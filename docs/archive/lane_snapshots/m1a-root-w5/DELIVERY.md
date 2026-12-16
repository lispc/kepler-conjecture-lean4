# DELIVERY — 车道 `m1a-root-w5`（M1a 第五波：剩余根件 + general_482 侦察）

- 开工 HEAD：`e81907dd48083c5c1840c2151887bd7dee58546d`；收工 HEAD：**`27fb643c4db993549b6e839ea50c9ad489c8a2e6`**（飞行中已落库 w4 的 `24c292c9`）
- 目标文件在 `e81907dd..27fb643c` 之间零改动；三份 kit 在开工/收工 HEAD 上 `git apply --check -p1` 均通过
- 施工目录 `/tmp/m1a-root-w5/`（kernel 快照 shadow lib：`cp -al` 硬链接，LEAN_PATH 排仓 `.lake` 之前）；主仓零写入
- 纪律：只 standalone lean（`nice -n 19 lean`）；自有并发 = 2（LA27 与 LocalConcl 并行一次，其余串行）；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；2-strike = 0

---

## 0. 一句话结论

**闭 3 个声明，`#print axioms` 全部恰 `[propext, Classical.choice, Quot.sound]`：`ASSWPOW_p25`（LA25）、`PQCSXWG1_p11`（LA11）、以及额外收下的 `PQCSXWG1_SYM_p21`（LA21，差 20 行，直接复用 LA11 新证）；锥出口 `ASSWPOW_discharged` / `PQCSXWG1_discharged` 由 sorryAx 翻为标准三。** `UAGHHBM_p30` 未闭（硬阻塞：`isScsV39 (restrictionCs1V39/2V39)` 全仓不存在，HOL 为 ~1600 行 RESA_TAC bash）；`general_482_deformation_p21` 按工单只做侦察，结论是它不是一个“根”，而是 LA21 内 **30 个 sorry 声明**的塔顶，且 `CUXVZOZ_discharged` 另有一道 `p21_anchor := sorry` 闸门（LocalConcl:1994），单独闭 general_482 不会去掉锥上的 sorryAx。

---

## 1. 闭件表

| # | 件名 | 文件:行（新文件） | 证明路径 | axioms |
|---|---|---|---|---|
| 1 | `ASSWPOW_p25` | `lean/Kepler/Text/LocalAuto25.lean:2050` | `MMs→BBs` 给 annulus 与 `a ≤ dist ≤ b`；`isScs` 经 `periodic2_mod_eq_p25`+`hdiag` 给 `2 ≤ dist`；`OIQKKEP_concl` 两次给两短弧 `arcV ≤ arcLength 2 2 (2h0)`；Mathlib 向量角三角不等式 `InnerProductGeometry.angle_le_angle_add_angle` + `arclength_lt_1553_p25` 给 `arcV < arcLength 2 2 √15.53`；移植 LA1 私有 `w5cF1_arclength222_eq_acos` kit（4 个新 private 引理）算 `cos = (8-15.53)/8`；`xrr = 8(1-cos(arcV))` 收口 | 标准三 |
| 2 | `PQCSXWG1_p11` | `lean/Kepler/Text/LocalAuto11.lean:1432` | 向量路线：`u=v1-v0`、`w=v2-v0`、`S=u×w`，`v3-v0 = (1/upsX)(2√D·S + D5·u + D4·w)`；三条距离恒等式 + 三积正性归约为 `deltaX/deltaX4/deltaX5/upsX` 的多项式恒等式（全部 `ring`，已用 sympy 预验）；`upsX = 4‖S‖²`，非共线经 `crossProduct_ne_zero_iff_linearIndependent` + `LinearIndependent.pair_iff'` + `collinear_iff_exists_forall_eq_smul_vadd` 保证 `upsX ≠ 0` | 标准三 |
| 3 | `PQCSXWG1_SYM_p21`（bonus） | `lean/Kepler/Text/LocalAuto21.lean:146` | 对换三元组 `(v0,v2,v1)` 调用 `PQCSXWG1_p11`；`deltaX` 的 `x1↔x2,x4↔x5` 对称性 `ring`；共线集置换；`mkSimplex1 = mkSimplex1_p11` 为 `rfl`。需给 LA21 新增 `import Kepler.Text.LocalAuto11`（无环，见 §5） | 标准三 |

新增声明全部 `private`（LA25 `w5asswp_*` 5 个；LA11 `w5pq_crossV` + 10 个 `w5pq_*`/`inner_w5pq_*`）；无公共名冲突。

### 锥出口实测（shadow LocalConcl，`e81907dd` 源 + 新 oleans）

| 出口 | 改前 | 改后 |
|---|---|---|
| `ASSWPOW_discharged` | sorryAx | **标准三** |
| `PQCSXWG1_discharged` | sorryAx | **标准三** |
| `PQCSXWG1_SYM_p21`（LA21 公共） | sorryAx | **标准三** |
| `CUXVZOZ_discharged` | sorryAx | sorryAx（`p21_anchor` + general_482，见 §3） |
| `JCYFMRP_p27` / `TFITSKC_p27` | sorryAx | sorryAx（经 CUXVZOZ_concl） |

---

## 2. 未闭件与原因

| 件 | 状态 | 原因（实测） |
|---|---|---|
| `UAGHHBM_p30`（LA30:1204） | 未闭（侦察完成） | `scsArrowV39 {s} {t | t ∈ subdivV39 s i j c}` 需要 (a) 列表中每个 `t` 的 `isScsV39`，(b) `MMsV39 s = ∅ ∨ ∃ t∈subdiv, MMsV39 t ≠ ∅`。(a) 缺 `isScsV39 (restrictionCs1V39 s i j c)` / `(restrictionCs2V39 s i j c)` —— **全仓不存在**（仅 `restrictionTyp1/2V39` 有 isScs 证，LA1:2300/2468；cs1/cs2 只在 LA1:915-925 有定义）。LA30 Section D-G 的 `c = am` 链、`BBINDEX_*`/`MM_IS_NOT_2EMPTY_*` 都已在位，`psort`/`override` 工具也齐，但 21 个合取项的 override 重写（HOL RESA_TAC ~1600 行）与四分支 fork 装配仍未做。 |
| `general_482_deformation_p21`（LA21:1161） | 未闭（仅侦察，见 §3） | 依赖 LA21 内 30 个 sorry 声明 + 缺失跨车道桥（taustar/BBprime 最小化、Polar_fan `AZIM_DIHV_SAME`、nonlinear registry 注入）。 |

**没有“试了没过”的件**（2-strike = 0）；UAGHHBM/general_482 是侦察后主动放弃，未消耗证明预算。

---

## 3. 侦察工单：`general_482_deformation_p21`（LA21）

### 3.1 事实

- 语句（LA21:1161）以 `h : mainNonlinearTerminalV11_p21`（= `∀ y : Fin 6 → ℝ, MainNonlinearTerminalV11_p21 y`，纯六元数值前提）为前提，结论 `dist (v p1) (v p2) = 2`；HOL 锚 `CUXVZOZ.hl:3649`，640 行 strata dispatch。
- **它不是根**：LA21 内开工时共 **30 个 sorry 声明**（本波闭掉其中 `PQCSXWG1_SYM_p21`，剩 29），general_482 是塔顶。按节：
  - Section A/B simplex 完成 kit（10）：`PQCSXWG1_SYM_p21`（**本波已闭**）、`simplex_unique_p21`、`mk_simplex_uniq_p21`、`deform_simplex_decrease_edge23_p21`、`deform_simplex_684_pent_p21`、`mk_planar_unique_p21`、`mk_planar2_continuous_p21`、`collinear_expand_p21`、`deform_planar_p21`、`deform_planar_second_version_p21`。
  - Section E BBs/fan 运输（7）：`azim_dominated_split_p21`、`VV_SUC_EQ_IVS_RHO_NODE_PRIME_p21`、`vv_azim_le_alt_p21`、`vv_split_azim_alt_p21`、`interior_angle1_azim_scs_p21`、`deformation_BBs_p21`、`deformation_BBs_ALT_p21`。
  - Section F assumption reductions（3）：`a_/b_/azim_assumption_reduction_p21`。
  - Section G obtuse kit（6）：`WNWSHJT_ALT_p21`、`dih_x5_mono_p21`、`dih_obtuse_mono_p21`、`dih_obtuse_mono_b_p21`、`dihV_obtuse_mono_a/b_p21`。
  - Section H 终端链（3）：`MMs_minimize_tau_fun_p21`（NEEDS taustar/BBprime lane）、`tau3_taum_nonplanar_p21`（NEEDS `DIHV_EQ_DIH_Y`）、`tau3_azim_p21`（NEEDS Polar_fan `AZIM_DIHV_SAME_STRONG`）。
- **第二道闸门**：`LocalConcl.CUXVZOZ_discharged`（:4722）已经是 `CUXVZOZ_p21 p21_anchor`，而 `p21_anchor : mainNonlinearTerminalV11_p21 := sorry`（LocalConcl:1994）；LocalConcl 注释明说「no bridge from `mnt11` exists yet」。所以即使 general_482 真证，`CUXVZOZ_discharged` 仍带 sorryAx，直到补出 `main_nonlinear_terminal_v11 → mainNonlinearTerminalV11_p21` 的桥。
- **LA24 案库不可复用**：LA24 是 `XWITCCN_CASE_*/UXCKFPE` 一类的 SCS 最小化者 k=3..6 案库（`SgtrnafKernel` 路线），与 general_482 的 deformation/strata + 六元数值银行不是同一类对象；无公共引理可搬。
- 体量估计：640 HOL 行的最终 dispatch 对应约 600–900 Lean 行；其 29 个上游 sorry 约 1500–2500 Lean 行（其中 Section E/F 依赖的 fan/azim 桥最重）。**不建议作为单件根任务派发**。

### 3.2 建议工单（按依赖序）

1. **Section A 先行**：`PQCSXWG1_SYM_p21` 已闭（本波）；接着 `simplex_unique_p21` / `mk_simplex_uniq_p21`（纯度量唯一性，LA21 已有 `re_eqvl_pos_pos_p21`/`homog_2x2_p21`）→ 三个 deform_* 巨件。收益：解除 general_482 的 completion 输入。
2. **Section G 先行**（最便宜）：`dih_x5_mono_p21`/`dih_obtuse_mono*`/`dihV_obtuse_mono_a/b` 是单变量微积分/三角单调，`delta_x5_delta_x6_p21`/`square_add_neg_lemma_p21` 已证；预计 200–400 行可全清。
3. **Section H 桥**：`GGs_minimize_tau_fun_p21` 需先把 taustar/BBprime 最小化 lane 并入 LA21 闭包（或用 LA1 的 `MMs` 定义直接展开）；`tau3_taum_nonplanar`/`tau3_azim` 需 Polar_fan 的 `AZIM_DIHV_SAME` 桥。建议单独开「Polar_fan/taustar 桥」车道。
4. **Section E/F 巨件**：`deformation_BBs`/`_ALT` 与三条 assumption reduction，HOL 数百行；应在 Section A/G 之后。
5. **general_482 本体**：最后做 640 行 strata dispatch。
6. **并行的独立交付**：`p21_anchor` 桥（`main_nonlinear_terminal_v11 → mainNonlinearTerminalV11_p21`）。没有它，1–5 全部完成也不会让 `CUXVZOZ_discharged` 去掉 sorryAx。建议把它作为账本上显式的独立债项。

---

## 4. kit 与删除面核对

| kit | 增/删 | 删除面逐行核对 | apply-check |
|---|---|---|---|
| `kit-LocalAuto25.diff` | +191 / −9 | 1 行 `sorry` + 8 行过时 docstring（`skeleton sorry`/`NEEDS: BBS→fan kit…`）；**无其它删除** | ✅ @ `e81907dd` 与 `27fb643c` |
| `kit-LocalAuto11.diff` | +268 / −3 | 1 行 `sorry` + 2 行过时 docstring；**无其它删除** | ✅ 同上 |
| `kit-LocalAuto21.diff` | +21 / −4 | 1 行 `sorry` + 3 行过时 NEEDS 注释；另 +1 行 `import Kepler.Text.LocalAuto11` | ✅ 同上 |

- 新增 `sorry` = 0；新增公共声明 = 0（全 private，除被闭件本身）。
- 三份 kit 在干净副本上 `git apply -p1` 后与 `Work_*.lean` **逐字节相同**（roundtrip 已验，收工 HEAD `27fb643c`）。
- statement 冻结：
  - `ASSWPOW_p25`：新旧 olean 的 `#check @` 输出**逐字节相同**（`logs/stmt_asswp_old.txt` vs `logs/stmt_asswp_new.txt`，仅 axioms 行不同）。
  - `PQCSXWG1_p11`：签名即 `PQCSXWG1_concl_p11`（def 未动，diff 仅插入 private helper + 替换 sorry）；`#check @PQCSXWG1_p11 : PQCSXWG1_concl_p11`。
  - `PQCSXWG1_SYM_p21`：diff 仅替换注释 + sorry，签名行未动。
- 集成（shadow，standalone lean，全部 EXIT=0）：
  - `LocalAuto11` / `LocalAuto21` / `LocalAuto25` 重编（8 s / 20 s / 10 s）；
  - 直接消费者 `LocalAuto27`（`import LocalAuto25`）重编 EXIT=0；
  - `LocalConcl`（`e81907dd` 源，13969 行）用新 oleans 全量重编 **EXIT=0**（两次，第二次含 LA21，1m47s）；无名字冲突/import 环/statement 不匹配。
  - 注：集成期间并发 `lake build` 瞬时删过仓内 `PackingAuto13/18.olean`，故全部集成跑在硬链接快照上（`leanpath.txt`：shadow → packages → toolchain）。

---

## 5. 预算自报

- 工具调用：约 **115 次**（侦察/读 ≈55，sympy 2，standalone lean ≈22，kit/拷贝/核对 ≈15，其余 git/grep）。
- 墙钟：约 **2 h 30 m**（00:45–01:16）。
- 自有并发：峰值 2（LA27+LocalConcl 并行一次；其余串行）；未触发 2-strike。
- 主仓写入：0（`git status` 中的 ` M Fan.lean/LocalAuto6.lean/LocalAuto26.lean` 均为其它车道）。

---

## 6. 风险与交班

1. **LA21 新增 import**：`LocalAuto21` 现在 `import Kepler.Text.LocalAuto11`。已确认无环（LA11 仅被 LocalConcl import；LA11 闭包不含 LA21）且 LocalConcl 闭包不变（它本来就 import 两者）。代价：LA21 单独构建要先建 LA11。若编排者不接受 import 面变化，可删掉 `kit-LocalAuto21.diff` 的 import 行与 `PQCSXWG1_SYM_p21` 证明（LA25/LA11 两份 kit 独立成立）。
2. **代码重复**：LA25 的 `w5asswp_arclength222_eq_acos` 是 LA1 私有 `w5cF1_arclength222_eq_acos` 的逐字移植（连同 3 个 atn2 小引理）。LA1 若改这些引理，需镜像；反之可考虑后续提升为公共件去重。
3. **多项式恒等式脆性**：`PQCSXWG1` 的 `key3/key4/key5` 与 `deltaX` 对称性都用 `simp only [deltaX, deltaX4, deltaX5, upsX]; ring` 直接展开。若上游改 `deltaX*` 的 body，这三处 `ring` 需同步（statement 不受影响）。
4. **`p21_anchor` 是 CUXVZOZ 的真正闸门**：本波实测 `CUXVZOZ_discharged` 仍 sorryAx；`JCYFMRP_p27`/`TFITSKC_p27` 也因此仍 sorryAx。建议账本把「mnt11 → p21 terminal bank 桥」列为独立可派发件，而不是折在 general_482 里。
5. **`UAGHHBM` 的下一位**：先写 `isScsV39 (restrictionCs1V39 s i j c)` / `(restrictionCs2V39 …)` 两条（可先只做 cs2，再 cs1），这是纯 override/psort 簿记；LA30 已有 `comp_psort_p30`/`a_psort_p30`/`b_psort_p30`/`override` 与 Section D-G 全部索引引理可复用。做完后再看 fork 装配是否只剩 `MMs` 非空选择。
6. **HEAD 漂移**：收工 HEAD `27fb643c`（w4 已落库 `24c292c9`）。三份 kit 均在该 HEAD apply-check 通过；若集成前 HEAD 再推进，只需重跑 `git apply --check -p1`（目标文件 LA11/LA21/LA25 目前无并发车道在飞）。
