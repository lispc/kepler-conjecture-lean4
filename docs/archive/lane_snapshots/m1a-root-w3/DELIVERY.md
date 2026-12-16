# DELIVERY — 车道 `m1a-root-w3`（M1a 第三波：LA26/LA27 同族根件）

- 开工 HEAD：`95947cad0eed15bd8819e0475853a941aa8f8331`；打包时 HEAD 已推进到 **`0c1d5a6093c5ceef78134ac71b1685f1ac0645b1`**（飞行中 95947cad→b2af07a9→d1bcc2a5→0c1d5a60）
- **kit 基座 = `95947cad`**；`git diff --stat 95947cad..0c1d5a60 -- lean/Kepler/Text/LocalAuto26.lean` 为空（目标文件在飞行中零改动）。kit 在 `95947cad`/`b2af07a9`/`d1bcc2a5`/`0c1d5a60` 上 `git apply --check -p1` 均**通过**（记录见 `head_at_pack.txt`）。
- 施工目录 `/tmp/m1a-root-w3/`（shadow olean lib + shadow src）；**本车道对主仓零写入**（收工时主仓 `git status --porcelain` 为空）。
- 纪律：只用 standalone lean（`nice -n 19 lean`，LEAN_PATH 指向 shadow lib；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器）；自有 lean 并发 = 1；**2-strike = 0**。

---

## 0. 一句话结论

**闭 2 件 LA26 根件：`PPBTYDQ_p26`（直接采用 LocalAuto1 已证的 `PPBTYDQ_concl`）与 `AXJRPNC_p26`（补齐 `w5sg3b_axjrpnc_p26` 的 `helim` 距离-2 月球消去：k=3 用 `IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23`，k=4/5/6 用弧长和 + `PPBTYDQ` + 扇形 `conv0` 成员性）；`#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`，`#check` 新旧 olean 逐字节相同。** 交付 1 份 per-file kit（纯改 `LocalAuto26.lean`），无新 kernel 模块。

---

## 1. 闭件表

| # | 件名 | 文件:行（收工文件） | 证明路径 | axioms |
|---|---|---|---|---|
| 1 | `PPBTYDQ_p26` | `lean/Kepler/Text/LocalAuto26.lean:1644` | `:= PPBTYDQ_concl u v p …`（LocalAuto1 W5c-F1 已证忠实孪生，实测标准三） | propext, Classical.choice, Quot.sound |
| 2 | `AXJRPNC_p26` | `lean/Kepler/Text/LocalAuto26.lean:1320` | `k=3`: `IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23` 与 `Lunar` 的共线性矛盾；`k≥4`: `w5sg3b_axjrpnc_p26` + 新证 `w3sg_helim_p26` | propext, Classical.choice, Quot.sound |

`helim`（`¬ Lunar (v p) (v (p+2))`）的证明结构（`LocalAuto26.lean:1047-1315`，private）：

- `w3sg_conv0_subset_convexHull`：`conv0_p2 {a,b} ⊆ convexHull ℝ {a,b}`（正系数组合；`mem_segment_iff_div`）。
- `w3sg_oiqkkep` / `w3sg_ppbtydq`：`OIQKKEP_concl` / `PPBTYDQ_concl` 的段前本地包装（Section C 在 Section B 之后，不能前向引用；两孪生均实测标准三）。
- `w3sg_d2_kill_p26`：两相邻边中一条 `≤ 2*h0`、另一条 `≤ cstab`（`hb`）⇒ `arcV` 和 `≤ arclength(2h0)+arclength(cstab) < π`（`arclength_2h0_cstab_p26`）⇒ `PPBTYDQ` 禁止 `0 ∈ convexHull`，而 `FAN_SUB_NOT_EQ_COLL_IN_CONV0`（扇形，经 `w5sg_clf2_p26`/`CVLF_LF_F`）给出 `0 ∈ conv0`，矛盾。
- `w3sg_short_k4_p26`：k=4 时坏边残基集 `ncard ≤ 2`（`isScsV39` 末合取），若第一弧两边皆坏（>2h0）则第二弧两边皆好；k=5 用 `DIST_LE2_BB_CASSE_5_p26`，k=6 用 `DIST_LE_2h0_IN_CASES_6_p26`。
- k=4 双坏时用 `LUNAR_COMM` 换到 `(p+2, p)` 弧。
- `LOCAL_FAN_IN_FF_NOT_COLLINEAR` 必须显式给 `(d := …)`，否则隐式 pair 推断触发 `isDefEq` 超时（本波实测，留给下一手）。

---

## 2. 新 kernel 模块清单

**无。** 两件的全部引擎都在 LA26 的既有 import 闭包内（LA1 的 `OIQKKEP_concl`/`PPBTYDQ_concl`，LA5 的 `FAN_SUB_NOT_EQ_COLL_IN_CONV0`/`CVLF_LF_F`/`LOCAL_FAN_IN_FF_NOT_COLLINEAR`，LA23 的 `IS_SCS_NOT_COLLINEAR_BBs_CASE_3_p23`）；LA27 的 `ne_step_mod_p27` 也在闭包内。未复制任何章节。

---

## 3. 未闭/未动件与原因

| 候选 | 状态 | 原因（实测/勘定） |
|---|---|---|
| `RRCWNSJ_p26` | 未动 | HOL RRCWNSJ.hl:248-861 为 ~610 行总装（CIZMRRH 三分 + lunar 分支经 `AXJRPNC` 后仍有 ~570 行 `CHANGE_*_SCS_MOD` / `B_BBS_MOD` 案 bash）。本轮预算内不可靠，主动放弃（非 2-strike）。 |
| `FEKTYIY_p27` | 未动 | 引擎 `AZIM_PI_ITER_LOCAL_FAN_p37` 在 LA37（实测标准三，且 LA37 闭包**不含** LA27 ⇒ 可无环 import）；但需给 LA27 新增 `import Kepler.Text.LocalAuto37` 并移植 ~150 行 azim-sum/`AZIM_COMPL_EXT` 终局。属“可攻但超预算”，不是硬阻塞。 |
| `JCYFMRP_p27` | 未动 | 依赖 `CUXVZOZ_concl`（LocalAuto1，实测 `sorryAx`；其根 `general_482_deformation_p21` 仍 sorry）。`CUXVZOZ_p21` 同时在假孪生黑名单。 |
| `TFITSKCv1_p27` / `TFITSKC_p27` | 未动 | 同一 `CUXVZOZ` 链 + `CHANGE_A_SCS_MOD` 折叠的非线性 LP，Lean 侧无引擎。 |
| `AURSIPD_p18` | 未动 | 依赖 `SUM_AZIM_EQ_ANGLE_LE4_FUN_p18`（LA18，源码 sorry）。 |
| `ASSWPOW_p25` / `UAGHHBM_p30` / `XWITCCN` / `URRPHBZ2` | 未动 | 首波/二波已勘为几何巨人或上游根链，未消耗预算。 |

---

## 4. per-file kit 与删除面核对

| kit | 增/删 | 删除面（逐行核对） | apply-check |
|---|---|---|---|
| `kit-LocalAuto26.diff` | +300 / −7 | 2 段过时 docstring（4 行）+ 2 个被闭件的 `sorry` 载体行（`sorry` 1 行；`PPBTYDQ` 签名末行 `:= by`→`:=`，statement 文本不变）；**无其它删除**，无 sorry 搬移 | ✅ `git apply --check -p1` @ `95947cad`/`b2af07a9`/`d1bcc2a5`/`0c1d5a60` |

- `grep sorry` 词频：原 11 → 新 9（减少 2 = 本车道闭件数；新声明 0 个 sorry）。实际 tactic `sorry`：5 → 3（`RRCWNSJ_p26`、`CARD_F_SY_IN_B_SY_p26`、`B_SY_LE_CSTAB_p26` 保持原样）。
- 新增声明全部 `private`（`w3sg_*`），无公共名冲突；`import` 面零新增。
- **statement 冻结**：`#check @PPBTYDQ_p26` / `#check @AXJRPNC_p26` 新旧 olean 输出除 axioms 行外**逐字节相同**（`logs/stmt_old.txt` vs `logs/stmt_new.txt`，`diff` 仅 9-10 行 axioms 不同）。

## 5. 预算自报

- 工具调用：约 **120 次**（含多次 shadow 编译、7 次 axiom/statement probe、kit 生成与 apply-check）。
- 墙钟：约 **55 分钟**（23:55–00:47）。
- 自有并发：1（lean 串行；等待并发 `lake build` 重建 LA35 期间只做只读侦察）。
- 2-strike：0。

## 6. 风险与给下一手的注记

1. **并发构建会瞬时删除 olean**：本波期间另一车道 `lake build` 重建 `LocalAuto35/LocalAuto27`，`LocalAuto35.olean` 一度缺失 ~20 分钟、shadow 编译中断。建议下一手在 shadow lib 里对依赖模块做**实文件快照**，或先确认 `LocalAuto35/LocalAuto27` 稳定。
2. **LEAN_PATH 顺序**：shadow lib 必须排在仓 `.lake/build/lib/lean` **之前**；本波一开始把仓路径留在前面，导致 probe 读到仓 olean（险些误判 axiom 面）。最终 `leanpath_shadow.txt` 已修正：shadow → packages → toolchain。
3. **隐式 pair 的 `isDefEq` 超时**：`LOCAL_FAN_IN_FF_NOT_COLLINEAR hlf (hedge i)` 会 5M heartbeats 超时；显式 `(d := (v i, v (i+1)))` 后 1 秒内通过。同类 `Classical.epsilon`/投影引理建议一律显式命名 pair。
4. **axiom 面复核**：两件在 shadow（基于仓内 LA1/LA5/LA23/LA27 olean）测得标准三；正式落库后建议重跑表 1 两件。`OIQKKEP_p26` 也实测标准三（未改源码）。
5. **未新建 kernel**：本波无需；`AXJRPNC` 的 `helim` 完全在文件内完成，`import Kepler.Text.LocalAuto27` 保持原样。
