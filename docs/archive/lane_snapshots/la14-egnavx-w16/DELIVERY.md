# la14-egnavx-w16 交付

## 一句话结论

**EGHNAVX 闭**（`local_lemmas.hl:7170` 五合取，无条件，标准三）；其最后一条先决
`MONO_AZIM_AS_BTA_I`（hl:6448）已从 LA35 条件形升级为**无条件形**（新证回卷支
`w16_noWrap`，KCHMAMG + `SEQUENCE_OF_RHO_NODE_IS_SUC` 路线）；LA14 全文件
`lake env lean` **exit 0 / 0 error / sorry 9→9**（0 新增、0 搬移），kit **+921 / -0**。

## 闭件表

| 件名 | 文件·行 | HOL 锚 | `#print axioms` |
|---|---|---|---|
| `CONV02_SU_CONV2` | `LocalAuto14.lean:5554` | `Geomdetail.CONV02_SU_CONV2` | `[propext, choice, Quot.sound]` |
| `AZIM_EQ_PI_ALT` | `LocalAuto14.lean:5634` | `local_lemmas.hl` AZIM_EQ_PI_ALT（LA2 private `w11_azim_pi_iff_affLt` 的公开复制） | 同上 |
| `w16_affGe_empty_singleton` | `LocalAuto14.lean:5745` | `AFF_GE_EQ_AFFINE_HULL` + `AFFINE_HULL_1`（`aff_ge {x} ∅ = {x}`） | 同上 |
| `w16_smul_mem_affGe` | `LocalAuto14.lean:5791` | 射线引理 `t≥0 → t•u ∈ aff_ge {0}{u}` | 同上 |
| `w16_smul_mem_affLt` | `LocalAuto14.lean:5798` | 射线引理 `t<0 → t•u ∈ aff_lt {0}{u}` | 同上 |
| `w16_affGt_empty_subset` | `LocalAuto14.lean:5805` | `aff_gt ∅ S ⊆ aff_gt {0} S`（`0∉S`） | 同上 |
| `w16_noWrap` | `LocalAuto14.lean:5867` | `local_lemmas.hl:6740-6927`（回卷支 `vb-va=-π` 消解） | 同上 |
| **`MONO_AZIM_AS_BTA_I`** | `LocalAuto14.lean:6145` | `local_lemmas.hl:6448`（无条件形） | 同上 |
| **`EGHNAVX`** | `LocalAuto14.lean:6211` | `local_lemmas.hl:7170` | 同上 |

另加 private 支撑件：`w16_dot3_*` / `w16_coe_cross3` / `w16_cross3_dotL,R` /
`w16_dot3_self_pos` / `w16_cross3_ne` / `w16_smul_of_collinear0` / `w16_lf2` /
`w16_affLt_coeffs` / `w16_affLt_of_coeffs` / `w16_affsign_single` /
`w16_cross3_dot_eq` / `w16_triple_identity`（全部标准三，含于 17 条 axioms 行内）。

## MONO_AZIM 的无条件化路径

HOL 原证（hl:6457-6927，480 行）的两条支：

1. **非回卷支**（`vb ≥ va`）：LA35 已闭的 `monoWindowNowrap_p35`
   （= `NEXT_PRO_IMP_ALLS_STRICT_p35` + `monoStepOrbit_p35`）直接供给；
   `monoStepOrbit_p35` 的三角核（`monoStepCore_p35`：`JBDNJJB` + `pmCrossGeAll_p35`）
   把唯一残差压成析取 `azim ≤ azim ∨ (azim = π ∧ next = 0)`。
   **本轮实测 `#print axioms` 为标准三**（非 sorry 传递），故按纪律可消费。
2. **回卷支**（`vb - va = -π`，即 `va = π ∧ vb = 0`）：本轮新证 `w16_noWrap`，
   与 HOL 逐步对应：
   - `AZIM_EQ_0_ALT` → `vv(i+1) ∈ affGt {0,v0} {vv1}`；
     `AZIM_EQ_PI_ALT`（本轮公开化）→ `vv i ∈ affLt {0,v0} {vv1}`；
   - `OPPOSITE_SIDES_IMP_INTER`（w15 闭）→ `conv0 {vv(i+1), vv i} ∩ aff{0,v0} ≠ ∅`，
     交点 `p = t • v0`；
   - **A 支（t ≥ 0）**：`CONV02_SU_CONV2` + `CONV_SUBSET_AFF_GE` + `fan7`
     得 `affGe{0}{v0} ∩ affGe{0}{vv i,vv(i+1)} = affGe{0}∅ = {0}`，故 `p = 0`；
     `0 ∈ conv{vv(i+1),vv i}` → `collinear {0,vv i,vv(i+1)}`，
     抵触 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`；
   - **B 支（t < 0）**：`conv0 ⊆ affGt{0}{vv(i+1),vv i}` + `p ∈ affLt{0}{v0}`
     给出 `circular_p2 V E`；`KCHMAMG` 得平面 `A`（`V ⊆ A`、`0 ∈ A`）；
     `SEQUENCE_OF_RHO_NODE_IS_SUC`（取 `v=v0`, `l=i+1`, `P=A`,
     `e=v0×vv1`）得 `azim 0 e v0 (vv i) < azim 0 e v0 (vv(i+1))`；
     再由 `affGt/affLt` 系数表示 + 标量三重积
     `((v0×vv1)×v0)·vv1 = |v0×vv1|² > 0` 与 `JBDNJJB` 夹出
     `sin(azim(vv i)) < 0 < sin(azim(vv(i+1)))`，配合 `SIN_AZIM_NEG_PI_LT`
     与严格单调矛盾。
3. 组装：`monoWindowNowrap_p35` 吃 `hnowrap = w16_noWrap`，再经
   `hbta` 换回 `bta i ≤ bta j`。

与 w15 工单的差异：工单点名的 `SIN_AZIM_MUTUAL_SROSS` / `AFF_GT_2_1` 未单独移植——
前者由公开 `JBDNJJB` + 标量三重积恒等式替代（`w16_triple_identity`），后者由
`affGt_pair_iff` + `AFF_LT_2_1` 替代；`CONV02_SU_CONV2` 按工单新证（~35 行）。

## EGHNAVX 合取组装表

| # | 合取 | 来源 |
|---|---|---|
| 1 | `bta 1 = 0` | `FIRST_EQ0_LAST_LT_PI`（LA5，已闭） |
| 2 | `bta (k-1) ≤ π` | `FIRST_EQ0_LAST_LT_PI` |
| 3 | `∀ i j, i<j → j<k → bta i ≤ bta j` | **`MONO_AZIM_AS_BTA_I`（本轮闭）** |
| 4a | `bta i = 0 ∧ i<k → ∀ j, 0<j<i → interiorAngle1 0 FF (vv j) = π` | `CNVX_IMP_INTERIOR_ANGLE_PI`（w15 闭），`l=i`、`U={ρ^n v0 \| n≤i}`、`P=affineSpan{0,v0,vv1}`（`plane_p2` 由 `¬Collinear{0,v0,vv1}` 供），`U⊆P` 由 4b 的 `affGt` 包含 + `AFF_GT_SUBSET_AFFINE_HULL` |
| 4b | `{vv n \| 0<n≤i} ⊆ affGt {0,v0} {vv1}` | `bta n = 0`（单调 + `hbi`）→ `azim=0` → `AZIM_EQ_0_ALT` |
| 5a | `bta i = bta(k-1) ∧ 0<i<k-1 → ∀ j, i<j<k → interiorAngle1 ... = π` | 先 5b 得 `affGt`；再 `CNVX_IMP_INTERIOR_ANGLE_PI`（`v=ρ^i v0`、`l=k-i`、`U={ρ^n(ρ^i v0) \| n≤k-i}`、`P=affineSpan{0,v0,vv(k-1)}`），`U⊆P` 由 5b + 周期 `ρ^k v0 = v0` |
| 5b | `{vv n \| i≤n<k} ⊆ affGt {0,v0} {vv(k-1)}` | 单调夹出 `bta n = bta(k-1)` → `azim_eq_azim_iff` |

陈述注记：HOL 合取 4/5 中的自由 `i` 在 Lean 里统一为 `∀ i, (4) ∧ (5)`；
集合 `{vv k | 0<k ∧ k≤i}` 的 HOL 绑定变量遮蔽按 `{z | ∃ n, 0<n ∧ n≤i ∧ vv n = z}` 落地。
`1 < k`（用于 `vv 1 ≠ v0`）由局部扇至少两顶点（`LOCAL_FAN_NOT_V_SING` + fan1）推出，HOL 未显式。

## boundary 剩余缺口

`zlz_wedge_boundary_p14`（LA14:5070，仍 sorry）的 HOL 证明（`ZLZTHIC.hl:3130-3260`）
依赖清单与现状：

| 依赖 | 状态 |
|---|---|
| `zlz_azim`（LA14 `zlz_azim_p14`, hl:1664） | **仍 sorry（SF-99）——唯一阻塞** |
| `EGHNAVX` | **本轮闭** ✓ |
| `CVX_LO_IMP_LO` / `DETER_RHO_NODE` / `ITER_CARD_MINUS1_EQ_IVS_RN1` / `LOCAL_FAN_IMP_IN_V` / `LOFA_IMP_LT_CARD_SET_V` / `LOFA_IN_V_SO_DO_RHO_NODE_V` / `LOCAL_FAN_IVS_IN_V` / `WEDGE_IN_FAN_RHOND_IVS_RHOND` / `PROPERTIES_GENERIC_LOCAL_FAN_p9` / `XRECQNS_UPDATE_p37` | 全在树上，`#print axioms` 均标准三 ✓ |
| `WEDGE_GE_WEDGE`（REUHADY.hl:77） | 已移植为 `wedgeGeWedge`（`PackingAuto24.lean:193`，标准三），但**不在 LA14 的 import 面**——合并时需 `import Kepler.Text.PackingAuto24` 或本地复制（~40 行） |

即：`zlz_wedge_boundary_p14` 剩余 = **`zlz_azim`（SF-99）** + `WEDGE_GE_WEDGE` 的
import/复制 + 装订（HOL 原证其余部分）。LA14 其余 sorry（`XIV_DEFORMATION_p14`、
`XIV_ECAU_p14`、`XIV_ECAU_BACK_p14`、`ZLZTHIC_p14`）不在 `zlz_wedge_boundary` 的直接依赖里
（`XIV_*` 属 `ZLZTHIC` 装订层）。下游 `EGHNAVX1_ALT`（LA38:2634）、
`EGHNAVX_COLL_SCS_p18`（LA18:501）随本轮 EGHNAVX 解除阻塞。

## kit 删除面核对

- `la14_w16.patch`：**+921 / -0**（唯一 `-` 行是 diff 头 `--- a/...`）。即零删除：
  未删任何 sorry 行、未改任何既有陈述/注释；唯一非追加改动是文件头新增
  `import Kepler.Text.LocalAuto35` 一行。
- LA14 `sorry` 计数：基 **9 → 后 9**（`grep -c`，其中 3 处在注释；实际 sorry body 6 处未动）。
- `patch -p1` apply-check：在开工 HEAD 的 LA14 上 `--dry-run` 与实打均通过，
  结果与 post 文件 `diff -q` 为空（见 `logs/` 与 Evidence.md）。
- 开工 HEAD `3403d723` → 收工 HEAD `1de7a0ba`（主仓被其他 lane 推进）；LA14 tracked
  内容未变（`git diff --stat -- lean/Kepler/Text/LocalAuto14.lean` 为空）。

## 预算自报

约 **96/120** 次工具调用、约 2h。2-strike 记录：

- LA35 olean 被并行 lane 重建（`LocalAuto35.olean` 消失约 20 min），首轮编译报
  `unknown module prefix`/object file missing，等待后恢复（非代码问题）；
- `obtain`/`rcases` 会清空被解构的局部定义（`hlf2`），导致后续 `unknown identifier`
  （改用 `hclf2.1`）1 轮；
- V3 的 `⬝ᵥ` 展开为 `WithLp.ofLp` 形式，自定义 dot 引理需配
  `WithLp.ofLp_add/smul` + `dotProduct_add/smul` 归一 1 轮；
- 定理陈述中的 `{vv n | p n}` 集合 builder 解析异常（`Invalid pattern`），改为
  显式 `{z | ∃ n, p n ∧ vv n = z}` 1 轮。

未使用 `lake build` / `auto_gate.sh` / 官方地图仪器；自有并发实际为 1（≤3）。

## 风险

1. **LA14 新增跨 lane import `Kepler.Text.LocalAuto35`**（LA35 编译约 25 min CPU）。
   已核实无 import 环（LA35 闭包不含 LA14，反之亦然）。若合并方不接受重依赖，
   备选：把 `monoStepCore_p35`/`monoStepOrbit_p35` 及私有依赖
   （`azimAddTriple_p35`/`pmCrossGeAll_p35`）复制进 LA14（约 300 行，全部标准三）。
2. `w16_noWrap` 依赖 LA5 的 `KCHMAMG`、`SEQUENCE_OF_RHO_NODE_IS_SUC`、
   `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` 与 LA14 的 `OPPOSITE_SIDES_IMP_INTER`（w15 闭）——
   均为已闭公开件，`#print axioms` 标准三。
3. `AZIM_EQ_PI_ALT` 是 LA2 private `w11_azim_pi_iff_affLt` 的公开复制（~110 行，含
   `w16_affLt_coeffs`/`w16_affLt_of_coeffs`）。合并时建议把 LA2 的 private 改为调用本件去重。
4. 双胞胎：`w16_lf2` ↔ LA14 private `w15_lf2`；`w16_dot3_*`/`w16_cross3_*` ↔ LA14
   既有 private `dot3_*`/`cross3_*`；`w16_smul_of_collinear0` ↔ private
   `smul_of_collinear0_p14`。kit 保持自包含（便于独立复核），合并时可直接改调原件去重。
5. EGHNAVX 的 `1 < k` 由局部扇结构推出（HOL 未显式），若后续在 `k=0/1` 边界另有
   用法需复核。
6. 未消费任何仍 sorry 的件：`MONO_AZIM_AS_BTA_I` 消费 LA35 条件形（`#print axioms`
   标准三）+ 自证 `w16_noWrap`；`EGHNAVX` 消费 `MONO_AZIM_AS_BTA_I` +
   `FIRST_EQ0_LAST_LT_PI` + `CNVX_IMP_INTERIOR_ANGLE_PI`（w15 闭）。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-egnavx-w16/LocalAuto14.lean`（post-patch 全文件，6387 行）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/la14_w16.patch`（+921 / -0，apply-check 通过）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/Work.lean`（独立自包含版，`import LocalAuto14 + LocalAuto35`，全部 `#print axioms`）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/logs/la14_w16_full.log`（全文件编译，exit 0 / 0 error / 17 条 axioms 行）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/logs/la14_w16_work.log`（Work.lean 编译）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/logs/Probe2.lean`、`Probe3.lean`（boundary 依赖的 axioms 探针）
- `~/c17_backup/lane_snapshots/la14-egnavx-w16/Evidence.md`
