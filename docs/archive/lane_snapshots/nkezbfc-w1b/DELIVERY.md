# DELIVERY — wave B：`EJRCFJD_ALT2` 真证

- 车道：`nkezbfc-scout`（施工 wave B）；主仓 HEAD `ce1fed96`（2026-11-09）；**主仓零改动**，
  只交 patch（按用户指示走 `/tmp`）。
- 产物：
  - 源文件：`/tmp/nkezbfc-b/Kepler/Text/LocalFanNkezbfcAlt2.lean`（快照副本
    `~/c17_backup/lane_snapshots/nkezbfc-w1b/LocalFanNkezbfcAlt2.lean`）
  - Patch：`~/c17_backup/lane_snapshots/nkezbfc-w1b/patch.diff`（新增
    `lean/Kepler/Text/LocalFanNkezbfcAlt2.lean`；`git apply --check` OK，空树应用后逐字节相同）
  - 日志：`logs/c42.log`（最终岛编译，零 warning）、`logs/probeB_pre.log`（开工前逐件 axioms 盘点）

## 1. 件数 / 行数

| 项 | 值 |
|---|---|
| 文件 | 1 个（新文件；未写入主仓） |
| 行数 | **729**（含文件末尾探针；主体 723 行） |
| 公开声明 | **1**：`pB_EJRCFJD_ALT2`（= LA2:1589 的陈述，逐字同形） |
| private 辅助 | **22**（切片恒等式 / 基数 / `setSum` 重索引 / 加权和 / generic 保持 / 小代数） |
| 探针 | 4 条 `#print axioms`（目标 + 3 个关键辅助件） |

## 2. 岛编译 RC

```bash
cd lean
nice -n 19 lake env lean -R /tmp/nkezbfc-b \
  -o /tmp/nkezbfc-b/build/Kepler/Text/LocalFanNkezbfcAlt2.olean \
  /tmp/nkezbfc-b/Kepler/Text/LocalFanNkezbfcAlt2.lean
```

**RC=0**（编译前池内 `bin/lean` 进程数 = 0；import olean 全部新鲜：LA6/LA9/LA37 OK；零 warning，见 `logs/c42.log`）。

## 3. axioms 输出（逐字）

```
'Kepler.Text.pB_EJRCFJD_ALT2' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Kepler.Text.LocalFanNkezbfcAlt2.0.Kepler.Text.pB_face_eq_slicef' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'_private.Kepler.Text.LocalFanNkezbfcAlt2.0.Kepler.Text.pB_sum_azim' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'_private.Kepler.Text.LocalFanNkezbfcAlt2.0.Kepler.Text.pB_generic_slice' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

→ 目标件 **标准三**（无 `sorryAx`、无新增公理）。LA2:1589 的 `sorry` 句在语义上被本件替代
（主仓文件未动；接线见 §5）。

**陈述同一性机器检查**（`logs/typecheck_tmp.log`，RC=0）：把 LA2:1589 的 `EJRCFJD_ALT2`
**证明项** `@Kepler.Text.EJRCFJD_ALT2` 赋给本件目标的完整陈述类型——类型检查通过
⇒ 两个陈述 defeq（除隐式参数外逐字同形）。

## 4. 开工前机器盘点（用户要求的「先列后写」）

`logs/probeB_pre.log` 逐条 `#print axioms` 的结论：

- **在库且 std3，可直接消费**：`EJRCFJD`（LA6:6763）、`SUM_INTERIOR_AGL_LEMMA`（LA6:6100）、
  `DETERMINE_FV2`、`CONDS_IN_V_PRIME_NUM(2)`、`POINTS_IN_HAFL_CIRCLE`、
  `CARD_V_TWO_HAFL_CIRCLE`、`PROVE_SLICING_FAN`、`HYP_LEMMA`、`LOFA_IMP_BIJ_FF_V`、
  `LT_CARD_MONO_LOFA`、`LOCAL_FAN_RHO_NODE_PROS`、`IVS_RHO_NODE1_DETE`、
  `AFF_LT_SUBSET_AFF11_p37`、`COLLINEAR_ONCE_VEC_0`、`AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL`、
  `aff_ge_INTER_aff_lt`、`E_PRIME_SUBSET_E`、`V_PRIME_SUBSET_V`、
  `WEDGE_IN_FAN_LOFA_DETER2`、`aff_ge_eq_aff_gt_union_aff_ge`。
- **不在库（LA2 未完成声明，按「立即报」）**：`ejr_generic`、`CARD_SLICEF`、`CARD_SLICEV`、
  `CARD_SLICEV_LT`、`COMPATIBLE_BW_TWO_LEMMAS2_ALT`、`EJRCFJD_ALT2`、`ejr_distinct` 全是
  `sorryAx`。本件**全部重证**（不消费它们）：
  - `ejr_distinct` → 主件内 `hvw`（用 `pB_mem_affGt_self` + `WEDGE` 矛盾）；
  - `vPrime=slicev`、`ePrime=slicee`、`fv=slicef` → `DETERMINE_FV2` + `order_p2` 最小性；
  - `CARD_SLICEV(_LT)` / `CARD_SLICEF` → `CARD_V_TWO_HAFL_CIRCLE` + `LOFA_IMP_BIJ_FF_V`
    + `LOFA_IMP_CARD_FF_V_EQ`；
  - `ejr_sum` → `pB_sum_azim`（从 `SUM_INTERIOR_AGL_LEMMA` + 轨道重索引推导）；
  - `ejr_generic` → `pB_generic_slice`（HOL `localization.hl:1074-1170` 路线重证）。

## 5. 与 `hNKE` / NKEZBFC 的接线（stepB 车道可直接消费）

本件证明的陈述与 LA2:1589 `EJRCFJD_ALT2` **逐字同形**（p2 词汇：`convexLocalFan_p2` /
`slicev_p2` / `slicee_p2` / `slicef_p2` / `tauFun_p2` / `solLocal_p2` / `generic_p2`）。
LA9 的 `EJRCFJD_concl_p9`（LA9:3076）只是同一命题的 p9 渲染（`slicev_p9`/`order_p9` 与
p2 版定义体逐字相同，defeq），因此：

1. stepB 车道在 LA14 下游新文件里 `import Kepler.Text.LocalFanNkezbfcAlt2`；
2. `have hconcl : EJRCFJD_concl_p9 := pB_EJRCFJD_ALT2 hcl hv hw hcol hsub`
   （defeq 直取；若需要可加一行 `show EJRCFJD_concl_p9 from …`）；
3. `NKEZBFC_PREP_p9 hconcl` 现在只剩 `p9_main_induction` 的 **`stepB` 槽**：
   `exact NKEZBFC_PREP_p9 hconcl` 里的 `sorry` 被本件 + stepB 真证替代。

**结论：`hNKE` 的剩余缺口从「EJRCFJD_ALT2 + stepB」收缩为 **仅 stepB 一件**
（外加 NKEZBFC_PREP_p9 的 ~60–120 行组装；`EJRCFJD` 前提已由本件 std3 供给）。**

## 6. 行数超预算的披露（AGENTS §7 诚实边界）

- 预算 400–600 行；实际 **729 行（+21%）**。**没有截断/凑数**：目标 7 合取全部真证、std3。
- 超支的两块（侦察估行偏低）：
  1. `pB_sum_azim` 加权和重索引（HOL `ejr_sum` 186 行）——实际 ~130 行；
  2. `pB_generic_slice` generic 保持（HOL `ejr_generic` 97 行）——实际 ~90 行；
  另加切片恒等式 / 基数 ~200 行（侦察原估 150–250）。
- 若要求压到 ≤600：只能删注释/空行/合并小件（预计可省 30–50 行），或把 generic 保持拆到
  下一件（但那会让本件目标不完整）。**请裁决：接受 729 行完整件，还是做一轮纯格式压缩。**

## 7. 闸门自查

- 禁词（code lines）：`sorry`/`admit`/`native_decide` **NONE**；`axiom` 声明 **NONE**
  （文件末尾只有 `#print axioms` 探针）。
- comment depth：**max=1 final=0**。
- import 闭包：`Kepler.Text.LocalAuto6` + `LocalAuto9` + `LocalAuto37`；**不含 `LocalAuto14`**
  （LA37 的 import 闭包已核对：LA1/LA4/AzimBridge/LA5/LA17/LA6/PlanarityAngle，均不经 LA14）。
- 主仓 tracked 零改动；新文件**未写入主仓**（只交 patch）。
- 池并发：编译前 `ps` 检查 0 个 `bin/lean`；单文件编译。
