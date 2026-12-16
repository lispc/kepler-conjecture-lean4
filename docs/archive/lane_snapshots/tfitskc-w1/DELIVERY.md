# DELIVERY — lane `tfitskc-w1`（TFITSKC 波阶梯三档全绿）

- 日期: 2026-11-13
- 车道: `tfitskc-w1`（工作区 `/tmp/tfitskc-w1/`；主仓 tracked 与主仓 .lake **零写入**——岛协议）
- 基线: 主仓**工作树未 commit 态** = HEAD `3cb72c17` + jv23（LA29 V2∉叉 + PROPERTIES_GENERIC_p29）
  + tfitskcv1（LA27 K2 = TFITSKCv1_p27 真证）。三笔 patch 全部相对此基线生成；
  若编排者已先落库 jv23/tfitskcv1，patch 对新 HEAD 同样适用（基点字节相同）。
  机器当日三次重启致 /tmp 清空 + 两次失联，车道 09:48 从工作树重建，三档一次跑通。
- 编译纪律：全程单 lean（nice 19 岛编），编译前 pressure=1、pgrep lean ≤1；未碰 Graphs/Interval 分片。

## 0. 结论（一句话）

**三档全部落地并真证**：`TFITSKC_p27`（LA27，13 行包装）→ `JCYFMRP_V2_p29` 的 ∈-叉（LA29）
→ `JCYFMRP_V3_p29`（LA29 组装）；三件 `#print axioms` 均 =
**[propext, Classical.choice, Quot.sound]**（零 sorryAx）；三个声明（docstring+陈述）逐字节冻结；
LA27 sorries 2→1（余 LKGRQUI_p27），LA29 sorries 11→9（删面恰 = 被真证的两条）。

| 验收点 | 结果 |
|---|---|
| patch-1 岛编 LA27 | RC=0 / **0 error**（logs/compile_m1.log） |
| patch-1 探针 | TFITSKC_p27、TFITSKCv1_p27、JCYFMRP_p27 全 = 标准三（logs/probe_tfitskc.log，RC=0） |
| patch-2 岛编 LA29 | RC=0 / **0 error**（compile_m2.log；一轮 hd01→hdist 命名笔误已修） |
| patch-2 探针 | JCYFMRP_V2_p29 = 标准三（**sorryAx 清零**）；PROPERTIES_GENERIC_p29 仍标准三（probe_v2.log，RC=0） |
| patch-3 岛编 LA29 | RC=0 / **0 error** 一次通过（compile_m3.log） |
| patch-3 探针 | JCYFMRP_V3_p29、JCYFMRP_V2_p29 均 = 标准三（probe_v3.log，RC=0） |
| 下游 LA33 岛编（新 LA27+29 olean） | RC=0 / **0 error**（compile_la33_probe.log）——rows 9/10 消费件类型检查不破 |
| rows 9/10 探针 | 仍带 sorryAx，但**仅经 `JLXFDMJ_p27`**（V3 红层已解除）（probe_la33.log） |
| 陈述冻结 | 三件 STATEMENT_FROZEN（logs/*_stmt_base/work.txt diff 为空） |
| 顺序套用 | patch-1→LA27、patch-2+3→LA29 复现工作文件逐字节同（applytest/ P1_OK/P23_OK） |
| 主仓 | `git status` 与接手时完全一致（AGENTS.md/Assembly/LA27/LA29 四条均为既有工作树态） |

## 1. 分档说明

### patch-1（70 行，单文件 LA27）：`TFITSKC_p27`

- HOL `TFITSKC.hl:649-659` 逐行核对：agent-9 判词成立——`MP_TAC TFITSKCv1` +
  `scs_basic` 展开派生 J-empty 前提 + `ARITH_RULE` 对齐；Lean 化 = 3 条：
  `hJ2 : ∀ i', ¬ s.J (i+2) i'` 取 `hbasic.2`（`scsBasicV39 := unadornedV39 ∧ ∀ i j, s.J i j = False`，
  LocalAuto1:770，HOL appendix.hl:834 同形），`hdb0` 由 `rw [hd01]` + `hb0gt`，然后直调 `TFITSKCv1_p27`。
- **改经（披露）**：声明整体**下移**至 `TFITSKCv1_p27` 之后（原 :329 位 → :1399 位）——
  Lean 声明序约束（前向引用报 unknownIdentifier，实测一轮）；做法与 tfitskcv1-w1 挪位
  TFITSKCv1_p27 完全同型；docstring+陈述逐字节未动（独立 `-- Placement` 注释记档）。
- 附带：文件头 Section A 状态行 `TFITSKCv1_p27`/`TFITSKC_p27` (sorry)→(proved)（注释准确性清扫）。

### patch-2（50 行，单文件 LA29）：`JCYFMRP_V2_p29` ∈-叉

- HOL `HIJQAHA.hl:3427-3461` singleton 路线：`(scsM s).ncard ≤ 1` + `i % s.k ∈ scsM s`
  ⇒ `scsM s = {i % s.k}`（`FINITE_SCS_M_p27` + `Set.ncard_le_one` + `Set.eq_singleton_iff_unique_mem`）；
  `SCS_M_EQ_1_p27 s (i%s.k) hMs hs (i+1) (succ_mod_ne_p27 ..).symm` 给出 `i+1` 处两紧边界；
  `TFITSKC_p27` 在固定边 `i` 关闭 `dist (v(i+1)) (v(i+2)) = 2`；witness = `i+1`。
- `(i+1)+1` 与 `i+2` defeq（Nat.add 递归于第二参），全程无需 show/change。
- intro 行改名 `_hmnl…→hmnl…`（∉ 叉调用不受影响）；jv23 的 ∉ 私件与 docstring 首两段未动，
  第三段（原"NEEDS TFITSKC_p27…sorry retained"）按实改写 + DISCHARGES 注记。

### patch-3（22 行，单文件 LA29）：`JCYFMRP_V3_p29`

- HOL `HIJQAHA.hl:3498-3507`：`JCYFMRP_p27`（LA27，jcyfmrp-w2 已真证，探针 = 标准三）
  供给紧边 `⟨i, hi⟩`；`JCYFMRP_V2_p29` 在同一 `i` 处直接关闭目标。
  前提映射：V3 的三分 diag 假设拆给 JCYFMRP_p27 的 `4h0<b` 与 `a≤cstab∧cstab<dist` 两行；
  `∀ i, a i (i+1) = 2` 直通。
- **矩阵影响（实测）**：rows 9/10（`SCS_4I1/4I2_IMP`）LA33 岛编 0 error、axioms 仍 sorryAx
  但**仅剩 JLXFDMJ_p27 一条红层**；row 11 红层 5→3（V3 + jv23 的 PROPERTIES_GENERIC 壳），
  余 JLXFDMJ_p27 / IUNBUIG_p18+coplanar_aff_gt_simple_p18 / xrr_le_1553_BB_p29 链，不在本波。

## 2. 施工勘误增补（本车道实测）

1. **岛协议探针必须写全限名 `Kepler.Text.<name>`**：LA27/29 等文件包在
   `namespace Kepler.Text` 内，独立探针 `#print axioms TFITSKC_p27` 全报
   unknownIdentifier（"import 成功但常数不可见"假象，曾误判 olean 损坏一轮）。
2. **`lean -o` 经岛 symlink 输出会 unlink 符号链接并新建实体文件**——主仓 .lake 不被写穿
   （已核对 mtime），但岛 farm 层数要够（Kepler/Text 逐文件）。
3. **声明序**：LA27 内 `TFITSKC_p27`（原 :329）在 `TFITSKCv1_p27`（:1148）之前，
   包装件必须挪位（tfitskcv1-w1 同型先例）。
4. LA29 经 `LA26 → LA27` 传递 import 消费 LA27 全部内容（LA29 无需也不应新加 import；
   LA33 已 import 两文件）。plain `lean` 不校验 import 内容哈希，岛编可直接覆盖消费。

## 3. 产物清单（`~/c17_backup/lane_snapshots/tfitskc-w1/`）

- `patch-1.diff`（LA27，70 行）/ `patch-2.diff`（LA29，50 行）/ `patch-3.diff`（LA29，22 行）
- `DELIVERY.md` / `MILESTONES.md` / `Evidence.md`
- `logs/`：compile_m1..m3、compile_la33_probe、probe_tfitskc/v2/v3/la33、stmt_*_base/work（冻结比对）
- `probes/`：ProbeTFITSKC.lean、ProbeV2.lean、ProbeV3.lean、ProbeLA33.lean
- `work/`：LocalAuto27.m1.lean、LocalAuto29.m2.lean、LocalAuto29.m3.lean（三档交付主本）

## 4. 遗留/边界

- LA27 余 1 条 sorry：`LKGRQUI_p27`（在案，非本波）。LA29 余 9 条 sorry 均为在案件
  （xrr 两件、SCS_5M2_IMP_SCS_5T1、HIJ_STEP_1、IS_SCS  giants 等，见矩阵）。
- 未跑 `lake build`/`auto_gate.sh`（§4 禁）；roots 全量步本就不作为拒绝理由。
  编排者落库后跑闸 + 亲跑 `#print axioms Kepler.the_kepler_conjecture_e2e` 即可。
- rows 9/10 彻底转绿需 `JLXFDMJ_p27`（矩阵 row 9 自载 EST 600-800，另派）。
