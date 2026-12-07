# M-05 LP Phase 2 落地说明（landing gate，2026-12-07）

> 本目录是 `lp-m05-pin-fleet-w1` 的生成器/清单。**fleet COMPLETE**：
> 42,889/42,889 条 pin 内核 PASS，fail=0；173 片全量实编 PASS；master
> `lpTerminalBoundAll`/`lpTerminalBoundAllPinned` 标准三、零 sorryAx。
> 基线 main `90da1f27b`。

## 补丁内容（`patch.diff`，≈30–40 MB）

- **新增** `lean/Kepler/LP/M05/PinKit.lean`（packed → LPCM 直接解码器）；
- **新增** `lean/Kepler/Text/LP/LPAllBound.lean`（173 片 master 装配 +
  冻结桥，`allPinned_append` 链，无 checker 重展开）；
- **修改** 173 个 `lean/Kepler/Text/LP/LPLeaf{Root,Easy,Hard}*.lean`
  （叶目标升级 `LpTerminalCertifiedPinned` + `⟨Kepler.LP.M05.T<id>.pin⟩` +
  `lpAll<Chunk>Pinned` + 冻结桥 `lpAll<Chunk>`；`LPLeafInfeas00` 不动）；
- **新增** `lean/scripts/m05/*`（生成器/清单/本说明）与
  `lean/scripts/m05/manifest.tsv`（42,889 行信任面：id/module/宽度/
  packed sha/fleet sha/源 sha/olean sha/axioms/耗时）。

**pin 数据不进 git**：`pin_src.tar`（42,889 个 `T<id>.lean`，1.40 GB）与
`pin_olean.tar`（42,889 个 olean，3.64 GB）只进快照；sha256 见 SHA256SUMS，
逐条 sha 见 manifest.tsv。

## 落库步骤（编排者）

1. `git apply --check patch.diff`（基线 `90da1f27b`）→ `git apply patch.diff`。
2. 物化 pin 数据（二选一）：
   - 解开快照 `pin_src.tar` 到 `lean/Kepler/LP/M05/`（推荐，sha 已钉）；或
   - `M05_HARD7=<hard_7.dat> python3 lean/scripts/m05/m05fleet.py gen --srcdir lean/Kepler/LP/M05`
     （从 `reference/flyspeck/formal_lp/glpk/binary/*.dat` 确定性重生成）。
3. 编译（2 lean，实测 72.35 CPU·h；单模块 `lake build` 或既有验收流程；
   **禁止** Assembly 级全树 build 按 AGENTS §4）：
   - 42,889 个 `Kepler.LP.M05.T*`；
   - 173 个 `Kepler.Text.LP.LPLeaf*`（实测 173/173 rc=0，0.125 CPU·h）；
   - `Kepler.Text.LP.LPAllBound`（实测 rc=0，olean 106,376 B）。
4. 验收（编排者亲跑）：
   ```
   #print axioms Kepler.Text.LP.lpTerminalBoundAll
   #print axioms Kepler.Text.LP.lpTerminalBoundAllPinned
   ```
   期望均为 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。
   （本车道已亲测：两定理 + 三段总量 + 42,889 pin 的 `dual_check:[propext]`、
   `pin` 标准三，见 Evidence。）

## 范围与边界

- 42,889 条 **bound** 记录；`LPLeafInfeas00`（189 infeasible）不在本波
  （lppin 发件 5 另案，189 sorry 保留）。
- pin 只钉 id↔(graphId,ti)（lppin E4）；payload 归属 = 生成器 + manifest
  sha（`fleet_check=PASS 42,889/42,889`，与 `lp-dat-fleet-w1` 全量 done JSON
  逐条一致）+ Python `audit_one` 重放；`LPCert` NEEDS ② 仍另案。
- 未动 certtm / D 层 / 585 基座 / 已落库 checker；零新增
  axiom/sorry/admit/native_decide。
