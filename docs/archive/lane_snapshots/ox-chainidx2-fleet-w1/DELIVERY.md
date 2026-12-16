# DELIVERY — `ox-chainidx2-fleet-w1`

日期：2026-12-01；工具链：Lean 4.32.2（`.lake-432` 池，仅读取，主仓 tracked 零改动）。

## Verdict: **Phase 0 FULL PASS（8,608 叶 100% 闭合 `box1`） / Phase 1 `PAUSE_COST`（未分段 `checkNLI6` 单叶 967.10 s ⇒ 全量 ~2,312 CPU·h > 100 CPU·h 闸门；非数学 NO-GO）**

### 核心突破（对比历史两条 `chain_idx2` 烧毁记录）
1. **数学真值 60-dps 钉死**：`∂²(c2_mfuna)/∂y4²` 在整个 `box1` 上**严格为负**，最大值为 `-0.33044597067485954459`（角点 `[2.4635, 2.46352, 2.0, 2.0, 2.46352, 2.0]`，60-dps 符号/数值二阶差分差 `2.33e-24`），`min Δ(y²) = 137.999 > 0`。
2. **代数化简 + Gram 合并**：`∂²(c2_mfuna)/∂y4² = S · g(y)`（`S = √Δ > 0`），经 Gram 恒等式 `Σ₄ solY = 2·Σ₆ dihY − 4π` 合并 12 面 + 6 棱 + 1 恒等项为 6 棱项（总计 8 项），并写成 `O(1)` 因子化有理式后，`-f''(y)/S` 的 `jet6_v2` DAG 仅 **700 节点（0 `sqrt`、0 `atn`、0 `acs`）**，仅用 `g4v_AB_bounds` 两个有理区间常量。
3. **100% 全盒闭合**：`jet6_v2` 精确有理（`2⁻²⁵⁶` 格）全量搜索以 **`8,608` 叶、0 未闭叶**（深度 `12..17`，最小下界 `+4.962e-07`）完整覆盖 `box1`（6 进程耗时 `1,796.9 s`），通过 Phase 0 ≤ 20,000 叶闸门。
4. **Lean 4.32.2 单叶内核实测 PASS**：代表叶 `ChainIdx2Leaf0.lean`（700 节点，`decide +kernel`）在 4.32.2 复制池下 **RC=0**：
   - `#print axioms Kepler.Text.TaylorSecond.NLI6.ChainIdx2Leaf0.leafCheck` = `[propext]`
   - `#print axioms Kepler.Text.TaylorSecond.NLI6.ChainIdx2Leaf0.leaf_pos` = `[propext, Classical.choice, Quot.sound]`
   - 实测单叶编译成本：**`967.10 s` wall**（`964.01 s` user / `4.32 s` sys），峰值 RSS **`12,318,883,840 bytes`（11.47 GiB）**。
5. **成本定带（`PAUSE_COST`）**：
   - 未分段 `checkNLI6` 单叶 `967.10 s` × `8,608` 叶 = **`2,312.4 CPU·h`**（3 槽墙钟 ≈ 32.1 天），超过 Phase 1 的 30–100 CPU·h 窗口，按工单止损线停在代表叶验证与完整叶表交付，不启动全量编译。
   - **明确非数学 NO-GO**：瓶颈纯粹是 700 节点未分段 `checkNLI6` 的 `O(N²)` 列表索引/forcing 墙。下一步只需将发射器切到在库已有的分段累加链（`AccKit` / `SegChain`）或进一步 CSE 压节点数，即可把单叶编译成本降 10–30× 至 70–230 CPU·h 档。

## 交付清单（`~/c17_backup/lane_snapshots/ox-chainidx2-fleet-w1/`）
- `DELIVERY.md`、`Evidence.md`、`SHA256SUMS`（0 symlink）
- `logs/mpmath_probe.json`：64 角点 + 50,000 随机 + 坐标上升 + 60-dps 符号/数值交叉校验
- `logs/probe_jet6_factored.json`：500 叶定带探针结果
- `logs/full_search_summary.json`、`logs/leaves.jsonl`：**8,608 叶完整精确有理叶表（100% 闭合 `box1`）**
- `sample_leaves/ChainIdx2Leaf0.lean`、`ChainIdx2Leaf760.lean`：代表叶（含最紧叶）
- `logs/logs_leaf0.out`、`logs/logs_leaf0.err`：Lean 4.32.2 编译日志、`#print axioms` 与 `/usr/bin/time -l` 实测
- `scripts/`：`mpmath_probe.py`、`neg_f2_ast.py`、`probe_jet6_factored.py`、`full_search.py`、`emit_sample_leaf.py`

## 范围与合规
- 主仓 tracked 文件、`.lake`、`.lake-432`、`reference` 零改动；无 `patch.diff`（未进入全量闭账）。
- 新增 `axiom` / `sorry` / `admit` / `native_decide` 均为 0；未跑 `lake build` / `auto_gate.sh` / certtm；严格走 `orch_guard.sh` `guard_wait`。
