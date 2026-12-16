# DELIVERY — `wt1-p1-atoms-w1`

日期：2026-11-21（Asia/Shanghai）。补丁基线：`5f5d755f28dea2f87061de7ff3dd2acb78a80891`。

## 结论与状态

- **`REPRESENTATIVE_BOX_CLOSED`**：仅针对 `p0_i0j1k1`，即
  `y4∈[2.4635,2.49175]`、`y5,y6∈[2.23176,2.46352]` 的闭外包盒。
  24/24 原子及 6/6 个 matan 自变量都有精确有理外证区间；`pending=0`。
  独立重放后的聚合上界为 **`-0.01370369496558244`**，严格小于 0。
- **`LEAN_PILOT_CLOSED`（仅限最小定标范围）**：120 行新文件独立编译无 error、无 warning；
  D5chain 原子结构符号、一个角点值和一段真实聚合 glue 三条定理均只依赖标准三。
- **全盒 P1 仍为 `UNRESOLVED`**：其余 15 个 2³ 子盒未做，未做 50–60 证书扩展，
  未做三边、`Targets/Wt1`、Assembly 或总装；不预支 `SORRIED −1`。
- 本结果证明的是**一个代表片具备 Lean 施工资格**，不是全 P1 施工 GO。

## 交付物

- `patch.diff`：纯新增 `a/lean/Kepler/Text/Wt1P1RepPilot.lean` /
  `b/lean/Kepler/Text/Wt1P1RepPilot.lean`，120 行；在主仓执行 `git apply --check` 通过。
  未应用、未 commit、未 push。
- `Wt1P1RepPilot.lean`：被编译的源文件；`out/Wt1P1RepPilot.olean` 为对应产物。
- `Evidence.md`：定义核对、证书方法、负结果、命令和公理原文。
- `out/representative_candidate.json`：30 个对象的完整精确区间、次数、证人位置、
  每对象耗时、采样对照、槽区间和聚合区间。
- `out/representative_replay.json`：第二求值器的最终闭环记录。
- `out/certificate_summary.md`：24 个原子及 6 个自变量的区间宽度与采样对照总表。
- `work/`：全部可复现脚本及 `atoms2.pkl`；`logs/`：运行原文；`SHA256SUMS`：全产物哈希。

## 已证 / 仅采样 / 未决

### 已证

- 从树内 pinned 公式重新生成的 24 个原子与继承 `atoms2.pkl` 逐一符号恒等（24/24）。
- 代表盒上 9 个 D-slot 硬目标（`D4/D5chain/D6w` 各 `A/B/C`）的紧有理界；
  全部 24 个原子和 6 个自变量均由第二实现逐位精确复现。
- 代表盒完整外证聚合及独立重放，未删除 D4 项。
- Lean 三条定理：
  `wt1_rep_d5chainA_nonneg`、`wt1_rep_d5chainA_corner_lower`、
  `wt1_rep_aggregate_glue`，均 `#print axioms = [propext, Classical.choice, Quot.sound]`。

### 仅采样（`NUMERICAL_ONLY`）

- 16 个子盒的 5×5×5 网格选路，共 2,000 个点；这些值没有用作证书上界。
- D4 符号扫描：外包网格最小点值约 `+0.0589981`，实际盒内近边界网格最小约
  `+0.0590007`。独立区间乘积出现负下界不等于点反例。
- `probe/mono_test.lean` 的既有 20 原子 `nlinarith` 失败仅作为负结果继承，未重试旧路线。

### 未决（`UNRESOLVED`）

- 全盒 P1、其余 15 个代表子盒、三边 `hE00/hE01/hE11` 和最终接线。
- 24 个原子的**完整区间**尚未全部内核化；Lean pilot 只含 D5chain_A 的非负性、
  一个下角点值，以及把六个槽界作为显式假设的聚合定理。
- `matanD` 增、`matanDD` 减的 Lean 单调性工具仍需施工；外证使用其级数/闭式数学事实。
- `DIHCDD ≥ 0` 在实际盒上的直接代数证明仍 unresolved；本车道不依赖它。

## 关键复核

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/wt1-p1-atoms-w1/patch.diff

cd ~/c17_backup/lane_snapshots/wt1-p1-atoms-w1/work
PYTHONDONTWRITEBYTECODE=1 python3 audit_model.py
PYTHONDONTWRITEBYTECODE=1 python3 certify_representative.py
PYTHONDONTWRITEBYTECODE=1 python3 replay_representative.py
```

最终 Lean 编译命令、guard、日志和公理原文见 `Evidence.md` §6。主仓 tracked 文件未改；
主仓现有其它会话的 `IysL23*` 与 `.DS_Store` 未跟踪文件均未触碰。
