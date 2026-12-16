# DELIVERY — cell3-wt1-closure-w1

派单基线：`3f3f1782c7578223bf0c4d4c1caf932343e88890`。

## 判词：BLOCKED（Gate 1，既定独立槽聚合）

固定 16/16 盒的主外证和第二实现重放均已完成，480/480 个有理对象逐位一致，pending=0，D4 全项保留；但只有 **5/16** 盒双向聚合上端严格为负，**11/16** 盒双向聚合上端为正。统一校验结论为 **`P1_EXTERNAL_GATE_FAILED`**。

这不是 `w1F2 ≤ 0` 的点反例，不表示目标命题为假；它精确否定了本轮既定的“24 原子 + 6 自变量区间后独立槽聚合”闭法。失败区间的完整有理值见 `out/manifest.json`。

严格负的五个外证盒为：

```text
p0_i0j0k1  p0_i0j1k0  p0_i0j1k1  p0_i1j1k1  p1_i0j1k1
```

未闭合的十一盒为：

```text
p0_i0j0k0  p0_i1j0k0  p0_i1j0k1  p0_i1j1k0
p1_i0j0k0  p1_i0j0k1  p1_i0j1k0  p1_i1j0k0
p1_i1j0k1  p1_i1j1k0  p1_i1j1k1
```

例如首盒 `p0_i0j0k0` 的主证/重放上端为 `+0.046276630653900773` / `+0.046276630653900454`；最大正上端出现在 `p1_i1j0k0`，为 `+1.7008176467781611` / `+1.7008176467781602`。16 行完整表见 `Evidence.md` §4。

## 外证交付

- 每盒 24/24 原子、6/6 matan 自变量、9/9 D-slot 硬原子；共 480 对象、144 D-slot 原子。
- 主证与重放各检查 1,617,824 个完整张量商系数和 3,235,648 个对应不等式；不是采样。
- 修正了 sqrt2 外向括号；为大正 matan 参数补了固定 sqrt/atan 有理闭式级数；未增加自适应盒或证书农场。
- 重放使用独立稀疏 Bernstein 实现和 120 位 `mpmath.iv`，所有 480 个有理区间与主证逐位相同。
- `out/manifest.json` 记录每盒端点、精确聚合区间、生成器版本、各文件 SHA256 和未闭合状态。

## Lean 覆盖与未决面

前置闸失败，故按工作顺序**未进入** P1 内核化、matanD/DD Lean 单调性工具、三边、`Targets/Wt1` 或 Assembly 接线。

- 新增 Lean 文件/定理/olean：0。
- `patch.diff`、`assembly.diff`：**未提供**。在没有可消费的全盒外证时生成它们会违反前置闸；本车道不交带 sorry 的总装或未编译 WIP。
- 新增公理审计：N/A；未宣称目标标准三，未宣称 SORRIED 49→48。
- 五盒严格负仅是外证结果，不是五条 Lean 定理，也不是全 P1 GO。
- 后续首要缺口是保留相关性的 D4/槽证书或另行批准的有限设计；不能通过剪掉 11 个失败盒、删 D4、采样顶替或无界细分来绕过。

## 文件

- `START.md`：范围、基线、护栏与开工进程核查。
- `Evidence.md`：公式对账、全部命令/RC、覆盖计数、16 行结果、调试记录及 Lean N/A 边界。
- `out/`：16 candidate + 16 replay JSON、primary/replay summary、manifest、certificate summary。
- `work/`：可重生成主证/重放器、统一校验器、覆盖审计、`atoms2.pkl`、哈希生成器。
- `logs/`：主证、全部重放批次、补漏、统一校验、单元测试与同步检查日志。
- `SHA256SUMS`：最终快照逐文件哈希。

快速复核：

```bash
cd ~/c17_backup/lane_snapshots/cell3-wt1-closure-w1/work
PYTHONDONTWRITEBYTECODE=1 python3 validate_external.py
```

最终输出必须为 `EXTERNAL_MANIFEST P1_EXTERNAL_GATE_FAILED closed 5 pending 0`，不能误读为 GO。

## 主仓与其他会话

本车道只写 `/tmp/cell3-wt1-closure-w1/` 和本快照。未改主仓 tracked 文件或 `.lake`，未 apply/commit/push/stash/clean/checkout，未触碰既有 `.DS_Store`、`IysL23*`、`IysSlots.lean`。收尾时主仓 HEAD 已由其他会话推进到 `f342fe80020824c64421d69dd767394c678baee2`，最终状态仍只有上述既有未跟踪文件。所有本车道后台任务已结束。
