# Lean 4.36 兼容补丁逐笔落库交付

基线：`113c8096`。主工具链保持 4.32.2。候选来源：`lean436-blockers-w1`；编排者逐笔应用、复验并独立 commit。

## 已落库

`LANDED.tsv` 记录 15 笔：01、07、03、04、02、08、05、06、09、10、12、13、14、15、17。

每笔均完成：

- `git apply --check` / `git apply` / `git diff --check`；
- 当前主仓源码在 4.32.2 与 4.36.0 单文件直编 RC=0；
- 相关公开及私有声明 `#print axioms`；无新增 sorryAx/native_decide；
- 根面公理列表与 `root-baseline.axes` 逐名一致：589 = 585 native + 标准三 + sorryAx；
- 独立 commit。

## 最终岛验收

- `Kepler/Assembly.lean`：RC=0，106.60 s；
- `Kepler/Final.lean`：RC=0，5.85 s；
- `RootAudit.lean`：RC=0，根面 589 同集；
- `uv run --python 3.11 --no-project python scripts/check_acceptance_targets.py`：全部 PASS，0 FAIL。

所有 olean 只写 `/tmp/lean436-landing-w1` 的复制式池，两个池均 0 symlink；主仓 `.lake` 未写。

## 未落库与升级阻塞

- `11` Planarity：4.36 原 5M heartbeats 仍 BLOCKED；20M 仅诊断工件。
- `16` PackingAuto2：含陈述印刷形 DIFFERS，无 SF 立案，未落库。
- `18/19` PackingAuto6/7：依赖 `16` 的 4.36 适配，随 `16` 保留。
- GoodList `+Classical.choice` 漂移、PackingAuto8 VSub、Assembly 三处同模式未解决。
- 未执行 139、585 全量复核或工具链切换；K009 实测无公理漂移。

因此本批是双版本兼容期落库，不是 Lean 4.36 升级完成。
