# DELIVERY — 施工车道 `la36-kernel-w1`

- 基线：`48144ea3`；编制交付时主仓 HEAD = `46d915dc`（LA36 在两者间无 diff，行号未漂移）。
- 主仓 tracked 文件零改动（本车道）；所有编辑在 `/tmp/la36-kernel-w1/repo`（`git clone --shared` + sparse checkout，branch `la36w1` 基于 `48144ea3`，`.lake` 只读软链到主仓构建产物）。
- 备注：交付复核时主仓 `git status` 另见 `lean/Kepler/Text/LocalAuto37.lean` 的并发改动（09:54，711 insertions，非本车道产物）；本车道目标 `lean/Kepler/Text/LocalAuto36.lean` 在主仓仍与基线一致（`git status` 无输出）。
- 改动范围：仅 `lean/Kepler/Text/LocalAuto36.lean`（`git diff --stat`：18 insertions, 21 deletions）。
- 纪律：只用 `nice -n 19 lake env lean` 单文件编译；未跑 `lake build` / `auto_gate.sh` / 官方 map 仪器；未新增 `axiom`/`sorry`/`admit`/`native_decide`，未改陈述。

## 结论（4/4，全部真证）

w1 的 4 件全部关闭，LA36 own-sorry 从 **11 → 7**。四件都走 `XwitccnKernel` 的通用 `isScsV39` 级定理（比具体表陈述更强），证明体分别只有 1 条 `exact` 或 4 条 tactic；`#print axioms` 全部恰为标准三 `[propext, choice, Quot.sound]`（`choice` 即 `Classical.choice` 的打印名），无 `sorryAx`、零新 taint。

| # | 目标 | 基线 decl/sorry | 最终 decl | 证明体（新增 tactic 行） | 增/删行 | `#print axioms` |
|---|---|---|---|---|---|---|
| 1 | `XWITCCN_TYPE` | 2633 / 2636 | 2631 | 1（`exact XWITCCN_xw6 s vv hmem hBB hta`） | +4 / -5 | `[propext, choice, Quot.sound]` |
| 2 | `XWITCCN_CASE_4` | 1768 / 1772 | 1768 | 4（`apply` + 2 子目标 + `subst hs; rfl`） | +6 / -10 | `[propext, choice, Quot.sound]` |
| 3 | `XWITCCN_CASE_5` | 1938 / 1942 | 1934 | 4（同上，k=5） | +4 / -3 | `[propext, choice, Quot.sound]` |
| 4 | `XWITCCN_CASE_6` | 2270 / 2274 | 2267 | 4（同上，k=6） | +4 / -3 | `[propext, choice, Quot.sound]` |

（最终行号因前面 proof block 缩短而前移：CASE_5 −4、CASE_6 −3、TYPE −2；CASE_4 不变。）

### `#print axioms` 逐条摘录（`logs/axioms.log`，exit 0）

```
'Kepler.Text.XWITCCN_TYPE' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_4' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_5' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_6' depends on axioms: [propext, choice, Quot.sound]
```

### 证明路线

1. `XWITCCN_TYPE`：`exact XWITCCN_xw6 s vv hmem hBB hta`。`XWITCCN_xw6` 已对全部 `sInitListV39` 成员量化（`s_init_scs_xw6` + `UXCKFPE_xw6`），`k`/`hk` 是陈述兼容参数、证明不需要（因此出现一条 `hk` unused 警告，非错误）。
2. `XWITCCN_CASE_4/5/6`：
   ```lean
   apply XWITCCN_CASE_{4,5,6}_IS_SCS_xw6 s vv _ hBB _ hta
   · rw [hs]
     exact s_init_scs_xw6 _ (by simp [sInitListV39])
   · subst hs; rfl
   ```
   两个 `_` 分别是 `isScsV39 s`（由 `rw [hs]` 归约到具体表，再用 `s_init_scs_xw6` 查 `sInitListV39` membership；`upperbd := 6` 由 `simp` 展开）和 `s.k = k`（`mkUnadornedV39` 的 `.k` 投影 rfl）。

## 陈述零改动 / 零新 taint 证据

- `patch.diff` 的每个 hunk 都只触及 `:= by` 之后的 proof 区与失效的 `-- DISCHARGES` 注释；4 件的 binder 列表与结论逐字未动（见 `patch.diff`）。
- 机械复核：对 4 件分别从 `theorem` 行截取到 `:= by` 的陈述切片，baseline 与 final 逐字节 `cmp` 全部 IDENTICAL（TYPE / CASE_4 / CASE_5 / CASE_6）。
- `git apply --check --reverse patch.diff` 通过，说明 patch 可无冲突地应用到 `48144ea3` 基线。
- 新增文本只有 `apply`/`rw`/`exact`/`subst`/`rfl` 与注释；无 `axiom`、`sorry`、`admit`、`native_decide`、无假定理。
- 依赖面只有已证的 kernel 件（`XWITCCN_xw6`、`XWITCCN_CASE_{4,5,6}_IS_SCS_xw6`、`s_init_scs_xw6`），不消费任何 still-sorry。

## sorry 计数（口径写清）

- **Method A（own-sorry，本车道口径）**：精确匹配 `^  sorry$` 的 tactic 占位行（即导致声明使用 `sorryAx` 的行）。
  - baseline `48144ea3`：**11**
  - final：**7**
- **Method B（raw）**：`grep -c 'sorry'`（额外计入 docstring/注释里提到 sorry 的 3 行）。
  - baseline：**14**
  - final：**10**

剩余 7 条 own-sorry（最终行号）：
`CARD_SLICE_EQ`（927/932）、`HDPLYGY_CASE_3`（1535/1551）、`XWITCCN_CASE_3`（1574/1578）、`XWITCCN_CASE_5_sqrt8`（2352/2356）、`XWITCCN_CASE_5_pro_cs`（2443/2448）、`XWITCCN_CASE_4_3`（2527/2531）、`XWITCCN_CASE_4_sqrt8`（2618/2623）。

## 编译与日志

- `logs/baseline_compile.log`：基线文件 `lake env lean`，exit 0（仅既有 warning）。
- `logs/final_compile.log`：最终文件 `lake env lean`，exit 0；`declaration uses 'sorry'` 警告只剩 7 条，且正好对应上面 7 个声明；无 error。
- `logs/axioms.log`：最终文件副本 + 4 条 `#print axioms` 编译，exit 0。
- `logs/XWITCCN_{TYPE,CASE_4,CASE_5,CASE_6}.axioms.log`：逐件 axiom 输出与命令摘录。
- `logs/compile_status.txt`：编译/计数汇总。

## 产物

- `~/c17_backup/lane_snapshots/la36-kernel-w1/patch.diff`（相对 `48144ea3`，只含 `lean/Kepler/Text/LocalAuto36.lean`）
- `~/c17_backup/lane_snapshots/la36-kernel-w1/workcopy/lean/Kepler/Text/LocalAuto36.lean`（最终工作副本文件）
- `~/c17_backup/lane_snapshots/la36-kernel-w1/logs/`（上述 7 个日志）
- 可编辑工作副本仍在 `/tmp/la36-kernel-w1/repo`（不在主仓内）。

## 剩余 7 件的下一波建议（取自 workorder w2 + 6.6/6.7）

w2 可直接照 w1 模板/已 probe 的 aPro 桥关闭 5 件（预计 1–2 h，~80 行，全部零新 taint）：

1. **`XWITCCN_CASE_3`**（1574/1578）：同 CASE_4，模板换成 `XWITCCN_CASE_3_IS_SCS_xw6`、`hk : s.k = 3`，membership 为 `sInitListV39` 第 4 项（8–12 行）。
2. **`XWITCCN_CASE_5_sqrt8`**（2352/2356）：同 CASE_5，表为 `csAdj 5 2 (Real.sqrt 8)` / `csAdj 5 (2*h0) 6`（entry 5，8–12 行）。
3. **`XWITCCN_CASE_4_3`**（2527/2531）：同 CASE_4，表为 `csAdj 4 2 3` / `csAdj 4 (2*h0) 6`（entry 6，8–12 行）。
4. **`XWITCCN_CASE_5_pro_cs` + `XWITCCN_CASE_4_sqrt8`**（2443/2448、2618/2623）：aPro 包用 `change` 展开成字面 lambda 后 `rw [init7a_xw6, init7b_xw6]` / `init8a_xw6, init8b_xw6`，再 `exact SCS_5I3_IS_SCS_xw6` / `init8_isScs_xw6`（各 20–30 行；**不要**用 `simp [aPro]`，实测 no progress）。

另 2 件不在 w2：`CARD_SLICE_EQ`（927/932）与 `HDPLYGY_CASE_3`（1535/1551）按 workorder 6.6/6.7 延后——前者是无消费者的 GIANT 且 `Nat.card` 有无限集截断的真值风险，后者在 CASE_3 走 kernel 后成为死叶；开写前先做真值/有限性侦察，不要硬填。
