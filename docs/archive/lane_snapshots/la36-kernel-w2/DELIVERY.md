# DELIVERY — 施工车道 `la36-kernel-w2`

- 基线：`162bd61ec3eb14f994b3bff0e209b9c250a5a051`；交付编制时主仓 HEAD = `02369c06`（其他车道前进），但 `git diff 162bd61e..HEAD -- lean/Kepler/Text/LocalAuto36.lean` 为空，行号未漂移、patch 可直接应用。主仓 tracked 文件零改动（`git status` 干净），所有编辑在 `/tmp/la36-kernel-w2/repo`（`git clone --shared` + sparse `lean/`，`.lake` 只读软链到主仓 `lean/.lake`）。
- 改动范围：仅 `lean/Kepler/Text/LocalAuto36.lean`（`git diff --numstat`：60 insertions, 18 deletions）。
- 纪律：只用 `nice -n 19 lake env lean` 单文件编译（并发 ≤3）；未跑 `lake build` / `auto_gate.sh` / 官方 map 仪器；未新增 `axiom` / `sorry` / `admit` / `native_decide`，未改陈述。

## 结论（5/5，全部真证）

w2 的 5 件全部关闭，LA36 own-sorry 从 **7 → 2**。三件具体表（CASE_3 / CASE_5_sqrt8 / CASE_4_3）走 w1 的 `s_init_scs_xw6` membership 模板；两件 `aPro` 包（CASE_5_pro_cs / CASE_4_sqrt8）走 `change` 展开 + kernel entry-7/entry-8 表恒等式桥。五件 `#print axioms` 全部恰为标准三 `[propext, choice, Quot.sound]`，无 `sorryAx`、零新 taint。

| # | 目标 | 基线 decl/sorry | 最终 decl | 证明体（新增 tactic 命令） | 增/删行 | `#print axioms` |
|---|---|---|---|---|---|---|
| 1 | `XWITCCN_CASE_3` | 1574 / 1578 | 1574 | 4（`apply` + `rw` + `exact` + `subst; rfl`） | +6 / -6 | `[propext, choice, Quot.sound]` |
| 2 | `XWITCCN_CASE_5_sqrt8` | 2352 / 2356 | 2352 | 4（同上） | +6 / -3 | `[propext, choice, Quot.sound]` |
| 3 | `XWITCCN_CASE_4_3` | 2527 / 2531 | 2549 | 4（同上） | +6 / -3 | `[propext, choice, Quot.sound]` |
| 4 | `XWITCCN_CASE_5_pro_cs` | 2443 / 2448 | 2446 | 11（aPro 桥 + 上列 4） | +22 / -3 | `[propext, choice, Quot.sound]` |
| 5 | `XWITCCN_CASE_4_sqrt8` | 2618 / 2623 | 2643 | 11（aPro 桥 + 上列 4） | +20 / -3 | `[propext, choice, Quot.sound]` |

（最终行号因前面 proof block 变化而漂移：CASE_5_sqrt8 净 +3，CASE_5_pro_cs 再 +19，CASE_4_3 再 +3 → CASE_4_sqrt8 落在 2643。）

### `#print axioms` 逐条摘录（`logs/axioms.log`，exit 0）

```
'Kepler.Text.XWITCCN_CASE_3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_5_sqrt8' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_4_3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_5_pro_cs' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XWITCCN_CASE_4_sqrt8' depends on axioms: [propext, choice, Quot.sound]
```

### 证明路线

1. `XWITCCN_CASE_3 / CASE_5_sqrt8 / CASE_4_3`（w1 模板）：
   ```lean
   apply XWITCCN_CASE_{3,5,4}_IS_SCS_xw6 s vv _ hBB _ hta
   · rw [hs]
     exact s_init_scs_xw6 _ (by simp [sInitListV39])
   · subst hs; rfl
   ```
   `s_init_scs_xw6` 对任意 `sInitListV39` 成员给 `isScsV39 s`；`simp [sInitListV39]` 分别命中第 4/5/6 项（`upperbd := 6` 展开）。`hk` 由 `mkUnadornedV39` 的 `.k` 投影 `rfl`。
2. `XWITCCN_CASE_5_pro_cs / CASE_4_sqrt8`（aPro 桥，禁用 `simp [aPro]`）：
   - `rw [hs]` 后目标为 `isScsV39 (mkUnadornedV39 … (aPro …) (aPro …))`；
   - 对两个 `aPro` 字段各做 `have h : aPro … = funlistV39 […表…] …, := by change (fun i j => <字面 lambda>) = _; exact init7a_xw6`（或 `init7b/init8a/init8b_xw6`）；
   - `rw [hA, hB]` 后分别 `exact SCS_5I3_IS_SCS_xw6` / `exact init8_isScs_xw6`（`scs5I3` / `scs4I3` 定义展开即目标）。
   - 两个 `change` 的 lambda body 与 kernel 的 `init7a/b_xw6`、`init8a/b_xw6` 左侧逐字一致；`aPro` 的 body 与 `sInitListV39` 内联 `let aPro` 逐字相同。

## 陈述零改动 / 零新 taint 证据

- `patch.diff` 的 5 个 hunk 全部只触及 `:= by` 之后的 proof 区与失效的 `-- DISCHARGES` 注释；binder 列表与结论逐字未动。
- 机械复核：5 件分别从 `theorem` 行截取到 `:= by` 的陈述切片，baseline 与 final `cmp` **全部 IDENTICAL**（`logs/statement_cmp.log`）：
  - `XWITCCN_CASE_3`：238 bytes
  - `XWITCCN_CASE_5_sqrt8`：245 bytes
  - `XWITCCN_CASE_4_3`：229 bytes
  - `XWITCCN_CASE_5_pro_cs`：268 bytes
  - `XWITCCN_CASE_4_sqrt8`：272 bytes
- `git apply --check --reverse`（worktree vs HEAD）与 `git apply --check --cached`（clean baseline index）均通过（`logs/patch_checks.log`）。
- patch 的新增行扫描：无 `axiom` / `admit` / `native_decide` / `sorry`；无假定理。
- 依赖面只有已证 kernel 件（`XWITCCN_CASE_{3,4,5}_IS_SCS_xw6`、`s_init_scs_xw6`、`init7a/b_xw6`、`init8a/b_xw6`、`SCS_5I3_IS_SCS_xw6`、`init8_isScs_xw6`），不消费任何 still-sorry。

## sorry 计数（口径写清）

- **Method A（own-sorry，本车道口径）**：精确匹配 `^\s+sorry\s*$`（`grep -cE`）。
  - baseline `162bd61e`：**7**
  - final：**2**（仅 `CARD_SLICE_EQ` 932、`HDPLYGY_CASE_3` 1551）
- **Method B（raw）**：`grep -c 'sorry'`（额外计入 docstring/注释提到 sorry 的 3 行）。
  - baseline：**10**
  - final：**5**
- 编译警告口径：Lean 4.32 的警告文本为 ``declaration uses `sorry` ``（反引号）。final 恰 **2** 条，正好等于剩余 2 个声明；无 error。

剩余 2 条 own-sorry（最终行号，均非本波目标）：
`CARD_SLICE_EQ`（decl 927 / sorry 932）、`HDPLYGY_CASE_3`（decl 1535 / sorry 1551）。

## 编译与日志

- `logs/baseline_compile.log`：基线文件 `lake env lean`，exit 0；7 条 sorry 警告。
- `logs/final_compile.log`：最终文件 `lake env lean`，exit 0；2 条 sorry 警告；无 error。
- `logs/axioms.log`：最终文件副本 + 5 条 `#print axioms`，exit 0。
- `logs/XWITCCN_CASE_{3,5_sqrt8,4_3,5_pro_cs,4_sqrt8}.axioms.log`：逐件命令/路线/axiom 输出。
- `logs/statement_cmp.log`：5/5 陈述切片逐字节一致。
- `logs/patch_checks.log`：patch 正反向 apply 检查 + 禁用 token 扫描。
- `logs/compile_status.txt`：编译/计数汇总；`logs/baseline.txt`：基线 hash/计数。

## 产物

- `~/c17_backup/lane_snapshots/la36-kernel-w2/patch.diff`（相对 `162bd61e`，只含 `lean/Kepler/Text/LocalAuto36.lean`）
- `~/c17_backup/lane_snapshots/la36-kernel-w2/workcopy/lean/Kepler/Text/LocalAuto36.lean`（最终工作副本，sha256 `5ce20c7e…131db75d`）
- `~/c17_backup/lane_snapshots/la36-kernel-w2/logs/`（上述 9 个日志/汇总）
- 可编辑工作副本仍在 `/tmp/la36-kernel-w2/repo`（不在主仓内）。

## 剩余 2 件死叶的处置建议

w2 后 LA36 只剩 `CARD_SLICE_EQ`（927/932）与 `HDPLYGY_CASE_3`（1535/1551）两条 own-sorry，二者在 kernel 化后均无消费者（`CASE_3` 已改走 `XWITCCN_CASE_3_IS_SCS_xw6`，`HDPLYGY_CASE_3` 成为纯死叶；`CARD_SLICE_EQ` 在 LA36 内无引用，且 `Nat.card` 对无限集截断为 0 的真值风险仍在）。**建议继续延后，不在 kernel 波内施工**：若项目以“LA36 own-sorry 归零”为卫生目标，另立一个侦察项先做真值/有限性核验（`CARD_SLICE_EQ` 需核 `ConvexLocalFan` 是否强制 V 有限，并评估 LA2 slice kit 的 200–400 行成本；`HDPLYGY_CASE_3` 需先过 SF-C1 真值核验并新造 `B_SY1_nc2_p36` 紧性 + tau3 连续性），确认有数学价值再排施工；否则保持延后即可，闭它们不增加任何 capstone 强度。
