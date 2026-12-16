# vasab4-w4 — `ab4_assumption_reduction_p23` 真证

**判词：LANDED-READY（目标件已真证，标准三，零 sorryAx）**

- 文件：`lean/Kepler/Text/LocalAuto23Vas.lean`（唯一改动文件）
- 起点：`448ccff2`（worktree `/tmp/vasab4-w4-wt`）
- patch：`patch.diff`（204 行，`+192 / −1`，单文件）
- 编译：岛编 RC=0，`error` 计数 **0**（`logs/c4_islean.log`）
- 目标件 axioms：`[propext, Classical.choice, Quot.sound]`（`logs/ax_NEW.log`）
- 删除面：恰好 1 行 `-  sorry`（`git diff | grep '^-'` 只有这一行）
- 件规模：新增证明 192 行 < 450 行止损线

## 1. 验收证据（三件套）

| 项 | 结果 | 日志 |
|---|---|---|
| ① 模块岛编 | `rc=0` / `error: 0` / 无 linter 警告 | `logs/c4_islean.log` |
| ② `#print axioms` 目标件 | `[propext, Classical.choice, Quot.sound]` | `logs/ax_NEW.log` |
| ③ 其余 13 名 axioms 对比 HEAD | **逐行相同**（`diff` 只有目标件那一行） | `logs/ax_HEAD.log` vs `logs/ax_NEW.log`，`logs/ax_diff.log` |

岛编命令（1 lean 进程，`orch_guard.sh` 放行后 `nice -n 19`）：

```
LEAN_PATH="<主仓 .lake/build/lib/lean>:<mathlib/batteries/aesop/Qq/proofwidgets/Cli/importGraph/plausible/LeanSearchClient 各自 .lake/build/lib/lean>"
lean -R /tmp/vasab4-w4-wt/lean -o /tmp/vasab4-w4-wt/lean/Kepler/Text/LocalAuto23Vas.olean \
     /tmp/vasab4-w4-wt/lean/Kepler/Text/LocalAuto23Vas.lean
```

`-o` 只写 worktree 侧；主仓 `.lake/.../LocalAuto23Vas.olean` 未被覆盖（mtime 仍为 `Nov 13 21:53`）。
探针走 `/tmp/vasab4-w4/lp` 的 symlink farm（`Kepler/` 全树镜像 + 本车道新 olean），不落主仓 `.lake`。

其余 13 名 axioms 逐行对比（HEAD → 本车道）：

```
ab4_assumption_reduction_p23      : [propext, sorryAx, Classical.choice, Quot.sound]  →  [propext, Classical.choice, Quot.sound]
MOD_4_CASES_p23                   : [propext, Quot.sound]                              →  不变
PERIODIC_INJ_MOD_p23              : [propext, Quot.sound]                              →  不变
ab4_assumption_reduction2_p23     : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
ab4_assumption_reduction_sym_p23  : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
deform_azim_sum_p23               : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
NEHXMWH_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
BZQNDMN_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
JOTSWIX_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE1_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE2_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LINDIH_11_p23                     : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE3_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE4_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
```

`grep -c "declaration uses"` = **11**（HEAD 为 12）：删掉的正是目标件那一条。

## 2. 陈述未动

`sed -n '43,58p'` 新旧逐字节 `diff` → **STATEMENT IDENTICAL**（签名 → `:= by` 的 16 行逐字未动）。
补丁 hunk 头 `@@ -59 +59,192 @@`：第 1–58 行零改动，唯一删除行是第 59 行的 `  sorry`。

模块 header 的 "2 proved + 12 `sorry`" 是 V3 搬迁时的历史记述（且属 doc-only），**本车道未改**；
如需口径刷新请编排者按 §6 文档纪律另开一笔（改 `448ccff2` 的 header 会扩大删除面）。

## 3. 证明结构（HOL 步 ↔ Lean 步）

HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:476-668`。Lean 段落在
`LocalAuto23Vas.lean:59-250`（192 行）。

| HOL 步 | 行 | Lean 对应 |
|---|---|---|
| `is_scs_v39` + `k=4` 取 `periodic2 a/b` | 487-491 | `obtain ⟨… hpa … hpb …⟩ := hs`；`hpa4 := hk ▸ hpa` |
| `!i j. scs_a_v39 s (i MOD 4) (j MOD 4) = scs_a_v39 s i j` | 488-491 | `hAred`/`hBred` := `periodic2_MOD_p21 h4 hpa4` |
| `periodic v 4` / `!i. v (i MOD 4) = v i` | 492-499 | `hperv4`；`hvred := periodic_mod_eq_p23 hperv4` |
| `BBs_inj` | 500-502 | `hinj := BBs_inj_p21 s v 4 hs hk hBB` |
| `!j. j < 4 ==> j MOD 4 = j` | 503-504 | 由 `Nat.mod_lt` + `omega` 就地收口（未单列） |
| `periodic2_mod_reduce` 把 a-目标降成单行 `P p j` | 505-511 | `hrowA : ∀ j < 4, …` + `hArow`（脱离 `% 4` 类）—— 见下「路线差异」 |
| a 侧 `MOD_4_CASES j p` | 559-577 | `hrowA` 的 `rcases MOD_4_CASES_p23 j p hj with h\|h\|h\|h` |
| `j = p`：`DIST_REFL` + `e1 = 1` | 561-562 | `rw [hz, ha0 p, hjv, dist_self]` |
| `j = p+1`：`hab.1` 使其空虚 | 563-565 | `absurd he1 (ne_of_lt hab.1)` |
| `j = p+2`：`SCS_DIAG_2` 取 `hdg` | 566-577 | `hdiag2 : scsDiag 4 p (p+2)`（就地展开 + `omega`）；`(hdg p (p+2) hdiag2).1` |
| `j = p+3`：`e` + `hdist` | 578-600 | `⟨e, he, …⟩`；`hd3 := (dist_comm _ _).trans ((hdist t ht).trans (dist_comm _ _))`；`(hdistBB p (p+3)).1` |
| b 侧（`now the b end`）对称四支 | 605-668 | `hrowB` 四支：`0 ≤ s.b p p` 由 `hch`+`ha0`；`hab.2`；`hdiag2` + `hnorm`/`htri`（`dist ≤ 4*h0 < s.b p (p+2)`）；`e`+`hdist` |
| 主 case（`i = p MOD 4` / `j = p MOD 4` / 其余，`e1 = 1` + `hfix`） | 512-556 | 装配段三支，a/b 各一遍 |

**路线差异（Lean 侧简化，不改陈述）**

1. HOL 把「`P i j` 对 `i j` 任意成立」做成 `Terminal.periodic2_mod_reduce`（`LocalAuto38.lean:3529`，
   本模块不在 import 闭包内）。Lean 侧改为**直接对 `(i,j)` 做 `by_cases i%4 = p%4` /
   `j%4 = p%4` 的三支**（`hArow j` 已先把行引理从 `j < 4` 抬到全 `j`，靠 `hAcong p (j%4) p j`）。
   数学等价，且少一层 `Prop` 上的 `Periodic2` 构造。
2. HOL 的 `SCS_DIAG_2`（`Tfitskc.hl:115`，Lean 在 `LocalAuto27.lean:304` 的 `SCS_DIAG_2_p27`，
   不在 import 闭包内）在本件只被用在**具体** `scsDiag 4 p (p+2)` 上，故就地 `unfold scsDiag`
   + 三条 `omega`（`%4` 的常数算术 omega 可判）。无新增公理、无 `decide`/`native_decide`。
3. `Terminal.periodic2_mod_reduce` 的 `hb` 在 HOL 里只对单行 `p` 立（因为 `p`/`p%4` 等价），
   Lean 侧对应 `hrowA`/`hrowB` 也只在 `p` 行立，等价性由 `hAcong`/`hBcong` 处理。

## 4. 用到的既有件（全部在 import 闭包内）

| 件 | 位置 | axioms |
|---|---|---|
| `BBs_inj_p21` | `LocalAuto21.lean:2297` | `[propext, Classical.choice, Quot.sound]` |
| `periodic2_MOD_p21` | `LocalAuto21.lean:1979` | `[propext]` |
| `periodic_mod_eq_p23` | `LocalAuto23.lean:236` | `[propext]` |
| `MOD_4_CASES_p23` | `LocalAuto23Vas.lean:39`（本文件已证件） | `[propext, Quot.sound]` |
| `scsDiag` | `LocalAuto1.lean:811` | 无公理 |
| `ballAnnulus` | `PackingAuto2.lean:538` | `[propext, Classical.choice, Quot.sound]` |
| Mathlib | `dist_triangle` / `dist_comm` / `dist_self` / `dist_nonneg` / `Metric.mem_closedBall` / `dist_eq_norm` / `norm_neg` / `Nat.mod_mod` / `Nat.mod_lt` / `linarith` / `omega` / `linarith` | 标准三（Mathlib 内） |

`hdef : Deformation f (Set.range v) (-e) e` **未被使用**——HOL 亦然（原证明只吃 `hfix` + `hdist`）。
`hdef` 与 `hfix` 的 Continuity/`f v 0 = v` 两分量对本引理无贡献，保留在签名中（陈述不动）。

## 5. 禁项扫描

- 新增行里 `axiom` / `admit` / `native_decide` / `sorry` 出现次数 = **0**
  （`git diff | grep '^+' | grep -E '\b(axiom|admit|native_decide|sorry)\b'` → 无命中）。
- 无 `else True` 回落、无索引盲谓词、无空量化注册表（本件不涉注册表）。
- 无 `decide` / `native_decide`：所有 `%4` 常数算术走 `omega`，实数算术走 `linarith`。
- 主仓 tracked 文件零改动（`git status --short` 在 worktree 内只有本文件）。

## 6. UNRESOLVED

无。目标件在现有桩下可证；`Deformation` 形状、量词与 HOL 一致（`LocalAuto1.lean:130`
= HOL `deformation ff V (a,b)`），未发现实质差异。

一条**观察**（非 UNRESOLVED，供编排者决定）：同文件 `ab4_assumption_reduction2_p23`
（`LocalAuto23Vas.lean:266`）与 `ab4_assumption_reduction_sym_p23`（:285）几乎是本件的子集，
可复用本车道的 `hrowA`/`hrowB`/三支装配骨架（HOL `JOTSWIX.hl:693-1084`）。本车道按工单
只动一件，未越界。
