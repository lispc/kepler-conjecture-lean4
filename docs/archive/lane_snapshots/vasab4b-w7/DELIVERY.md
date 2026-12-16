# DELIVERY — vasab4b-w7 (VASYYAU 闸族 V7)

**判词：PASS（两条全部真证，无 UNRESOLVED）。**

- 起点 HEAD：`e2d0ad27`（worktree `/tmp/vasab4b-w7-wt`，detached）。
- 目标：`lean/Kepler/Text/LocalAuto23Vas.lean` 中
  `ab4_assumption_reduction2_p23` 与 `ab4_assumption_reduction_sym_p23` 的 `sorry`。
- 删除面 = **恰好这 2 条 `sorry`**（HEAD 行号 280、299）；14 条声明的陈述逐字未动；
  其余 12 条声明（5 已证 + 7 sorry）一字未动。
- patch：`patch.diff`，**1 file changed, +353 / −2**（相对 `e2d0ad27`）；
  `git apply --check -p1` 在干净 HEAD 主仓 worktree **RC=0**。
- 文件 1145 → 1496 行。

## 1. 目标件 axioms（`logs/ax_NEW.log`）

```
'Kepler.Text.ab4_assumption_reduction2_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ab4_assumption_reduction_sym_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

两条均**标准三**，零 `sorryAx`。

## 2. 其余 12 名 axioms 与 HEAD 逐行相同（`logs/ax_HEAD.log` vs `logs/ax_NEW.log`）

`diff` 输出**只有两行**（即两个目标件从 `[propext, sorryAx, Classical.choice, Quot.sound]`
变为标准三），其余 12 名逐行相同：

| 声明 | HEAD | 本车道 |
|---|---|---|
| MOD_4_CASES_p23 | `[propext, Quot.sound]` | 不变 |
| ab4_assumption_reduction_p23（V4 件，未动） | 标准三 | 不变（重探确认） |
| PERIODIC_INJ_MOD_p23 | `[propext, Quot.sound]` | 不变 |
| deform_azim_sum_p23（V6 件，未动） | 标准三 | 不变 |
| NEHXMWH_p23（V6 件，未动） | 标准三 | 不变 |
| BZQNDMN / JOTSWIX / PWE1 / PWE2 / LINDIH_11 / PWE3 / PWE4 | `[propext, sorryAx, ...]` | 7 条全部不变 |

## 3. 编译（`logs/c2_islean.log`）

```
$ LEAN_PATH="/tmp/vasab4b-w7/lp:<主仓 .lake/build/lib/lean>:<packages...>" \
    nice -n 19 lean -R /tmp/vasab4b-w7-wt/lean \
      -o /tmp/vasab4b-w7-wt/lean/Kepler/Text/LocalAuto23Vas.olean \
      /tmp/vasab4b-w7-wt/lean/Kepler/Text/LocalAuto23Vas.lean
RC=0
$ grep -c error logs/c2_islean.log
0
$ grep -c 'declaration uses `sorry`' logs/c2_islean.log
7        # 行号 1387/1402/1417/1434/1453/1462/1480；原 9 条 = 7 + ab4_2 + ab4_sym
```

中间轮 `logs/c1_islean.log`：RC=1 / 10 error（`hinj` 在 `obtain` 消费 `hs/hBB` 之后才引用，
2×2 条；另有 6 条 `rw [h, Nat.mod_mod]` 已用 defeq 收口而多余的 `; omega` → "No goals"）。
修正后 c2 全绿；两轮日志均保留。

主仓 `.lake/.../LocalAuto23Vas.olean` mtime 仍为 `Nov 13 23:32`（本车道编译前），未被覆盖；
主仓 tracked 零改动（`git status --short` 空）。

## 4. HOL ↔ Lean 对照

| HOL（JOTSWIX.hl） | Lean（本文件） |
|---|---|
| `ab4_assumption_reduction2` `:693-899` | `ab4_assumption_reduction2_p23`（`:370-502`） |
| `ab4_assumption_reduction_sym` `:900-1084` | `ab4_assumption_reduction_sym_p23`（`:505-649`） |
| `periodic2_mod_reduce` + `MOD_4_CASES` 装配（`:487-668`） | private `ab4_assemble_row_p23`（`:269-367`），按被移动顶点 `q` 参数化 |

`_2`（`q = p`，`hdist` 到 `v (p+3)`）逐行 b 侧差异：

- a 侧四分类与 V4 的 `ab4_assumption_reduction_p23` 完全同构（j≡p `dist_refl`、
  j≡p+1 用 `hab`（本变体只有下界）、j≡p+2 `scs_diag p (p+2)`、j≡p+3 `hdist` 不变性）。
- b 侧 j≡p+1 **是本变体唯一新增分支**：用 `hb3`（`∃ e3 > 0`，沿变形边），
  并先用 `PERIODIC_INJ_MOD`/模 4 的 `(p+1)%4 ≠ p%4` 得 `f (v (p+1)) t = v (p+1)`（`hfix`），
  把 `dist (f (v p) t) (f (v (p+1)) t)` 化成 `dist (f (v p) t) (v (p+1))` 后直接落 `hb3`。
  其余 j≡p（`a ≤ am ≤ bm ≤ b` 链）、j≡p+2（三角 ≤ 4h0 < `s.b`）、j≡p+3（`hdist`）同 V4。

`_sym`（`q = p+1`，`hdist` 到 `v (p+2)`，`hab` 双侧）：

- 行引理平移到 `(p+1)`：MOD_4_CASES 的四支为 j≡p+1 / j≡p+2 / j≡p+3 / j≡p（绕回）。
- a 侧：j≡p+1 `dist_refl`；j≡p+2 `hdist` 等式；j≡p+3 `scs_diag (p+1) (p+3)` 反证；
  j≡p（绕回）经 `hAcong` + `hsym p (p+1)` 化为 `s.a p (p+1)`，再以 `DIST_SYM` 与 `hab.1` 反证。
- b 侧：j≡p+1 `a ≤ b` 链；j≡p+2 `hdist` 等式；j≡p+3 三角+`scs_diag` 反证；
  j≡p（绕回）同法化到 `hab.2` 反证。
- 与 `_2` 的差异正是 HOL 的 index 平移：`hfix` 的固定点、`hdist` 的目标点、
  `scs_diag`/三角不等式所用点全部换成 `(p+1)`/`(p+3)`；绕回支从"不可能假设"变为
  `hab` 双侧反证（HOL `_sym` 的 `TYPIFY scs_*_v39 s (p+1) (p MOD 4) = ...` 两步）。

## 5. substrate 复用方式

新增 **private** `ab4_assemble_row_p23`：把 V4 证明里的"行引理提升到全 `j`（`%4` 类搬运）+
四分类装配（i 在变形点 / j 在变形点（DIST_SYM）/ 双固定）"整体参数化到任意顶点 `q`。
两个新定理只提供：(i) 周期/同余/单射 substrate（`hpa4`/`hpb4`/`hvred`/`hne`），
(ii) `hsym`/`hdistBB`/`hfix`，(iii) 在 `q` 处两条 `j < 4` 的行引理；
其余装配由 helper 一次完成。**V4 的 `ab4_assumption_reduction_p23` 未改一字**，
探针确认其仍为标准三（见 §2）。

## 6. 禁项核查

- 新增 `axiom` / `admit` / `native_decide` / `sorry`：**0**（patch 增行扫描为空）。
- 陈述改动：**0**（删除面仅 2 行 `sorry`）。
- `lake build` / `auto_gate.sh` / 地图仪器：未运行；仅 1 个 `lean` 进程（guard 放行后
  `nice -n 19`，逐次编译）。
- 主仓 tracked：零改动；未 commit/push。

## 7. UNRESOLVED

无。
