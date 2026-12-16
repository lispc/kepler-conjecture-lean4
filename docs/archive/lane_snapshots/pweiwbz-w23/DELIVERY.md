# DELIVERY — pweiwbz-w23 (VASYYAU V23)：公共 `PWEIWBZ_kit`

**状态：DONE**（body 组装 + 全绿验证；patch 落盘；无 UNRESOLVED）

- 车道：`pweiwbz-w23`，恒 1 lane，worktree `/tmp/pweiwbz-w23-wt`（detach HEAD `79f1cf07`）
- 目标文件：`lean/Kepler/Text/VasMasterKit.lean`（起点 1632 行 → 交付 1681 行）
- 新增：**+49 / −0**（纯追加），`git diff --numstat` = `49	0	lean/Kepler/Text/VasMasterKit.lean`
- 主仓 tracked 文件**零改动**；未 commit / 未 push
- 起点快照：`b/START_HEAD.txt` = `79f1cf0701ea7a343cdbc8f198325bf291262be0`；`b/VasMasterKit.lean.start`（1632 行）
- 交付正文：`b/VasMasterKit.lean.final`（md5 `6df3d95c466f91b02706503835cedbb7`）

## ① 定理名 / 行号

| 项 | 值 |
|---|---|
| 定理 | `Kepler.Text.PWEIWBZ_kit`（**公共**，非 private） |
| 行号 | `lean/Kepler/Text/VasMasterKit.lean:1632-1680`（docstring 1632-1644；`theorem` 自 **1645**；`end Kepler.Text` 在 1681 前） |
| 陈述来源 | HOL `VASYYAU.hl:1126-2348`；Lean 对表对象 = LA1 `PWEIWBZ_concl`（`lean/Kepler/Text/LocalAuto1.lean:5291`） |
| 消费的叶（全 private，本文件内落定于 HEAD） | `pweiwbz_B_a30eq2`、`pweiwbz_B_a30ne2`、`pweiwbz_B_norm_ne`、`pweiwbz_C1`、`pweiwbz_C_a12`、`pweiwbz_C_a12ne2`、`pweiwbz_C_norm_ne`、`YEBWJNG_kit`（公共）、`pweiwbz_str_uniq` |
| 禁项 | 零新增 `axiom`/`sorry`/`admit`/`native_decide`；零 import 变更；零删除 |

## ② 与 LA1 `PWEIWBZ_concl` 的陈述对表（逐行 quote）

LA1（`lean/Kepler/Text/LocalAuto1.lean:5291-5299`）：

```lean
theorem PWEIWBZ_concl (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    s.a p (p + 1) = 2 → dist (v p) (v (p + 1)) = 2 := by
  sorry
```

交付（`lean/Kepler/Text/VasMasterKit.lean:1645-1653`）：

```lean
theorem PWEIWBZ_kit (h : main_nonlinear_terminal_v11) :
    ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), isScsV39 s →
    scsBasicV39 s → s.k = 4 → v ∈ MMsV39 s →
    (∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j) →
    (∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab)) →
    s.a p (p + 1) = 2 → dist (v p) (v (p + 1)) = 2 := by
  intro s v p his hb hk hv hdiag hval ha
```

**机械核**：两处各取 9 行，把定理名归一为 `PWEIWBZ_XXX` 后 `diff`：

```
$ sed -n '5291,5299p' LocalAuto1.lean | sed 's/PWEIWBZ_concl/PWEIWBZ_XXX/' > la1.txt
$ sed -n '1645,1653p' VasMasterKit.lean | sed 's/PWEIWBZ_kit/PWEIWBZ_XXX/' > kit.txt
$ diff la1.txt kit.txt
9c9
<   sorry
---
>   intro s v p his hb hk hv hdiag hval ha
```

即**签名 8 行逐字节相同**（含 binder 顺序、隐式性、全部前提），唯一差异是第 9 行 = 证明体
（LA1 为 `sorry`，交付为 `intro`）。再加 §③-3 的 `example := PWEIWBZ_kit h` 编译通过
（反向定义等价检查），陈述同形双保险。

## ③ dispatch 结构与每个叶子的实参映射

```
intro s v p his hb hk hv hdiag hval ha
by_cases hstr0 : scsIsStr s v p
├─ true  -- str p
│   ├─ hns1 : ¬scsIsStr s v (p+1)          （str_uniq p (p+1) + omega）
│   ├─ hns3 : ¬scsIsStr s v (p+3)          （str_uniq p (p+3) + omega）
│   ├─ by_cases hn : ‖v p‖ = 2
│   │   ├─ by_cases ha30 : s.a (p+3) p = 2
│   │   │   ├─ true  → pweiwbz_B_a30eq2  h s v p his hb hk hv hdiag hval hns1 hns3 hstr0 hn ha ha30
│   │   │   └─ false → pweiwbz_B_a30ne2  h s v p his hb hk hv hdiag hval hns1 hns3 hstr0 hn ha ha30
│   │   └─ false → pweiwbz_B_norm_ne     h s v p his hb hk hv hdiag hval hstr0 hn ha
└─ false
    by_cases hstr1 : scsIsStr s v (p+1)
    ├─ true  -- str (p+1)
    │   ├─ by_cases hn1 : ‖v (p+1)‖ = 2
    │   │   ├─ by_cases ha30 : s.a (p+3) p = 2
    │   │   │   ├─ true  → pweiwbz_C1       h s v p his hb hk hv hdiag hval ha hstr1 ha30
    │   │   │   └─ false → by_cases ha12 : s.a (p+1) (p+2) = 2
    │   │   │       ├─ true  → pweiwbz_C_a12    h s v p his hb hk hv hdiag hval ha hstr1 hn1 ha30 ha12
    │   │   │       └─ false → pweiwbz_C_a12ne2 h s v p his hb hk hv hdiag hval ha hstr1 hn1 ha30 ha12
    │   │   └─ false → pweiwbz_C_norm_ne   h s v p his hb hk hv hdiag hval ha hstr1 hn1
    └─ false -- ¬str p ∧ ¬str (p+1)
        → YEBWJNG_kit h s v p his hb hk hv hdiag hval hstr0 hstr1 ha
```

实参形状逐一对表（`#check` 语义，源自本文件既有签名）：

- `pweiwbz_B_a30eq2/_a30ne2 (h) (s) (v) (p) (his) (hb) (hk) (hv) (hdiag) (hval) (hns1) (hns3) (hs1) (hn : norm (v p) = 2) (ha) (ha30|¬)`
- `pweiwbz_B_norm_ne (h) (s) (v) (p) (his) (hb) (hk) (hv) (hdiag) (hval) (hs1) (hnne : ‖v p‖ ≠ 2) (ha)`
- `pweiwbz_C1 (h) (s) (v) (p) (his) (hb) (hk) (hv) (hdiag) (hval) (ha) (hstr1) (ha30 : = 2)`
- `pweiwbz_C_a12/_C_a12ne2 (h) (s) (v) (p) (his) (hb) (hk) (hv) (hdiag) (hval) (ha01) (hstr1) (hn1 : norm (v (p+1)) = 2) (ha30 : ≠ 2) (ha12 : = 2 | ≠ 2)`
- `pweiwbz_C_norm_ne (h) (s) (v) (p) (his) (hb) (hk) (hv) (hdiag) (hval) (ha) (hstr1) (hnne : ‖v (p+1)‖ ≠ 2)`
- `YEBWJNG_kit (h) (s) (v) (p) (his) (hbasic) (hk) (hv) (hdiag) (hval) (h1 : ¬str p) (h2 : ¬str (p+1)) (ha)`
- `pweiwbz_str_uniq (h) (s) (v) (his) (hk) (hv) i j hi hj : i % 4 = j % 4`

要点：
- `norm (v p) = 2` 与 `‖v p‖ = 2` 是同一记号（`‖·‖` 展开即 `norm`），`by_cases hn : ‖v p‖ = 2`
  的正支直接喂 `hn : norm (v p) = 2`，负支 `hn : ¬‖v p‖ = 2` 直接喂 `hnne : ‖v p‖ ≠ 2`；
  探针实编通过（§③-2/3）。
- `str p ∧ str (p+1)` 的矛盾不单列：`str p` 支内先由 `pweiwbz_str_uniq` 得 `hns1`，
  故该支结构上不可能再进 `str (p+1)` 叶；`¬str p` 支的 `hstr1` 才是真分支。
- 未消费任何装债件（`WGDHPPI_*` / `NOT_STR_IN_CASES_4*` / `TUAPYYU_IMP_CASES_p25` /
  `delta4_y_imp_obtuse_p22` 均未出现）。

## ④ 编译 / 探针原始输出摘要（全绿）

1. **全文件岛编（最终确认编，严格 1 lean，`nice -n 19`，`/usr/bin/time -l`）**
   ```
   lean -R /tmp/pweiwbz-w23-wt/lean -o /tmp/pweiwbz-w23-wt/out/VasMasterKit_final.olean \
        /tmp/pweiwbz-w23-wt/lean/Kepler/Text/VasMasterKit.lean
   rc=0
        5.17 real         7.36 user         1.81 sys
          6022299648  maximum resident set size     (5.61 GiB)
                   0  swaps
   ```
   `logs/compile_final.log` 为**空文件（0 行）** ⇒ **error 计数 0** 且
   **`declaration uses 'sorry'` 计数 0**（AGENTS §7.1-14 双检）。
   两次独立编译（08:14 与 08:19）产出的 olean 逐字节同：md5 `b114809a990b61e67c648ed61b3020d2`。
   起点基线 olean（主仓池）1,925,792 B → 交付 1,938,280 B（+12.5 KB，即新定理）。
2. **陈述同形探针**（`logs/probe2.log`，RC=0）：探针里 `example (h : …) : <LA1 陈述逐字> := PWEIWBZ_kit h`
   编译通过。
   ```
   rc=0
   'Kepler.Text.PWEIWBZ_kit' depends on axioms: [propext, choice, Quot.sound]
   'Kepler.Text.WKZZEEH_kit' depends on axioms: [propext, choice, Quot.sound]
   'Kepler.Text.TUAPYYU_kit' depends on axioms: [propext, choice, Quot.sound]
   ```
3. **in-file axioms 探针**（副本 = 交付原文 + 文末 15 条 `#print axioms`；`logs/probe_infile.log`，RC=0）
   —— **15/15 = `[propext, choice, Quot.sound]`、零 `sorryAx`**：
   `PWEIWBZ_kit`、`WKZZEEH_kit`、`TUAPYYU_kit`、`pweiwbz_str_uniq`、`pweiwbz_prep`、
   `pweiwbz_B_a30eq2`、`pweiwbz_B_a30ne2`、`pweiwbz_B_norm_ne`、`pweiwbz_Cprep2`、`pweiwbz_C1`、
   `pweiwbz_C_a12eq2`、`pweiwbz_C_a23le`、`pweiwbz_C_a12`、`pweiwbz_C_a12ne2`、`pweiwbz_C_norm_ne`。
   （`pweiwbz_C_a12` / `pweiwbz_B_norm_ne` 复核 = 标准三，**不变**。）
4. **根面探针**（本车道亲跑；主仓池 olean，**未装池**；`logs/root_probe.log`，RC=0）：
   ```
   589 行 = 585 条 native_decide 公理 + [propext, sorryAx, Classical.choice, Quot.sound]
   md5 logs/root_probe.log = d97f95f284f8102a61b9d1e59903db03
   peak memory footprint 2,151,618,848 B
   ```
   与 V22 同法同 md5（`pweiwbz-w22/logs/root_probe.log` 亦 `d97f95f2…`）⇒ 根面同构成。
   **注**：账本 `root.txt` 的 md5 `246e952c…` 是另一格式（产物不在 repo 内，V22 已记载同一限制）；
   本探针跑在主仓**旧** olean 上（未装池），故只证「基线根面同构成」。本笔为纯追加、且
   `Kepler.Final` 的 import 锥不含 `VasMasterKit`（见 §⑤ 的 0 命中），结构上不可能改变根面；
   **装池后的根面 md5 请编排者按流程亲跑**。
5. **import 面自核**：`rg -n "^import .*VasMasterKit" lean/Kepler` = **0 命中**（本文件仍是 DAG 汇点）。
6. 首轮探针 `logs/probe1.log` 的 3 条 `synthInstanceFailed` 是**探针自身缺 `open Kepler.Geom`**
   （裸 `V3` 解析到同级别名、`dist` 走 Mathlib `Dist`），补 open 后同文件 rc=0；与交付文件无关
   （交付文件在被编文件内、`open Kepler.Geom Set Classical` 在 58 行）。留档以示区分。

## ⑤ patch 卫生 / apply

```
$ git status --porcelain
 M lean/Kepler/Text/VasMasterKit.lean
$ git diff --numstat
49	0	lean/Kepler/Text/VasMasterKit.lean
$ rg "^\+" patch.diff | rg -v "^\+\+\+" | rg -c "\baxiom\b|\badmit\b|\bnative_decide\b|\bsorry\b|sorryAx"
0
$ rg "^-" patch.diff | rg -v "^---" | wc -l
0
$ rg -n "^import .*VasMasterKit" lean/Kepler | wc -l
0
```

`git apply` 三重核（`-p1`）：
```
# (a) 索引面（索引 = HEAD，干净）
$ git apply --check --cached -p1 patch.diff          → rc=0
# (b) 反向核（当前工作树 = HEAD+patch）
$ git apply --check --reverse -p1 patch.diff         → rc=0
# (c) 逐字面「干净 worktree」核：在 /tmp/w23-applycheck 用 `git show HEAD:` 还原原文件后
$ mkdir -p /tmp/w23-applycheck/lean/Kepler/Text
$ git show HEAD:lean/Kepler/Text/VasMasterKit.lean > /tmp/w23-applycheck/lean/Kepler/Text/VasMasterKit.lean
$ cd /tmp/w23-applycheck && git apply --check -p1 <patch.diff   → rc=0
$ git apply -p1 <patch.diff                                     → rc=0
$ md5 /tmp/w23-applycheck/lean/Kepler/Text/VasMasterKit.lean    = 6df3d95c466f91b02706503835cedbb7
$ md5 /tmp/pweiwbz-w23-wt/lean/Kepler/Text/VasMasterKit.lean    = 6df3d95c466f91b02706503835cedbb7
```
⇒ patch 是交付正文的**逐字节**表示，应用后与交付 md5 相同。

## ⑥ UNRESOLVED

**无。** 唯一注记（不阻塞落库）：根面 `root.txt` 的 canonical md5 `246e952c…` 无法在 repo 内
复刻（格式不在 repo、V22 同限制）；本车道给了等价的 589 行组成核 + 与 V22 同 md5 的探针产物，
装池后的最终根面请编排者亲跑（AGENTS §4 验收三件套 ③）。

## ⑦ 账本对表（编排者落库时用）

- `docs/priority-queue.md` §1 在飞 V23 → 撤单；§8 续1106 一条日志（建议口径：
  `pweiwbz-w23` 落库：`VasMasterKit.lean` +49/−0，公共 `PWEIWBZ_kit`（陈述 = LA1 `PWEIWBZ_concl`
  逐字），岛编 rc=0/error0/sorry0，15/15 标准三，根面同构成 589）。
- 本笔为 **cone-neutral 资产**（未被 `Kepler.Final` 锥消费），按 handoff §6「只需根面核」。
