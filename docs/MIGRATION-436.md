# Lean 4.36 迁移报告（MIGRATION-436）

> **SNAPSHOT** — 2026-11-27 迁移报告（4.36 世界现存档于 `.lake-436`）；当前工具链裁决见 AGENTS §1。
>
> **2026-12-01 换位注记（用户裁决）**：本报告描述的 4.36 默认世界已整体迁至
**`lean/.lake-436`**（保留不删）；主仓默认池 = `lean/.lake`（4.32.2），
`lean/lean-toolchain` = `leanprover/lean4:v4.32.2`，`lean/.lake-432` = 兼容符号链接
→ `.lake`。4.36 世界恢复使用：`elan run leanprover/lean4:v4.36.0 -- lake …` 或临时翻
lean-toolchain。下文「默认」字样均指 2026-11-27–12-01 窗口的历史状态。

> 状态：**切换完成（2026-11-27）；Text 锥 868/868 全部编译通过，`textCapstone` 验收 = 标准三；
> 2026-11-28 结构重构 + NLI P1 后为 885/885，见 §9**
> （2026-11-27）。用户裁决：停掉 4.36 precompile / Tsk replay，直接升级 4.36；
> 默认只编 Text；NLI/LP/Tsk/CertShards/tame-graph 视作 legacy。
> 本文只记录迁移本身；实时账本仍是 `docs/priority-queue.md`。

---

## 0. 一句话

主仓从 **Lean 4.32.2 + Mathlib v4.32.2** 切到 **Lean 4.36.0 + Mathlib `fc4f59e`**
（master-2026-11-14-46），默认构建目标改为 `KeplerText`（root = `Kepler.TextCapstone`，
闭包 **868 模块 / 680,239 行**；2026-11-28 结构重构 + NLI P1 后 **885 模块 / 678,581 行**，见 §9）。**Text 锥 868/868 oleans 已齐**；
`#print axioms Kepler.Assembly.textCapstone` = `[propext, Classical.choice, Quot.sound]`
（无 `sorryAx` / native）。4.32 的 589 根面 / 48 sorry 体系完整保留在
`lean/.lake-432/` 与 git 历史里，不默认编译。

---

## 1. 环境切换

| 项 | 迁移前 | 迁移后 |
|---|---|---|
| Lean | 4.32.2 | **4.36.0**（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`） |
| Mathlib | `905b95818eb32af7874a58b427f50c1711a5e96c`（v4.32.2） | **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**（master-2026-11-14-46） |
| packages | 4.32 构建（54 GB `.lake`） | 4.36 构建（7.7 GB，从 `lean436-trans-workaround-w1` 复用） |
| lake-manifest | version 1.2.0，mathlib v4.32.2 | version 1.3.0，mathlib rev `fc4f59e`，`inputRev = master` |
| 默认 target | `["Kepler"]`（legacy 全库） | **`["KeplerText"]`**（`roots = ["Kepler.TextCapstone"]`） |
| 4.32 回退 | — | `lean/.lake-432/`（54 GB，gitignored）；`lean-toolchain` 回 4.32.2 即恢复 |

变更文件：
- `lean/lean-toolchain`：`v4.32.2` → `v4.36.0`
- `lean/lakefile.toml`：mathlib `rev = "master"`；`defaultTargets = ["KeplerText"]`；
  新增 `KeplerText` target；`Kepler` / `KeplerAcceptance` 标 LEGACY（保留）
- `lean/lake-manifest.json`（gitignored）：9 packages，version 1.3.0
- `.gitignore`：加 `lean/.lake-432/`
- `scripts/check_acceptance_targets.py`：defaultTargets 断言改为 `["KeplerText"]`，
  新增 `KeplerText` roots 断言；`.lake-*` 目录排除
- `lean/.lake/packages`：复制 4.36 包（copy-only，0 symlink）

---

## 2. 4.36 已有 olean 的复用

| 资产 | 内容 | 用途 |
|---|---|---|
| `/tmp/lean436-trans-workaround-w1/repo/.lake/packages` | 4.36 Mathlib 构建（8,731 olean，6.2 GB）+ 嵌套 packages 构建 | 复制为 `lean/.lake/packages` |
| `/tmp/lean436-precompile-w1/island/build/lib` | 1,448 Kepler olean（Graphs 736 / Interval 442 / Assembly 203 / Text 57 / Geom 9） | 4.36 sink；Text 锥内 129 个可直接复用 |
| `/tmp/lean436-census-w1/pool436` | 1,660 olean（Tsk/Interval 为主） | Text 锥内 170 个可复用（含 island 129） |

复用判据：**源文件 sha256 与当前主仓一致**（不是只看文件名）。Text 锥 868 模块中：
- **170 个复用**（pool436；其中 129 个 island 也有），19.6%
- **698 个从当前源码新编**，80.4%

> 复用 olean 的闭包与当前源码逐字节同源；没有用陈旧 olean 顶替。

---

## 3. Text 锥规模

`Kepler.TextCapstone` 的 Kepler import 闭包 = **868 模块 / 680,239 行**。

| 族 | 模块 | 行数 |
|---|---:|---:|
| Text.LocalAuto* | 90 | 207,292 |
| Text.PackingAuto* | 24 | 128,218 |
| Text.other | 140 | 116,211 |
| Text.TameSpine | 268 | 74,529 |
| Text.Reduction* | 213 | 46,052 |
| Text.ConformingAuto* | 23 | 25,113 |
| Text.Planarity* | 17 | 21,026 |
| Graphs.core/other | 32 | 20,357 |
| Graphs.ArchiveData | 4 | 19,795 |
| Geom | 10 | 5,477 |
| Interval.other | 9 | 5,434 |
| Interval.Cases | 25 | 3,538 |
| Text.Euler* | 4 | 2,862 |
| Assembly(helpers) | 4 | 2,630 |
| other | 5 | 1,705 |
| **合计** | **868** | **680,239** |

Text.* 小计：779 模块 / 621,303 行；非 Text 依赖 89 模块 / 58,936 行。

前 25 大文件：

| 行数 | 模块 |
|---:|---|
| 41,149 | `Kepler.Text.LocalAuto35` |
| 17,432 | `Kepler.Text.PackingAuto25` |
| 16,611 | `Kepler.Text.PackingAuto22` |
| 16,100 | `Kepler.Graphs.ArchiveData.Pent` |
| 15,928 | `Kepler.Text.LocalConcl` |
| 13,413 | `Kepler.Text.PackingAuto24` |
| 12,339 | `Kepler.Text.Hypermap` |
| 11,603 | `Kepler.Text.PackingAuto21` |
| 10,979 | `Kepler.Text.TameLp` |
| 10,899 | `Kepler.Text.PackingAuto18` |
| 9,192 | `Kepler.Text.LocalAuto5` |
| 8,379 | `Kepler.Text.LocalAuto34` |
| 8,090 | `Kepler.Text.LocalAuto28` |
| 7,895 | `Kepler.Text.LocalAuto14` |
| 7,680 | `Kepler.Text.LocalAuto7` |
| 7,141 | `Kepler.Text.LocalAuto6` |
| 7,057 | `Kepler.Text.PackingAuto15` |
| 6,861 | `Kepler.Text.LocalAuto22` |
| 6,423 | `Kepler.Text.PackingAuto23` |
| 6,204 | `Kepler.TextCapstone` |
| 6,047 | `Kepler.Text.LocalAuto21` |
| 5,887 | `Kepler.Text.PackingAuto2` |
| 5,869 | `Kepler.Text.Planarity` |
| 5,665 | `Kepler.Text.ClosedSyKit` |
| 5,514 | `Kepler.Text.LocalAuto1` |

---

## 4. 4.36 编译结果

**Text 锥 868/868 oleans 已齐（2026-11-27）。** 构建记录：694 次调度器编译
（含首轮失败后重试），其中 634 直接 OK；60 条 FAIL 记录均已人工修复并重编装 olean
（`state.tsv` 的 FAIL 是历史记录，不是当前状态——以 olean 存在性 + `#print axioms` 为准）。
成功编译的串行墙钟 **≈ 3,323 s ≈ 0.92 h**（平均 5.2 s/模块），单进程峰值 RSS
**6.4 GB**；最重件 `PackingAuto20` 166.9 s。全锥用 3 槽并行（`-M 24576 -j 1`
+ `nice -n 19`，护栏 ≤3 lean / ≤24 GB / pressure<2）。

### 4.1 已修的 4.36 兼容点（proof-level，不改数学陈述）

| 类 | 症状 | 修法 | 命中文件 |
|---|---|---|---|
| Set 结构 | `s x` / `mcellSet V X` 不再合法 | 文件局部 `private instance instCoeFunSet… : CoeFun (Set α) … := ⟨Set.Mem⟩` | PackingAuto16/18/19/21/23/24/25、LocalAuto1 |
| `Set.BijOn` 证明项 | `rw`/`simp` 在隐式透明下报 function expected | `Fan.lean` 三个 `hset_*` 加 `show Set.BijOn … from`；`extendPerm` 的 `Equiv.ofBijective` 证明加 `show Function.Bijective … from` | Fan（根修）；下游 AzimBridge/ClosedSyKit/CA19/CA20/FanBaseKit/TameLp 类自动过 |
| `VSub (Set V3)` | `Set` 结构后 pointwise `-ᵥ` 被 scope 门控 | 文件头 `open scoped Pointwise` | PackingAuto25、LocalAuto14（后续同类按同样修） |
| `Matrix.det ![..]` | `simp [Matrix.det_fin_three]` 不再匹配 | `det3_of : det ![a,b,c] = det (of ![a,b,c]) := rfl` + `Matrix.of_apply` | PackingAuto18（8 处） |
| TFAE 索引 | `List.TFAE.out` 4.36 改为 1-based | `.out 0 2` → `.out 1 3` | LocalAuto11/17/28/33/38 |
| `Set.Subset` 证明项 | `measure_mono_null` 参数类型不匹配 | 子集证明 hoist 成 `have hsub : _ ⊆ _ := fun …` | PackingAuto23（3 处）、PackingAuto24（2 处） |
| 函数当 Set | `affGeAlt` 返回 `V3 → Prop` | 点加 `Set.ofPred (affGeAlt …)` | PackingAuto23 |
| `noncomputable` | 4.36 `Set` 为 Type，Set-valued def 依赖非 computable 时需标注 | `def` → `noncomputable def` | PackingAuto22/23/24、LocalAuto36、PackingAuto13/15（此前） |
| `mem_image` | `Set.mem_image_of_mem` 类型不匹配 | 直接给 witness `⟨m, hm', rfl⟩` | LocalAuto5 |
| `Set.mem_preimage` | `refine … ⟨⟨?_,?_⟩,?_⟩` 期望类型 lost | 先 `rw [Set.mem_preimage]` | ClosedSyKit |
| `Equiv.ofBijective_apply` | `simp` 不再重写 | 用 `Fan.apply_extendPerm_of_mem/_not_mem` | ConformingAuto19、ClosedSyKit |
| pointwise neg | `simp` 不再闭合 `-(-A) = A` | `ext x; simp` | FanBaseKit |
| `ncard_image_of_injOn` | 4.36 改名 | `Set.InjOn.ncard_image` | LocalAuto34 |
| `affineSpan_insert_zero` | 结果缺 `↑` coercion | `simpa using (affineSpan_insert_zero (k := ℝ) (V := V3) (…))` | LocalAuto35、LocalAuto37 |
| `funext` on set equality | `range f = range g` 不是函数相等 | `rw [hk]` 直接重写（不再 `funext i`） | LocalAuto35（2 处） |
| `isOpen_Iio/Ioi.mem_nhds` | `x < h` 不再是 `x ∈ Iio h` | `Set.mem_Iio.mpr h` / `Set.mem_Ioi.mpr h` | Gamma4Deriv6、LocalAuto22、LocalAuto23Jotswix |
| `Metric.mem_ball` | 方向用反（`.mp` vs `.mpr`） | `.mpr hz'` | LocalAuto22 |
| `setSum` 的 `Bool.rec` | 4.36 `split` 不再拆 `decide (Set.Finite)` 的 Bool.rec | `funext` 后用 `rw [setSum]; rw [dif_pos hfin]` 转成 Finset 和 | XwitccnKernel |
| `lintegral_add_compl` | 参数名 `A` → `s` | `(s := …)` | PackingAuto21 |
| `Set.mem_image_of_mem`/`mem_preimage` 类 | 见上 | 见上 | — |
| 无目标 | 4.36 `rw` 有时直接闭合 | `try rfl` | PackingAuto18、LocalAuto1、LocalAuto9 |
| linter 递归 | `constructorNameAsVariable` 爆栈 | `set_option linter.constructorNameAsVariable false in` | LocalAuto38（2 处） |
| `Whnf` 超时 | 大定理 / Real 结构展开 | 局部/文件级 `set_option maxHeartbeats 20000000` | LocalAuto11/21/38、LocalAuto23Vas |
| `fun_prop`（Real 结构） | 在 `.div`/`.sub` 参数位失败 | 显式 `have hnum/hden/hp : Continuous/DifferentiableAt (fun u : ℝ => …)` | LocalAuto11/21/22、PackingAuto25 |
| `interval_cases` 内部 generalize | 目标 ite 的 `Decidable` 实例含被泛化项时，4.36 在隐式透明下报 "result is not type correct" | `omega` 得余数析取式 → `rcases` → `simp only [h, h']` 代入（simp 处理实例）→ `simp [...]` | LocalAuto18/20/29/32/33、LocalConcl（约 180 块） |
| J 表 ite 的 `split` | 4.36 `split` 不再拆 `{i%N,j%N} = {0,N-1}` 的 ite | `by_cases h : ({i % N, j % N} : Set ℕ) = {0, N-1} <;> simp [h]` | LocalAuto18/20/29/32/33、LocalConcl（约 60 处） |
| ite 条件实例过期 | `rw`/`simp only` 的 lemma 用 `psort N`，目标实例仍是 `psort scsX.k` → motive 不 correct / pattern not found | `show` 重述目标（重新 elaborate、实例刷新）后再 `rw`；或 `simp only` | LocalAuto20/24/29/32/33 的 STAB/EQ/opp 类 |
| `simp_all` 爆 heartbeat | 4.36 `simp_all` 对含大假设的 25 格枚举 5M heartbeats 超时 | 改 `simp only [...] <;> first \| rfl \| (exfalso; omega) \| norm_num` | LocalAuto24（2 处） |
| `setSum` 被 whnf 折成 `Bool.rec` | `refine Continuous…` 前 `setSum` 已折成 `Bool.rec`，`setSum` 重写失配 | 先证 `hfun`（`unfold …; rw [setSum]; rw [dif_pos hfin]`）再 `rw [hfun]` | LocalAuto24 `w1continuous_dFun3` |
| Mathlib 改名 | `Finset.filter_card_add_filter_neg_card_eq_card` 不存在 | `Finset.card_filter_add_card_filter_not` | LocalAuto18 |
| `List.idxOf_cons` 条件 | 4.36 条件为 `(x == y) = true`（旧 `bif`），`cond_false` 失配 | `rw [List.idxOf_cons]` 后 `simp only [h, Bool.false_eq_true, ite_false]` | Reduction4、Reduction4Idx |
| `List.getElem_zip` 的 index proof | 4.36 在隐式透明下要求 `i < (zip …).length`；`listPairs`/`map` 型 proof 不转换 | 引入 `hiZip/hjZip : i < (zip …).length`（default 透明下检查）再用；或改在 `getElem?` 层证 | MoreLemma2Island3/PartsFst、TameList7/10/16/19/37、TameCorrNode/Card、TameList11（`getElem_map`） |
| 归纳子句名 | `Nat.strong_induction_on` case 名不是 `h` | `\| h N ih` → `\| ind N ih` | Reduction3Thm5C |
| 深项递归深度 | 4.36 深 `linarith`/`rcases` 触 `maxRecDepth`；`constructorNameAsVariable` 爆栈 | `set_option maxRecDepth 65536 in` + `set_option linter.constructorNameAsVariable false in` | LocalAuto22Close（4 处） |
| 非 computable / heartbeat | `def` 依赖 `hypermapOfFan`；`concaveOn_arcLen_x` 的 nlinarith 超 200k | `private noncomputable def`；`set_option maxHeartbeats 4000000 in` | TameLp |
| 冗余 tactic | 4.36 `rw` 已闭合目标 / `rw` 重写两侧 → `No goals`、重复 `iterate_succ_apply'` 失配 | 删除死代码 | Reduction5Kbwpbhq |

> 全部为 proof-body / local instance / `noncomputable` / option 标注；**没有改数学陈述**。
> `PackingAuto23` 的 `p23_region_exists_c` 是 private theorem，`Set.ofPred` 是 4.36 类型适配（4.32 下同义）。
> `Fan.lean` 的 `show` 是证明项类型标注（proof irrelevance，陈述不变）。

### 4.2 构建账本（最终，2026-11-27）

| 项 | 值 |
|---|---:|
| Text 锥闭包 | 868 模块 / 680,239 行 |
| 复用 4.36 olean（源码 sha256 一致） | 170 |
| 新编 | **698** |
| 当前 olean | **868 / 868（100%）** |
| 调度器编译记录 | 694 次尝试（634 OK + 60 FAIL→修复后重编） |
| 串行成功墙钟 / 峰值 RSS | ≈ 3,323 s（0.92 h）/ 6.4 GB |
| 累计修复模块 | LocalAuto16/18/20/24/27/29/32/33、LocalAuto22Close、LocalAuto26（直接过）、LocalAuto19/19Euler/19Four、LocalConcl、LocalAuto32/36 等；TameLp、TameList3/7/9/10/11/16/19/21/37、TameCorrNode/Card、MoreLemma2Island3/PartsFst、Reduction3Thm5C、Reduction4/4Idx、Reduction5Kbwpbhq/5J5InstBridges/5J5BetweenInst、JcajyduAqLeaf4W3aI、JcajyduRxBridge、TextCapstone |
| 构建脚本 | `/tmp/lean436-migration/build_text.py`（DAG 调度、失败持久化、失败不重试、3 槽、重件单槽、`-M 24576 -j 1`） |
| 日志/状态 | `~/c17_backup/lane_snapshots/lean436-migration-w1/`（`state.tsv` / `failed.txt` / `logs/`） |

> 失败-修复主要来自三类 4.36 语义漂移：①`Set`/`Real` 结构导致 proof 项的
> 隐式透明检查变严（stale `Decidable` 实例）；②`interval_cases`/`split` 的
> generalize/拆解在新透明度下拒收；③Mathlib/Lean core API 改名与签名变化
> （`List.idxOf_cons` 条件形状、`List.getElem_zip` 的 index proof、
> `Nat.strong_induction_on` case 名、`Finset.card_filter_add_card_filter_not` 等）。
> 全部为 proof-body / option 标注修复；没有改数学陈述。

---

## 5. 验收

**当前状态（2026-11-27，Text 锥完成）**：

| 项 | 值 |
|---|---|
| Text 锥 olean | **868 / 868（100%）** |
| `#print axioms Kepler.Assembly.textCapstone` | **`[propext, Classical.choice, Quot.sound]`** |
| `sorryAx` / native | **无**（探针输出仅标准三） |
| 静态闸 | `check_acceptance_targets` PASS（0 FAIL；defaultClosure=868，Final closure=9,138，Final 不在默认闭包）；`sorry_census --check` PASS（SORRIED=48 基线） |
| 4.32 根面 | 589（585 native + 标准三 + `sorryAx`）——legacy，未动 |

验收口径不变：唯一语言是 `#print axioms`。`textCapstone` 的条件性未变
（`TextCapstone := ∀ a, TameClassification a ∧ GoodLinearProgrammingResults a
∧ TheNonlinearInequalities → TheKeplerConjecture`）。

> 注：Text 锥内个别文件仍有与 capstone 证明无关的 legacy `sorry`（如
> `LocalAuto27.JLXFDMJ_p27`）；`textCapstone` 的 axioms 探针表明它们不在其
> 证明项里。验收以探针输出为准，不以文件级 `sorry` 计数为准。

**静态闸口径变化**：`check_acceptance_targets.py` 与 `sorry_census.py --check` 在 4.36
默认 tree 下 PASS（前者断言 `defaultTargets = ["KeplerText"]` 且 `Final` 不在其闭包；
后者排除 `.lake-432`）。`trust_manifest.py --check` 是 **4.32 legacy gate**：它要
`Kepler.Assembly.olean`，而 4.36 默认 tree 不编 Assembly/NLI；未迁到 4.36 前应在
`.lake-432` + Lean 4.32.2 下跑，或 checkout 4.32 commit 的独立 worktree。

---

## 6. Legacy 边界（4.36 不默认编译）

| 项 | 4.36 状态 | 证据 |
|---|---|---|
| 589 根面 / 48 sorry | **仅 4.32**；`.lake-432` + 4.32 历史 commit | `#print axioms` 589（4.32） |
| CQITNPEA | 4.36 `DEPTH-EXCEEDS`（maxRecDepth 1e6 仍失败；≥1.5e6 栈溢出） | `REPRODUCE.md` §5.1 |
| CertP | 4.36 需 `-M 28672`（750.92 s / 26.28 GB） | `REPRODUCE.md` §5.2 |
| Tsk / CertShards / Top* | 4.36 全量 replay ≈285–518 h 单车道 | `docs/compile-speed.md` / census |
| NLI / LP | 未编；Text-only 不含 | `wrapup/INTERFACES-NLI/LP.md` |

---

## 7. 复现

```bash
cd lean
export LEAN_PATH="$PWD/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/batteries/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/Qq/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/aesop/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/proofwidgets/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/importGraph/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/LeanSearchClient/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/plausible/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/build/lib/lean:\
$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
$LEAN -M 24576 -j 1 -o .lake/build/lib/lean/Kepler/TextCapstone.olean Kepler/TextCapstone.lean
cat > /tmp/textcap436.lean <<'EOF2'
import Kepler.TextCapstone
#print axioms Kepler.Assembly.textCapstone
EOF2
$LEAN -M 8192 /tmp/textcap436.lean
```

4.32 回退：`mv .lake .lake-436 && mv .lake-432 .lake`，`lean-toolchain` 改回
`v4.32.2`，恢复 4.32 `lake-manifest`（git 历史 `98cd86c8` 之前）。

---

## 8. 风险与未决

- 4.36 Text 锥只证明 `textCapstone`（条件 capstone）；NLI/LP/Tsk 仍是 legacy。
- 4.36 的 `Real`/`Set` 结构变化导致一批 proof-level 补丁；已逐文件记录。
- `lake env lean` 的 LEAN_PATH 指向顶层 packages，但 4.36 构建的嵌套 packages 在
  `mathlib/.lake/packages/*`；本报告的编译命令用显式 LEAN_PATH（见 §7）。
- Text 锥内的 legacy `sorry`（如 `LocalAuto27.JLXFDMJ_p27`、部分 Reduction5）
  仍在源码里，但不在 `textCapstone` 的证明项；`#print axioms` 无 `sorryAx`。
  若未来把 capstone 的证明路径接到这些文件上，需要重新审计。
- `state.tsv` 里 60 条 FAIL 记录是历史（首轮 4.36 语义差异），全部已修复并重编；
  当前状态以 868 个 olean + 探针输出为准。

---

## 9. 2026-11-28 结构重构（迁移后变更）

迁移完成后按用户指示做代码整理（A3 / B5 / B3 / C1a / C1b + NLI P1–P6 + P5-b），均不改变任何陈述、定义或信任类别。

| 项 | commit | 内容 | 结果 |
|---|---|---|---|
| A3 | `42812b30` | 拆除全树构建误触扳机 | 删 `reprove-legacy-unsafe`（唯一 `rm -rf .lake/build` 配方）；`Kepler` lib 保留为单模块 target 提供者，lakefile 明写 DO NOT BUILD；静态闸强化为 5 条断言 |
| B5 | `976ad111` | 95 个零引用死叶模块 `git mv` → `lean/legacy/` | 111,483 行，全 R100；`lean/legacy/README.md` 映射表；13 个候选因被生成物/生成器/闸根引用而保留 |
| B3 | `d3c952df` | 16 组重复引理去重到 `Kepler.Text.ListKit` | 47 模块 +243/−510，净删 53 条声明；公开 API 仅删 `Reduction1.getElemBangH`（唯一消费者已改） |
| C1a | `cbe8273d` | LocalAuto35 / PackingAuto25 / PackingAuto22 / PackingAuto24 / PackingAuto21 拆 16 个 part | 模块名与下游 import 不变；296 条 private 提升；声明多重集逐文件相等 |
| C1b | `64634c92` | Hypermap / LocalConcl / TameLp 拆 7 个 part | 声明多重集 681 / 188 / 485 相等；14 条 private 提升 |
| P1 | `cd33c431` | NLI `Core` 抽取（A1–A5）+ 删两条死 import | 8 个模块退出验收面；`Nli/Core/{Monotone,Sqrt2}` |
| P2+P3 | `6377ee30` | 58 个树内手写 NLI 模块 `git mv` → `Kepler/Nli/{Banks,Kernels}/`；8 个 legacy 真资产（10 源文件 → 7 目标）拉回；58 个旧路径 2 行 shim | 内容零改动（58/58 + 8/8 blob 全等；Wt0 合并逐行 verbatim）；155 次 4.32 编译 RC=0；7 条探针标准三 |
| P4 | `502414b0` | `Assembly.lean` 第 188–1842 行（113 个 NLI 债声明）原样搬入 `Kepler/Nli/Assembly/Nli.lean`；`sorry_census.py` 的 Assembly 债区改文件集 | Assembly 1,972 → **318 行**；搬块 1,655 行逐字节一致、113/113 声明名集合相等；4.32 下 Nli/Assembly/Final 全 RC=0；根面 `#print axioms` 589 行与 P4 前 **diff 空** |
| P5 | `20de99c2` | 全树 146 条 import 切到新路径（78 文件：69 非 legacy + 9 legacy import-only）；删除 58 个旧路径 shim；`NliBanks21` 原地保留（P5-b） | 136 文件 +146/−262，非 import 行改动 0；69/69 模块 4.32 编译 RC=0；根面 589 行与 P5 前 **diff 空**；`Kepler.Final` 闭包 9,199 → **9,165**（−34） |
| P6 | `12196186` | 36 个只被 NLI 消费、不在 Text 锥的 Text 模块（74,812 行）`git mv` → `Nli/Kernels/{Gamma4,Ztg,Ztg/Trio}` + `Nli/Banks/{Tsk,Cell3}`；77 条 import 切新路径（54 文件 = 44 非 legacy + 10 legacy import-only） | 7 件纯 R100，29 件仅自身 import 行变化；+77/−77 全为 import 行；52/52 编译 RC=0；根面 589 行 **diff 空**；Text 锥 885、Final **9,165 不变** |
| P5-b | `73f4a70f` | `NliBanks21`（397 行）`git mv` → `Kepler/Nli/Banks/Cell3/NliBanks21.lean`（无 shim）；6 个 tracked consumer + 2 个 legacy import-only；`gen_m9.py` 模板切新路径、`gen_all.py` 新增显式 `--write-manifest`、`manifest.sha256` 重钉 221 行 | blob `4b4927bd…` 全等；254 模块重编 RC=0（7,005 s）；合并 P6 后根面 589 行 **diff 空**；Text 锥 885、Final **9,165 不变**；census 七项 pin 不变；`make gen-wt1` 221 件 / `check-wt1` 0 bad |

结果口径（2026-11-28 实测）：

- Text 锥：**885 模块 / 678,581 行 / 885 oleans**（迁移日 868；A3/B3/C1 后 892，NLI P1 删除 8 个零引用/死 import 模块并新增 `Nli/Core.Monotone` 后 885）。
- NLI P1（`cd33c431`）：`Kepler/Nli/Core/{Monotone,Sqrt2}` 抽取 A1–A5；删 `TextCapstone` 两条死 import；8 个模块退出验收面。
- NLI P2+P3：58 个树内模块与 8 个 legacy 资产搬入 `Kepler/Nli/`，旧路径留 shim；
  **默认 Text 锥不含任何被搬模块**（885 不变），`Kepler.Final` 闭包 9,164 → **9,198**（+34）；
  4.36 olean 集合无变化（被搬模块只属 4.32 Assembly 侧）。4.32 下 155 次单文件编译
  RC=0、7 条 `#print axioms` 标准三。
- NLI P4：`Assembly.lean` 1,972 → **318 行**，113 个 NLI 债声明移入
  `Kepler/Nli/Assembly/Nli.lean`（namespace 不变，FQN 全不变）；默认 Text 锥仍 885，
  `Kepler.Final` 闭包 **9,198 → 9,199**（+1）。
- NLI P5：58 个 shim 删除、146 条 import 全部切到新路径（69 个非 legacy 模块 + 9 个
  legacy 文件的 import-only 改动）；全树无旧路径文件、无旧 import 残留；
  `Kepler.Final` 闭包 **9,199 → 9,165**（−34 = 锥内 shim 数），fresh checkout 8,932；
  `NliBanks21` 与 `gen_m9.py` 未动（后续 P5-b 处理）。
- NLI P6：36 个只被 NLI 消费、不在 Text 锥的 Text 模块（74,812 行）搬入
  `Nli/Kernels/{Gamma4,Ztg,Ztg/Trio}` + `Nli/Banks/{Tsk,Cell3}`；77 条 import
  切新路径（54 文件 = 44 非 legacy + 10 legacy import-only）；
  Text 锥 **885 与 Final 9,165 均不变**（36 件对 Text 锥是闭的）；根面输出不变。
  `CornersK/P` 等大表为外部生成物（`probe/kp_gen.py` 等，不在仓），记 provenance。
- NLI P5-b：`NliBanks21` 搬入 `Kepler/Nli/Banks/Cell3/NliBanks21.lean`（无 shim），
  6 个 tracked consumer 与 2 个 legacy 文件只改 import 行；`gen_m9.py` 模板切新路径，
  `gen_all.py` 新增显式 `--write-manifest`，`manifest.sha256` 重钉 221 行（漂移仅
  import 行：221/221 回退旧行即旧 manifest）。254 模块 4.32 重编 RC=0（7,005 s；
  221 W1DC = 6,792 s）；合并 P6 后重编 `NliBanks11`/`NliBanks21`，根面 589 行
  sha256 `b2b6ebff…` diff 空；Text 锥 885、Final 9,165 不变，census 七项 pin 不变。
- `Kepler.TextCapstone` 重编 **7.0 s**；`#print axioms Kepler.Assembly.textCapstone` = `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。
- 静态闸：`check_acceptance_targets.py` PASS（default closure 885、Final closure 9,165）；`sorry_census.py --check` PASS（SORRIED=48 / cone-decl=496 / asm-decl=53）。
- 4.32 根面 589/48 不受影响：P4 / P5 / P6 / P5-b 候选对各自基线的 `#print axioms Kepler.the_kepler_conjecture_e2e`
  均 589 行、sha256 `b2b6ebff…`、diff 空；P4 重编 `Final.olean` 与基线逐字节相同。
- 4.32 仪器基线（`docs/e2e-reachability-map.tsv` 的 K_REACH 315,346 等）未重跑；B3 净删 37 个声明、NLI P2/P4/P5/P5-b/P6 纯搬移与 import-only 改动，复跑时可能有小幅漂移。
