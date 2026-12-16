# DELIVERY — wt1-emission-cont-w1（四段全部收线，2026-11-24 深夜）

接手自 `wt1-full-emission-w1`（上下文饱和换 fresh 会话）。**四段全部 RC=0**，
模板终端定理 `w_terminal` 已出，`#print axioms` 恰标准三。

## 0. 状态一句话

b0 单箱 → 8 箱 → 3 轴 `by_cases` → 模板终端定理 `w_terminal`
（父盒 `[2.491914507, 2.5059966] × [2.018059914, 2.035959636] × [2.016098303, 2.032069079]`）
全部 `RC=0`、0 error、0 `sorry`/`axiom`/`native_decide`，实测 **9.4 s/箱**（不含 import
分摊为 8.8 s/箱）。6,989 箱按现方案 ≈ **17–18 h 单 lean**、源 **1.9 GB** ⇒ 必须压缩版
（§6 给出具体切分）。

## 1. 四段状态（每段都有 RC=0 日志）

| 段 | 件 | 结果 | 日志 |
|---|---|---|---|
| 1 | `_eq`（71 条/箱：55 常规定义槽 + 7 SE/DIH + `sumSEDD/pq1/pq4/neg1/pos/neg2` 8 条 + D11） | **71/71 闭**，单条 `norm_num`（2–12 op），**无需两段拆分** | `logs/leafb0_s1.log`：8.69 s / 6.07 GB |
| 2 | `_mem`（71 槽 + 18 matan 值/mD/mDD 的 `∀ t∈槽` 形式 + 12 端点括线 + 12 DD 点件 + 23 `pos`） | **全部闭**，`w_b0_D11_mem` 恰标准三 | `logs/leafb0_s2.log`：11.98 s / 6.23 GB |
| 3 | `D11.hi < 0` + 箱定理 `w_b0_box_lt : ∀ x ∈ Box, w1F2 (x 0) (x 1) (x 2) < 0` | **恰标准三** | `logs/leafb0_final.log`：11.54 s / 6.26 GB / **1,581 行 / 272 KB** |
| 4 | 8 箱 + 3 轴 `by_cases` → `w_terminal` | **恰标准三** | `logs/leaf8_term.log`：**74.95 s / 9.00 GB / 12,670 行 / 2.1 MB** |

`#print axioms` 原文（`logs/leaf8_term.log` 尾 + `logs/leafb0_final.log`）：

```
'Kepler.Text.TaylorSecond.w_b7_box_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.w_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.w_b0_box_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`w_b0_box_lt` … `w_b7_box_lt` 八条全部同一行文本，见日志；`w_b0_D11_mem` 同。
生成件 `grep -cE '\bsorry\b|\badmit\b|^axiom |native_decide'` = **0**。）

## 2. 关键勘误：前车道 checkpoint 的失败诊断是错的（无两段拆分问题）

`wt1-full-emission-w1` 的 P1d 结论「36 条 unsolved 全在含 `QInterval.inv` 分母的
t\*/g\*/W\*/SE\*/DIH\* 槽，需两段链」**不成立**。机器证据（`leafb0_v2.log` 全文）：

1. **13 条**是 `w_b0_sI / h0I / h0m1I / halfI / mm1I / piI / mm2I` **根本没有 def**
   —— Lean `autoImplicit` 把它们当隐式变量（错误上下文里 `w_b0_sI : QInterval`），
   goal 永远闭合不了。`gen_leaf.py` 只物化了 `BASE_MAT + ORDER∩MAT`，漏掉 21 条
   boot 字面量（`boot_lits` 的全部非 base 项）。
2. **其余 23 条**同源：树引用了 `KpB/KpC/KppA/NpA/NpB/NpC`（同上无 def），
   以及 `D11` 树引用 `neg1/pos/neg2`（在 `NAMED` 有实数渲染但不在 `ORDER`，从未物化）。
3. `t*/g*/W*/SE*/DIH*` 里**除了**上述缺 def 的，**本来就已经闭合**（`tA/tAD/tADD` 等
   9 条从一开始就不在错误表里）——`QInterval.inv` 的 `min/max` 角点比较对
   `norm_num` 完全无碍。

修法（已实装、单条 `norm_num` 2–12 op，无两段）：把叶集合定义成
`{NAMED 中实数字符串 ≠ '0' 的全部} ∪ boot 字面量 ∪ matan 渲染名`，**且与
`gen_shapes.py` 的 `real_of_slot` 用同一规则**；物化全部 71 槽（含 `sumSEDD/pq*/neg1/pos/neg2`）。
实测 71/71 一次全闭（`logs/leafb0_s1.log`）。

## 3. `_mem` 的实装形状（可直接复用到压缩版）

* 每条 mem 引理**对 y4 y5 y6 通用**，假设统一为三对 box 界
  `(w_y4.lo:ℝ) ≤ y4 ∧ y4 ≤ (w_y4.hi:ℝ)`（= `w_b0_y4.mem y4` 的定义展开，
  可直接当叶子的 mem 用）。⇒ 一箱一套引理，可被整箱任意点复用。
* 组合子 = 树递归：`mem_mul/mem_add/mem_sub/mem_neg/mem_inv`，
  `inv` 节点的正性用去重后的 `pos_i : (0:ℚ) < <分母树>.lo`（每箱 23 条）。
* 实数侧归一是 **`sh_<slot> y4 y5 y6`（含 `hA := w1aA≠0` 6 条）**，QInterval 侧是
  `_eq`；两侧树同构，故 `exact <递归项>` 一次通过。
* 叶类特例：
  - `Dlt`：`lk_Dlt_mem` + 两条**实数等式**桥（`(w_Dlt.lo:ℝ) = w1Dlt hi hi hi`），
    **不能**桥成 `QInterval.mk`（后者的字段是 ℚ，`w1Dlt` 是 ℝ——本轮踩过）；
  - matan 端点括线 `P`、`E`、`Dp` 全部用**表达式形式 def**（不是字面量），
    于是 `lk_matan_direct/wplus/u`、`lk_matanDD_pt_mem` 的 `hV/hE/hD` 是 **`rfl`**；
    再用 `m_bridge`/`mDD_bridge`（各自 1 条 norm_num）接回字面量给下游 `_eq` 用；
  - `mD` 走 `lk_matanD_ops`，需要 `mD_eq`（7 op norm_num）把字面量换成算符表达式；
  - `h0cut y4`：`h0cut = if x ≤ 2*h0 then 1 else 0`，由 `h4.2` 经
    `norm_num [w_b0_y4] at hb` + `h0 = 1.26` 判 1。
* **不要给「字符串本来就等于渲染形」的槽发 `_real` 桥**：`rw` 会为桥里未出现的
  显式 binder（y5/y6/h5/h6）产生 `⊢ ℝ` 侧目标；`div` vs `mul⁻¹` 的差是 **defeq**，
  `exact` 直接过。`sh_lf4/5/6` 这类只用一个 y 的形状引理必须**显式给 y4 y5 y6**
  （否则同样留 goal）。
* `mem` 引理的实数侧**必须加括号**：`.mem ({real})`，否则 `w1DltD y4 y5 y6`
  被解析成三次应用。

## 4. 三数（本机实测，`/usr/bin/time -l`，nice 19，memlim 12 GB）

| 件 | 墙钟 | 峰值 RSS | 行数 / 字节 |
|---|---|---|---|
| b0 `_eq` 层（stage eq） | **8.69 s** | 6.07 GB | 375 行 |
| b0 `+_mem`（stage mem） | 11.98 s | 6.23 GB | 1,177 行 |
| **b0 单箱全量**（stage box，含箱定理） | **11.54 s** | **6.26 GB** | **1,581 行 / 272 KB** |
| 8 箱（无终端定理） | **73.44 s** | 9.00 GB | 12,571 行 |
| **8 箱 + `w_terminal`** | **74.95 s** | 9.00 GB | **12,670 行 / 2.1 MB** |

* **每箱边际 = (73.44 − 11.54)/7 = 8.84 s**；含 import 摊派 **9.18 s/箱**；
  终端 `by_cases` 装配本身只花 **1.5 s**。
* 内存边际 ≈ (9.00 − 6.26)/7 = **0.39 GB/箱** ⇒ 单 lean 文件 10 箱 ≈ 9.8 GB（贴 12 GB 上限）。
* 6,989 箱按此方案：**8.84 × 6,989 = 61,800 s ≈ 17.2 h 单 lean**；
  源 **272 KB × 6,989 ≈ 1.9 GB**（2.1 MB / 8 箱）。这**不可直接落库**（见 §6）。

## 5. 交付物

* `scripts/gen_leaf.py` — 生成器，`gen_leaf.py <boxes.json> <out.lean> [eq|mem|box|all]`。
  唯一事实源仍是 `scripts/wtspec.py`（原样复制，未改一个 op）。
* `scripts/compile_one.sh` — 槽协议（PPID 自检、≤3 lean、memlim 12 GB、nice 19、
  olean 入主池；与前车道同款）。`scripts/wtspec.py`。
* `lean/Kepler/Text/TaylorSecond/LeafB0.lean` — b0 单箱全量（1,581 行 / 272 KB）。
* `lean/Kepler/Text/TaylorSecond/Leaf8T.lean` — **8 箱 + `w_terminal`**（12,670 行 / 2.1 MB，
  `logs/leaf8_term.log` 是验收原文）。`Leaf8.lean`（8 箱无终端）留作 s/箱 计量对照。
* `patch.diff` — `a/lean/... b/lean/...`，新增 `LeafB0.lean`。**PR-59 三相检查已做**：
  ① `@@` 头 1 个、`diff --git` 1 个；② 主仓 `git apply --check` PASS；
  ③ `git apply` 后 `wc -l` = **1,581**（非零），随后已还原，主仓 tracked **零改动**
  （`git status --short` 为空）。
* `logs/` — `leafb0_s1/s2/final`、`leaf8_box`、`leaf8_term`（含 `#print axioms` 原文）、
  `probevec`（vector 记法探针，负结果）。
* `out/boxes_b0.json`、`out/boxes8.json`（8 子盒原样取自
  `wt1-leaf-chain-w1/out/lean_eval.json` 的 `subboxes`）。

## 6. 压缩版切分方案（6,989 箱的必由之路）

**哪些数据必须每箱不同**：152 条区间字面量 def（= 4 base + 21 boot + 6×9 matan 常量 +
71 槽 + …）＋ 71 条 `_eq` 的数值目标 ＋ 23 条 `pos` ＋ 12 条 matan 端点括线的
`ql/qh/tI` 侧条件 ＋ 1 条 `D11.hi<0`。这些是**数据**，无法共享。

**哪些可收回组引理（一次写成库）**：本轮的 262 条定理里，
**`_mem`/`_vf` 的证明体全部与箱无关**——它们只消费 `_eq`（把字面量换成树）与叶子的
mem 假设。因此把每条改成**对区间变量通用**的形式：

```
theorem g_tA_mem (Dlt aA : QInterval) (Y4 Y5 Y6 : ℝ)
    (hD : Dlt.mem (w1Dlt Y4 Y5 Y6)) (hA : aA.mem (w1aA Y4 Y5 Y6)) :
    (QInterval.mul Dlt (QInterval.inv (QInterval.mul (QInterval.const 4) (QInterval.mul aA aA)))).mem
      (w1tA Y4 Y5 Y6) := by <本轮现成的组合项，一字不改>
```

* 通用库（**一份**）：~71 条 `g_<slot>_mem`（inv 分母的正性改成 `(hpos : (0:ℚ) < <den>.lo)`
  假设）+ 12 条 `g_P_<slot>_<side>_mem`（`lk_matan_*` 的 hV 已是 `rfl`，
  侧条件全从参数拿）+ 6/6/6 条 `g_m/mD/mDD_vf` + 71 条 `_eq` 的**形状模板**（不可共享，
  见下）+ 终端 `by_cases` 模板（1 条，父盒作为参数）。
* 每箱只剩：**152 def + 71 `_eq`(norm_num) + ~23 `pos` + 12 端点括线（每个 ≤8 条
  `by norm_num`）+ 1 `D11.hi<0` + ~150 条「`rw [X_eq]; exact g_X_mem …`」两行体**。
  估 **~300–400 行/箱**（现 1,581 行的 1/4），墙钟估 **5–7 s/箱**（`_eq` 的 norm_num 仍占大头），
  内存 ~0.2 GB/箱 ⇒ 10 箱/文件 ≈ 8 GB，安全。
* **还必须做端点舍入**：现方案字面量分子分母 200–600 位十进制（平均行 170 字节），
  源体积 1.9 GB 是它撑起来的。把每个区间端点按固定位宽（建议 80–96 bit 分母，
  相对误差 ~1e-12）**向外**舍入：D11 实测最薄 `hi = −0.0064401`（b0 即八箱中最薄；8 箱
  `hi ∈ [−0.009857, −0.006440]`，用 wtspec 重算复核），余量 6.4e-3，
  ~70 层累积 ~1e-10 量级，绝对安全。
  舍入后估 **40–60 KB/箱** ⇒ 6,989 箱 ≈ **300–420 MB**，按 500 箱/分片
  ⇒ 14 片 × ~25 MB，可落库、可 replay。
* 若采纳：6,989 箱 ÷ 3 车道（每车道 1 lean）× 6 s ≈ **3.9 h 墙钟**（串行 11.6 h），
  与 §1 的「不比 Flyspeck 更差」信任类别不变（全程仅标准三）。

## 7. 雷区（新增，建议入 `docs/pitfall-register.md`）

1. **物化叶集合必须 = `gen_shapes.real_of_slot` 的叶集合**（`NAMED` 中实数字符串 ≠ `'0'`
   的全部 ∪ boot 字面量 ∪ matan 名）。少一个 → `autoImplicit` 隐式变量，
   报「unsolved goals + 上下文里 `w_xx : QInterval`」，**极易误诊成数学/精度问题**
   （前车道就是这么误诊成 `QInterval.inv` 分母的）。
2. **`QInterval.mem` 的实数侧必须加括号** `.mem ({real})`。
3. **`Dlt` 的桥只能是 ℝ 等式**（`(Dlt.lo:ℝ) = w1Dlt hi…`），不能桥成 `QInterval.mk`（ℚ 字段）。
4. **无条件 `rw [h]` 会为 `h` 里没出现的显式 binder 造 `⊢ ℝ` 侧目标**（`rw [w_b0_x4_real]`、
   `rw [sh_lf4]`）；形状引理显式给 y4 y5 y6，无用的 `_real` 桥直接不发（`div` vs `mul⁻¹` 是 defeq）。
5. `lake env lean` 直编时，`w_b0_boxLo : Fin 3 → ℝ := ![...: ℝ]` 里
   **`(x:ℚ)/(y:ℚ) : ℝ` 会把 `: ℝ` 挂到除法上**（变成 `Real.instDivInvMonoid`，noncomputable
   → `def` 报错）；要写 `((x:ℚ)/(y:ℚ)) : ℝ` 或用 `(w_yy.lo : ℚ) : ℝ`。

## 8. 未做 / 下一步

* 6,989 正叶 / 459 负叶（Phase 2/3）、588 glue、Assembly 未动；本轮只出模板终端的
  **8 个子盒**。
* `w_terminal` 的父盒是 `lean_eval.json` 的 demo 终端（8 等分子盒），**不是**正式叶表里的
  任何一个父盒；正式发射前须用 `leaves_exact.json` 的 box 表替换 `out/boxes8.json`。
* 压缩版（§6）未实装——本轮按工单只到「量准 s/箱 + 给切分方案」。
* `patch.diff` 只含 `LeafB0.lean`（272 KB）；`Leaf8T.lean`（2.1 MB）留在快照，
  **建议不落库**（8/6,989 叶却占 2.1 MB 源）；若编排者要落，patch 可由
  `git diff --no-index /dev/null lean/Kepler/Text/TaylorSecond/Leaf8T.lean` 现生成，
  三相检查同款。
