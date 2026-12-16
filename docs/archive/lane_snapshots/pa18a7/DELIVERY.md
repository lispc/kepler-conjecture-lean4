# DELIVERY — PA18 A7 `pa18_ccCell_swap` 专项攻坚（lane T / pa18a7）

日期：2026-10-23。lane 文件：`Kepler/Text/PackingAuto18.lean`（/tmp/p4pA clone）。
基线：/tmp/origPackingAuto18_a7.lean（md5 15298f37328ea90f2461099ebdfef215，
= 主仓 HEAD = pa18fill2 交付件，动手前已核验）。
交付 md5：361ef1265eeb7db15bf53c09b1e1c0da（本目录 PackingAuto18.lean）。

## 0. 阶段 1 重评结论（打头）

**A7 旧定性彻底失效，且方向反转：`pa18_ccCell_swap` 不是"待证的 Skolem 交换
不敏感性"，而是假陈述（机器可检反证已落地）。** Wave-2 把 `cc_pe_exists`
真证之后，特征性质显式化，反而暴露了换位不匹配：

1. **χ 反对称是显式 kit 事实**：`chi_msb_swap_01`（PA18:2676，真证）
   `chiMsb [a,b,c] d = -chiMsb [b,a,c] d`。
2. **Skolem 重合路线被排除**：`cc_pe_exists` 的特征性质 `0 < chiMsb ul p1`
   在 ul 与换位 ul 下选中的是 Voronoi 线段的**相反端点**（JDWAWAY 给两端点
   χ 非零且反号 ⟹ 正性端点唯一）。因此 `ccPe1 V [u0,u1,u2] ≠
   ccPe1 V [u1,u0,u2]`；旧 NEEDS 注记"两胞同点集 {u0,u1,u2,cc_pe1}"的
   前提不成立。
3. **决定性两撑**：
   - `CELL3_NONDEG`（:3402）/`K4_CHI_MSB_POS`（:3333）⟹ cc 胞顶点
     `0 < chiMsb ul apex`；`CC_CELL34`（:3078）⟹ 胞 = 茎三点 ∪ 顶点的凸包
     ⟹ **胞 ⊆ {χ(ul;·) ≥ 0} 且含 χ>0 点**；
   - 换位胞同理 ⊆ {χ([u1,u0,u2];·) ≥ 0} = {χ([u0,u1,u2];·) ≤ 0}。
   两胞分居茎平面两侧闭半空间，必不等。
4. **根因（为什么当年会"需要"A7）**：`CFFONNL`（:4610）的 Lean 陈述前提
   偏离 HOL 原文（leaf_cell.hl:2178-2514）：HOL 前提是
   `¬(X = cc_cell V ul)`（**原序**），Lean 误植为
   `X ≠ ccCell V [EL 1, EL 0, EL 2]`（**换位序**）。HOL 证明的方向裁决步
   （COND_CASES wl = ul）靠该前提**直接矛盾**闭合，全程不需要任何 swap
   引理；Lean 版前提错位，才在 `wl = [u0,u1,u2]` 支人为制造了对 A7 的依赖
   （:4896 `rw [hXYc, pa18_ccCell_swap hp hs hl']`）。

## 1. 填证清单（本轮全部为新增，按文件内顺序）

| 件 | 行号 | 证法一句话 |
|---|---|---|
| `pa18_chi_halfspace_convex` | :4907 | χ 对点仿射（`CHI_MSB_ADDITIVE`）⟹ 非负半空间凸（`convex_iff_forall_pos` + `mul_nonneg`） |
| `pa18_ccCell_apex_pos` | :4917 | `CC_CELL34` 拆 4 点凸包 + `by_cases ccKe`：k=3 支 `CELL3_NONDEG.2`、k=4 支 `K4_CHI_MSB_POS`（照抄 CFFONNL 第 5 步内联论证升格为独立引理） |
| `pa18_ccCell_chi_nonneg` | :4939 | `CC_CELL34` + `convexHull_min`：茎三点 χ=0（`EL_CC_UH`+`AFFINE_IMP_CHI_MSB_0`，成员经 `pa18_getD3_*`/`subset_affineSpan`），顶点 χ>0，半空间凸性收口 |
| **`pa18_ccCell_swap_ne`** | :4988 | **A7 的机器检查反证**：LHS 含 χ>0 点（apex_pos），若相等则该点 ∈ RHS ⊆ {χ ≤ 0}（chi_nonneg 换位实例 + `chi_msb_swap_01`），linarith 爆炸 |

四件全部公开（非 private），`#print axioms` 全部 = `[propext, choice,
Quot.sound]`（探针临时行验后已删，日志 /tmp/a7_axioms2.log）。

## 2. A7 本体处置（诚实止步）

`pa18_ccCell_swap`（现 :4604）**陈述冻结保留，仍有其 sorry 行**——它被本轮
反证钉死为假，不可填证。docstring 已整体改写为 REVERSED VERDICT 记录：
假陈述定性、根因（CFFONNL 前提偏差）、UNBLOCK PATH（见 §5）。文件头部
债务登记注记（:144-148）同步刷新。

## 3. sorry 计数与 diff 审计

- 代码 sorry 行（`^\s*sorry`）：**32 → 32**（A7 的 sorry 保留；零新增）。
- diff：新增 131 行（反证块 ~113 + 两处注释改写的换行），删除 15 行
  **全部为纯注释行**（A7 docstring 旧文本 + 头部注记旧文本），逐一核对无
  结构性代码行。
- 新增行禁词审计（sorry/admit/native_decide，含注释）：**0 命中**。

## 4. 三分类统计（本轮目标集 = {A7}）

- 机械未填：0。
- 卡具名桥或外部锚：0。
- **疑似假陈述：1——`pa18_ccCell_swap`，反例已机器证实**（非"疑似"：
  `pa18_ccCell_swap_ne` 是完整证明）。修复方式不是填证，是 §5 的
  STATEMENT-FIX。

## 5. 陈述问题清单 + 给下一波的上下文笔记（最重要的遗产）

### 5.1 STATEMENT-FIX 提案（CFFONNL，A 级，反证在库）

- **CFFONNL（PA18:4610）前提应回归 HOL 原序**：`hne : X ≠ ccCell V ul`
  （HOL leaf_cell.hl:2180 原文 `~(X = cc_cell V ul)`）。修复后其证明的
  方向裁决步改为：`wl = [u0,u1,u2]` 支 `exact absurd hXYc hne`（hXYc :
  X = ccCell V [u0,u1,u2] 即 ccCell V ul），`rw [e1, e0, e2] at hne` 一行
  删除；`wl = [u1,u0,u2]` 支原样。**A7 随修复整体删除**（连同其 sorry）。
- **连带消费点审计（PA25:2898 `MCELL4_LEAF_S_LEAF`）**：现消费
  （k3k4wim 草稿 :2901-2906）按换位形式供 hne；修复后其 `by_cases` 换到
  原序等式 `mcell4 V ul = ccCell V [elV ul 0, elV ul 1, u]`——等式支的
  AJRIPQN 派单值论证**逐字对称可用**（草稿 :2877-2889 原样），不等式支
  改供原序 hne。纯机械改动，PA25 侧同步即可。
- **解锁面确认（对 pa25wim §5.1-1 的修正）**：池 A 的正确解锁方式是
  STATEMENT-FIX 而非填 A7。CFFONNL 转净后：`MCELL4_LEAF_S_LEAF`(:2898
  实引 CFFONNL) → `LEAF_RANK_ONTO` → `LEAF_IN_WEDGE_GE` → `MCELL4_FI_EL`
  → `MCELL4_FI`；随之 `MCELL4_AZIM_LT_PI`→`LEAF_RANK4_CHI_MSB(_ALT)` 与
  `CC_CELL_WEDGE_MATCH_UH`（+ 其 NOT_COPLANAR_AFF_3 本地复制 ~70 行）按
  k3k4wim 草稿机械填（草稿仍有效，仅 hne 供给序向需按上面同步）——合计
  **5+ 枚 e2e 直源入清偿射程**的预期维持，路径改道而已。
- 反证四件套（`pa18_ccCell_swap_ne` 等）建议保留为永久公共资产：它们是
  "两取向 cc 胞分居茎平面两侧"的独立数学事实，后续任何 cc-唯一性/分离型
  论证（如 WEDGE_UNIQUE_CC_CELL）都可能消费。

### 5.2 本波新 tactic 雷（建议录入 §5.3）

- `convex_iff_forall_pos` 给的是严格 `0 < a`/`0 < b`，喂 `mul_nonneg` 需
  `le_of_lt` 过桥。
- `AFFINE_IMP_CHI_MSB_0` 型"ul, p 双 `_` + tactic 块参数"应用：tactic 块
  会在 ul/p metavariable 未定时提前 elaboration——全部显式喂参（含
  `(by simp)` 的长度参数），成员前提提为具名 have。
- `Eq.le`（`.le`）方向：`(h : a = b).le : a ≤ b`；要 `b ≤ a` 用 `.symm.le`。
- `hEq : LHS = RHS` 下把 `x ∈ RHS` 变 `x ∈ LHS` 用 `rw [← hEq]`（正向 rw
  找不到 pattern）。
- heredoc `cat >>` 追加会吃掉文件原尾的"无结尾换行"状态；python 字节级
  手术前先 `od -c` 看尾字节。

## 6. 验证记录

- 迭代自查（lake env lean，双格式 grep）：iter1 6 错 → iter2 3 错 →
  **iter3 EXIT=0, error=0**（/tmp/a7_iter1/2/3.log）。日志尾部 32 个
  `declaration uses 'sorry'` 警告 = pa18fill2 基线的 32，未变。
- 公理面探针：4 件新定理全部 `[propext, choice, Quot.sound]`（
  /tmp/a7_axioms2.log，探针行验后已删净）。
- 终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build nice
  -n 19 lake build Kepler.Text.PackingAuto18`（/tmp/p4pA/lean 下，共享锁内
  自然退出）：**EXIT=0，`Build completed successfully (8707 jobs)`，
  error=0**（/tmp/a7_final_build.log）。
- diff 审计：删行 15 全注释；新增行禁词 0；未触任何 def 桩；未 git
  commit/add/stash；草稿/日志全在 /tmp。
