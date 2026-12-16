# DELIVERY — g4hol-w1

- **车道**：`g4hol-w1`（只读考古）
- **日期**：2026-11-16
- **基线**：HEAD `36c90dd0`（工作区唯一改动是编排者自己的 `docs/priority-queue.md`，本车道未触碰）
- **耗时**：约 3 h（工单预算 2–4 h，24 h 止损未触发）
- **纪律**：零 lean / 零编译 / 零 `lake` / 零地图仪器 / 零 `lean_global_lock` /
  零主仓改动 / 零 commit / 零 push

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `HOL_G4_ROUTE.md` | 主报告：工单 §2 的 **7 个问题逐条回答** + 事实/推断/未决三栏 + 引用索引 |
| `LEAN_MAP.tsv` | 43 行（44 行含表头，7 列）：HOL 声明 → Lean 对应件（带行号）→ 可移植性 → 预计行数 → 注记 |
| `RECOMMENDATION.md` | 一页纸：立不立 `g4port-w1`、scope、判停线、明确不做的五件事 |
| `EVIDENCE.md` | 读过的文件/行段、实测聚合方法与校验、Lean/文档侧清单、未做事项 |
| `DELIVERY.md` / `STATUS.md` | 本文件 / 状态 |

## 2. 一句话结论

**HOL 没有更便宜的形式化路线，只有更便宜的信任路线**（叶子层外包给
`formal_ineqs` 验证器 + 23,242 条 digest 经 `deserialization` 公理导入）；
但它暴露了降本的真正杠杆：**32–139 叶/盒**的二阶 Taylor + 局部单调/凸性证书。
我们的合并层其实已全部移植完，剩余债就是 10 条 `bank_ZTGIJCF4_*`（+ `GLFVCVK4` 4 条）
与 184 条 ox3q1h γ4；把这套证书能力搬进 `CertTM` 后，折算成本为
**ZTGIJCF4 10 条 ≈4–8 CPU·h、GLFVCVK4 4 条 ≈2–5 CPU·h、ox3q1h 230 条 ≈81 CPU·h**
（若二阶 Taylor 使单叶成本 ×2–4：前两者仍 ≤10² CPU·h，ox3q1h 落到 10²–10³），
行数 ≈10⁴（每盒 ≤~5k），满足 ≤10² CPU·h（ox3q1h 视加价而定）、
不满足「10 条 ≤10³ 行」。

## 3. 7 条答案速览（细节见 `HOL_G4_ROUTE.md`）

1. **γ4_div_sqrtdelta 形态**（merge:1160）：`γ4(√x) = √Δ·(1/12 − (A·Σ₄sol − B·Σ₄ldih))`，
   `A=2mm1/π=0.64431…`、`B=8mm2/π=0.0647175…`；前提是**两长四短**的窄型盒
   （长槽 `lmfun(√x/2)=0`），因此**不适用于 ZTGIJCF4 宽盒**。
   Lean 侧已移植且已闭（`PA21:10992`，Euler 锚经 `EulerAssembly` 真证）。
2. **tsk_lemma1**（merge:1383）：前提 = 10 条 `Ineq` 记录（`GXSABWC DIV`、`IYOUOBF
   sharp v2/sym`、`RIBCYXU sharp/sym`、`TADIAMB`、`WKGUESB sym`、`XLLIPLS`、
   `delta_x4`、`eulerA`）；结论 = `[2.8,√8]×[2,2.01]²×[2.8,√8]×[2,2.01]²` 上
   `Δ>0 ⇒ γ4≥0`。步骤 = 平方化 → `gamma4fgcy_div_sqrtdelta` → `ineq_square2`
   → GXSA/delta_x4/eulerA 三条 bank。Lean 侧已闭（`PA21:11092`）。
3. **WLOG/Simplex**（merge:1468–1553）：Klein 四元群 `{(12)(45),(23)(56),(15)(24)}`
   + `{2,3,5,6}` 反向；覆盖整个 6 维盒，**不降维**（3 变量版 `:3412` 属 3-cell）。
   适用 ZTGIJCF4（`ztg4` 用 min 版 LE）；不适用 ox3q1h（无 6 元置换，逐条独立）。
   Lean 侧 `p21k_wlog` + `ztg4w1_wlog4/step1` 已闭。
4. **CRIT/ineq_critical_edge**（merge:1606/1648）：`critical_edge_y y ⇔ 2h−≤y≤2h+`
   的**空带**排除 ⇒ 把 `[2,√8]` 拆成 `[2,2h−]`/`[2h+,√8]`；`BRANCH_TAC` 再按
   2.001/2.01/2.8 二分。**每叶只引用一条预计算记录**，capstone 的 `ineq` 引用数
   =10（TSKAJXY）/18（ztg4），**不是** 10³——CRIT 是路由，不是区间计算。
   Lean 侧 `p21k_ordered_core`（`PA21:11420`）与 `ztg4w1_main`（`PA25:13047`）已闭。
5. **ineq 引擎成本**（实测，`azure/results/output` 的 `Time` 行，23,237 叶）：
   全库 **5,002.6 CPU·h**（中位 404 s/叶）；ZTGIJCF4 16 条 **76.04 CPU·h/556 叶**
   （10 条剩余 **72.5 CPU·h**；`0_0_0_0` 17.8 h、`0_1_0_0` 22.1 h、`1_1_1_1` 0.29 h）；
   ox3q1h 230 条 **757.3 CPU·h/7,318 叶**；XLLIPLS **2.96 CPU·h/2 叶**；
   WKGUESB sym 256.8 CPU·h/234 叶；GLFVCVK4 127.9 CPU·h/846 叶。
   引擎 = 形式区间算术 + 二阶 Taylor + `mono_depth=200` 导数剪枝 + 凸性 glue；
   叶子以 digest 公理导入（`serialization.hl:612/623`）。
6. **移植判断**：
   - **合并层：已 100% 移植**（含 `ztg4_ALT`，反直觉但已在树内）；
   - ZTGIJCF4 剩余 10 条：缺口 = 叶子证书能力；引擎升级后 ≈0.5–0.8 CPU·h/盒；
   - ox3q1h：46 条线性可立刻 `linarith`（余量 1.42e−7）；184 条 γ4 走联合角点表
     （48 盒/1,056 点/18 补丁，~10³ 求值）或引擎（~81 CPU·h）；
   - 其他宽盒 rest（FHBVYXZa 81 h、GLFVCVK4 128 h、QITNPEA 322 h）：引擎 ROI 最高。
7. **yes/no**：照抄 HOL（digest 公理）= **NO 且禁止**；只移合并层 = **NO（零收益）**；
   引擎升级（Taylor2 + 局部单调/凸性）⇒ **≤10² CPU·h = YES（有条件）**
   （ZTGIJCF4+GLFVCVK4 稳；ox3q1h 按单叶 ×2–4 加价会落到 10²–10³）；
   **≤10³ 行（10 条全债）= NO**（≈10⁴ 行），**≤10³ 行/盒 = YES**；
   现行一阶 Taylor/角点表直上宽盒 = **NO**（实测需 4⁶–16⁶ 叶）。

## 4. 建议

**立 `g4port-w1`，但定位为「证书引擎车道」而非合并层车道**：
二阶 Taylor 节点（`CertTM2`）+ 局部导数符号剪枝 + 凸性对接 + 自适应搜索，
pilot 两盒（`bank_ZTGIJCF4_0_0_0_0`、`bank_ZTGIJCF4_0_1_0_0`）+ ox3q1h `#147`；
判停线：pilot 三件 ≤3 CPU·h 内核且 ≤5k 行/件。并行零风险项：46 条 ox3q1h 线性立即落。
明确不做：移植 ztg4/WLOG/CRIT（已完成）、逐分量包络、全局单调/折面、
centered-form 直上 ox3q1h、digest 公理。

## 5. 顺带发现的勘误（只读核对，未改文件）

1. `lean/Kepler/NliBanks17.lean:12–14`、`lean/Kepler/NliBanksZTGIJCF4Route.lean:57–60`
   仍称 `p21k_euler_anchor` 未证 —— **过时**：`EulerAssembly.lean:599`
   `ea4_euler_anchor6` 已真证，`PackingAuto21.lean:11558` 已赋值
   `p21k_euler_anchor_true`。建议后续文档波修正。
2. `lean/Kepler/Text/PackingAuto25.lean:12031` 的
   「真证行 : sorry 行 = 233 : 2（`ztg4_ALT` 本体 + `gamma4fgcy_sym23P25`）」
   —— **过时**：两者都已有证明体，当前 `PackingAuto25.lean` 裸 `sorry` 计数 0。
3. `NliBanksZTGIJCF4Route.lean:55–60` 把「路由阻塞」归因于
   `p21k_gamma4fgcy_div_sqrtdelta` 私有 + 锚未证；**真正原因是该桥只适用窄型盒**
   （两长四短），与锚是否证出无关。建议修正表述，避免下一手误判。

## 6. 数据出处

所有成本数字 = `reference/flyspeck/azure/results/output/**/stdout` 的 `^Time` 行，
用 `/tmp/g4hol-w1/agg3.py`、`ztg.py`、`agg4.py` 聚合（`EVIDENCE.md` §3 有校验与口径差异）。
所有 HOL 陈述 = `reference/flyspeck/text_formalization/**` 原文行号（`HOL_G4_ROUTE.md` §9 索引）。
