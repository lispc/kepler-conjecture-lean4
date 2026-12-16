# DELIVERY — emptykit-3（OCBICBY_p22 的 empty_* kit，分段第 1 波）

车道：`emptykit-3`（lean 车道）。基线 HEAD：`3cb72c17`（2026-11-13 重跑 SCC 时实测；
ffc74162 之后的 lean 树相对本工单相关文件无变化——工作树未 commit 的
jv23/tfitskcv1/接线改动均不触 LA22/38 的 import 面，已核）。

## 0. 判词

**Wave 1 GO（已交付、已验证）**：14 件中 **8 件**真证落盘（1 红件 + 7 新件），
两件目标文件编译零 error、8 件 `#print axioms` 全部 = 标准三（零 `sorryAx`、
零新增 `native_decide`）。
**Wave 2 未完成的 6 件**：4 件 quad（`empty_4T2/4T3/4T4/4T5`，桥引理全绿、
无 sorry 依赖，纯体量）+ 2 件巨件（`empty_5T1_p22`、`empty_6T1_p22`，被
`vv_split_azim_generic` 族与 `JKQEWGV1_concl` 卡——依赖链规模见 §3）。
判词不变（GO 证明波），但**净 −14 的目标本波只兑现 −1（LA38 的 `empty_3T2`）**：
LA22 的 7 件是新声明即证（不增不减 sorry 计数），5T1/6T1 两红件仍在。

## 1. 本波改动（patch-1.diff，+308/−6，仅 2 文件）

### `lean/Kepler/Text/LocalAuto38.lean`
- `empty_3T2`（原 sorry，三红件之一）：真证。HOL `terminal.hl:2558-2574` 原法——
  `taustar_taum` + registry `OMKYNLT 3336871894`（无置换）。**−1 sorry**。

### `lean/Kepler/Text/LocalAuto22.lean`
- **+1 import** `Kepler.Text.LocalAuto38`（带 5 行车道注记）。SCC 模拟：541 模块 /
  2149 边，加边后 SCC 全单点（`logs/scc_3cb72c17.txt`）。注：LA22 此前已可经
  LA23 传递看见 LA38，此边只为显式化（dagcut-eval-w1 工单要求）。
- **6 个 private helper**（`emptykit_delta_swap23/12`、`emptykit_taum13/rev`、
  `emptykit_delta13/rev`）：`taum`/`deltaY` 的腿置换，全部由已证的
  `taum_sym2`（LA38）与 `deltaX` 多项式恒等式（`ring`）合成。3-cycle 形
  （`emptykit_*13`）**不自逆**，消费侧须注意 rw 方向（踩过，见 §5）。
- **7 条新定理**（陈述按 EVAL §3.2 的 `(h)(vv)(hB)` 形，紧邻 `empty_5T1_p22` 后）：

| 定理 | HOL 源 | 路线 |
|---|---|---|
| `empty_3T1` | terminal.hl:2721 | ear 形走 `taustar_taum_dfun`；`J≡False` 修正项 `simp` 塌缩；registry `3603097872` 反置换 + 析取双支（`emptykit_taum_rev`/`delta_rev`） |
| `empty_3T3` | terminal.hl:2598 | `taustar_taum` + `4010906068` 置换 `[y1;y3;y2;y4;y6;y5]`（`taum_sym2.2`） |
| `empty_3T4` | terminal.hl:2618 | `taustar_taum` + `6833979866` 置换 `[y3;y1;y2;y6;y4;y5]`（`emptykit_taum13`） |
| `empty_3T5` | terminal.hl:2644 | `taustar_taum` + `5541487347` 顺序无置换；`b 0 1 = √8` 精确命中 registry 上界 |
| `empty_3T6'` | terminal.hl:2668 | `taustar_taum` + `5026777310a` 置换（`taum13`）；`tameTableD_t11 4 1 = 0.6548`，左支直闭 `d = 0.4348`，右支 `←emptykit_delta13` 矛盾桥 `deltaY` 前提 |
| `empty_3T7` | terminal.hl:2696 | `taustar_taum` + `2468307358` 反置换（`taum_rev`）；`cstab` 双界精确落字面量 |
| `empty_4T1` | terminal.hl:2752 | 非桥路线：`csAdj` 逼四边 = 2、两对角 ≥ 3，`DELTA_Y_POS_4POINTS` vs `deltaX 4 b² 4 4 a² 4 = a²b²(16-a²-b²) ≤ -162`（`BBs` 空集） |

**未动**：`empty_5T1_p22`/`empty_6T1_p22`（仍 sorry）、`OCBICBY_p22`（仍 sorry）。
本 patch 零删除面（只删 `empty_3T2` 的 3 行 sorry 注记），符合"删除面 = 真证声明"纪律。

## 2. 验证（Evidence.md 附原始日志）

1. `nice -n 19 lake env lean` 单文件编译（@3cb72c17 的 .lake 池）：LA38、LA22 均
   **0 error**（`logs/build_la38_final.log`、`build_la22_final.log`）。
2. `#print axioms` 探针（`logs/probe`）：8 件全部
   `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。
3. `git apply --check`：PASS；`patch -p1` round-trip 与 b/ 逐字节同。
4. 主仓零改动（a/b 隔离工作区制）；产物已备份 `~/c17_backup/lane_snapshots/emptykit-3/b/`。

## 3. 被卡子集与依赖链规模（Wave 2 交接）

### 3.1 quad 四件（`empty_4T2/4T3/4T4/4T5`@LA22）——**不卡，纯体量**
桥引理全部已证且在 LA38（LA22+import 后可见）：`terminal_quad_lemma`（3185）、
`tau3_taum_40`（1329）、`vv_quad_split012/123/short`（2789/2874/2967）、
`cs_adj4_EXPLICIT`（3006）、`DELTA_Y_POS_4POINTS`（1358）、`periodic_vv_inj`（3556）、
`periodic2_mod_reduce`（3510）、`sqrt8_bounds/flyspeck`。registry 全在 LA1：
4T4 = `3603097872`+`5405130650`；4T5 = `2445657182`+`9096461391`；
4T2/4T3 = `9563139965 d/e/f` + **`ineq_5691615370_asym`（LA38:3143，sorry）**。
- `ineq_5691615370_asym` 的 HOL 原证仅 ~30 行（`REAL_WLOG_SQUARE2_LEMMA`（LA38:2077 已证）
  + registry `5691615370`），**无 sorry 依赖**，应先手真证（顺带 −1 sorry）。
- HOL 体量：4T1 45 行（本波已做）、4T4 107、4T5 105、4T2 181、4T3 190。
  估计 Lean 每件 150–350 行，共用一套 skeleton（quad_lemma → 正性 16 格扫描 →
  vv_periodic → quad_split → tau3_taum_40×4 → registry 置换 + delta_pos 收束）。

### 3.2 `empty_5T1_p22`（LA22，HOL OCBICBY.hl:3476-3942 ~470 行）——被卡，可解
依赖链（全部已定位，均**可 import 进 LA22**，逐个 SCC 验证无环）：
- `vv_split_azim_generic`（LA38:2669，**SORRY**）——HOL terminal.hl:1552 仅 46 行，
  但其依赖 `EGHNAVX1_ALT`（16 行）→ `Local_lemmas.EGHNAVX`：**LA14:6965 已证**
  （LA38 看不见 LA14——LA14→LA38 有路会成环；LA22+import LA14 无环 ✓）。
  ⇒ 路线：LA22 直接 import LA14，证 LA22 本地 `_p22` 版 fan-split（或推动 LA38 侧搬迁）。
- `VPWSHTO`：`VPWSHTO_concl`（LA1:2270，sorry）有**已证孪生** `VPWSHTO_PRIME_p15`
  （LA15:870，逐字同形）；LA22+import LA15 无环 ✓（LA15 只 import LA4）。
- 其余：`tau_fun_azim`（LA38:2454 已证）、`PROPERTIES_GENERIC_LOCAL_FAN_p9`
  （LA9:1832，LA22 闭包内）、`AZIM_DIHV_SAME_STRONG`（LA7:592；LA22+import LA7 无环 ✓）、
  `PERIODIC_IMAGE`（PA25:1094；LA22+import PA25 无环 ✓）、`vv_inj_lemma_p22`/
  `scs_5T1_generic_p22`（LA22 本地已证）、registry `2125338128` ✓。
- 工作量估计：import 4 条 + fan-split 族 + 本体 ~600–800 行 Lean。可解但超本波余量。

### 3.3 `empty_6T1_p22`（LA22，HOL OCBICBY.hl:2860-3475 **616 行**）——**BLOCKED（判词升级点）**
在 5T1 全部卡点之上，另加两件**现树无解**的：
- `JKQEWGV1_concl`（LA1:2196，**SORRY**，13 条 Text 章级债之一）：HOL 原证
  `Jkqewgv.hl` 3307 行（k=4/5/6 case 分拆 + local-fan 大机器）。**本车道不碰**
  （章级战线，非本工单范围）。
- `terminal_hex_taum`（Pent_hex.hl:3180）：Lean 树**无此声明**；其母题
  `terminal_hex_135_reduction_p19`（LA19:1690）已证，但 **LA19→LA22 有路、import 即环**
  ⇒ 只能在 LA22 内由 5 条 registry（`2485876245a/4887115291/6459846571/6789182745/7175074394`，
  全在 LA1）重导出（机械 but 实在的工作量）。
- ⇒ `empty_6T1_p22` 判 **BLOCKED-on-JKQEWGV1**：除非先清章级债，否则任何"真证"都会
  把 `sorryAx` 注进 axioms 面（AGENTS §17 机制），假关闭不如不关闭。

## 4. 净 sorry 账（本波）

| 文件 | 前 | 后 | 说明 |
|---|---|---|---|
| LA38 | N | N−1 | `empty_3T2` 真证 |
| LA22 | 70（档） | 70 | +7 新声明即证（零新增 sorry）、+1 import |

目标 −14 的余量（−13）留待 Wave 2（4 quads + ineq_5691615370_asym 先走，−5）与
5T1（−1）；6T1 挂 BLOCKED。

## 5. 机械雷区备忘（本波实烧过的轮次，供 Wave 2 直接复用）

1. **registry 字面量三态**：多数项用 plain `(2:ℝ)`/`(2.52:ℝ)`，但
   `OMKYNLT 3336871894` 用 `(2.0:ℝ)`、`(0.0:ℝ)`，`5026777310a`/`3603097872` 的
   y2 下界也是 `2.0`。`2.0 ≢ 2`（OfScientific 不 defeq）。安全范式：
   `unfold mainEstimate_* at h` → `norm_num [funlistV39, psort, assocdV39, h0, cstab] at hy…h`
   双侧同洗 → 直 `linarith [h …]` 收结论（linarith 内部归一字面量），避免
   `exact`（`GT.gt`/`GE.ge` 与 `LE` 不 defeq）。
2. `norm_num [h0]` 会把 `2.52` 洗成 `63/25`——**registry 与 hy 必须同洗**，否则原子不合。
3. `simp only [funlistV39, psort, assocdV39]` 化不动**非空** data 的
   `List.map`（`simp only` 关默认引理）——边条件用 `norm_num [funlistV39, psort, assocdV39]`
   一步到位；若残留 `√8` 不等式，接 `linarith [sqrt8_flyspeck_p22.x]`。
4. `emptykit_*13`（3-cycle 腿置换）**不自逆**：改写假设里的置换形用 `rw [← helper]`，
   改目标里的原形用 `rw [helper]`；`emptykit_*rev`（对合）两向随意。
5. `exact hB` 收尾 `BBsV39 (mkUnadornedV39 …)` 与 `BBsV39 scs…` 的 defeq 直通没问题；
   丢 `· exact hB` 子弹的报错形态是 refine 末格 "unsolved goals"（级联，别被骗去查 BBs）。
6. 车道两连重启教训：产物**即刻**落 `~/c17_backup/lane_snapshots/emptykit-3/b/`，
   别留在 /tmp。

---

# 附录（2026-11-13 wave 2 侦察增补，基线 9f345486）

**勘误**：① jkqewgv1-w2 已独立重验 **LA22 import LA19 无环**——正文 §3.3"import 即环"
作废；`empty_6T1_p22` 升级可解（terminal_hex_taum 可直接消费 LA19 已证母题的下游
导出），优先级仍在 wave 3。② 正文 §3.1 对 ineq_5691615370_asym"30 行 WLOG 先手"
的评估**过于乐观**，实测如下。

## A. ineq_5691615370_asym 深勘（HOL ineq 实为蕴涵链 + 位置形 P-rot）

- HOL `Sphere.ineq` 定义（sphere.hl:27）：`ineq ((a,x,b)::xs) c ⇔ (a ≤ x ∧ x ≤ b ⇒ ineq xs c)`
  ——**全界蕴涵式**，与 Lean `ineqP38`（违例析取）仅经典等价、形状不同。HOL 的
  WEAKER_STRIP 走蕴涵形（界作假设），Lean 消费自己的 `ineqP38` 陈述必须走析取形。
- WLOG 的 P 是**位置形**：`REAL_WLOG_SQUARE2_LEMMA` 的 rot 实例是
  `P a b c d e f = P b c d a f e`（位置旋转），**不是**"原变量名旋转"。
  数值探针（2 万随机样本）：`P ↔ P-rot` 与 `P ↔ P-refl` **零反例**，不变性成立。
- **hmax 平凡**：序假设 `b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ d ≤ b` 下，d 界 [3,3] 不满足则违例析取
  直接成立；d = 3 则 `d ≤ b` 给 `3 ≤ b`，于是 `2.52 < b`，b 界违例成立。
  **不需要 registry 5691615370**（HOL 该步是风格性/防御性消费）。Lean 形态：
  `simp only [ineqP38]` 后 `grind`（或 by_cases d 界 + linarith 两案）。
- **hrot 是真难点**：dir1 取 hP = δ < 0 纯前提时，需证
  `deltaY b c d a f e < 0 ∨ c+d+f+e > 8.472`；全界成立情形化到 a=b=3、
  c,d,e,f ∈ [2,2.52]，此时 δ = deltaX(9,9,c²,d²,e²,f²)、δ' = deltaX(9,c²,d²,9,f²,e²)
  **不是同一多项式**（σ=(2 3 4 5 6) 五环，非四面体对称），δ < 0 对 δ' 的符号约束
  是条件非线性事实（HOL 靠 delta_x 展开后 REAL_ARITH 的因式分解）。
  ⇒ Lean 侧预计 `grind` 吃不下 δ 叶；需 nlinarith + 手工 hints（如
  `sq_nonneg (c²-d²)` 类）或对 δ-δ' 差作因式分解引理。**这是 wave 2 的实际卡点，
  不是 30 行。**
- 建议 wave 2 执行序：**先做 quad（4T4/4T5，桥全绿、线性为主），ineq 件改用
  "nlinarith 因式分解"预算重估后再动**。4T2/4T3 依赖 ineq 件，排最后。

## B. wave 2 本轮产出
- a/b 工作区已按 9f345486 重建并备份至本目录 a/、b/（含已落库 wave 1 内容）。
- 未产出新 patch（ineq 件未达可编译状态即止损，符合 §7 止损纪律）。

## C. ineq 件实测更新（本轮一编结果，LA38 @9f345486）
- **hmax 已被 `grind` 闭**（确认平凡性分析正确，且 registry 确不需要）。
- **hrot 四向 `grind` 全失败**（如附录 A 预测的 δ 叶）。 crux 引理已完全定型：
  `c,d,e,f ∈ [2,2.52] ∧ c+d+f+e ≤ 8.472 ∧ deltaX(9,9,c²,d²,e²,f²) < 0
   ⊢ deltaX(9,c²,d²,9,f²,e²) < 0`（箱体多项式非线性，反例扫描无违例）。
  下一步路线：`rcases` 出 δ 支 → 对 P-rot 的界做 `by_cases` 级联 → 界全成立支
  收约到 crux → `nlinarith [sq_nonneg (c^2-…), …]`（需手工 hints，预计 2–4 编迭代）。
- 本轮的 ineq 尝试全文存 `logs/LocalAuto38.ineq-attempt.lean`（含可用的 hmax 段，
  hrot 四向 grind 待换 crux 方案）；b/ 已恢复为 HEAD（wave 1 落库态）。
