# Lane GRHIDFA-W3 交付书 — PA3 OXLZLEZ2 IPVICGW 支（10 行）

日期：2026-10-23。基线 `60753fd6`，工作区 `/tmp/grhidfa-w3/repo/lean`。
施工文件 `Kepler/Text/PackingAuto3.lean`：**+814 / −0 纯追加**（插在 W2 段块
`p3h_UNPNFVW` 之后、`end Kepler.Text` 之前，新开小节
`/-! ## OXLZLEZ2 W3: IPVICGW 支 (OXLZLEZ2.hl:1830-3315; GRHIDFA wave plan W3) -/`）。
九大结论桩（:671-720 一带）与文件尾未动；**bare sorry 9→9 不变**；
新增行零 `sorry`/`admit`/`native_decide`；零 git 操作。

## 1. 终验实测

- `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.PackingAuto3`
  → **EXIT=0**，日志行 `⚠ [8687/8687] Built Kepler.Text.PackingAuto3 (9.2s)`
  （诚实重编，非 replay；olean 4555448 → 5986440 字节）。
- `#print axioms` 实测（10 枚公开件全部）：
  ```
  p3i_IPVICGW           [propext, Classical.choice, Quot.sound]
  p3i_IPVICGW_C33       [propext, Classical.choice, Quot.sound]
  p3i_UNIQUE_QY         [propext, Classical.choice, Quot.sound]
  p3i_UNIQUE_QY2        [propext, Classical.choice, Quot.sound]
  p3i_IPVICGW_C43_C44   [propext, Classical.choice, Quot.sound]
  p3i_EXISTS_QY_CARD5   [propext, Classical.choice, Quot.sound]
  p3i_CARD5_1074_LE_QYI [propext, Classical.choice, Quot.sound]
  p3i_CARD5_LT_1074_QYI [propext, Classical.choice, Quot.sound]
  p3i_PRE_IPVICGW       [propext, Classical.choice, Quot.sound]
  p3i_CC_CARD_LESS_THAN_5 [propext, Classical.choice, Quot.sound]
  ```
- bare sorry 计数：填前 9 → 填后 **9**（全部在 :671-720 九大结论桩内；
  build 日志里第 10 条 sorry 警告来自上游 `Kepler/Text/Statement.lean:111`，
  非本车道）。
- 禁词扫描：新增行（:2023 起）`sorry`/`admit`/`native_decide` 零命中。

## 2. 填证清单（10 枚，按文件内顺序；全部机械真证，无显式前提槽、无假陈述）

| # | 定理名 | HOL 锚 | 证法一句话 |
|---|---|---|---|
| 1 | `p3i_IPVICGW_C33` | OXLZLEZ2.hl:1830 | card=3 → 4cell 集 = 0..2（CHQSQEY 下界 + 计数）；全 qx 支 sum≥0 爆；否则取 qu 见证 i'，small(i'+2) 时三残差覆盖 ℤ/3（MOD_INJ1_ALT + omega 析取鸽笼）传 small；否则全 4cell、(i'+1)(i'+2) 为 qx，row22 给 cc_eps、row9 给 −cc_eps、periodic_sum 三项和 ≥ 0 爆 |
| 2 | `p3i_UNIQUE_QY` | :2009 | UNPNFVW（qy 计数 ≤1）+ {j,k} ⊆ filter 计数 2 ≤ 1 |
| 3 | `p3i_UNIQUE_QY2` | :2052 | UNIQUE_QY 换位（by_cases k=j） |
| 4 | `p3i_IPVICGW_C43_C44` | :2068 | ¬small i ⇒ ¬qu i, ¬qu(i+3)（periodic_nk 传 small(i+4)=small i）；qy 唯一性（UNIQUE_QY2 残差形 + MOD_INJ1_ALT）分三族 AB/AC/BB 共 14 叶，每叶以 rows 9/12/13/18/22/23 + QX/QY 非负 + 相邻对（R13+R26+R27 / R12+R26+R28）linarith 拼出 0 ≤ ∑ gg 爆 |
| 5 | `p3i_EXISTS_QY_CARD5` | :2464 | UNPNFVW(≤1) + LXDEYBO(≤4) + qy/4cell 划分 Icc（card_union_of_disjoint）⇒ qy 计数 ≥ 1 |
| 6 | `p3i_CARD5_1074_LE_QYI` | :2527 | qy 唯一 ⇒ 窗口 i..i+4 内 k≥1 全 4cell ⇒ spine 逐点下界；∑ = gg i + ∑SS ≥ 0.008·azim i + 4a + b·(2π−azim i)；数值钥匙 `0.008·1.074 + 4a + b·5.2092 > 0`（π<3.1416） |
| 7 | `p3i_CARD5_LT_1074_QYI` | :2811（**新陈述，无 PA4 桩**） | 两条路线：small_eta(i∨i+1) 时 rows 30/31/32 给 spine(i)，五窗全 spine ⇒ 5a + b·2π > 0；否则 −cc_eps 全局地板 + rows 20/21/22/23 把 ∑ 拆成 gg i − (gg3a i + gg3b i) 加两个非负三元组，row 26 收口 |
| 8 | `p3i_PRE_IPVICGW` | :3229 | EXISTS_QY_CARD5 取见证 j，by_cases azim j < 1.074 分投 CARD5_LT / CARD5_LE（LE 侧额外前提由 real model rows 14/29/2/5/7 直接供） |
| 9 | `p3i_CC_CARD_LESS_THAN_5` | :3264 | qy(≤1) + 4cell(≤4) 划分 Icc ⇒ card ≤ 5 |
| 10 | `p3i_IPVICGW` | :3308 | THREE_LE_CC_CARD + CC_CARD_LESS_THAN_5 ⇒ card∈{3,4,5}：3→C33、4→C43_C44、5→PRE 与 sum<0 矛盾 |

新增 private 支撑件 14 枚：`p3i_Icc0_eq_range`、real-model 行 9/10/11/20/21/22/23/30/31/32
访问器 `p3i_rm_*`（10 枚，索引显式传参）、`p3i_gg_ge_neg_eps`（∀i, gg ≥ −cc_eps）、
`p3i_split_qy_4cell`（Icc 的 qy/4cell 划分计数）、`p3i_qy_unique_mod`
（UNIQUE_QY2 的残差形：qy w, qy x ⇒ x % card = w % card）。

## 3. 三分类清单

- **机械已填 10 / 10**（上表全部真证闭合，零 sorry 消费）；
- **卡桥显式前提槽 0**；
- **疑似假陈述 0**。

陈述问题记录（不属"假陈述"，是 PA4 参考桩的两处笔误，PA3 侧已按 HOL 冻结，供编排者知悉）：

1. **PA4:510 `CARD5_1074_LE_QYI` 的 azim-和前提区间笔误**：PA4 写
   `∑ Icc 0 (ccCardP4 cc) = 2π`（0..card，6 元）；HOL :2527 原文是
   `sum (0..cc_card_v11 cc - 1)`（0..card−1，5 元）。PA4 形与模型不相容
   （card=5 时该前提蕴含 azim 0 = 0，与 row5 的 0.606 ≤ azim 矛盾 ⇒ 前提不可满足，
   该桩即使填了也永远无法被 PRE_IPVICGW 消费）。PA3 两枚 CARD5 行均按 HOL 冻结为
   `∑ k ∈ Finset.Icc 0 (cc_card_v11 cc - 1)`。**这是对 PA4:510 前提表的唯一一处
   有意偏离**（DELFIVERY 对照表见 §4）。
2. **waves 文档对 CARD5_LT_1074_QYI 的前提数描述与 HOL 原文不符**：waves 行说该陈述
   带全量前提表（h4c/hqy/periodic/hgb/hsum），实际 HOL :2811-2825 只有 7 前提
   （见 §4 对照表）；该行在 HOL 里自己从 real model 重推 spine 界。PA3 按 HOL 原文冻结。
   消费面（PRE_IPVICGW :3236 `ASSUME_TAC2 CARD5_LT_1074_QYI; ASM_REWRITE_TAC[]`）
   恰好只供这 7 前提 ✓。

## 4. CARD5_LT_1074_QYI 冻结陈述全文 + 逐前提对照表

PA3 冻结文本（逐字取自文件）：

```lean
theorem p3i_CARD5_LT_1074_QYI (cc : CcV11) (i : ℕ)
    (h : cc_bool_model_v11 cc ∧ cc_bool_prep_v11 cc ∧ cc_real_model_v11 cc ∧
      ∑ k ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc k < (0 : ℝ))
    (hqyi : cc_qy_v11 cc i) (hc : cc_card_v11 cc = 5)
    (hlt : cc_azim_v11 cc i < (1.074 : ℝ)) :
    (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc k
```

HOL 原文（OXLZLEZ2.hl:2811-2825）：
```
(cc_bool_model_v11 cc /\ cc_bool_prep_v11 cc /\ cc_real_model_v11 cc /\
 sum (0..cc_card_v11 cc - 1) (cc_gg_v11 cc) < &0) /\
cc_qy_v11 cc i /\ cc_card_v11 cc = 5 /\ cc_azim_v11 cc i < #1.074
==> &0 <= sum (0..cc_card_v11 cc - 1) (cc_gg_v11 cc)
```

逐前提对照（PA3 ↔ HOL :2811 ↔ PA4:510[HOL :2527 的 PA4 桩]）：

| PA3 (CARD5_LT_1074_QYI) | HOL :2811 (LT) | PA4:510 / HOL :2527 (LE) | 对齐说明 |
|---|---|---|---|
| `h.1 : cc_bool_model_v11 cc` | 合取 1 | `h.1` | 同 |
| `h.2.1 : cc_bool_prep_v11 cc` | 合取 2 | `h.2.1` | 同 |
| `h.2.2.1 : cc_real_model_v11 cc` | 合取 3 | `h.2.2.1` | 同 |
| `h.2.2.2 : ∑ Icc 0 (card−1) gg < 0` | 合取 4（0..card−1） | `h.2.2.2`（同区间） | 同 |
| `hqyi : cc_qy_v11 cc i` | 合取 5 | `hqyi` | 同 |
| `hc : cc_card_v11 cc = 5` | 合取 6 | `hc` | 同 |
| `hlt : cc_azim_v11 cc i < 1.074` | 合取 7（#1.074） | `h1074 : 1.074 ≤ azim i`（方向相反） | 唯一方向差 ✓ |
| —（无） | —（无） | PA4:510 另有 `h4c`/`hqy`/`hper`/`hgb`/`hsum` 五前提 | **LT 行在 HOL 中无此前提**；其证明自 real model 重推（rows 14/29/30/31/32 等）。PA4:510 的 `hsum` 区间笔误见 §3.1 |
| 结论 `0 ≤ ∑ Icc 0 (card−1) gg` | 同 | 同 | 同 |

（hsum-azim 前提：LT 行不需要；LE 行 PA3 取 HOL :2527 原文区间 `Icc 0 (card−1)`，
PRE_IPVICGW 用 real-model row 7 直接供货，零缝隙。）

## 5. 给 W4（RSIWAMP / UTEOITF）的接口注记

1. **RSIWAMP（HOL :3320）一行式**：`CC_CARD_LESS_THAN_5` 给 ≤5；`p3i_PRE_IPVICGW`
   在 card=5 时给 0 ≤ ∑ gg 与 sum<0 矛盾 ⇒ card ≤ 4。照 PA4:541 的
   `a ≤ 5 ↔ a ≤ 4 ∨ a = 5` 分叉即可，预计 ~6 行。
2. **UTEOITF（HOL :3457-3918）吃三件**：`p3i_IPVICGW`、RSIWAMP、`p3i_UNIQUE_QY`。
   首步 NOT_QY_LEM 照 PA4:612 模板
   `fun hqy => hqy (p3i_IPVICGW cc hb hp hr hsum i)`。
3. **可直接引用的公开件全表**：上表 10 枚 + W1 `p3g_*` 24 枚 + W2 `p3h_*` 公开件。
   W3 的 14 枚 private（`p3i_Icc0_eq_range`/`p3i_rm_*`/`p3i_gg_ge_neg_eps`/
   `p3i_split_qy_4cell`/`p3i_qy_unique_mod`）同文件可见，W4 在同文件内可直接用
   （尤其 `p3i_qy_unique_mod` 与 `p3i_gg_ge_neg_eps`——UTEOITF 的分类论证大概率要
   qy 唯一性和 gg 地板）。
4. **可复用的证明模式**（本波沉淀，W4/W5 照抄省时）：
   - 残差唯一性消灭 `¬qy (i+k)`：`fun hq => (MOD_INJ1_ALT hnn0 (show (k:ℕ) < card by rw [hc]; omega) (show (k:ℕ) ≠ 0 by omega) w) ((p3i_qy_unique_mod hb hp hr hsum w hw (i+k) hq))`；
   - 周期窗口和搬运：`p3i_Icc0_eq_range` + `periodic_sum hpgg hn w`（先 `have htop : n-1+w = … := by omega` 再 `rw [htop] at h1`）；
   - 计数型划分：`p3i_split_qy_4cell` + `Finset.one_le_card.mp`；
   - qu/qx 配置叶的 linarith 收口：先备 `hqx0/hqy0/hquE` 三件 + 相邻对（pairAB/pairCD），逐叶 `linarith [hsum4, hsum, …]`。
5. **环境雷区（本波实测，playbook §5.3 未录）**：
   - `by omega` 作 MOD_INJ1_ALT 的显式参在 k 未定时必挂（metavariable）——一律
     `show (k : ℕ) < n by omega` 显式定形；
   - `(5:ℕ) - 1 + i = i + 4` 用 `omega` 不用 `norm_num`（norm_num 不做加法交换）；
   - `Finset.sum_const` + `nsmul_eq_mul` + card 代换后残差 `↑4 * a` 与 `4 * a` 需
     `ring` 收尾；
   - qu（getD-match 型 Prop-def）上**三连投影** `.1.1.2` 会被 match 卡住——拆成
     `have hh := hq.1; … hh.2`；两连投影 `.1.1` 安全；
   - `rcases … with h | h | h` 的 alt 顺序跟随 `∨` 的书写顺序（QU_OR_QXY 是
     qu ∨ qx ∨ qy，不是 qy 在前）——多条族分支时建议先用 `have hi_case : A ∨ B`
     定形再 rcases，避免 bullet/goal 错位；
   - `Finset.mem_filter.mpr ⟨h, hp⟩` 对 simp 展开过的目标失效（List.Mem 形）——
     目标侧保持 Finset 记法、只用 `.mpr/.mp`，或按 W2 先例把 `simp only` 同时打到 `⊢`；
   - clone 工作区首跑探针若全军覆没报 unknown identifier：先
     `lake build`（或按 playbook ㊽ rm 目标四件套强制重建）再跑；probe 文件必须
     `open Kepler.Text`（文件内容在 `namespace Kepler.Text` 内，模块名 ≠ 命名空间）。
6. **九大结论桩（W5 回填）可复用本波件**：CHQSQEY_concl/MTMLSRF_concl/LXDEYBO_concl
   直接 `exact p3h_*`；EXISTS_QY_CARD5_concl（若有）→ `p3i_EXISTS_QY_CARD5`；
   IPVICGW_concl → `p3i_IPVICGW`；GRHIDFA_concl 装配链见 waves §W5。

## 6. 交付物

- `PackingAuto3.lean`（快照副本，MD5 `7b2ca56038fb53f729e4f6548349a449`）
- `DELIVERY.md`（本书）
- `APPLY.md`（LANE_FILES / GATE_ROOTS / THM）
- `MD5SUMS`、`PROGRESS.md`、`BASE_COMMIT.txt`（= `60753fd6`）
