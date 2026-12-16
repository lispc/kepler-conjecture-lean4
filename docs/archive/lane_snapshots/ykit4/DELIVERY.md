# Lane AA 交付 — y-kit W4·W1（CFYXFTY 墙件 AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN）2026-10-23

## 0. 闭合结论

**W1a 主件已闭合（真证落位）：`AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`
（+ `_tl` 接口版 + 密度胶水私件，三件全自身完全证明，零新增 sorry、零删行）。**
**W1b（wedge 闭合胶水）诚实止步**：处方依赖的 `IsClosed (wedgeGe …)` 在当前树是
**未证桩**（WAVES.md 情报失准，见 §4 勘误①），其移植 = azim 连续性机制专项，非机械。
**W2 前置件未新增**（判定 + 缺件地图修正见 §5）。

消费链状态：W1 半成品零消费者（全部追加在文件末 §9g），e2e 直源恒 4
（perimeter :847 + tau4/5/6_std :2112/:2125/:2138 附近，四枚原位未动）。

## 1. 填证清单（新增 3 件，全部自身完全证明；追加于 §9g，文件末 `end` 之前）

| 件 | 可见性 | 证法摘要 |
|---|---|---|
| `wk_affGt12_subset_closure_affGt13` | private | **密度胶水**：`affGt {x}{u,w} ⊆ closure (affGt {x}{v,u,w})`。HOL CLOSURE_AFF_GT_1_3_EQ_AFF_GE_1_3（CFYXFTY.hl:940，35 行、需非共面）的消费侧替代——不走 affGe 闭性（OPEN_DIFF_AFF_GE 只给 closure(affGt) ⊆ affGe 的"错向"包含，拼不出本步），而是经公开件 `aff_gt_1_2`/`AFF_GT_1_3` 的显式系数形，取内点 p=(x+v+u+w)/4、逼近点 y'=(1−t)•y+t•p，u/w 侧锥系数 (1−t)t+t/4>0，`Metric.mem_closure_iff` + module/linear_combination 收口。无需 CLOSED_WEDGE、无需非共面。 |
| `AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN` | **public**（闸门审计目标） | **W1a 主件**（CFYXFTY.hl:982 忠实移植）。链：faceSet→darts→`{e.1,e.2} ∈ E`（照抄 PlanarityComponent.dartset_leads_into_is_topological_component_yfan 的取边技巧）→ σ:=sigmaFan x V E e.1 e.2、`{σ,e.1} ∈ E`（sigma_fan_in_setOfEdge + properties_of_setOfEdge_fan + pair 交换）→ `aff_gt_1_3_subset_dart_leads_into_fan`（hsigma:=rfl）给 affGt{x}{σ,e.1,e.2} ⊆ dartLeadsInto → closure_mono → `DARTSET_LEADS_INTO_FAN` 换 dartsetLeadsIntoFan f；首环 = 密度胶水。互异性（Disjoint 两枚）经 fan_not_collinear + collinear3_of_eq/collinear3_pair_left。fan80 仅作上游假设透传，非共面内容全程不需要；HOL 的 ext_dart 同构步按 Y 已核消失，未移植。 |
| `AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl` | **public** | **Tl 接口版**：面成员改走 `hypermapOfFanTl` 的 faceSet（= TameLp `faceSetOfFan` 惯例味），faceSet 集合等式经 §0b 的 `dartsTl_eq`/`faceMapTl_eq`（rfl 桥）+ faceSet 的 setOfOrbits 展开转移，主件一行实例化。W1c/W3 直接消费本件。 |

## 2. sorry 前 → 后

- 本文件定理证明 sorry：**4 → 4**（perimeter + tau4/5/6 原位未动；
  `grep -c sorry` 前 8 行 = 后 8 行，新增行零禁词，FORBIDDEN-COUNT=0 机检）。
- def 桩：0 → 0；新增 sorry：0。
- diff（对手改前备份 /tmp/origTameLp_w4.lean，md5 7fea88c4…）：**+184/−0**（纯追加）。
- axiom 探针（收笔终查 build 后）：两公开件均为
  `[propext, Classical.choice, Quot.sound]` 标准三。

## 3. 三分类统计

- 机械已填：W1a 全部 3 件（主件 + 接口版 + 胶水私件）。
- 卡桥或外部锚（1 枚，具名）：**W1b `wedgeClosureSubsetWedgeGe`
  （closure(wedge 0 v w σ) ⊆ wedgeGe 0 v w σ）** —— 处方写
  "IsClosed wedgeGe（PackingAuto18:6884/6895）"，实况是该件（现位
  PackingAuto18:5629-5644 `CLOSED_WEDGE_LT_PI/_EQ_PI/CLOSED_WEDGE`）三枚全部
  `:= by <桩>` 且全树零消费者。诚实止步，施工图见 §5.2。
- 疑似假陈述：0。

## 4. 陈述问题清单（DEP_MAP/WAVES 勘误，供编排者合入）

1. **CLOSED_WEDGE 状态失准（W1b 定级根因）**：WAVES.md W1b 行与 DEP_MAP.tsv
   "closure(wedge) ⊆ wedgeGe" 行记 "IsClosed wedgeGe（PackingAuto18，已证可引）"，
   实况 PackingAuto18:5629-5644 三枚 CLOSED_WEDGE* 均为未证桩（行号已从 6884/6895
   漂移；proof-position grep 零）。W1b 从"极低"升为"需 azim 连续性移植专项"。
2. **DEP_MAP 缺件 1 部分过时**：`vPrime`/`ePrime` defs 已有 Lean 对应物
   `vPrime_p2`/`ePrime_p2`（LocalAuto2:259/:263，pair-dart 编码、TameLp 闭包内
   可见），W2 前置件不需移植 defs 本体。
3. 主件陈述与 HOL 逐项同义（FAN/card>1/fan80/面成员/e∈f 五前提 + 结论
   affGt{e.1,e.2} ⊆ closure(dartsetLeadsIntoFan f)；hcard/hfan80 显式参照
   ConformingAuto1 惯例），无弱编码、无假化风险。

## 5. 给下一波（W4·W2/W1c 线）的上下文笔记

### 5.1 W1c 消费面（W1a 已就位后）

`AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl`（本波，Tl 味）+
`POINT_IN_CLOSURE_AFF_GT_1_2`（PlanarityAuto13:584）+
`DARTSET_LEADS_INTO_SUBSET_WDART_FAN`（ConformingAuto1:531，hconf 由
TameLp.p6g_fullySurrounded_conforming:1239 喂——注意该件内部用裸 `H.darts`
dot 投影，其文件闭包无 dartDecEq2 不触雷）+
`sigmaFan_univ_eq`/`wedgeInFanGe_eq_wedgeInFanGe_p3`（AzimBridge:461/:483）。
唯一缺口 = W1b（§5.2）。

### 5.2 W1b 施工图（按优先序）

- **路线 B（推荐，免连续性）**：`wedge_eq_affGt`（LuneVolume，公开：wedge =
  affGt {0,v}{w,σ}，喂 fan80 两支 + fan_not_collinear）→ closure(wedge) =
  closure({β•v+γ•w+δ•σ | γ,δ>0})（**纯锥密度**：z+t(w+σ) 逼近，同本波密度
  私件技巧，~40 行、免任何闭性/非共面）⊆ {β•v+γ•w+δ•σ | γ,δ≥0} →
  **≥0 系数 ⟹ wedgeGe**（0≤azim≤azim_end）：
  - γ,δ>0 情形 = `azim_cone_of_combo`（**private** 三副本：LuneVolume:387 /
    Planarity:1811 / PlanarityNotCut:2102，含 zOf 复平面框动机制 ~90 行）——
    **建议编排者裁决公开化（或授权复制）**，这是路线 B 唯一的量；
  - γ=0 ∨ δ=0 边界情形 = `azim_eq_azim_iff`（AzimLemmas:193，公开）+
    pair-affGt 显式形（同 §9g 技巧）+ azim 轴上取 0（def 的 if 分支）。
  估 150–220 行（其中 cone 件 90 行若公开化则 ~60 行）。
- **路线 A（忠实）**：port leaf_cell.hl `CLOSED_WEDGE` = azim 的非退化连续性
  （AzimSpec 唯一性→坐标表征），估 GIANT，仅在 GT/leaf_cell 章立项时顺带。

### 5.3 W2c LocalFan 构造接口核对（Y 所料 vs 实况）

`LocalFan`（LocalAuto1:157）= `∃ hfan : FAN 0 V' E', ∃ x ∈ (hypermapOfFan 0
V' E' hfan').darts, FF = orbitMap (hypermapOfFan 0 V' E' hfan').faceMap x ∧
Dih2k (hypermapOfFan 0 V' E' hfan') FF.ncard`——Y 的 checkpoint 拆分
（FAN+orbit 先行、Dih2k 后补）与 def 结构吻合，接口如 Y 所料。
两点补充：
1. **FAN 0 vPrime ePrime 继承的真前置不是 fan1/2/6/7 本身**（那些确为逐条
   继承），而是 **face-reversal 轨道簿记**：vPrime 的 w 侧成员与 ePrime 的
   无向边都需 `(v,w) ∈ f → (w,v) ∈ f`。路线 = comp_eq_one（Hypermap:781，
   edgeMap = faceMap⁻¹*nodeMap⁻¹，Hypermap.lean:430 注记）+ 轨道交错引理，
   全树未见现成件（Hypermap 的 face/edgeMap 交关引理只有
   face_subset_darts/mem_face_self 一层）。
2. defs 免移植：`vPrime_p2`/`ePrime_p2`（LocalAuto2:259/:263）即 HOL
   localization.hl:97/:100 逐字（有向 (v,w) ∈ FF 语义 ✓）。

### 5.4 踩雷沉淀（供 §5.3 增补）

- **dartDecEq2/instProd 实例陷阱（§0a 的 W4 实录，比记载更广）**：TameLp
  闭包内，凡对 `Hypermap (V3×V3)` 型项做 **namespaced-def 投影**
  （`.faceSet`/`.darts`——注意二者是 `Kepler.Text.Hypermap` 内自带
  `[DecidableEq α]` 参的 def，非结构体字段）**和** `.faceMap_permutes` 类
  字段投影，实例合成一律落到 dartDecEq2，与 `hypermapOfFan` 烤定的
  instProd 味冲突（错误形 "synthesized type class instance is not
  definitionally equal…"）。对策 = 全部 `@`-显式钉
  `(fun a b => instDecidableEqProd a b)`（本波主件已示范）；消费
  DARTSET_LEADS_INTO_FAN 的 hf 必须与其 PlanarityComponent 烤定味一致。
- `↑@f x y` 解析为 `(↑@f) x y`（coercion 粘 @-头）——`↑` 后的 @-应用
  必须整体加括号（两处 compile error 的根因）。
- `le_trans (by rw…; exact …) (by …)` 的中项 metavar 会被第一个 by-block
  吞占（"No goals to be solved" 在第二块）——中项显式（rw 后用
  `exact le_trans (min_le_left _ _) h` 结构）。
- `dist a b = ‖b − a‖`（dist_eq_norm 方向）：逼近估计的不等式链按
  `‖z − y'‖` 走，别按 ‖y' − z‖ 写 hsub。
- 纯追加块放文件末 `end` 前完全可行（W1a 实证）；`grep "^>" | grep -c
  禁词` 的 diff 自查对**注释里的禁词也计数**（本波首版注释含 "sorry"
  字样被机检逻辑抓出，已改写——工人自查请含注释一起查）。

## 6. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean` → EXIT=0，0 error
  （/tmp/w4_iter5.log、/tmp/w4_iter6.log）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build
  nice -n 19 lake build Kepler.Text.TameLp` → **EXIT=0，0 error，
  "Build completed successfully (8747 jobs)"**（/tmp/w4_finalbuild.log）。
- axiom 探针：`AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN` 与
  `…_tl` 均为标准三（探针 /tmp/w4probe/ax.lean）。
