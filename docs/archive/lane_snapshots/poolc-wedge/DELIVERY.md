# DELIVERY — lane poolc-wedge (2026-10-23, 基线 e21a568e)

文件: `lean/Kepler/Text/PackingAuto25.lean`（主仓同路径）
diff: **+380 / −22**（−22 = 5 行 bare `sorry` + 17 行纯注释 NEEDS；新增行禁词扫描 0 命中）
文件级 sorry: **87 → 82**（`grep -c sorry`）
陈述冻结: 五件 `theorem NAME … := by` 前缀逐字不变（机械比对 FROZEN_OK，见下）
终验: `lake build Kepler.Text.PackingAuto25` 自然退出 **EXIT=0，0 error**（锁构建，第 6 轮）

## 逐件闭合清单

| # | 定理 | 闭合 | 证法一句话 |
|---|---|---|---|
| 1 | `REUHADY` (:1798) | ✅ | PA24 `REUHADY_p24` 总装：leaf 拆 barV/hl → `p25w_dist_lt_sqrt8`（HL_DECREASE+truncateSimplex1_pair+HL_2 给 dist<√8）→ `p25w_azim_ne_of_leaves`（azim=0 → affGt 锥成员 → 锥相等（affGt_pair_iff 射线重组）→ ccA0 → FCHKUGT 刚性给 v1=v2 矛盾）→ 截断像集 → 楔形二分用 PA18 `EWYBJUA` |
| 2 | `MCELL3_DIHX_POS` (:2988) | ✅ | 不走 MCELL3_DIHX 恒等式：RIJRIED 非零测 → PA18 `MCELL3_EDGE_FIRST` 拿 witness list → PA20 `MCELL_CELL_PARAMETERS_D_EXIST`（AJRIPQN 已真，k=3）定 cellParamsD 首分量 → dihu3 归 dihV → arccos_nonneg ≥ 0 → witness 四点反共面（MCELL3_CONVEX_HULL + 仿射子空间零测）给 ≠ 0 |
| 3 | `LEAF_RANK_REUHADY` (:2745) | ✅ | 纯装配：leaf_rank 像条件给 f j 落叶（内联 LEAF_RANK_S_LEAF，两行，原其在文件后部禁前向引用）→ LEAF_RANK_AZIM_NZ + azim_self 反证 f i ≠ f (i+1) → `show` 展开 azim_mcell → `exact REUHADY …` |
| 3.5 | `MCELL4_DIHX_AZIM` (:4117) | ✅（任务书四债外发现的第 5 债，一并闭合） | MCELL4_BARV_FI 给 witness list `[u0,u1,f i,f (i+1)]` 复现胞 → PA20 `DIHX_DIH_Y_lemma` 把 dihX 折到 dihY → `DIHV_EQ_DIH_Y_4PT_B`（LocalAuto38Bridge，经 PA20/PA21 在闭包内）+ `azim_dihv_same`（MCELL4_AZIM_LT_PI 已由 poola 波真证）把 dihV 折回 azim |
| 4 | `MCELL4_FULL_WEDGE` (:4180) | ✅ | 四支：k≤1 用 BumpP4.EDGE_IMP_K2 反证；k=2/3 用 LEAF_RANK_REUHADY 把楔角变 wedge-胞族 setSum，两 点族 {X, mcell4} 子集和 ≤ 全和（新私件 `p25_sum_le_of_subset`+`p25_setSum_pair`，即 HOL SUM_SUBSET_SIMPLE/SUM_DIS2）+ MCELL4_DIHX_AZIM ⇒ dihX V X ≤ 0，与 MCELL2/3_DIHX_POS（EDGE_FIRST 运输）的 >0 矛盾；k≥4 用 MCELL4_FI 把两 witness 4-胞折到同一凸包 {u0,u1,f i,f (i+1)} |

## axioms 探针原文（lake env lean ProbeLane.lean，构建后跑）

```
'Kepler.Text.REUHADY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL3_DIHX_POS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEAF_RANK_REUHADY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_DIHX_AZIM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL4_FULL_WEDGE' depends on axioms: [propext, Classical.choice, Quot.sound]
```

全部恰为 `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**（REUHADY1 消费链经 PA24 已净，探针实证）。

## 陈述冻结自检

五件 FROZEN_OK（HEAD 版与工作版 `theorem NAME … := by` 前缀 awk 提取逐字节比对一致）。

## 锥直源翻转预测

- **LEAF_RANK_REUHADY（锥直源）→ 翻**
- **MCELL4_FULL_WEDGE（锥直源, parent cc_4_cc_ke4）→ 翻**
- MCELL3_DIHX_POS / REUHADY 为邻层（账面 −2 直源，155 → 153 预测）

## import 路线结果（编排者接线建议）

- `import Kepler.Text.PackingAuto24` 一行加入 PA25 import 块（PA21 之后）：**编译通过，无环、无同名冲突**，直接消费了 PA24 公开的 `REUHADY_p24` 与 `truncateSimplex1_pair`。
- 额外收获：MCELL4_DIHX_AZIM 所需的两座"不在闭包"的桥 **无需 LA5/LA38**——
  PA20 的 `DIHX_DIH_Y_lemma`（公开）+ LocalAuto38Bridge 的 `DIHV_EQ_DIH_Y_4PT_B`
  （PA20/PA21 已 import Bridge，随既有闭包可见）+ PA18 `MCELL4_AZIM_LT_PI`
  （poola 波已原位真证）拼出了 HOL 同款路线。

## SF 提案

无（五件陈述均与 HOL 同义，未发现假陈述/缺前提）。
附注（非提案）：PA25:3088 `MCELL3_DIHX` 与 :3105 `MCELL3_DOMAIN` 仍为独立 sorry
（MCELL3_DIHX 恒等式现可用同款 cellParamsD kit + DIHX_DIH_Y_lemma 闭合，已超出本波
目标链，留待下一波；MCELL3_DOMAIN 属独立深域条件件）。

## 加分项（未闭合，如实报告）

- `WEDGE_UNIQUE_CC_CELL`（:4734）— 未动。剩余债 = FUEIMOV_4（MXI_NOT_IN_V 链）+
  CC_CELL_WEDGE_MATCH 族装配，MCELL4_FULL_WEDGE 闭合后减债一件，仍非机械。
- `K3_CC_WI_ALT` / `K3_CC_WIM_ALT`（:5200/:5213）— 未动。卡 CC_CELL_SUBSET_WEDGE
  （BDXKHTW 链）+ K4_CC_WI/M 家族 + WEDGE_UNIQUE_CC_CELL。

## 给下一波的地图信息

1. PA20 `MCELL_CELL_PARAMETERS_D_EXIST` 是 cellParamsD 通用 k 版钥匙（AJRIPQN 已真），
   一切 "mcell k 唯一性" 装配直接用它，别碰 PA4 的 AJRIPQN 桩版本。
2. `DIHX_DIH_Y_lemma`（PA20:1177）一次给六条边的 dihX→dihY dispatch，配
   `DIHV_EQ_DIH_Y_4PT_B`（LocalAuto38Bridge）+ `azim_dihv_same/compl` 可拼任何
   dihX↔azim 桥；AZIM_LE_PI_EQ_DIHV（LA5）不需要。
3. `mcell k V ul` 对 k≥4 统一落 `mcell4 V ul`（PA2 def 尾分支）；拆 mcellSet 需
   自证 `hge4 : ∀ k ≥ 4, mcell k V ul = mcell4 V ul`（unfold mcell + split_ifs +
   omega，~8 行）。
4. 本波坑位（复用）：
   - `GBEWYFX` 消费必须走 PA18 惯用法（无名 ascription + simp only
     [List.getElem!_cons_zero/_cons_succ]），直接 `have : T := GBEWYFX …` 的
     类型 ascription 会 isDefEq 5M 心跳超时。
   - `mcell3`/`mcell4` 在 ascription 位置会被 delta 展开，`rw [BumpP4.MCELL3]`
     的方向要按目标当前形态选（模板的 ±← 舞步不能省）。
   - `cellParamsD` 是三元 `(V) (X) (vl)`，漏 V 会以 "List V3 expected Set V3"
     报在下游使用点，报错位置离病灶远。
   - `azim_eq_zero_iff`（w∈affGt{x}）与 `_alt`（x∈affGt{w}）易混；REUHADY 需要 _alt。
   - EDGE_FIRST 运输的 `hu0/hu1` 是 `elV ul j = vl.getD j 0` 形，与 `elV vl j` 的
     互换走 `hu0.symm` 的类型 ascription（elV 折 getD 是有界 delta+iota），
     不要用 simp only [elV, hu0, hu1]（elV 先展开会让 hu0 失配，残留目标）。
5. 工作区 `/tmp/poolc-wedge/repo` 的 `.lake` 是 cp -Rc 克隆 + 全程锁构建，olean
   状态干净；ProbeLane.lean 为 untracked 探针（不交付，主仓无此文件）。
