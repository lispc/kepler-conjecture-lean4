# PA25 K3/K4 WIM 复评+填证 lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean`（K3/K4 WIM 11 目标复评 + 原位 NEEDS 注记）。
Work copy: `/tmp/p4pA`（APFS 克隆，HEAD = 28752d1a 的树内容；基线文件 MD5
`10049e78ee93856e09e7be914bd3c1ad` 与主仓 HEAD 逐字节一致后动手）。

## 0. 结论摘要（先读这段）

- **三分类：A（现在可填）= 0，B（仍卡具名上游）= 11，C（疑似假陈述）= 0。**
  Lane B（k3k4wim, 2026-10-23 早）"全部 B"的结论**维持成立**，但阻断地图已
  **大幅收敛**：cc_pe_exists 全链 + K4_CHI_MSB_POS + MCELL4_EDGE_FIRST + STEM_EDGEX
  等 PA18 kit 本波前已落账，Lane B 列的 11 条阻断中 **7 条已消失**。
  全 lane 剩余真阻断收敛为 **四个具名债务池**（§3），全部不在本 lane 可编辑文件内
  （除 REUHADY/MCELL3_DIHX/_DOMAIN 三个本文件深件，均有归属 lane）。
- **编排者预期"MCELL4_GG→K4/K3_CC_WI(_ALT)→WIM 链多数可动"不成立**（§2 逐条）：
  MCELL4_GG 唯一引用 MCELL4_FULL_WEDGE，后者四重独立债（§3 池 C）；K4/K3 除
  BDXKHTW 链外还叠 CFFONNL 链两件。CFFONNL/BDXKHTW 相关"别碰"的指令执行无误，
  但按值级闭包这两个池**罩住了全部 11 个目标**。
- 本波交付 = **0 填 + 16 处原位 NEEDS 注记**（+89/−0，纯注释行，零删行）。
  下一波按 §5 断点地图施工即可，无需重跑本轮侦察。
- 附带发现：**MCELL2_DIHX_POS（不在 11 目标内）已从"卡 DIHV_EQ_DIH_Y 桥"降级为
  "纯装配"**（MCELL2_DIHX PA21:5906 + DIHV_EQ_0_PI_EQ_COPLANAR_ALT PA25:8830 均
  已真证）——本波试填 4 轮未收口按 2 次纪律回退，完整可粘贴处方在其原位 NEEDS
  注记 + §5.4，是池 C 最便宜的一格。

## 1. 填证清单

（空——0 填。MCELL2_DIHX_POS 试填已按纪律回退，见 §5.4。）

## 2. 复评三分类总表（本线最有价值的产出）

分类定义：**A = 现在可填**（值级闭包零 plain 债）；**B = 仍卡具名上游**（逐条
列名，附"需 X 先行"）；**C = 疑似假陈述**。行号为动手前 grep 实测（HEAD 基线）。

| # | 目标 | 行 | HOL (OXLZLEZ3.hl) | 类 | 仍卡（具名） | 需 X 先行 |
|---|---|---|---|---|---|---|
| 1 | `MCELL4_AZIM_LT_PI` | :3301 | 2576 | **B** | 池A：`MCELL4_FI`→`CFFONNL`→`pa18_ccCell_swap`(PA18:4590) | 关 pa18_ccCell_swap |
| 2 | `MCELL4_FULL_WEDGE` | :3348 | 2747 | **B** | 池A + 池C（`MCELL2/3_EDGE_FIRST`(PA18:5254/5294 GIANT) + `LEAF_RANK_REUHADY`→`REUHADY` + `MCELL2/3_DIHX_POS` + `SUM_SUBSET_SIMPLE` 自建） | 池C 四格 |
| 3 | `MCELL4_GG` | :3593 | 2926 | **B** | `MCELL4_FULL_WEDGE`（唯一引用） | = #2 |
| 4 | `CC_CELL_SUBSET_WEDGE` | :3619 | 2998 | **B** | 池B：`MCELL_IN_WEDGE`(:2399)←`BDXKHTW`(PA18:6873 GIANT)+`WEDGE_COMPLEMENT`(PA18:6902) | 关 BDXKHTW |
| 5 | `WEDGE_UNIQUE_CC_CELL` | :3631 | 3101 | **B** | #2 + 池D：`FUEIMOV_4`(PA18:5213) + `MCELL4_FI` | #2 + FUEIMOV_4 |
| 6 | `LEAF_RANK4_CHI_MSB` | :3642 | 3266 | **B** | `MCELL4_AZIM_LT_PI`（= #1） | 关 pa18_ccCell_swap |
| 7 | `LEAF_RANK4_CHI_MSB_ALT` | :3652 | 3308 | **B** | `LEAF_RANK4_CHI_MSB`（= #6） | 同 #6 |
| 8 | `CC_CELL_WEDGE_MATCH_UH` | :3662 | 3333 | **B** | `MCELL4_FI`（池A）+ `NOT_COPLANAR_AFF_3` 前向引用(本地复制 ~70 行) | 关 pa18_ccCell_swap |
| 9 | `K4_CC_WI_ALT` | :3674 | 3451 | **B** | #4（池B）+ #7、#8（池A） | 两链都关 |
| 10 | `K4_CC_WIM` | :3684 | 3521 | **B** | 同 #9（`MCELL4_REPARAM` 已标准三；`K4_CHI_MSB_POS` 已转真） | 同 #9 |
| 11 | `K3_CC_WI_ALT` | :3694 | 3620 | **B** | #4（池B）+ #10 + #5 | #4+#5+#10 |
| 12 | `K3_CC_WIM_ALT` | :3704 | 3665 | **B** | #4 + #9 + #5 | 同 #11 |

（相邻件 `MCELL4_DIHX_AZIM` :3311 另卡两座不在 import 闭包的桥：
`AZIM_LE_PI_EQ_DIHV`(LA5:7738)、`DIHV_EQ_DIH_Y_4PT`(LA38:1440 公开但模块不在
闭包)——维持 B，勿再盲试。）

### 2.1 相对 Lane B 地图的增量（哪些阻断消失了）

Lane B §3 的 11 条阻断中，以下 **已消失**（本波 grep + 全身体提取核实 PROVEN）：

- `cc_pe_exists`(PA18:1007)、`CC_PE_FACET_OF`、`cc_uh_exists`、`EL_CC_UH`、
  `JDHAWAY_0`、`JDWAWAY`（ca04533e）——池A 的 EL_CC_UH 臂全清；
- `K4_CHI_MSB_POS`(PA18:3319)——cc_pe_exists 落地后转真；
- `MCELL4_EDGE_FIRST`(PA18:6366, eb2c1387)、`STEM_EDGEX`、`ZWVCBMN`、
  `CC_CELL_NOT_NULLSET`、`CC_CELL4`、`SET_OF_LIST_CC_UH`、`U2_IN_CC_CELL`、
  `CC_CELL_IN_MCELL_SET`、`CC_CELL_EXTREME_CARD`、`chi_msb_swap_01/23`、
  `CC_KE_34`、`AJRIPQN_0`（04540067/6c37299c，现均已在主仓 HEAD）——
  WEDGE_UNIQUE_CC_CELL / CC_CELL_WEDGE_MATCH_UH 的 PA18 侧 kit 全部就位；
- `MCELL2_DIHX`(PA21:5906) 与 `DIHV_EQ_0_PI_EQ_COPLANAR_ALT`(PA25:8830)——
  MCELL2_DIHX_POS 降级纯装配（Lane B "卡 DIHV_EQ_DIH_Y 桥"过时）。

## 3. 四个具名债务池（剩余真阻断，全部有主）

### 池A · CFFONNL 链（唯一根 = `pa18_ccCell_swap` PA18:4590）
- 值级路径：`pa18_ccCell_swap`(plain 未证, A7 侦察判真阻塞, 估 80-200 行
  Skolem 交换性) → `CFFONNL`(PA18:4596, 证明体完整但消费上件) →
  `MCELL4_LEAF_S_LEAF`(PA25:2898 实际引用 CFFONNL) → `LEAF_RANK_ONTO` →
  `LEAF_IN_WEDGE_GE` → `MCELL4_FI_EL` → `MCELL4_FI`。
- 罩住：#1 #6 #7 #8 #9 #10（并经 #2 池C 拖 #3 #5 #11 #12）。
- PA25 内无绕行：`LEAF_RANK_ONTO` 需要 `el2/el3 ∈ s_leaf`，即 s_leaf 定义
  (:380) 的 ccKe 二择支——恰是"cc 对 0-1 撑边交换不敏感"内容本身。

### 池B · BDXKHTW 链
- `BDXKHTW`(PA18:6873, leaf_cell.hl:3984-4166, GIANT ~180 HOL 行) +
  `WEDGE_COMPLEMENT`(PA18:6902, ~40 行 azim_compl 逐点) →
  `MCELL_IN_WEDGE`(PA25:2399) → `CC_CELL_SUBSET_WEDGE` → 全部 K3/K4。
- WEDGE_COMPLEMENT 本身机械（Lane B §8 已给处方）但在 PA18，本 lane 不可改。

### 池C · MCELL4_FULL_WEDGE 装配（K3 侧总闸）
- `MCELL2_EDGE_FIRST`/`MCELL3_EDGE_FIRST`(PA18:5254/5294, leaf_cell.hl
  :3114-3374 GIANT ~260 HOL 行)——**最重一格**；
- `REUHADY`(PA25, REUHADY.hl lane 拥有) → `LEAF_RANK_REUHADY`；
- `MCELL3_DIHX`(:2608)/`MCELL3_DOMAIN`(:2623)（无 PA21 桥, 深域件）；
- `MCELL2_DIHX_POS`(:2452)——**纯装配, 本波试填未收口, 处方已给**（§5.4）；
- `SUM_SUBSET_SIMPLE` 全树缺失（HOL 通用件, 子集和 ≤ 全和, 自建一步）。

### 池D · FUEIMOV_4（PA18:5213）
- MXI_NOT_IN_V 链, Lane B §6 已侦察：~150-250 行, 建议独立 lane。

## 4. 剩余统计

| 口径 | 填前 | 填后 |
|---|---|---|
| 行首裸 `sorry`（证明体） | 82 | 82 |
| `:= sorry` def 桩（`ox3q1hP25`/`beta_bumpA_yP25` 等） | 2 | 2 |

（本波零新增零清偿；新增 89 行全部为 `--`/`/-!` 注释。diff = +89/−0，
`git diff` 删行实测 0；禁词 grep（sorry/admit/native_decide，含注释）= 0。）

## 5. 给下一波的断点地图

### 5.1 解锁顺序（按边际收益排序）

1. **关 `pa18_ccCell_swap`（池A 根，PA18:4590）**：一release 全线——
   MCELL4_FI 链转净后，#1→#6→#7 机械填（Lane B 草稿仍在
   `~/c17_backup/lane_snapshots/k3k4wim/drafts/PackingAuto25_with_draft_fills.lean.txt`，
   未编译，应用前先逐段 env-lean），#8 需另复制 NOT_COPLANAR_AFF_3 本地件
   ~70 行 + COPLANAR_IMP_NEGLIGIBLE 10 行（PA18:4534 同款）；
   #9/#10 随 #7/#8 就绪。**这一格回报最大，但它是 A7 判定的 Skolem 级硬骨头。**
2. **关 `BDXKHTW`（池B 根）**：专门 GIANT 波（leaf_cell.hl:3984-4166 移植）。
   关闭后 `MCELL_IN_WEDGE`→`CC_CELL_SUBSET_WEDGE` 机械（其余链全就绪），
   K3/K4 的 BDXKHTW 臂解除。注意 **K4 还卡池A 两件**，单关池B 不够。
3. **池C 四格**（MCELL2/3_EDGE_FIRST GIANT 波 / REUHADY 归 PA24 lane /
   MCELL3_DIHX 侦察 / MCELL2_DIHX_POS 纯装配）→ `MCELL4_FULL_WEDGE` →
   `MCELL4_GG` / `WEDGE_UNIQUE_CC_CELL`（还需池D FUEIMOV_4）→ K3 两件。
4. **下游提醒**：real_model 28 枚（e0d14810 侦察）的 e2e 下游正是本 11 目标
   （K3_CC_WIM_ALT/K4_CC_WIM/MCELL4_GG 是其新暴露源）——本 lane 清偿是
   real_model 链的前置。

### 5.2 依赖矩阵（目标 × 池）

```
            池A(ccCell_swap)  池B(BDXKHTW)  池C(FULL_WEDGE装配)  池D(FUEIMOV_4)
AZIM_LT_PI        ●
CHI_MSB(+ALT)     ●(经#1)
MATCH_UH          ●
FULL_WEDGE        ●            ●(经MCELL_IN_WEDGE? 否——见注)   ●
GG                ●                                              ●(经#2)
CC_CELL_SUBSET_W              ●
WEDGE_UNIQUE      ●                          ●                  ●
K4_CC_WI(_ALT)    ●            ●             ·                  ·
K4_CC_WIM         ●            ●             ·                  ·
K3_CC_WI(_ALT)    ●(经K4)      ●             ●                  ●
```
（注：FULL_WEDGE 自身只卡池A(经 MCELL4_FI)+池C；表中●=值级必经。）

### 5.3 本波新 tactic 情报（4 轮 MCELL2_DIHX_POS 试填实测）

- **PA19 不在 PA25 import 闭包**：`DIHV_LE_0`(PA19:491) 勿引——内联两行
  `simp only [dihV, Kepler.Geom.arcV]; exact Real.arccos_nonneg _` 即可。
- **`List.getD` 本版是 Option 链式实现**（`l[i]?.getD d`）：`hdV`/`elV` 换形
  （headD vs getD）**不能用 rfl/simpa-using-rfl**，用 `simp [hdV, elV]` 或
  先 `p25m_list4_eq ul hb.1` cases 成具体四元表再 simp。
- **`RIJRIED`(PA4:1224) 的结论是集合相等不是蕴含**：`edgeX V (mcell k V vl) = ∅`，
  从成员推 False 要 `rw [RIJRIED …] at he` + `Set.notMem_empty _ he`。
- **AffineSubspace ≤ 的成员传输**：`affineSpan_le.mpr` 产出 `≤`（非函数），
  用 `SetLike.le_def.mp (affineSpan_le.mpr hsp) hmem`（文件 :8906 有先例）。
- `MCELL2_DIHX`(PA21) 的非零测前提要 `¬ nullSet X`（不是 ¬nullSet (mcell2 …)），
  需 `hX` 捡形。

### 5.4 MCELL2_DIHX_POS 试填处方（未收口部分，粘贴级）

4 轮失败点逐个已修，剩余卡点集中在两处（最后日志 /tmp/p25_iter4.log，
快照 build_final.log 为终态非该轮）：
1. `obtain ⟨a,b,c,d, rfl⟩ : ∃ a b c d, ul = [a,b,c,d]`（经 p25m_list4_eq）后
   concrete-list simp 路线（hp0/hp1 `by simp [hdV, elV]`）——此步在本轮未
   跑到（前面错误级联），下一波从这里起步；
2. `SetLike.le_def.mp` 应用形状（:8906 idiom 照抄）。
完整骨架文本已从工作文件撤下，处方全文在其原位 NEEDS 注记（:2452 区域）。

## 6. 验证记录

- 迭代自查：`lake env lean Kepler/Text/PackingAuto25.lean`（双格式 grep）：
  最终态 **EXIT=0，error=0**（/tmp/p25_final_env.log）。
- 终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto25`，锁内自然退出：**EXIT=0，
  `Build completed successfully (8714 jobs)`，error=0**
  （build_final.log 已随快照存档）。
- `git diff`：+89/−0；删行=0；新增行禁词（sorry/admit/native_decide，含注释）=0。
- 交付副本与工作文件 MD5 一致（MD5SUMS）。

## 7. 教训（给编排者）

- **试填-回退的补偿**：MCELL2_DIHX_POS 花了 4 轮编译（~25 min）。教训：
  "全输入已证"≠"装配 15 分钟"——set-of/membership 运输在 v4.32.2 上的
  Option-getD 与 SetLike 语义坑比预期多。下一波该件预算应按 1-2 h 计。
- **编排者预期校准**：给 lane 派"预期多数可动"前，先跑一遍 Lane B 的
  value-audit 工具对最新树（本波证明：预期与地图差了一整层 PA18 kit 落账 +
  一个 CFFONNL 残根）。valueaudit2.lean（k3k4wim/drafts/）可直接复用。
