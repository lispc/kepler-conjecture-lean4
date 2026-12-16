# Lane FCHKUGT-W5 交付报告 — FCHKUGT 本体四分支装配原位真证（全链收官）

日期：2026-10-23　基线：`5b1b1e7b`（5b1b1e7b25ea43904d514de33762c120801f04bf，树净）
施工文件：`Kepler/Text/PackingAuto18.lean`（唯一 tracked 改动文件）

## 1. 结果一句话

`FCHKUGT`（PA18 :7432 桩，HOL leaf_cell.hl:3432-3528 cc_A0 单射性）
**原位真证完成，FCHKUGT 全链 W1-W5 收官**：hA 冻结前提经 ccA0 定义展开
即锥集相等改写（全证明钥匙）→ GBEWYFX 茎不退化（u0 ≠ u1）→ ZASUVOR
供交换叶 → CFFONNL 二择（TAUT 反证形：cell 同 ⇒ 左支；cell 异 ⇒
STEM_EDGEX[叶2] + NUNRRDS_0[叶2]（ccA0 经 hA 改写）喂 CFFONNL 得右支）
→ CC_KE_34 分支 → **case k=3**：二择两支各配 FUEIMOV_3（茎集相等
{u0,u1}={u0,u1}/{u1,u0}，经 EL_CC_UH 搬运 + hpair 交换），列表相等
getD-2 读出 u2' = u2；**case k=4（反证 u2 ≠ u2'）**：支 c 配 FUEIMOV_4
同茎，LIST_OF_CC_UH 对位读出 u0 = u1 与第 1 步矛盾；支 d 配 FUEIMOV_4
交换茎（ZASUVOR 叶 + stem 三件 sV/sU/sW 经 STEM_OF_LEAF + hpair），
对位读出 **u2 = (ccUh V [u0,u1,u2']).getD 3 0** → CC_CELL_NOT_COPLANAR_EXTREME
（pp := u2 走 getD-3 方程支，ccKe=4 经 if_neg）给
¬Coplanar {u0,u1,u2',u2}，而 u2' ∈ affGt {u0,u1} {u2'}（X_IN_AFF_GT_X）
= affGt {u0,u1} {u2}（hA 改写）⊆ affineSpan {u0,u1,u2}
（AFF_GT_SUBSET_AFFINE_HULL）⇒ Coplanar，矛盾。∎

微件三件（private `pa18w5_` 前缀，本地复制不引公版）：
- `pa18w5_affsign_mem_affSpan`（Affsign → affineSpan ℝ (s∪t) 运输，
  同文件 pa18w3 版逐字副本——pa18w3/w4 私件与公版 AFF_GT_SUBSET_AFFINE_HULL
  均在消费点之后，前向不可用）；
- `pa18w5_AFF_GT_SUBSET_AFFINE_HULL`（HOL Collect_geom 件本地复制）；
- `pa18w5_X_IN_AFF_GT_X`（LocalAuto5:7702 本地复制——LocalAuto5 无人
  import 不在闭包；hS 有限性前提由 Lean Affsign 编码要求）。
- BARV×2 微件（DEP_MAP 的 `BARV_SUBSET`/`BARV_IMP_HD_IN_SET_OF_LIST`，
  DEP_MAP 备注用途 = MXI_NOT_IN_V）已由 W2 在 MXI kit 落地时消费完毕，
  本体七步无需 BARV 微件，本波零新增 BARV 复制——与任务书"3 微件"口径
  一致（第三项即 BARV×2，已无债）。

**零 sorry、零新增前提、陈述逐字冻结**；private 微件三件自身全真证。

## 2. 验收实测

- 构建（闸门同款，锁内串行，排队自愈未手工清锁）：
  `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.PackingAuto18`
  → **EXIT=0**，`Build completed successfully (8707 jobs)`，error grep
  （双格式 `(^|[ :])error`）= **0**。日志存本目录 `BUILD_LOG.txt`。
- 公理审计（构建后 `lake env lean` 探针，实录存 `AXIOMS.txt`）：
  `'Kepler.Text.FCHKUGT' depends on axioms: [propext, Classical.choice, Quot.sound]`
  **= 标准三，无 sorryAx**。
- **p25_leaf_azim_inj 零编辑旁证**：PA25 全文零编辑，重建
  `lake build Kepler.Text.PackingAuto25` → **EXIT=0**（8718 jobs，0 error，
  PA25.olean 按新 PA18 重编）。`p25_leaf_azim_inj` 为 **private**（PA25:1970），
  外部 `#print axioms` = Unknown constant（playbook 规则⑤已知口径）；
  改审计其公开消费者 **`LEAF_RANKING_LEMMA`**（PA25:1997，证明体 ：2009
  直接消费 p25_leaf_azim_inj，:1987 消费 FCHKUGT）：
  `'Kepler.Text.LEAF_RANKING_LEMMA' depends on axioms: [propext, Classical.choice, Quot.sound]`
  ——标准三覆盖整棵消费子树 ⇒ **p25_leaf_azim_inj 与 FCHKUGT 链经零编辑
  自动转净**（scout 预告的"零编辑转净"实测成立）。
- diff 统计（`diff /tmp 备份 vs 新文件`，非 git）：**+210 / −2**；
  被删 2 行 = `-- NEEDS (GIANT): leaf_cell.hl:3432-3528 cc_A0 injectivity.`
  （纯注释行）+ `  sorry`（bare 桩行）——均为白名单可删行；
  FCHKUGT 陈述三行（:7432-7434）以 `grep -cF` 逐字节核对**原样在位**；
  新增 210 行 grep `sorry|admit|native_decide` = **0 命中**（注释也算）。
- 文件级 bare sorry 计数：**15 → 14**（符合任务书预期；剩余 14 枚全部
  在本 lane 范围外未动，见 §3 地图）。
- env-lean 迭代实录：第 1 轮 1 error（`Insert V3 ?m` typeclass 卡死——
  hset 语句裸集字面量缺 `: Set V3` ascription），修 3 处后第 2 轮
  EXIT=0，随后 lake build 终验一次通过。
- 施工前备份：`/tmp/origPackingAuto18.lean`（pristine 5b1b1e7b 版）；
  快照副本与工作区文件 `cmp` 逐字节一致，终验即最终态。

## 3. 三分类清单与剩余债地图

| 类别 | 数量 | 明细 |
|---|---|---|
| 机械已填 | 1 | `FCHKUGT`（本体桩，真证，见 §1） |
| 卡桥→显式 Prop 前提槽 | 0 | 本波目标只此一枚且未卡桥，无需降级槽 |
| 疑似假陈述→SF 通道 | 0 | FCHKUGT 陈述与 HOL :3432-3528 逐字同义（scout §1.2 已核 5/5），未发现移植失真 |

剩余 14 枚 bare sorry（行号 = 本快照文件，全部 lane 外未动）：
1589 `arc_derivative` / 1597 `arc_derivative2` / 1604 `arc_length2_increasing` /
1611 `arc_length1_increasing` / 1618 `YSSKQOY`（arclength 数值族）；
2095 `WEDGE_GE_ALMOST_DISJOINT`；2253 `PERMUTE_BARV3`；3189 `MCELL_EDGE_FIRST`
（BG lane 施工区）；4038 `AFFINE_DEPENDENT_EXPLICIT_4`；
7844 `IN_CONV0_IMP_AZIM_PI_ALT` / 7856 `AZIM_SPLIT_POINT` /
7862 `CLOSED_WEDGE_LT_PI` / 7868 `CLOSED_WEDGE_EQ_PI` / 7873 `CLOSED_WEDGE`
（wedge/azim 族）。

## 4. FCHKUGT 全链 W1-W5 收官总结

| 波 | 内容 | commit | 本波验证 |
|---|---|---|---|
| W1 | FUEIMOV_K + MCELL4_EXTREME_POINT（AJRIPQN 接线，标准三） | `365467c0` | 闸 PASS |
| W2 | MXI kit 三件（MXI_NOT_IN_V / MCELL_V_INTER_EXTREME / MCELL_EXTREME_DIFF_V，三件标准三） | `60753fd6` | 闸 PASS |
| W3 | FUEIMOV_4（茎对二择 + chi_msb_swap_23/01 符号排除，标准三；17→16） | `ef96e0eb` | 闸 PASS |
| W4 | FUEIMOV_3（ke=3 引子 + 剥层 + 茎对二择，标准三；16→15） | `fff95dbc` | 闸 PASS |
| **W5** | **FCHKUGT 本体四分支装配 + 微件三件（标准三；15→14）** | **本快照，待编排者落库** | 8707 jobs EXIT=0 |

下游收益（scout §3 预告全部兑现）：
- PA25 `p25_leaf_azim_inj` / `LEAF_RANKING_LEMMA` **零编辑转净**（§2 实测）；
- `REUHADY`（PA25:1797）azim≠0 wedge-二择支解锁，LEAF_RANK_REUHADY 债面
  收窄至 REUHADY1（PA24）+ EWYBJUA（池 B W6）两具名外部锚；
- PA25 `WEDGE_UNIQUE_CC_CELL`（:4377 一带）三重债之一（FUEIMOV_4）已由 W3
  解锁；`CC_3_AZIM_LT_PI_COPLANAR`（PA25 现 sorry）可入重填队列。

## 5. 给下一波的上下文笔记

- **裸集字面量 ascription 雷区（本波实录）**：`have hst : {a, b} = {c, d} := by …`
  在陈述位无期望类型钉住时 elaborator 报
  `typeclass instance problem is stuck: Insert V3 ?m`——一律写
  `({a, b} : Set V3) = ({c, d} : Set V3)`。同文件 hset/hpair 先例均有 ascription。
- **getD-读出免 injection**：列表相等抽分量统一走
  `congrArg (fun L : List V3 => L.getD k 0) h` + `exact`（getD 字面归约
  defeq 透传，pa18_getD3_k 已证 rfl 背书）——完全绕开 `injection … with _ h`
  在"相等头"（如 `[u0,…] = [u0,…]` 产生 u0 = u0 分量）上 with-绑定歧义。
- **同名对不同序的 apply 参数序**：STEM_EDGEX/NUNRRDS_0/ZASUVOR/EL_CC_UH
  /GBEWYFX 是 (hp)(hs)，LIST_OF_CC_UH/CC_CELL_IN_MCELL_SET/FUEIMOV_3/4 是
  (hs)(hp)——混用时逐条对陈述核（本波照抄 W4 记法无踩坑）。
- **STEM_OF_LEAF + pa18_getD3_k 显式喂参**：茎改写里
  `rw [pa18_getD3_0 u0 u1 u2', pa18_getD3_0 u0 u1 u2, …]` 显式喂参避免
  rw 首匹配实例化吞掉第二实例（茎 {u0,u1}={u0,u1} 两侧列表不同）。
- **CFFONNL 消费形**：he 前提（getD 形 edgeX 集合）经
  "hset 集相等 + rw [← hset] at h0" 搬运最稳；`rw [← f0]` 反向改写会
  殃及 goal 里其它 u0 出现点（ccCell V [u0,u1,u2'] 内），勿用。
- FCHKUGT 尾后紧邻的 AZIM_BASE_SHIFT_LE / WEDGE_GE_SPLIT（:7645 起，
  已真证）不受本波影响；PA18 头部 :83/:132 文件头注记的 leaf-cell 链
  "giants stay sorry" 记账已过时，可由编排者统一刷新（FCHKUGT 已真证，
  剩债 = arclength 族 / MCELL_EDGE_FIRST / wedge 族 / PERMUTE_BARV3 等，
  见 §3）。
