# Lane AJ 交付 — ykit8（y-kit 收官波：checkpoint 3 Dih2k + ncard vPrime 下半）2026-10-23

## 0. 闭合结论

**件 2（ncard vPrime 下半，真单圈性）全链闭合；件 1（checkpoint 3 · Dih2k）
闭合至 HasOrders-edge/node 与全部轨道簿记，HasOrders-face/合取二-swap 侧/
帽石四件纯簿记残差诚实止步（NEEDS 逐条精确记账，无新几何）。**

新增 **1153 行（+1153/−0 纯追加；文件尾 `end` 行原样重加）、30 枚 private yk8_*
定理**，追加于 §9j（0-4 小节）。e2e 恒 4（本波全 private 零消费）。
两克隆（主仓/工作区）动手前 md5 一致（ff25aef1…），交付后工作区 d191ba1c…。

## 1. 填证清单（按文件内顺序，yk8_* 全 private）

### §9j.0 σ-循环理论五件（LpSemantics A1/A2/A3/A5-pre/A5 的 TameLp 孪生）
| 件 | 证法摘要 |
|---|---|
| yk8_monoAzimSigma | 逐字镜像 lpMonoAzimSigma：sum2 分解 + 三补角 + SIGMA_FAN 极小性矛盾。 |
| yk8_sigmaIterInject | mono_sigma_fan 迭代化（image_power_map_points 保持邻集）。 |
| yk8_sigmaFirstReturn | 鸽笼（有限邻集）+ 迭代单射消位移 + Nat.find 取极小。 |
| yk8_sigmaCycleDistinct | 首回极小性 + 迭代单射（位移消去）。 |
| yk8_sigmaOrbitCovers | 两案例矛盾（环回 θ(k−1) 与空隙 max{j}），azim 单调 + θ-单射 + 补角算术。 |

### §9j.1 单圈性 + ncard vPrime 下半（件 2 主体）
| 件 | 证法摘要 |
|---|---|
| yk8_node_iterate | nodeMap 迭代显式形（保持首分量、沿 σ 递推；ConformingAuto1 private 墙外副本）。 |
| yk8_mem_node_of_fst | 同首分量 dart1 dart 必在 node-轨道（经 yk8_sigmaOrbitCovers）。 |
| yk8_face_fst_inj | **单圈性 fst 侧** = SRPRNPL 的 Simple（f ∩ node-轨道(d) = {d}）+ 覆盖件。 |
| yk8_face_snd_inj | snd 侧：faceMap 像（同 snd w）经 fst 单射相等 + ext σ 右逆（yk7_finite_surjOf_inj + Function.invFun_eq）。 |
| yk8_fst_ne_snd | 面 dart 非对角（faceMap d 与 d 同 fst ⟹ faceMap d = d ⟹ orbit = {d} ⟹ ncard = 1 矛盾）。 |
| yk8_faceMap_val | faceMap 值形状（dart1 上 (e.2, σ⁻¹_{e.2} e.1)）。 |
| yk8_symm_snd | faceMap-逆在面轨道内且第二分量 = 原 dart 第一分量。 |
| yk8_face_inter_swap | **f ∩ swap″f = ∅**（前驱 snd 夹 + faceMap² y = y ⟹ 轨道 = {y, swap y} ⟹ ncard ≤ 2 矛盾）。 |
| yk8_ncard_f_le_vPrime | ncard f ≤ ncard vPrime（Set.InjOn.ncard_image + fst″f ⊆ vPrime）。 |
| yk8_ncard_vPrime_eq | **ncard vPrime = ncard f**（AE 上半 yk6_ncard_vPrime_le 拼接，LOFA_IMP_CARD_FF_V_EQ 内容）。 |
| yk8_four_le_ncard_vPrime | **4 ≤ ncard vPrime**（4 ≤ ncard f 传递；tau4/5/6 章 dartsK k∈{4,5,6} 供给）。 |

### §9j.2 checkpoint 3 前置
| 件 | 证法摘要 |
|---|---|
| yk8_setOfEdge_ePrime_two | **|N′(v)| = 2**：N′(v) = {succ_v, pred_v}（fst/snd 单射各取唯一 dart；succ ≠ pred 经 f ∩ swap″f = ∅）。 |
| yk8_sigmaPrime_swap | **σ′ 在面顶点对合**：σ′u ≠ u 且 σ′(σ′u) = u（SIGMA_FAN + 二元素集枚举 + mono_sigma_fan）。 |
| yk8_swap_image_ncard | ncard(swap″f) = ncard f（swap InjOn）。 |
| yk8_dart1_ePrime_ncard | **dart1′ 基数 = 2k**（f ⊔ swap″f 不交并；encard_union_eq + toNat_add）。 |
| yk8_Hdarts_card | H′.darts.card = 2k（Finset 层，Set.ncard_coe_finset）。 |

### §9j.3 轨道结构（D1）
| 件 | 证法摘要 |
|---|---|
| yk8_invFun_eq_sigmaPrime | N′ 上 invFun-ext(σ′) 的显式值 = σ′（σ′ 二元交换 + yk7_invFun_eq_of_apply 值形式）。 |
| yk8_HfaceMap_val / yk8_HnodeMap_val | 受限 face/node Map 值形（dart1′ 上）。 |
| yk8_nodePrime_image_swap | **n′″f = swap″f**（⊆ 前驱值 σFan d.2 = (symm d).1 经 invFun 右逆 + mono_sigma_fan；⊇ 后继值 n′(f′y) = swap y 经右逆于 N′）。 |

### §9j.4 收口（部分）
| 件 | 证法摘要 |
|---|---|
| yk8_symm_fst_eq | **前驱第一分量 = σ′ 后继**：(symm y).1 = σFan y.1 y.2（invFun-ext 值形式 + σ′ 对合 + mono_sigma_fan 夹逼）。 |
| yk8_comm_swap | **交换关系**：faceMap′(swap y) = swap(faceMap′⁻¹ y)（LHS 值 = (y.1, σFan y.1 y.2) = RHS 经 hsy2 + symm_fst_eq）。 |

## 2. 剩余 sorry
定理证明 sorry：4 → 4（perimeter + tau4/5/6 原位未动）。新增禁词 0
（机检 grep -ciE "sorry|admit|native_decide" 对 +1153 行 = 0）。

## 3. 三分类统计
- 机械已填：30 件全部自身完全证明（零新增禁词桩）。
- 卡残差（具名，全部为 9j.0-9j.3 已证件的纯簿记拼装、无新几何，NEEDS 原位记账）：
  ①HasOrders edge 2（yk2_edgeMap_involutive + 非平凡对角排除）；
  ②HasOrders node 2（yk8_HnodeMap_val ×2 + yk8_sigmaPrime_swap.2）；
  ③orbit′(swap b) = swap″f（f′-不变性 f′(swap y) = swap(faceMap′⁻¹ y)，后者
    = swap(symm y) 即 yk8_comm_swap + preimage 唯一性 faceMap′⁻¹ y = symm y）；
  ④HasOrders face k 与合取二-swap 侧与帽石（经 ③ + orbitMap_pow_inj 于
    ncard(orbit′ b) = k）。
- 疑似假陈述：0。

## 4. 装配波交接清单（tau4/5/6 终装配波）
- **件 2 交付形态**：装配处给 (hfan : LpFan ⇒ FAN 0) + (hconf : conformingFan——
  经 fully_surrounded_imp_conforming 桥，该桥本身未移植、属 wdart/conforming 章)
  + hV.Finite + hb + hf + hk/hk4 即得 `yk8_four_le_ncard_vPrime … : 4 ≤ ncard vPrime`
  与等式 `yk8_ncard_vPrime_eq`（≤ 6 侧 AE 的 yk6_ncard_vPrime_le 已备——
  注意其上界是 ncard f，ncard f ≤ 6 需装配侧另给）。
- **件 1 交付形态**：Dih2k 帽石差 ④ 的四件纯簿记（~120 行，NEEDS 逐条）；
  已就绪面：card = 2k、f ∩ swap″f = ∅、|N′(v)| = 2、σ′ 对合、n′″f = swap″f、
  前驱值、交换关系、checkpoint 1（FAN 继承）+ checkpoint 2（FF = 受限轨道，
  AG 波 yk7_FF_eq_faceOrbit）。
- **conformingFan 缺口**：SRPRNPL 消费 conformingFan；装配上下文 LpFan 只有
  FullySurrounded——fully_surrounded_imp_conforming 的移植是装配波前置
  （HOL Conforming 章，Lane V 施工图已记）。

## 5. 给下一波的地图笔记（踩雷沉淀）
1. **LpSemantics import TameLp**（方向相反不可引）——σ-循环理论孪生必须本地
   重证；去重路径：若未来下沉 Fan.lean，yk8_sigma* 五件与 lpSigma* 五件同步收敛删除。
2. ▸-rewrite 在“expected-type 已知且等式一侧逐字出现”时才可靠；复合项（V′/E′
   含 f）上的 ▸/rw 会毒化 motive——一律经 hiff'-逐点-Iff 或 have-先定型。
3. `(hf ▸ (mem_orbitMap_self _ _))` 型 mvar-▸ 必败：先 `have h0 : 显式类型 := mem_orbitMap_self _ _` 再 ▸，或 mem_orbitMap_self 全参显式。
4. `@Hypermap.nodeMap … ^ 2` 不加括号时 ^ 绑定到最后一个实参——Perm-pow 必须
   `((@Hypermap.nodeMap …) ^ 2)`。
5. Set.ncard 不交并：走 encard（Set.Finite.cast_ncard_eq + Set.encard_union_eq +
   ENat.toNat_add）；cast_ncard_eq 的 rw 方向 = ncard → encard。
6. mono_sigma_fan 的 heq-arg = σFan v u = σFan v w（u/w 由 hu/hw-memberships 固定）。
7. 本 toolchain：Set.mem_image 无 .mp/.mpr（用 simp only [Set.mem_image] 或匿名
   构造器）；Set.mem_inter 是双前提蕴含；Set.mem_singleton_iff 方向 = a = b；
   Function.iterate_succ_apply' 参数序 (f) (n) (x)。

## 6. 验证状态
- 迭代自查：lake env lean 共 60 轮（r1-r59），终态 **0 error**（/tmp/yk8_r59.log）。
- 收笔终查（闸门同款）：source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.TameLp → **EXIT=0，自然退出，0 error，
  "Build completed successfully (8747 jobs)"**（/tmp/yk8_finalbuild.log）。
- 禁词机检：+1153 行 grep -ciE "sorry|admit|native_decide" = 0。
- diff：对基线 ff25aef1（/tmp/origTameLp_aj.lean）+1153/−0 纯追加。
- md5：交付副本 d191ba1ccb0bf5b3987768f9fec4b3a8（= 工作区，见 MD5SUMS）。
