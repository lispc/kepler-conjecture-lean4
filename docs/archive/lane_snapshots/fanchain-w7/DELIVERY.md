# DELIVERY — fanchain-w7（W7 车道：S9 + S10，fan 连续链 LA9 侧收口）

日期：2026-10-28。基线 HEAD = **c51f4c76**（续188，W6 落库后）；主仓 tracked 零改动。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `kit-fw7.diff` | diffgen a/b 双头（`a/diffgen/a/lean/Kepler/Text/LocalAuto9.lean` = HEAD c51f4c76 blob f0a3d2ff…；`b/…` = 套用后全文 blob 837d5da8…）；+106/−6，3 hunks |
| `Evidence.md` | EV32、探针日志、证明路线、API 陷阱 9 条、冻结与卫生核 |
| `DELIVERY.md` | 本文 |

## 2. 落地内容（LocalAuto9.lean，LA9 侧 S2–S10 全部真证）

- **S9 `CHANGE_SUM_TAU_FUN_p9`**（HOL HDPLYGY.hl:370–401）：`F_SY` 上的 `setSum`
  按 `INJ_B_SY_p9` 再指标到 `Finset.Icc 1 s.k_sy`。路线 = HOL 原路（setSum 解包 →
  福集 image 等长桥 `himg` → `Finset.sum_image`）。**标准三**。
- **S10 `CONTINUOUS_ON_TAU_FUN_p9`**（HOL :1771–1802）：`tauFun_p9` 在 `B_SY1_p9` 上
  连续。路线 = HOL 原路装配（`ContinuousOn.sub` + 两项各 `CONTINUOUS_ON_SAME_DOMAIN_p9`：
  项一 S8 + S9 对接（`.symm`），项二常值 + `CARD_F_SY_EQ`）。**标准三**——
  S8（W6）施工中途落库（c51f4c76），工单预期「仅继承 S8 的 sorryAx」实际**零继承**。
- 新增 private 服务件 2 件（`fw7_dart_eq`、`fw7_bijon`，紧邻 S9 前）+ S9/S10 两处
  docstring DISCHARGES 注记（纯注释）。G4 胶合（setSum↔Finset.sum 互换 + sum_image）
  按工单**并入 S9 体**，未单立件。
- 复用 W6 的 `fw6_fin_inj`（Fin 形行单射）喂 `CARD_F_SY_EQ`——初稿同型 `fw7_finj`
  已删，零重复。LA9 侧 S2–S10 至此 **9/9 真证**（S1 在 LA11，SF-92 空洞，链不依赖）。

## 3. EV32（完成判据，工单 §3 W7 行）

- 整文件 standalone 编译 RC=0（3450 行，oleans 热）；`#print axioms` 两件全名均为
  `[propext, choice, Quot.sound]`；归因探针 pA/pB（根 = 两件）叶状态与 recon pC/pD 一致
  （TOTAL 251/252，SORRIED 1 = 自身，AXIOMS 0）；落库后预期两根 SORRIED 归零、TOTAL 不变。
- GATE_ROOTS 建议：波内 = `Kepler.Text.LocalAuto9`；本波未跑 LocalConcl 全闸
  （两件为叶、零消费者，锥刻度变化为 0，编排者落库后全闸自证）。

## 4. 诚实边界

- **「落库后出清」是推断**：由 EV32 公理面 + 整文件 RC=0 + replay 字节一致支撑；
  lake 禁用无法现场重建 olean，最终以编排者重建后复跑 att 探针为准。
- **S9 的 `himg` 桥绕过了仓内 `p9_setSum_reindex`**（其在 Section 2 区、S9 之前不可
  见，Evidence §3.1）：SUM_IMAGE 以 `Finset.sum_image` 内联——语义同一（SUM_EQ_GENERAL
  形），非保真性缺口；若编排者希望形态统一，可另立小波把 p9_setSum_congr/reindex
  两件上移到 CONTINUOUS_ON_SAME_DOMAIN_p9 邻域（非本车道权限，未动）。
- **fw7_dart_eq 与 fw34_edge_rows 有约 6 行同法展开的形似**（ℕ 行 ↔ Fin 渲染）：
  未直接复用是因为 h1/h2 分量方程的证明项匹配需要自控 anon-constructor 证据
  （Evidence §3.6）；两件并存，合并波可择一（删除建议记在这里，不在 diff 里动）。
- 本 kit 未动 S1（LA11，SF-92 候选）、S12（bodyClosed，SF-89 已修陈述仍 sorry——
  归 SF-89 车道）、S13/S14（非关键路径）。全文件剩余 8 处 sorry 均为 HEAD 既有。

## 5. 缺口定尺（剩余链上缺口 = W8 一波）

链图 S1–S14 中本战役关键路径已全部真证（S2–S10），W8 剩 LA23 侧桥 + 终点件
（Est 60–100 行，见 §6）。

## 6. 给 W8 的接口说明（S10 → LA23 `continuousOn_tauFun_p23` 的 G2/G3 桥）

**S10 落地陈述（冻结）**：
```lean
theorem CONTINUOUS_ON_TAU_FUN_p9 (s : StableSyP9) {m : ℕ} (hm : StableSysHyp_p9 s m) :
    ContinuousOn (fun l : FinVec m 3 => tauFun_p9 (V_SY_p4 (vecmatsV3_p4 l))
        (E_SY_p4 (vecmatsV3_p4 l)) (F_SY_p4 (vecmatsV3_p4 l)))
      (B_SY1_p9 m s.a_sy s.b_sy)
```
LA23 现状：`continuousOn_tauFun_p23 {m} (aR bR : Fin m → Fin m → ℝ)` 仍为**未修复强
形式**（LA23:1173，docstring "Sorry 1/2"）；SF-91 三条款修复（`hm : 2 < m`、
`h2 : ∀ i j : Fin m, i ≠ j → 2 ≤ aR i j`、`hstab : ∀ i, bR i (finNext i) ≤ cstab_p4`）
**尚未落库**（W0 波遗留）。W8 需要的桥，按依赖序：

1. **G3a（rhoFun 孪生，Est 1–3 行）**：LA1 `rhoFun` ≡ LA9 `rhoFun_p9`
   （两体同为 `1 + (1/(2*h0-2))*(1/π)*sol0*(y-2)`，预期 `rfl`/simp 直通）。
2. **G2（azimInFan 渲染桥，Est 20–40 行）**：
   `azimInFan (u,v) E = azimInFan_p2 (u,v) E`。两 def 的 if 卫语句同为
   `1 < ncard`（`ee` ≡ `EE_p2` 走 defeq，先核——LA1:90 `ee v S := {w | {v,w} ∈ S}`）：
   负支两侧同为 `2π` 定义性；正支需 `sigmaFan 0 univ E u v = azimCycle_p2 (EE_p2 u E) 0 u v`
   —— 即 **AZIM_CYCLE_EQ_SIGMA_FAN_ALT**（LA2，已证；需 `FAN 0 V E` + setOfEdge 成员，
   同 fw34 的 `properties_of_setOfEdge_fan` 路线）。在链上取 `V/E/F := V_SY_p4/E_SY_p4/
   F_SY_p4 (vecmatsV3_p4 l)`、fan 条款来自 `B_SY1` 的 `convexLocalFan_p4` 分支。
3. **G3（tauFun 孪生，Est 10–20 行）**：`tauFun V E F = tauFun_p9 V E F`——
   `setSum` 同余（p9_setSum_congr 同法，p23 侧需自derivé 一份或上移）+ G3a + G2 +
   常数项逐字同。
4. **G1′（表平移集合桥，Est 30–60 行）**：对 `aR := fun p q => s.a_sy (p.val+1) (q.val+1)`
   （bR 同）：
   `B_SY1_p9 m s.a_sy s.b_sy = B_SY1_p4 aR bR`。
   分量：ballAnnulus 同；CONDITION1 的 ℕ 行对 ↔ Fin v 对（`fw6_row_fin`：
   `rowV3_p9 l (p+1) = vecmatsV3_p4 l p`）；CONDITION2 两侧同为
   `convexLocalFan_p4`；`B_SY1_p4` 的 image 形走 matvec 往返（`MATVEC_VECMATS_ID`
   孪生）。**勿走 `liftAB_p11`**——SF-92 空洞（fanchain-w2：周期条款全域 + 补零 ⇒ ⊥）。
5. **记录方向（关键约束，需编排者裁定）**：S10 的消费需要 `s : StableSyP9` 证据；
   其 `prop : stableSystem_p9 …` 含完整 `constraintSystem_p9`（3≤k≤6/J-边/周期性等）
   —— **SF-91 极小三条款（h2/hstab）不足以构造记录**。两条通路：
   - **（推荐）保守全稳定前提**（recon FIDELITY §A 已备）：SF-91 采用
     全 `stableSystem_p23` 前提，消费者经 `IS_SCS_STABLE_SYSTEM_p23`（LA23:762，已证）
     喂入；W8 桥 = `stableSystem_p23 → stableSystem_p9` 的条款平移（两形条款同构、
     仅索引容器异，FIDELITY §D）+ 记录构造，Est 60–100 行；
   - 三条款极小形：需在裸 Fin 表上重放 S2–S10 全链（≥400 行，不可控，不推荐）。
   旁注：`hstab` 不进 tauFun 连续性链（只进 bodyClosed）——与 FIDELITY §A 的极小性
   分析一致；S10 链实际消费的稳定内容 = {k=m, f=后继, 2<m, 对称, mod 周期, 2≤a(i,j)
   distinct}（fw2_row_inj 所用），全部由记录条款供给。
6. **消费地形**：LA24 三 CASE 的 CASE_4/5/6 债面各含 `continuousOn_tauFun_p23` 一根
  （recon probe pA/pB）；W8 落地后 CASE_4/5/6 零编辑升标准三，全锥 SORRIED −1
  （终点件一根；bodyClosed 另属 SF-89 车道）。

## 7. 预算实账

- lean 进程 11 发（p1 探针 ×8 迭代、ev32 整文件、pA/pB 归因），串行 + nice -n 19 +
  script pty 日志（/tmp/fanw7/*.log）。关键时长：整文件 ev32 ~40 s，归因探针各 ~30 s。
- 车道调用合计 ≈ 37 发（预算 ≤110）；墙钟 ≈ 55 min（预算 ≤2h）；中途简报阈值 55 未触发。
- scratch /tmp/fanw7/（自建）；禁写目录未触；主仓 tracked 零改动
  （`git status --porcelain` = 0 收尾核过）。
