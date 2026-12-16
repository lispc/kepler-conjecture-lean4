# Lane AQ 交付 — ykit9（9j.4 四件簿记残差收官：HasOrders×3 + orbit-swap + 合取二 + Dih2k 帽石）2026-10-23

## 0. 闭合结论

**AJ 的 9j.4 块尾 NEEDS 四件残差逐条消账完毕，checkpoint 3 · Dih2k 帽石
`@Dih2k (V3×V3) (fun a b => instDecidableEqProd a b)
(hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard` 本波闭合。**
checkpoint 3（Dih2k 主件）至此**全链闭合**（card = 2k + 合取二 + HasOrders
face k / edge 2 / node 2 五合取齐）。

新增 **470 行（+470/−0 纯追加；`end` 行原样重加文件尾）、12 枚 private yk9_***
，追加于 §9k 区块（AJ 的 9j.4 NEEDS 注记按纯追加纪律保留原位——其内容已被
§9k 逐条实现，合并波可酌情回收该注释块）。e2e 恒 4（本波全 private 零消费）。
动手前 md5 核对一致（d191ba1c…，9125 行 = ykit8 态），交付 9595 行。

## 1. 填证清单（§9k，yk9_* 全 private，按依赖序）

| 件 | 证法摘要 |
|---|---|
| yk9_base_ctx | 基 dart 落位四合取：b ∈ dart1′、(b.1,b.2) ∈ f、b.1 ∈ vPrime、b.2 ∈ 受限邻集（AJ 的 hbb-推导打包）。 |
| yk9_dart1_ctx | 任意受限 dart 两端落位：d ∈ dart1′ → d.1 ∈ vPrime ∧ d.2 ∈ setOfEdge d.1 V′ E′（第一支 dart1′⊆dart1 两端落位直取；第二支 swap-分支经 yk2_face_snd_mem_vPrime）。 |
| yk9_edge_hasOrders | **NEEDS①**：HasOrders e′ 2 = e′²=1（yk2_edgeMap_involutive）∧ e′≠1（e′ b = (b.2,b.1) ≠ b 由 yk8_fst_ne_snd 对角-排除）。 |
| yk9_node_sq_apply | **NEEDS②主步**：n′(n′ d) = d（d ∈ dart1′；中间 dart 留域由 nodeMap_permutes→PermutesOn.apply_mem 白给，两次 yk8_HnodeMap_val + yk8_sigmaPrime_swap.2 对合）。 |
| yk9_node_hasOrders | **NEEDS②**：HasOrders n′ 2 = n′²=1（sq + Perm.ext + d∉dart1′ 两重 if_neg）∧ n′≠1（n′ b = (b.1,σ′b.1 b.2) ≠ b ⟸ sigmaPrime_swap.1）。 |
| yk9_iterate_swap_abstract | 抽象望远镜：sw∘fc = fc⁻¹∘sw 于 fc-封闭集上 ⟹ sw(fc^j y) = fc⁻ʲ(sw y)（通用 Perm/映射版，hcl 封闭 + hcomm 交换）。 |
| yk9_face_swap_iterate | ③主步实例：swap(fc^j y) = fc⁻ʲ(swap y)（hcomm = yk8_comm_swap 在 fc z 处的换位形：apply Equiv.injective + apply_symm_apply）。 |
| yk9_orbit_swap_image | **NEEDS③**：orbit′(swap y) = swap″f（y ∈ f）。⊆ 走 swap″f fc-封闭（comm_swap + yk8_symm_snd 前驱回 f）+ yk2_orbit_subset_of_closed；⊇ 走望远镜 + pow_apply_mem_orbitMap + **PermutesOn.orbitMap_symm**（逆生成同轨道，Hypermap:6158）。 |
| yk9_face_hasOrders | **NEEDS④**：HasOrders fc k。f′^k=1 逐点（Perm.ext + show 归一 `1 d`→`d`）：d∈f 走 PermutesOn.pow_ncard_orbitMap_apply_self 于 orbit(fc·)=f；d∈swap″f 走同件于 orbit(swap y)=swap″f（③ + yk8_swap_image_ncard）；d∉dart1′ 走恒等归纳。f′^i≠1 走 **orbitMap_pow_inj**（x:=b, a:=0, b:=i）于 orbit′ b = f（yk7_FF_eq_faceOrbit）。 |
| yk9_nodePrime_image_swapImage | 合取二 swap 侧：n′″swap″f = f（← yk8_nodePrime_image_swap 把 swap″f 换成 n′″f + Set.image_image + n′²=1 的像-回卷 ext）。 |
| yk9_dih2k_union | 合取二：∀ d ∈ H′.darts，orbit′ d ∪ n′″orbit′ d = ↑H′.darts（d∈f 支 orbitMap_eq_of_mem + yk8_nodePrime_image_swap；d∈swap″f 支 ③ + nodePrime 镜像；两侧以 dart1′ = f ⊔ swap″f + yk2_darts_coe 收口）。 |
| yk9_Dih2k | **帽石**：五合取一步 refine ⟨yk8_Hdarts_card, dih2k_union, face_hasOrders, edge_hasOrders, node_hasOrders⟩。 |

## 2. 剩余 sorry
定理证明 sorry：4 → 4（perimeter + tau4/5/6 原位未动，847/2112/2125/2138 行
逐字节未改）。新增禁词 0（机检 +470 行 grep -ciE "sorry|admit|native_decide" = 0）。

## 3. 三分类统计
- 机械已填：12 件全部自身完全证明（零新增禁词桩）；AJ 四件 NEEDS 全部闭合。
- 卡残差：0（checkpoint 3 范围内无剩余）。
- 疑似假陈述：0。

## 4. 验证状态
- 迭代自查：lake env lean 共 3 轮（r1 11 error → r2 1 error → r3 0 error）。
- 收笔终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.TameLp` → **EXIT=0，自然退出，0 error，
  "Build completed successfully (8747 jobs)"**；探针恢复后复跑再证一次全绿
  （/tmp/yk9_finalbuild.log、/tmp/yk9_finalbuild2.log）。
- **axiom 面**：模内 #print axioms 探针（跑后即恢复原文件）——yk9_Dih2k /
  face_hasOrders / edge_hasOrders / node_hasOrders / orbit_swap_image /
  dih2k_union 全部 `[propext, choice, Quot.sound]` = 标准三，零 sorryAx。
- 禁词机检：+470 行 grep -ciE "sorry|admit|native_decide" = 0。
- diff：对开波 d191ba1c（/tmp/origTameLp_aq.lean）+470/−0 纯追加。
- md5：交付副本 = 工作区 = f612febc573a806c8aad611ad8af3eff。

## 5. 给解析装配波（tau4/5/6 终装配）的接线笔记
1. **件 1（Dih2k）已完全就绪**：装配上下文给 (hfan : LpFan/FAN 0 V E) +
   (hconf : conformingFan——经 fully_surrounded_imp_conforming 桥，该桥仍未
   移植、属 wdart/conforming 章，**仍是装配波前置**，AJ §4 记账继续有效) +
   hV.Finite + b/hb + f/hf + hk(2 < ncard f) + hfan′(yk2_FAN_vPrime_ePrime
   或继承件) 即得 `yk9_Dih2k …`。交付形：
   `yk9_Dih2k hfan hconf hV b hb f hf hk hfan'`（9 参，全显式）。
2. **具体消费样板**：§9k 各件的公共上下文八参（hfan hconf hV b hb f hf hk
   hfan′）与 yk8_symm_fst_eq / yk8_comm_swap 完全同形——装配处照抄
   yk8_symm_fst_eq 的 hbb/hfe/hiff′ 三件套开场即可。
3. **Private 注意**：全波 private（yk9_* 及所消费 yk2_/yk7_/yk8_ 均私有），
   跨文件消费需装配波在 TameLp 内落一个 public wrapper（或编排者裁决去
   private 化；现规则⑤下外部审计取同文件公开消费者）。
4. **件 2 交付形不变**（AJ §4）：4 ≤ ncard vPrime 需装配侧给 tau4/5/6 章
   dartsK 供给（hk : 4 ≤ ncard f）+ conformingFan 桥。
5. **9j.4 NEEDS 注记已全部兑现**：该注释块（9109-9122 行一带）按纯追加纪律
   保留原位，内容已由 §9k 实现与本 DELIVERY §1 取代——合并波可回收。

## 6. 踩雷沉淀（本波新增，供后续 lane）
1. **合取/定义展开后的 RHS `1 d`**：Perm.ext / HasOrders 展开产生的逐点目标
   RHS 是 `(1 : Perm) d` 非 `d`——先 `show`（defeq 归一，default transparency
   会 unfold One）再分支；`rw [hcon, Equiv.Perm.one_apply]` 对 hcon 的 RHS
   `1` 不稳定，用 `exact (Equiv.Perm.one_apply b).symm` 最稳。
2. **hfe 类「f = yk2_faceOrbit … hfan′ b」的 rw 双向毒**：目标/hyp 里含
   hypermapOfFan … hfan′（V/E 依赖 f）时 `rw [hfe]` 必 motive 中毒——
   ▸-expected-type 双向（`exact hfe ▸ h2`）或把等式铸成显式 have 再
   `rw [← hfe] at`（该形 motive 无依赖）。
3. **受限轨道成员-桥**：`orbitMap fc b = f` 的正确铸形是 `hfe.symm` 直接
   ascription（FAN 是 Prop 合取，proof irrelevance 使 yk2_FAN_vPrime_ePrime
   hfan b hb f hf 与 hfan' defeq——AJ 已验证，本波大量复用）；但
   `orbitMap_eq_of_mem hP h2` 的产物 RHS 是 `orbitMap fc b`（未展开形），
   再接 hfe 时必须经显式 have + `rw [← hfe] at`，不能直接 ▸。
4. **中间 dart 留域白给**：n′(d) ∈ dart1′ 不需要任何几何——H′.nodeMap 的
   PermutesOn（集外恒等 def）+ PermutesOn.apply_mem + yk2_mem_darts_iff
   三步即得；同法适用于 edge/face 的 pow/像论证。
5. **`pow_two.trans` 不存在**（Pow 基础 pow_two 不是 dot-chain 友好形）——
   `rw [pow_two]; exact …` 稳。
6. **Dih2k 应用必须钉实例**：`@Dih2k (V3 × V3) (fun a b => instDecidableEqProd
   a b) (hypermapOfFan …) k`——裸 `Dih2k (hypermapOfFan …) k` 会把 DecidableEq
   合成为全局 dartDecEq2（LocalAuto2:81 优先）而与 hypermapOfFan 烤定实例
   失配（0a 块注记的实例陷阱在 Dih2k 处再现）。
7. **orbitMap_pow_inj 可从 TameLp 无限定引用**（PermWindow section 变量，
   非 namespace）；签名 `{s : Finset α} (hp : PermutesOn p s) {x a b}
   (hab : a < b) (hb : b < (orbitMap p x).ncard) (h : (p^a) x = (p^b) x) : False`
   ——`hp` 用 `@Hypermap.faceMap_permutes … hfan'`，orbit 基数经 horbb rw。
8. **手术工具坑**：macOS `head -n -1` 不存在（用 `sed '$d'`）；本波第一次
   探针因此写空文件覆写了 lane——已从 pristine 副本恢复并复跑构建验证
   （教训：探针前先 `cp lane pristine`，恢复后必 diff+复编）。
