# DELIVERY — iunbfinish-w2（IUNBUIG_p18 本体收口 + LEMMA_6843920790_p22 附带真证）

- 车道：iunbfinish-w2（2026-11-14 凌晨；pent2iunb-w1 的接续）
- 基线 HEAD：开工 `9c6574a1`；交付时 `5f551f71`（其间 `a549e3e6` 剥了 LA18 尾部
  9 行泄漏 #print、两笔 docs、一笔 VASYYAU 落库——均不动 LA18/LA22 目标区；
  `git apply --check` @5f551f71 **PASS**）
- 状态：**IUNBUIG_p18 真证、双件探针恰标准三、LA18 in-file sorry 1→0**

## 0. 与工单字面的一处冲突及处置（请编排者复核）

工单称「LA18 其余在案件…全绿」，交接 §5 把 `LEMMA_6843920790_p22`（LA22:5199）
列为已就位的输入。**实测它是锥内 sorry**（`declaration uses sorry`，
LA22 编译日志 95 条 sorry 警告之一）。IUNBUIG 的 taum 单调区间非它不可
（diag 距离 > cstab ⇒ y5/y6 ∈ [3,·] 且 xrr ≤ 15.53，恰是它的注册盒；
孪生的 `LEMMA_4828966562_p22` 要求 y4 ≤ 2·h0，本处 y4 ≤ 3.01 不适用）。
处置：**一并真证**（LA22 的 La22TaumMonoKit 私有块同文件可及，~80 行，
模板 = 同文件 `LEMMA_4828966562_p22` 的 registry+MVT 证法）。删除面恰 =
该声明的 1 行 `sorry`，陈述逐字未动。若编排者本意不同可整体拒收 LA22 半边。

## 1. 交付件与机器证据

| 件 | 位置 | 探针（logs/probe_final.log 原文） |
|---|---|---|
| `IUNBUIG_p18` | LA18:2363（:2376-2827，~450 行） | `[propext, Classical.choice, Quot.sound]` ✓ |
| `LEMMA_6843920790_p22` | LA22:5199 | `[propext, Classical.choice, Quot.sound]` ✓ |

- 直编（单 lean，guard 通过）：LA22 RC=0 / error 0（logs/compile_la22_v1.log）；
  LA18 RC=0 / error 0 / LA18 区段 sorry 警告 0（logs/compile_la18_v10.log）。
- **探针方法（重要）**：拼接探针 + symlink farm（`probe_root/Kepler` 逐文件软链
  镜像主池，LocalAuto18/22.olean 指向 wt 侧新 olean），`LEAN_PATH=probe_root:
  $(lake env printenv LEAN_PATH)`。`#print axioms` 两行原文见
  logs/probe_final.log。**双件必须同批落库**：LA18 的 IUNBUIG 编译期解析
  LA22——若 LA22 仍是 sorry 版，IUNBUIG 的（编译期计算的）公理集就带 sorryAx；
  本车道已用双 wt olean 复验干净（落库后 lake 按依赖序重建 LA21→LA18 亦然）。
- patch：`LA18 +466/−4`（−4 = 1 sorry + 3 行 DISCHARGES 注释）+
  `LA22 +80/−1`（−1 = 1 sorry）；净增 546 行（预算 600 内）；零声明删除；
  陈述零改动（含 IUNBUIG_p18 与 LEMMA_6843920790_p22 签名逐字）。
- 主池零触碰（一次软链误写风险已排查：`find $POOL -type l` 空、
  LA18/22 池 olean 时间戳 11-13 23:51/23:55 未被改写）。

## 2. IUNBUIG_p18 施工路线（HOL IUNBUIG.hl:1496-1885 逐步对照）

按交接 §5 的全测绘落地，卡点 he1a 的破解方案（azim_dih_y 双侧 +
dih_y_mono slot-4 + he1b 恒等）原样施工成功：

1. **运输/拆包**（HOL :1516-1556）：`unadorned_MMs_p27 s hbas.1` + MMs⊆BBprime2
   ⊆BBprime⊆BBs；`obtain` 拆 BBs 四联（hann/hper'/bound/clf）；周期 v5..v8=v0..v3
   （`periodic_mod_p18`）；`INTERIOR_ANGLE1_AZIM_p22` 把 hia0/hia1 翻成
   azim014/azim120 < π（`rw [hk]; norm_num` 收 0+(5-1) 类项）；两则
   `¬Coplanar`（:1554）走 `AZIM_COND_FOR_COPLANAR.mpr` + LOCAL_FAN_AZIM_POS。
2. **azim013 窗口 + L13**（HOL :1559-1585）：`vv_split_azim_generic_p22 v 5 0 3 4`
   得 azim014 = azim013 + azim034，配 azim_nonneg 得 azim013 < π；
   `L13_LEMMA_p18`（hncop120 为输入）给 0 < azim013 = azim5 的 ha03。
3. **he1a**（HOL :1695-1772，交接点名卡点）：`NONPLANAR_OPEN_p14` 给
   ¬Coplanar{0,v3,f0 t,v1} 窗口 eNP；`WNWSHJT_p14`（deformation_subset 到
   {v1,v3,v0}）给 azim 0 v3 (f0 t) v1 < π 窗口 eWN；`epsilon_triple` 合成 eT；
   每个 t：azim_dih_y_p18 双侧（Collinear3 前提来自
   `notcoplanar_imp_notcollinear_fan` 拆 ¬Coplanar 的两组三元）+
   `dih_y_mono_p22`（y4 = dist(f0 t,v1) = d−|t| ≤ d = y4′，其余五槽经
   he1b 恒等；hd/hd′ 由 DELTA_Y_POS_4POINTS_B_B ≥ 0 + coplanar_delta_y_zero
   逆否给 ≠0；hy4 由 notcoplanar_disjoint 的 f0 t ≠ v1 给）⇒ he1a。
4. **形变与 a5/b5**（HOL :1587-1686）：`deform_pent_exists_p18` 在
   v₀:=v3, v₁:=v4, v₂:=v0, v₃:=v1、g₂₃:=−|t|、e:=1；hcp 用
   `coplanar_cross_reduction_p18 s 5 v 3`（v5=v0 集置换）；hncp := hncop301；
   hcr 走 pent2iunb_triple×2 + dot_comm + SIN_AZIM_MUTUAL_CROSS.2.1.mp
   （sin(azim013) > 0）；he1b 七件直接从形变结论打包。by_contra 取
   2 < dist v0 v1（ha01 + BBs 下界）；a5 的 h01 窗口 = min e′ (d−2)，
   b5 的 h01 用 d−|t| ≤ d。
5. **azim5 → BBs → 和不等式**（HOL :1702-1802）：azim5_reduction_p18 喂
   he1a/he1b；`deformation_BBs_ALT_p21`（haz=C5、hn 按 i mod 5 五案+
   `periodic_mod_reduce`、ha/hb = a5/b5 结论）；`MMs_minimize_tau_fun_p21`
   给 Σ rhoFun·azim ≤ Σ rhoFun·azim（变形列）。
6. **非线性区间与收口**（HOL :1803-1884）：`LEMMA_6843920790_p22` 应用于
   (‖v3‖,‖v0‖,‖v1‖,d,dist v1 v3,dist v0 v3)（annulus 界、d ∈ [2,3.01]
   由 ha01+hb01、3 ≤ 两 diag 距离由 hdiag+cstab=3.01、xrr 界由 hxrr1/2 经
   xrr_sym 换位、deltaY > 0 由 hncop301 + DELTA_Y_POS_4POINTS_B）；
   e2 窗口自造（min(d−aI, bI−d)，**注意 Lean 版区间是开的 Set.Ioo**，
   HOL 的 real_interval 闭区间版 `real_interval_contains_0_ball_p14` 不能
   直接用）；epsilon_hex 六窗（eT,e′,eC4,eC6,eB,e2）取 t=−e6/2；
   setSum {i|i<5} 展开成五项（finite_toFinset=range 5 + sum_range_succ），
   h51..h83/hn0/hn4/hf1-3 重写后按 C1-C6 逐项消去（`rw` 换元后
   `ring_nf` 展开，**linarith 不会按原子系数相乘**，必须先化成单项式）；
   `rho_rho_fun` 统一 rhoFun/rho（HOL :1860 的 ASM_REWRITE 同款）；
   tau3_azim/tau3_taum_nonplanar 双侧桥到 taum(d) ≤ taum(d−|t|)；
   严格单调给 taum(d−|t|) < taum(d)（d+t 与 d 同落开区间）→ 矛盾。

## 3. LEMMA_6843920790_p22 证法（LA22，~80 行）

`LEMMA_4828966562_p22` 同款模板：registry `6843920790`（T11Proofs `t11_6843920790`，
num1 > 0 在盒 (2/h0)² ≤ xrr y2 y3 y4 ≤ 3.01²、2.38² ≤ xrr y1 y3 y5 ≤ 15.53、
2.38² ≤ xrr y1 y2 y6 ≤ 15.53）；盒界用 `la22_xrr_simple_lower/upper`
（y4 侧上界 3.01 < 4 ✓）、`la22_upsX_pos3`（c ≤ 3.01 版）、hu5/hu6 不需要
（deriv 引擎只要 hu4）；S = deltaY>0 ∩ q>0 ∩ upsX>0 ∩ num1>0 开集，区间
(α,β) ∋ y4，`la22_taum_deriv_pos` + `strictMonoOn_of_deriv_pos` 收口。

## 4. 雷区实录（本轮实烧）

1. **`obtain ⟨...⟩ := h` 会清除上下文里的 h**（rcases 对假设破坏性拆包）——
   需要 h 本体后续再用时先 `have h0 := h`。本轮烧了 hBB/he1b 两处。
2. **AZIM_COND_FOR_COPLANAR 方向**：`.mpr` : Coplanar → azim=0∨π；
   `.mp` : (∨) → Coplanar。由非共面拆角度用 mpr，由角度得共面用 mp。
3. **FSQKWKK 一次只挪一格**：azim(v3)(v0)(v1) ≤ π 要套两次
   （azim013≤π → azim 0 v1 v3 v0 ≤ π → azim 0 v3 v0 v1 ≤ π）。
4. **linarith 不会按非数字原子乘假设**：带 rhoFun 系数的多项式消去必须先
   `rw` 换元 + `ring_nf` 展开成单项式，再 linarith；`rho_rho_fun` 桥
   rhoFun↔rho 必需（`simp only [rho_rho_fun]`，rw 只改首个出现）。
5. **Deformation ∃ 的 obtain 拆包后 witness 不透明**（he1b 的 e1x ≠ e′）：
   内部消费统一用包装前的全称事实（hpt），∃ 仅作接口喂给 azim5。
6. `dist a b = ‖a−b‖` 走 `dist_eq_norm`；`dist 0 x = ‖x‖` 是
   `rw [dist_eq_norm, zero_sub, norm_neg]`；HOL 的 DIST_0 在 Lean 拆成这两步。
7. `hBB.2.2` 是 ∧（界 ∀ i j 在 `.2.2.1`），别当函数直接 apply。
8. `a - b` vs `a + -b`：rw 匹配按语法——跨这两种写法用 `sub_eq_add_neg`。
9. 主仓他人正并行编译（见池里 LocalAuto23Vas.olean 00:51 的 mtime——非本车道）。
10. HOL 的 `real_interval` 是闭区间；本树 LA22 版 LEMMA_6843920790 陈述用开
    `Set.Ioo`（LA22 成形时的陈述选择）——e2 窗口自造 min(d−aI, bI−d)。

## 5. 产物清单

- `patch.diff`（LA18 +466/−4，LA22 +80/−1；apply-check @5f551f71 PASS）
- `b/LocalAuto18.final.lean`、`b/LocalAuto22.final.lean`（交付源）、
  `b/LocalAuto22.milestone1.lean`、`b/iunbuig_proof_block.txt`
- `logs/compile_la18_v10.log`（RC=0/0 err）、`logs/compile_la22_v1.log`、
  `logs/probe_final.log`（两探针原文）
- 工作区 `/tmp/iunbfinish-w2/`（wt + olean + probe_root farm）；主仓 tracked
  零改动、未 commit/未装池。
