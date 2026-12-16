# Pool A K3/K4 合取收割 lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean`（PA25 e2e 直源收割:K4_CC_WI_ALT /
K3_CC_WI_ALT）。
Work copy: `/tmp/p4pF`（APFS 克隆,池A收割车道工作区续用）。
**工作区基线（开波核对一致后动手）**:PA25 MD5 `91e0538140a36f9bd327d89296e7af68`
（= 池A收割态交付,基于 290afd48 + W5 + 收割波）;PA18 MD5
`e3a1c4238787258f5fe22a7efc768fa8`（= 池B W4 快照,BDXKHTW/EWYBJUA 真证,
克隆内已同步,本波只读零编辑）。交付文件 MD5
`dfd1bb9993054f822beeb3f97b829e26`（对照收割态基线 +218/−11）。

## 0. 结论摘要

- **原位闭合两件,全部 `#print axioms` = 标准三**（`print_axioms_final.log`）:
  1. `K4_CC_WI_ALT`（e2e map:91,parent `CC_4_PROPS`）**−1 e2e 直源**;
  2. `K4_CC_WIM`（不在册;K3 家族 b-侧 K4 桥,`K3_CC_WI_ALT`/`K3_CC_WIM_ALT`
     的直接前件）+1 真闭合（超任务书,系为 K3 扫清第二债）。
- **`K3_CC_WI_ALT` 停源、如实记账（见 §3）**:其 HOL 证法（OXLZLEZ3.hl:3620-3663）
  = 楔二择 + b-侧 k=4 归约 + **`WEDGE_UNIQUE_CC_CELL` 撞唯一性**。三支中
  CC_CELL_SUBSET_WEDGE ✅（W5）、K4_CC_WIM ✅（本波）、WEDGE_UNIQUE_CC_CELL ❌
  （卡池C `MCELL4_FULL_WEDGE` + 池D `FUEIMOV_4`,均 GIANT 外部锚）。
  任务书"两池支全清应可机械填"对 K3 不成立——其 NEEDS 注与收割车道
  DELIVERY §5.5（"K3_CC_WI_ALT 另欠池C MCELL4_FULL_WEDGE + 池D FUEIMOV_4"）
  一致,本波实测复核无误。
- 终验:闸门同款 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto25`（/tmp/p4pF/lean 下）**自然退出 EXIT=0、
  0 error、Build completed successfully (8714 jobs)**
  （日志 `build_final_gate.log`）。
- 文件裸 sorry 行 **75 → 73（−2,恰为闭合数）**;两闭合件所在区间
  （:4621/:4722）不再出现 `declaration uses sorry` 告警。

## 1. 填证清单（按文件内顺序;删除行 = 恰 2 行 bare `  sorry` + 9 行紧邻 NEEDS 纯注释）

| 定理 | HOL | 证法摘要 |
|---|---|---|
| `K4_CC_WI_ALT`(:4622 起) | OXLZLEZ3.hl:3451-3520 | CC_CELL_SUBSET_WEDGE（W5 真件）给相邻楔二择,反支（胞⊂反楔 (f(i+n-1),f i)）由 **chi 双算撞符号**:①LEAF_RANK4_CHI_MSB_ALT（收割波真件）以胞 = ccUh 载体置反楔,给 0 < chi[uh0,uh1,f(i+n-1)](f i)（胞改写用 harvest :4524 的 show/rw 模式 + CC_CELL_NOT_NULLSET）;②K4_CHI_MSB_POS（PA18:3374,真件）给 0 < chi[el0,el1,f i](uh3);③CC_CELL_WEDGE_MATCH_UH（收割波真件）钉 uh3 ∈ {f(i+n-1), f i}——uh3 = f(i+n-1) 支经 chi_msb_swap_23（PA18:2726）反号相撞（linarith）;f(i+n-1) = f i 支经 LEAF_RANK_AZIM_INJ + MOD_INJ1_ALT_p25（n-1 为非法周期,1<n）爆炸 |
| `K4_CC_WIM`(:4723 起) | OXLZLEZ3.hl:3521-3618 | 同配方,b-侧镜面:b-侧胞（[el1,el0,f i],ccKe=4）楔二择取**前楔反支**;MCELL4_REPARAM（标准三）把 b-侧载体（茎 [el1,el0] 序）重根到 ul 茎序表 [el0,el1,f i,uh3]（card 由 CC_CELL_EXTREME_CARD + BARV3_SET_OF_LIST4,非零测随 reparam 搬运）,LEAF_RANK4_CHI_MSB_ALT 在该表上给 0 < chi[el0,el1,f i](f(i+1)),K4_CHI_MSB_POS + chi_msb_swap_01 给 chi[el0,el1,f i](uh3) < 0;CC_CELL_WEDGE_MATCH_UH（u0:=el1,he:=Set.pair_comm）钉 uh3 ∈ {f i, f(i+1)}:uh3 = f(i+1) 支反号相撞;uh3 = f i 支推 f(i+1) = f i,LEAF_RANK_AZIM_INJ + MOD_INJ1_ALT_p25（1 非法周期）爆炸 |

零新增私件（全用既有公开件,无 p25k_* 落地需求;禁词机检见 §2）。

## 2. 禁区合规自证（机检）

对照基线 poola-harvest/PackingAuto25.lean（91e05381…）:
- **删除行 = 恰 11 行**:2 行 bare `  sorry`（两闭合件原位）+ 9 行紧邻
  NEEDS 复评纯注释。零结构性删除。
- **hunk 清单**（diff 行号）:仅两块——4629,4634c（K4_CC_WI_ALT 原位）与
  4644,4648c（K4_CC_WIM 原位）。K3_CC_WI_ALT/K3_CC_WIM_ALT 区（:4856/...）
  与收割车道新增区逐字节未动。
- **新增 218 行禁词机检**:`diff | grep '^>' | grep -inE
  "sorry|admit|native_decide"` → **0 命中**。
- **陈述冻结**:四枚（K4_CC_WI_ALT/K4_CC_WIM/K3_CC_WI_ALT/K3_CC_WIM_ALT）
  陈述行（theorem…:= by）程序化抽取比对 = **字节级一致**;与 HOL 对齐
  零前提形差（无 SF 通道事项）。
- **PA18 只读**:`/tmp/p4pF/lean/Kepler/Text/PackingAuto18.lean` 收波与交波
  md5 均 `e3a1c4238787258f5fe22a7efc768fa8`,零编辑。
- **无 git 操作**。

## 3. 停源记录（三分类:卡具名外部锚,非机械、非假陈述）

### 3.1 `K3_CC_WI_ALT`（map:90,parent `cc_4_cc_ke4`）— 停（原位 sorry 未动）
- HOL 证法（OXLZLEZ3.hl:3620-3663）:楔二择（支 A 即结论）→ 反支 B（胞⊂反楔）
  由 b-侧 k=4 归约:leaf_rank 展开 s_leaf 二择 + hk=3 ⇒ ccKe[el1,el0,f i]=4,
  K4_CC_WIM 给 b-侧胞 ⊂ 同一反楔,WEDGE_UNIQUE_CC_CELL 判同名楔不含双胞 → 爆炸。
- 三支现状:CC_CELL_SUBSET_WEDGE ✅（W5）;K4_CC_WIM ✅（**本波闭合,标准三**）;
  WEDGE_UNIQUE_CC_CELL ❌（:4377,NEEDS 三重债:MCELL4_FULL_WEDGE（池C,四重债,
  见 harvest DELIVERY §3.2）+ FUEIMOV_4（池D,PA18:5213 GIANT,MXI_NOT_IN_V 链）
  + MCELL4_FI（已真））。任一 GIANT 锚均非一波可清。
- axiom 实测:`K3_CC_WI_ALT` 仍 = [propext, sorryAx, Classical.choice,
  Quot.sound]（裸 sorry 本位,如实记账）。
- **下一波路径已铺死**:WEDGE_UNIQUE_CC_CELL 落地后,K3_CC_WI_ALT/K3_CC_WIM_ALT
  按各自 NEEDS 即机械（K3_CC_WI_ALT 只欠前者;K3_CC_WIM_ALT 欠 K4_CC_WI_ALT ✅
  + 前者）。

### 3.2 `K3_CC_WIM_ALT`（不在册）— 停（同 3.1,原位 sorry 未动）

### 3.3 顺带侦察:`MCELL4_FULL_WEDGE` 两债之一 MCELL2/3_EDGE_FIRST 拆波评估 — 判"不可一波拆"
- PA18:5406（M2）/5446（M3）,HOL leaf_cell.hl:3338-3374 / 3375-?。
  HOL M2 骨架:MCELL2_EDGE（PA4:1326 真件,顶点集收茎）+ PAIR_EQ_EXPAND 二择
  + **TWO_REARRANGEMENT_LEMMA_ALT** + **RVFXZBU@i=2** + QZKSYKG1。
- 具名锚三条:
  1. `TWO_REARRANGEMENT_LEMMA_ALT`:全 Lean 树**无件**（grep 实测）,需从
     leaf_cell.hl 移植（独立一波）;
  2. `RVFXZBU`（PA10:413）:**声明整体 sorried**（i=3 支未证,docstring 自认;
     实测 axiom = sorryAx）。M2 只用其 i=2 干净支——若要走此路,需先把 PA10
     拆支（i≤2 真件独立命名）去污,否则 M2 即便证出也带 sorryAx,对 e2e 无益;
     （PA4:1372 注记"RVFXZBU 已证"为陈旧信息,实测不符）
  3. `QZKSYKG1`（PA14 GIANT 链,PA4:1370 注"仍未证";PA15:1410 等在消费）,
     其现状态需独立侦察。
- 结论:三条锚任一都非顺带可清,**不强行开工**;建议编排者把 M2/M3 拆为
  "PA10 拆支去污 + TWO_REARRANGEMENT 移植"两小波前置,再收割 M2/M3 本体。

## 4. 三分类统计

- 机械未填:0（可机械者——两枚 K4——全闭合）。
- 卡具名桥/外部锚:`K3_CC_WI_ALT`、`K3_CC_WIM_ALT`（同卡 WEDGE_UNIQUE_CC_CELL
  → 池C MCELL4_FULL_WEDGE + 池D FUEIMOV_4）;另顺带侦察 MCELL2/3_EDGE_FIRST
  拆波判停（§3.3,三条具名锚）。
- 疑似假陈述:0（四枚陈述与 HOL 逐前提一致,程序化比对字节级同形）。

## 5. 给下一波的上下文笔记

1. **K3 家族最后一债 = `WEDGE_UNIQUE_CC_CELL`（:4377）**:K4_CC_WIM/
   K4_CC_WI_ALT 均已标准三,K3_CC_WI_ALT/K3_CC_WIM_ALT 的 NEEDS 配方不再需要
   改写——清掉 WEDGE_UNIQUE_CC_CELL（前提 = 池C MCELL4_FULL_WEDGE + 池D
   FUEIMOV_4 + 已真件）后两枚照 NEEDS 装配即闭,再往下游喂 NO_4CELL_IMP_K3
   （:4890 起,其消费点 :4959/:4971 中 K4_CC_WIM/K4_CC_WI_ALT 支已升真,
   K3 两枚支仍欠）。
2. **下游 axiom 面变化**:cc_4_cc_ke4/cc_4_UL/CC_4_PROPS 的 K4_CC_WI_ALT 支
   已升真（交付文件消费点 :6686/:6782/:7000/:7028）;但其整体仍 sorryAx
   （其余支:K3 两枚 + MCELL4_FULL_WEDGE 路线）,e2e 地图销行时按
   "直源 −1（map:91）"记。
3. **elaboration 备忘（本波实锤,后续 K3 装配会再遇到）**:
   - `F_SUC_PRE hn0 hper i` 的结论形是 `f (i + n - 1 + 1) = f i`
     （= ((i+n)-1)+1）,与楔指标的 `i + (n-1) + 1` **非 defeq**——用
     `rw [show i + (n-1) + 1 = i + n - 1 + 1 from by omega]` 桥接后再引;
   - `(...).getD 3 0` 作函数参数必须加括号（`chiMsb L ((ccUh V L).getD 3 0)`,
     否则被当成 chiMsb 的第 3/4 个参数）;
   - `x ∈ {x, y}` 首元用 `Set.mem_insert`（本版无 `Set.mem_insert_self`）,
     次元用 `Set.mem_insert_of_mem _ (Set.mem_singleton _)`;
   - `setOfList` 表的成员间化简,simp only 需同时给 `Set.mem_setOf_eq`
     （否则 RHS 停在 set-builder 上,tauto 咬不到）。
4. **K4_CC_WIM 的 reparam 配方**（本波新落）:b-侧胞去污的标准动作 =
   `ccCell` show/rw 改写 + CC_CELL_EXTREME_CARD/`if_neg`+BARV3_SET_OF_LIST4
   凑 MCELL4_REPARAM 三参 + 非零测搬运;凡"茎反序 4-胞要重根到正序表"的件
   （如后续 WEDGE_UNIQUE_CC_CELL 本体）可直接照抄。
5. **e2e 地图刷新**:map:91（K4_CC_WI_ALT）可销;map:90（K3_CC_WI_ALT）保留,
   但其债面从 3 支降为 1 支（WEDGE_UNIQUE_CC_CELL）。
