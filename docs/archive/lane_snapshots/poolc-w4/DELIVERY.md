# DELIVERY — lane poolc-w4 (2026-10-27, 基线 2df56b92)

文件: `lean/Kepler/Text/PackingAuto25.lean`（交付全文 = 本目录
`PackingAuto25.lean`，MD5 见 `MD5SUMS`，与工作区 `/tmp/poolc-w4/repo` 一致）

diff: +361 / −7（−7 = 7 行裸 `sorry`：批 1 四枚 + fhbv2_sym + gamma_qx + azim2；
零结构行删除，陈述冻结——五组被替换桩的 `theorem NAME … := by` 签名逐字未动）

文件级 sorry: 72 → 65（`grep -c sorry`；def 桩 `ox3q1hP25`/`beta_bumpA_yP25`
未动）

新增私件: 9 枚 `p25w4_*`（对称性件，全 ring/simp 型，自身零残桩）：
`p25w4_deltaX_sym23` / `p25w4_deltaX4_sym23` / `p25w4_dihY_sym23` /
`p25w4_deltaX_sym26` / `p25w4_deltaX4_sym26` / `p25w4_dihY_sym26` /
`p25w4_rhoX_sym23` / `p25w4_rad2YP25_sym23` / `p25w4_volY_sym23` /
`p25w4_gamma4fgcy_sym23`。

## 逐枚闭合清单（7 枚 TSV e2e 直源，锥预期 −7）

| # | 定理 | bank / 证法一句话 |
|---|---|---|
| 1 | `real_model_gaz4` | quarter 塌缩（GG_MCELL_QUARTER）+ c_4_azim_mcell_dih_y 楔角桥 + MCELL4_DOMAIN 盒 + `proj_bank_QITNPEA6206775865`（gamma4fgcy + 0.0142852 − 0.00609451·dihY > 0，纯不等式无逃逸支）+ gamma4fgcyP25↔gamma4fgcy rfl 桥 + linarith |
| 2 | `real_model_gaz6` | 同 gaz4 装配，bank 换 `proj_bank_QITNPEA3848804089`（−0.161517 + 0.119482·dihY） |
| 3 | `real_model_azim1` | 同 gaz4 装配，bank 换 `proj_bank_QITNPEA5653753305`（+0.0659 − 0.042·dihY） |
| 4 | `real_model_gamma_qu` | quarter 塌缩 + MCELL4_DOMAIN 盒 + `proj_bank_BIXPCGW9455898160`（quarter 盒内 gamma4fgcy > −0.00569 > −0.0057，纯不等式无逃逸支）+ linarith |
| 5 | `real_model_fhbv2_sym` | **换位实例化案**：FHBVYXZv2a 的 eta 逃逸是 eta_y y1 y3 y5（f(i+1) 侧），sym 案假设锁 eta_y y1 y2 y6（f i 侧）→ 把 bank 实例化在 z=(y1,y3,y2,y4,y6,y5)（盒参逐位由 MCELL4_DOMAIN + 五小供给），eta 逃逸恰落 f i 侧被假设反驳（RADV_ETAY + sq_le_sq₀，镜像 fhbv2 模板）；gamma 支经 `p25w4_gamma4fgcy_sym23`、rad2 支经 `p25w4_rad2YP25_sym23`+rfl 运回原序与 MCELL4_DOMAIN 矛盾 |
| 6 | `real_model_gamma_qx` | **双分支**：beta 支（茎+对边临界∧四小）= GG_MCELL_BETA 塌缩（gg = gamma4fgcyP25/2 + bump(d01/2) − bump(d23/2)）+ `proj_bank_GLFVCVK4a8328676778`（盒恰 beta 支；gamma4fgcy/2 + betaBumpForceY > 0，betaBumpForceY = bump(y1/2) − bump(y4/2) 与塌缩 bump 差定义性同体 rfl）+ rad2 反驳；非 beta 支 = GG_MCELL_NONBETA（gg = gamma4fgcyP25/wtcount，wtcount ≥ 1 经 `rw [if_pos hcey]; simp`）+ `proj_bank_GLFVCVK4`（盒 [2hmin,2hplus]×[2,√8]⁵ = MCELL4_DOMAIN）三支：gamma4fgcy > 0 直接胜利（div_pos）；rad2 > 2 反驳；norm2hh < (hplus−hminus)² 副支经算术反驳（mi_hminus_prop: 1.2 ≤ hminus ∧ hminus < 1.3 + hplus = 1.3254 ⇒ 每边 yi ≤ 2 + hplus − hminus < 2.4 ≤ 2hminus ⇒ 五小，与假设矛盾——六个 sq_nonneg 喂 linarith + sq_le_sq₀ 逐边剥） |
| 7 | `real_model_azim2` | 假设给 y4 > 2hplus（超临界）+ 四小 ⇒ 全部非茎边非临界 ⇒ wtcount6Y = 1（`rw [if_pos hcey, if_neg ×5]`）⇒ GG_MCELL_NONBETA 塌缩 gg = gamma4fgcyP25/1 + `proj_bank_QITNPEA9939613598`（盒 y4 ∈ [2hplus,√8] 余四小恰配；gamma4fgcy − 0.00457511 − 0.00609451·dihY > 0）+ c_4_azim 桥 + norm_num(/1) + linarith；rad2 逃逸反驳同上 |

闭源清单（7）: real_model_gaz4, real_model_gaz6, real_model_azim1,
real_model_gamma_qu, real_model_fhbv2_sym, real_model_gamma_qx,
real_model_azim2 —— 全部为 TSV e2e-reachability-map.tsv 中 parent=pkrmQu/pkrmQx
侧族 C 直源。**每闭一枚 = e2e 直源 −1，锥预期 −7**。

## axioms 探针原文（全文件 lake env lean 后探针）

```
'Kepler.Text.real_model_gaz4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_gaz6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_azim1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_gamma_qu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_fhbv2_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Kepler.Text.p25w4_gamma4fgcy_sym23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_gamma_qx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.real_model_azim2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

七枚闭源 + 代表私件探针全部恰为 `[propext, Classical.choice, Quot.sound]`，
**零 sorryAx**（gaz4/gaz6/azim1/gamma_qu 见 pa25check1.log；fhbv2_sym +
p25w4_gamma4fgcy_sym23 + gamma_qx + azim2 见 pa25check3.log）。

（锁构建 + 终探针见"终验"段。）

## w3 报告勘误（fhbv2_sym / gamma_qu bank 缺口记账 —— 任务书项 3）

1. **`real_model_gamma_qu` 非**缺口**（w3 附注 4 不成立）**：注册表内
   `bank_BIXPCGW9455898160`（PA21:601，BIXPCGW 9455898160, ineq.hl:985，81 条
   注册表成员）在 quarter 盒 [2hmin,2hplus]×[2,2hmin]⁵ 给
   `gamma4fgcy > −0.00569`，而 −0.00569 > −0.0057，逐字覆盖本件目标。w3 只
   核对了 FHBVYXZa（eta 逃逸不可反驳），漏查了 BIXPCGW9455898160。
2. **`real_model_fhbv2_sym` 非**注册表缺口**（w3 附注 3 部分不成立）**：w3 的
   观察前半正确——bank_FHBVYXZa 主支只给 gamma4fgcy > 0（非 0.0057），
   bank_FHBVYXZb 的 eta 逃逸方向相反，且 FHBVYXZv2a 的 eta 逃逸在 f(i+1) 侧
   与本件假设侧不配；**但不需要 HOL 新 bank**——把 FHBVYXZv2a 实例化在
   换位 z=(y1,y3,y2,y4,y6,y5) 上即可（盒参逐位由 MCELL4_DOMAIN + 五小供给，
   换位后 eta 逃逸恰落到 f i 侧被假设反驳），gamma/rad2 支用 ring/simp 型
   23-换位对称私件运回原序。**结论：两者都是装配级缺口，不是 bank 级缺口；
   无需报 W6-PIN/装配波要资产**。
3. 对下一波的真 bank 缺口（非本任务书两件）：`real_model_ztg4` 的 w=2 非
   beta 子案（ZTGIJCF4 模板给 gamma/2 + betaBumpLb > a + b·dihY，而塌缩给
   gg = gamma/w 无 bump 差，0.005 缺口）与 `real_model_gamma8/8b` 的
   ¬(y3,y5 小) 形（QITNPEA1 模板 y5 固定小不配）——需要 HOL merge_ineq.hl
   侧多 bank 剥案原文核对后才可定级，建议下波侦察。

## 逐枚定级记账（余 24 theorem 桩 + ox3q1hP25 def 桩；一句卡点）

| 定理 | 定级 | 卡点一句 |
|---|---|---|
| real_model_g_qxd | 可攻（下波首选） | gamma_qx 骨架 + `proj_bank_BIXPCGW7274157868a`（y4∈[2hplus,√8] 四小盒 gamma>0.0057 ∨ dihY<2.3，后者被 2.3<azim 假设反驳）；余 y4 临界子案需 QITNPEA 系剥案 |
| real_model_gamma8b | 可攻（下波首选） | gamma8 的 26-换位镜像（本波 p25w4_*_sym26 私件已入库可复用），卡点同 gamma8 |
| real_model_gamma8 | 可攻 | 卡 ¬(y3,y5 小) 形与 QITNPEA1 模板（y5 固定小）不合；需 GLFVCVK4 系 + wtcount∈{2,3,4} 除法记账逐案核对 bank 盒 |
| real_model_gaz9 | 可攻（方案已侦察） | 三 bank 联合：QITNPEA2134082733（y4 临界支=beta 塌缩 GG_MCELL_BETA）+ QITNPEA9939613598（dihY≥1.667 副案）+ 2134082733 主案；需 bump-diff ≥ betaBumpLb 私件（bump 值域分析，未证） |
| real_model_ztg4 | 中 | quarter 支机械（ZTGIJCF4_0_0_0_0 + rad2 反驳已侦察）；卡 w=2 非 beta 子案 0.005 缺口 + beta 支 bump 界 → GG_MCELL_GENERAL/beta_bumpA_yP25 语句级链 |
| real_model_gr | 中 | gg ≥ 0.008·azim（非 4-胞楔）需 real_model_008 剩余项 + CC_3 kit |
| real_model_txq | 中 | TXQTPVC_MERGED 已在库（:10367），装配卡 3-胞 gg 分解 kit（cell23/008/3a/3b） |
| real_model_tew | 中 | TEWNSCJ_MERGED 已在库（:10409），卡点同 txq |
| real_model_pema/pemb | 中 | PEMKWU bank + JSP_BOUNDS（:9995 已证）组合，卡 3-胞 gg 分解 kit |
| real_model_3a/3b | kit 闸 | 3-胞 gamma·W ≥ 0 需 cell3_bank（QZECFIC 系）消费路径 + MCELL3 kit（critical_weight1/1a/1b 桩） |
| real_model_cell23/cell23_008/008/GAMMAX_008a/b | kit 闸 | 0.008·dihX ≤ gamma·W 的 3-胞不等式 = MCELL3_008 桩面 |
| real_model_quqy/quqy_sym | kit 闸 | 需 3a/3b（3-胞 gamma·W ≥ 0）+ gamma4fgcy_POS 桩 |
| real_model_gckb | 分叉 | 4-胞支机械（bank_GCKBQEA + c_4_azim 桥）；3-胞支（全称无 cc_4 前提）的 0.606 下界几何来源未定位（fan/leaf 论证） |
| real_model_sum_azim | 深水 | ∑ azim_mcell = 2π 扇形和恒等式无在库件（real_periodic_data 仅周期性 :7362）；需新 fan-cover 几何证明 |
| real_model_gamma10/gamma11 | kit 闸 | 邻胞组合不等式，需 3-胞 kit + critical_weight1a/1b |
| pkLeafRankCriticalEdge / pkLeafRankAzimPointwise / cc_prep_model_data | 族 B | 卡 CELL_CLUSTER_ESTIMATE_REDUCE / CELL_CLUSTER_N_LE_1 / MCELL_WEDGE_UNIQUE 三结构件 + 深几何（w3 已定级，本波 stretch 未触） |
| ox3q1hP25 | 族 A 外部锚 | def : Prop := 不透明银行；等 Oxl_def.hl 230 条本体 + A2 证书（w3 已定级，本车道不可填） |

## 终验

1. **全文件编译验证**：对交付字节（MD5 b6e43b99…）三次 `lake env lean` 全文件
   编译 EXIT=0 零 error（pa25check1/2/3.log；第三次 = 终稿逐字节），唯一
   warning = 文件尾 `HL_IMP_BARV` 残余桩 `declaration uses 'sorry'`——证明
   本文件确被完整重编译非假绿。
2. **axioms 探针**：七枚闭源 + 代表私件全为 `[propext, Classical.choice,
   Quot.sound]`，零 sorryAx（上文探针原文）。
3. **禁词审计**：diff 新增行 `sorry`/`admit`/`native_decide` 扫描零命中。
4. **冻结审计**：diff 删除面 = 恰 7 行裸 `sorry`，零结构行删除。
5. **锁构建**：A2 的 W6Align/Bulk 大构建持锁 6h+（心跳正常，本车道未清锁）。
   本车道排队两窗：第一窗满 1h 获取超时诚实退出（未动锁），第二窗排队 1h+
   后被运行环境回收（SIGKILL，非超时、未触锁）。工作区 PA25 全部产物
   （olean/ilean/trace/hash/ir）构建前已删空防假绿。**锁构建留给编排者补跑**：
   按 APPLY.md 第 4 步闸命令现成，预期 EXIT=0（第 1 条的全文件编译即为同一
   源字节的完整重编译证据）。

## import 申报

无新增 import（九私件消费的 deltaX/deltaX4/dihXf/rhoX/rad2X/rad2XP25/
volY/volXf/solY/betaBumpForceY 全在本文件既有 import 闭包
IneqClosureDefs/SphereKit/PackingAuto20；bank 投影件 proj_bank_* 七枚全为
PA21 公开件；mi_hminus_prop/mi_sqrt8_eq 为 PA21 公开件）。

## SF 提案

无（七枚被替换桩的陈述均与 HOL 同义；零陈述变更；diff 删除面 = 7 行裸
sorry + 0 注释行）。

## 雷区与仪器（本波实录，供下波）

1. **scratch 文件头必须** `namespace Kepler.Text` + `open Kepler.Geom Set
   Classical MeasureTheory`——`Dist V3` 等是 namespace 内 instance，裸文件
   编译报 `failed to synthesize Dist V3`（w3 W3.scratch.lean 同款头）。
2. **dihY/deltaX 对称性必须 23+26 双规则**：单条 23-换位 simp 规则不闭合
   gamma4fgcy 换位（Klein-4 轨道需双生成元收敛到规范形）；ring 会报海量
   dihY 原子残差。已入库的 p25w4_dihY_sym23/sym26 可直接复用。
3. **wtcount6Y 展开后是嵌套 if**（wtcount3Y 左结合），omega 搞不定
   `0 < wtcount6Y …`；用 `rw [if_pos hcey]; simp`。
4. **平方型 linarith**：从 Σ(yi−2)² < c 剥单边 (yi−2)² < c 需先喂
   `sq_nonneg _` 六连，否则 linarih 报找不到矛盾。
5. warm-clone `.lake` 首跑会因缺 lake-manifest 重克隆 mathlib（post-update
   hook + cache 解压 ≈ 半分钟，无害）。
6. 换位实例化 bank 是通用手法：凡 bank 逃逸支指向 (y1,y3,y5) 或 (y1,y2,y6)
   三元组而假设锁另一侧时，检查盒参换位后是否逐位仍被 MCELL4_DOMAIN + 案件
   小性假设覆盖（本波 fhbv2_sym 实证有效）。
