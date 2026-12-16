# DELIVERY — lane la29-slice-w2（主目标 SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29 真体化）

## 状态：**主目标达成 + slice 簇 8 件全闭**（文件直源零新增 sorry；陈述冻结逐字；主仓 tracked 零改动）

kit = `~/c17_backup/lane_snapshots/la29-slice-w2/kit-la29-w2.diff`
（对仓库当前文件——基线 HEAD 4ee28758 的 LocalAuto29.lean，落库后 HEAD 前移至 3461f153
不触本文件，`git apply --check` PASS @3461f153 工作树实测；应用后逐字节 = 编译通过的
`/tmp/la29w2/Work.lean`（cmp 实测 BYTE_IDENTICAL）。只许 `lean/Kepler/Text/LocalAuto29.lean`
一个文件，+972/−15。）

## 8 件闭合明细（LA29 sorry 13 → 5）

| # | 件（原 sorry 行，基线） | 路线 | axiom 面（shadow 实测） |
|---|---|---|---|
| 1 | SCS_5M3_SLICE_02_p29 (:2246) | `LKGRQUI_p27` 装配（la18-slice-w1 形）：`STAB_5M3_SCS_p29` 供 isScs、`SCS_DIAG_SCS_5M3_02_p29` 供 diag、`isScsSliceV39` 槽 = 半表恒等 `la29w2_half_02_lo/hi`（d'=0.2759/0.513，靶 = `scsPropEquV39 scs3T4Prime_p29 2` / `…scs4M6Prime_p29 1`） | 标准三 + sorryAx（传递） |
| 2 | SCS_5M3_02_ARROW_3T4_4M6_p29 (:2253) | FZIOTEF_TRANS 经 SLICE_02 + `la29w2_pair_union_arrow`（两支：YXIONXL3 回旋 + `la29w2_pe_pe` 旋转恒等 + `SCS_3T4/4M6_prime_ARROW_MM_*_p29`） | 同上 |
| 3 | SCS_5M3_03_ARROW_3T1_4M7_p29 (:2336) | 同 2 形（SLICE_03 + 4M7/3T1 prime 箭头） | 同上 |
| 4 | SCS_5M3_SLICE_24_p29 (:2382) | `LKGRQUI_p27` 装配（`la29w2_half_24_lo/hi`，d'=0.11/0.513，靶 rot 1 / rot 3） | 同上 |
| 5 | SCS_5M3_SLICE_03_p29 (:2390) | `LKGRQUI_p27` 装配（`la29w2_half_03_lo/hi`，d'=0.513/0.11）——**声明位已移**至 ARROW_03 之前（声明序；原文逐字，见下） | 同上 |
| 6 | SCS_5M3_24_ARROW_3T1_4M8_p29 (:2397) | 同 2 形（SLICE_24 + 3T1/4M8 prime 箭头） | 同上 |
| 7 | SET_EQ_DIAG_STAB_5M3_p29 (:2540) | diag 集五代表展开（`stab_mod_p29`/`stab_eq_of_key_p29`/`diag2_keys_p29` + 新 `la29w2_diag_rel`）+ 五支箭：三支 FZIOTEF_REFL（02/24/03 经 `stab_eq_of_key` 换位），**(1,3)/(1,4) 两支经 opp 路线**——LA1 blanket `YXIONXL2_concl` **未被消费**：LA33 孪生（`OPP_IS_SCS_p33`+`YXIONXL2_p33`）私件移植（`la29w2_opp_*`；LA33 import LA29 故只能拷贝）+ FanBaseKit `MM_SCS_OPP_fb`（ cone 内）+ 已证 `PROP_OPP_DIAG_5M3_{02,03}_p29` 收尾 | **标准三（净零债）** |
| 8 | SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29 (:2548) | FZIOTEF_TRANS：SET_EQ_DIAG_STAB_5M3_p29 → 三合件（HL HIJQAHA.hl:3299 路线逐字；靶集 {4M6',4M7,4M8,3T1,3T4} = 两两 union，`la29w2_arrow_tgt` 换靶） | 标准三 + sorryAx（传递，根 = 引擎三行） |

**6 件新私件组（全部 private、零 sorry/admit/native_decide，26 个新增声明见 kit diff）**：
- 半表恒等 6 件 `la29w2_half_{02,03,24}_{lo,hi}`（`ScsV39.mk.injEq` 10 场表 bash，
  覆盖 p∈{0,2,3,4}、k'∈{3,4} 的 override/residue 机制；la18slice_half_* 同配方）
- Set 辅助 4 件 `la29w2_pair_eq02/03`、`la29w2_sing_ne02/03`
- `la29w2_pe_pe`（`scsPropEquV39∘scsPropEquV39` 在 mkUnadorned 上的旋转合成，10 场 funext）
- `la29w2_arrow_lift` / `la29w2_pair_union` / `la29w2_pair_union_arrow` / `la29w2_arrow_tgt`（装配胶水）
- `la29w2_diag_rel`（scsDiag 5 → 距离-2 剩余关系，25 case omega）
- opp kit 移植 11 件 `la29w2_opp_{phi_lt,mod_eq,phi_inv,pair_adj,adj_swap,b_adj,key,isScs,mm_ne}` +
  `la29w2_oppArrow`（LA33 OppKit+OPP_IS_SCS_p33+YXIONXL2_p33 私件逐字移植；`la29w2_oppArrow`
  与 `la29w2_opp_isScs` 实测标准三）

**陈述冻结**：diff 删除行仅 8 个 `sorry` 体 + SLICE_03 搬位块（docstring/陈述 3 行/尾注逐字，
新位复插）；13 件（余 5 件含）签名零改动。搬位说明已写入文件头 fill-wave 注记（纯注释）。

## #print axioms 原文（shadow = 主库全 olean + 新 LocalAuto29.olean；probes/probeax.log）

```
'SCS_5M3_SLICE_02_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SCS_5M3_SLICE_03_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SCS_5M3_SLICE_24_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SCS_5M3_02_ARROW_3T4_4M6_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SCS_5M3_03_ARROW_3T1_4M7_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SCS_5M3_24_ARROW_3T1_4M8_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'SET_EQ_DIAG_STAB_5M3_p29' depends on axioms: [propext, Classical.choice, Quot.sound]   ← 标准三
'SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'HIJQAHA_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'HIJ_STEP_1_p29' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

引擎节点归因（probes/probeax2.log）：
```
'LKGRQUI_p27'            [propext, sorryAx, choice, Quot.sound]   ← 两条腿（见下）
'SGTRNAF_p27'            [propext, sorryAx, choice, Quot.sound]   ← XWITCCN bank 腿
'QKNVMLB1_p35'           [propext, sorryAx, choice, Quot.sound]   ← pmPlaneCrowding 腿
'QKNVMLB3_p35'           [propext, choice, Quot.sound]  （净）
'SCS_HALF_SLICE_IS_A_SCS_p35' / 'SCS_SLICE_SYM_p35' / 'YXIONXL3'(LA12) /
'mm_BBs_taustar_p27'     均 [propext, choice, Quot.sound]  （净）
```
即 slice 六件 + SET_EQ_IMP 的 sorryAx **全部传递**，根 = 任务给定的三件既有地图行：
`pmPlaneCrowding_p35`（LA35:7520，LA35 唯一余根，经 QKNVMLB1_p35 的 LE4F 链）、
LA24 `XWITCCN_CASE_3/4/5/6_IS_SCS_p24` bank（经 SGTRNAF_p27 腿）与 LA23 `bodyClosed_p23`
（CASE_5/6 的上游；**bodyclosed-w2b（3461f153）已在上游把 bodyClosed 收口**——编排者闸重建后
此行应更轻）。与 LocalConcl.la35-access-wd1 的实测注记一致（LA1 blanket `LKGRQUI_concl` /
`QKNVMLB1-3_concl`、`YXIONXL2_concl`/`YXIONXL3_concl` 一概未被本 kit 消费）。

## 整文件编译（配方：LEAN_PATH=$LP:/tmp/pm12_oleans，单进程 nice -n 19 经 script pty）

- 闭合前（HEAD 4ee28758 基线）：RC=0，**13** 个 sorry 警告（w1 full12.log 口径）。
- 闭合后（full3.log，probes/ 存档）：**RC=0，0 error，5 个 sorry 警告**，净减 8。
  余 5 = `JCYFMRP_V2_p29`(:3587) / `JCYFMRP_V3_p29`(:3601) / `xrr_le_1553_p29`(:3627) /
  `xrr_le_1553_BB_p29`(:3636) / `SCS_5M2_IMP_SCS_5T1_p29`(:3651)——5T1 终端簇 + xrr 簇，
  本车道范围外（5T1）/尽力未动（xrr，见下）。

## e2e 净变化预估

- **中继件出列（−1）**：`SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29` 离开 e2e 直源 sorry 列
  （文件直译零 sorry 警告 + axiom 面纯传递，均实测）。
- **新进列**：无。本 kit 消费的唯一新引擎 `LKGRQUI_p27` 的 sorried 祖先集 =
  {pmPlaneCrowding_p35, XWITCCN_CASE_3/4/5/6_IS_SCS_p24(→bodyClosed_p23)} —— 三件**既有**
  地图行（LA24 bank 两行已在 w1 锥内；pmPlaneCrowding_p35 为现行记分根，LocalConcl
  la35-access-wd1 注记"WA(pm12) 收口该根即得分于 assembly exit"）。
- 次级改善：`SET_EQ_DIAG_STAB_5M3_p29` 达**标准三**（比预期更干净——opp 路线未接 LA1 blanket）。
- 口径披露：theorem 证明项在 olean 导出时被擦除（实测 `value? = none`），车道侧无法复刻
  w1 的 reachable=1742 全值闭包计数；上述账以（i）文件直译 sorry 计数、（ii）逐节点
  `#print axioms`/引擎节点归因为准。闸侧 e2e 工具重建后即得精确值。

## SF 提案

无（未改任何陈述；`SCS_5M3_SLICE_03_p29` 为纯搬位非变体）。

## xrr 簇（次目标，尽力）——未动

预算耗于主目标 + opp 移植（LA1 `YXIONXL2_concl` 的替代路线发现与 11 件私件移植）。
评估备忘：`xrr_le_1553_p29`/`xrr_le_1553_BB_p29` 需 xrr 单调包络几何（w1 缺口清单"中"）；
`JCYFMRP_V2/V3_p29` 卡 `JCYFMRP_p27`（LA27:490，needs CUXVZOZ）。建议另开专用车道。

## 余 5 sorry 缺口清单（更新）

| # | 叶 | 阻塞根 | 估算 |
|---|----|--------|------|
| 1 | SCS_5M2_IMP_SCS_5T1_p29 | RRCWNSJ_p26(LA26:340 sorry)→scsGeneric；JCYFMRP_p27；终局扇形几何（HL 3579-3949） | 大 |
| 2-3 | JCYFMRP_V2_p29 / V3_p29 | JCYFMRP_p27 sorry（needs CUXVZOZ） | 中 |
| 4-5 | xrr_le_1553_p29 / xrr_le_1553_BB_p29 | xrr 单调包络几何 | 中 |

## 预算记账

- 工具调用 ~70/110；wall ~2.6h（探针 10 轮 + 整文件编译 3 轮 + olean 空窗等待 ~5min）。
- 遇 olean 空窗一次（gate 重编 LocalAuto24.olean 消失），按新规等 2+2 分钟重试通过。
- 交付物：`kit-la29-w2.diff`、本文件、`Evidence.md`、`probes/`（full3.log=整文件闭合后、
  probe10.log=探针 kit 零错、probeax.log=8 件+HIJQAHA axiom 面、probeax2.log=引擎节点归因）。
- 复验配方（编排者）：kit diff `git apply` 后整文件
  `LEAN_PATH=$LP:/tmp/pm12_oleans lean Kepler/Text/LocalAuto29.lean`（预期 RC=0 / 0 error /
  5 sorry 警告）；axiom 复验须以新编译 LocalAuto29.olean 入 LEAN_PATH 首位（旧 olean 遮蔽
  会测到 w1 态）。
