# DELIVERY — lane la33-w2（LA33 战役收官波: `ARDBZYE_p33` + `FYSSVEV_p33` 真体化）

## 状态：**两目标 + 中继件共 3 件真体化（口径 B）**（文件直源 sorry 16 → 13；陈述冻结逐字；
主仓 tracked 零改动；零新 sorried 声明、零新 sorry——新增块只有 3 个真证体 + 纯注释注记）

kit = `~/c17_backup/lane_snapshots/la33-w2/kit-la33-w2.diff`
（基线 HEAD 5ad17d09 的 `lean/Kepler/Text/LocalAuto33.lean`；`git apply --check` PASS @5ad17d09
工作树实测，`git apply --stat` 只许本文件 +92/−12；沙盒 `git apply` 后 `cmp` = BYTE_IDENTICAL
编译通过的 `/tmp/la33w2/Work.lean`。theorem/def 签名集合 diff 为空 = 全部陈述冻结，两目标的
`_hmn : main_nonlinear_terminal_v11` 形参原样。）

## 3 件闭合明细

| # | 件（原 sorry 行, 基线） | 闭法 | axiom 面（shadow 实测, probeax.log） |
|---|---|---|---|
| 1 | `ARDBZYE_p33` (:1645) | 定义级装配（HOL ARDBZYE.hl:2514 逐路线）：`⟨isScs 半: SCS_4T1/4T2_IS_SCS_p33, MMs 半⟩`——`MMsV39 scs4I2` 空支 `Or.inl`；实支按 **HOL 二分**：全 diag 开支 = 冻结叶 `SCS_4I2_IMP_SCS_4T1_p33`，diag 闭支（`push_neg` 取 `(i,j,hd,dist ≤ cstab)`）= 冻结叶 `MM_4I2_IMP_4T2_4T1_p33` 二择一 `Or.inr` 入 `{scs4T1, scs4T2}` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| 2 | `SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33` (:1679) | 同构定义级装配（HOL :2707 逐路线）：isScs 半 = `SCS_4I2_IS_SCS_p33` + `STAB_4I1_SCS_p33`（setOf 成员）；空支 `Or.inl`；全开支 = 冻结叶 `SCS_4I1_IMP_SCS_4I2_p33`；diag 闭支 = **已净证** `MM_4I1_IMP_STAB_4I1_p33`（witness `stab 4I1 i j` 经 `Set.mem_union_right` + setOf ⟨i,j,hd,rfl⟩） | 同上（sorryAx 亦经 `MM_4I1_IMP_STAB_4I1_p33`→`MM_STAN_p33`→`XWNHLMD_MM_p33`→LA24 bank 传递，probeax2.log 归因） |
| 3 | `FYSSVEV_p33` (:1873) | **HOL FZIOTEF_TRANS 逐字路线**（:2881）：中继 = `{scs4I2} ∪ {stab-diag class}`，第一腿 = `SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33 _hmn`；第二腿 = `FZIOTEF_BOTH_p33 {scs4I2} diagclass {scs4I2, stab 0 2}`（`SING_PAD_p33` 单点垫 ×2 + `FZIOTEF_TRANS` `SET_EQ_DIAG_STAB_4I1_p33`（已净证）+ hisT 槽） | 同上 |

三件 `#print axioms` 全名原文见下。sorryAx 来源双重（口径 B，如实记录，**不是债**）：
(i) 型面 `_hmn : main_nonlinear_terminal_v11`（LA1:980 def-sorry，实测 `#print axioms` = `[sorryAx]`）；
(ii) 消费的三片冻结叶。**body 全部真证：文件直译 13 个 sorry 警告 = 全部属终端 case bank 叶，
本 kit 零新增。**

## #print axioms 原文（shadow = 主库全 olean clone + 新 LocalAuto33.olean 顶替；
probes/probeax.log；旧 olean 遮蔽会测到基线态，复验须以新编译 olean 首位）

```
'Kepler.Text.ARDBZYE_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.FYSSVEV_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4I1_ARROW_SCS_4I2_STAB_4I1_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4I2_IMP_SCS_4T1_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MM_4I2_IMP_4T2_4T1_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4I1_IMP_SCS_4I2_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_4I1_p33' depends on axioms: [propext, Classical.choice, Quot.sound]   ← 标准三（消费腿净）
'Kepler.Text.MM_4I1_IMP_STAB_4I1_p33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]  ← 传递自 LA24 bank（XWNHLMD 腿, 既有记账）
'Kepler.Text.main_nonlinear_terminal_v11' depends on axioms: [sorryAx]
```

引擎节点归因（probeax2.log）：`STAB_SCS_p33` / `STAB_4I1_SCS_p33` / `BB_STAN_p33` /
`YRTAFYH_p17` / `SCS_4T1/4T2/4I2_IS_SCS_p33` / `SCS_DIAG_SCS_4I1_02_p33` 均**标准三（净）**；
`MM_STAN_p33` 的 sorryAx = `XWNHLMD_MM_p33`→`LocalAuto26.XWNHLMD_MM_p26`→LA24 `XWITCCN_CASE_*`
bank（既有地图行，非本 kit 新引入）。

## e2e 直源净变化（**主根 reach-map 实测，非估算**；M0'/M1 双跑，见 Evidence）

- 口径：`scripts/e2e_reach_map.lean` 的 sed 探针（import Kepler.Assembly，根 =
  `Kepler.Assembly.the_kepler_conjecture_from_interfaces`；lean `-o` 影子库顶替 LA33.olean）。
- **M0'（原 LA33）**：TOTAL_REACHABLE 2,076,569 / SORRIED **125** / AXIOMS **624**（624 与
  DEMD.md 脊柱探针口径一致，交叉验证 PASS）。
- **M1（新 LA33）**：TOTAL 2,076,**595**（+26）/ SORRIED **126** / AXIOMS **624（恒等）**。
- SORRIED 逐行 diff（M0r/M1c tsv 存档）：
  - 出列 **2**：`ARDBZYE_p33`、`FYSSVEV_p33`（parent = LocalConcl `ARDBZYE_discharged`/
    `FYSSVEV_discharged` wire）。
  - 进列 **3**（全为既有声明、陈述冻结的终端叶，非新声明）：
    `SCS_4I2_IMP_SCS_4T1_p33`、`MM_4I2_IMP_4T2_4T1_p33`（parent=`ARDBZYE_p33`）、
    `SCS_4I1_IMP_SCS_4I2_p33`（parent=`ARROW`）。
- **净 +1（≥0）→ 本 kit 按纪律单独分文件标「编排者裁决」**（见
  `ADJUDICATION-net-plus-one.md`）。两目标从 e2e 直源 sorry 列除名，债根从
  "mnt11 整块" 具体化为三片**已归因**终端叶（叶的公理债根全部在既有 624 公理面内，无新公理）。
- 附：per-root 锥（probe1c.log）：`ARDBZYE_p33` 252→279（sorried = mnt + 两叶）；
  `FYSSVEV_p33` 255→1172（sorried = mnt + `SCS_4I1_IMP_SCS_4I2_p33` + `CLOSED_SY_cs`——
  后者经 ARROW→`MM_4I1_IMP_STAB_4I1_p33`→`XWNHLMD_MM_p33`→LA24 bank，**既有行非新进**）。

## 整文件编译（配方：LEAN_PATH=$LP，单进程 nice -n 19 经 script pty；读时 tr -d '\r'）

- 闭合前（base.log）：RC=0，0 error，**16** sorry 警告（:891/:1382/:1544/:1570/:1576/:1583/
  :1590/:1608/:1615/:1622/:1629/:1637/:1645/:1651/:1679/:1873）。
- 闭合后（full2.log，存档）：**RC=0，0 error，13 个 sorry 警告**，净减 3。余 13（新行号）=
  `GSXRFWM1_p33`(:904)、`SCS_4I2_IMP_SCS_4T1_p33`(:1395)、`ear_acute_p33`(:1557)、
  `SCS_4I2_STRAIGHT_p33`(:1583)、`SCS_4I2_STRAIGHT_ALL_p33`(:1589)、`EDGE_EQ_2_4I2_p33`(:1596)、
  `EXPAND_DIAG_4_DIST_p33`(:1603)、`EDGE_EQ_2_4I2_1_p33`(:1621)、`EDGE_EQ_2_4I2_2_p33`(:1628)、
  `EDGE_EQ_2_4I2_3_p33`(:1635)、`EDGE_EQ_2_4I2_ALL_p33`(:1642)、`MM_4I2_IMP_4T2_4T1_p33`(:1650)、
  `SCS_4I1_IMP_SCS_4I2_p33`(:1687)。

## 缺口清单（终端 case bank，farm 族——按裁定不硬凑，三叶保持 sorry、陈述冻结）

| # | 叶（新行号） | 阻塞根（HOL 源实证） | 估算 |
|---|---|---|---|
| 1 | `SCS_4I2_IMP_SCS_4T1_p33`(:1395; HOL ARDBZYE.hl:1357) | `Rrcwnsj.RRCWNSJ`（scsGeneric 巨人）+ `JCYFMRP_V3`（needs CUXVZOZ）+ `Jlxfdmj.JLXFDMJ` 巨人；`XWNHLMD_MM` 腿已净（LA26 twin, sorryAx 站位在 LA24 bank） | 大（farm 族） |
| 2 | `MM_4I2_IMP_4T2_4T1_p33`(:1650; HOL :2339) | `SCS_4I2_STRAIGHT_ALL`(:1589) ← `SCS_4I2_STRAIGHT`(:1583) ← `ear_acute`(:1557) ← terminal_nonlinear（y5 ≥ 3 ⇒ dih < π/2 终端非线性）；余腿 `ASSUME_MIN_DIAG`/`SCS_4I2_3_LE_A`/`DIST_DIAG_2_CASES_EQ_3`/`XWNHLMD_MM` 本文件已净 | 大（farm 族） |
| 3 | `SCS_4I1_IMP_SCS_4I2_p33`(:1687; HOL :2575) | 同 1（RRCWNSJ + JCYFMRP_V3 + JLXFDMJ） | 大（farm 族） |
| 4 | `EDGE_EQ_2_4I2` 族 5 件(:1596-:1642; HOL :1965/:2118/:2235/:2256/:2282) | `CUXVZOZ` 巨人 + `SCS_4I2_GENERIC`（scsGeneric 腿）+ `SCS_4I2_STRAIGHT` + `Rrcwnsj.BB_RHO_NODE_IVS`（rho-node/ivs 终端几何） | 大（farm 族） |
| 5 | `ear_acute_p33`(:1557; HOL :1751) | terminal_nonlinear 本体（main_nonlinear_terminal_v11 的 y-row 实例） | 大（farm 族） |
| 6 | `SCS_4I2_STRAIGHT/_ALL_p33`(:1583/:1589; HOL :1813/:1919) | 同 5（消费 ear_acute） | 大（farm 族） |
| 7 | `EXPAND_DIAG_4_DIST_p33`(:1603; HOL :2084) | 同 4 | 大（farm 族） |
| 8 | `GSXRFWM1_p33`(:904) | 本波范围外（LA33 头注既有记注） | 不变 |

三叶闭后 LA33 的 e2e 直源预期再 −3（届时 ARDBZYE/FYSSVEV/ARROW 的 sorried 根仅余 mnt11——
若 mnt11 同步收口即全线标准三，受 farm 族排期支配，不属本车道）。

## SF 提案

无（未改任何陈述；零新声明；纯体替换 + 注释注记）。

## 预算记账

- 工具调用 ~68/110；wall ~1.2h。
- olean 空窗一次（gate 重编 LA24.olean 消失 ~11:26，等 2 min 重试通过）。
- 工具坑（重要，建议记档）：`lean -o` 影子 olean 的 private 常量名按**编译期文件相对路径**
  mangling——`blean/Kepler/Text/...` 路径产出 `_private.blean.Kepler.Text.LocalAuto33.…`，
  reach-map 的 `isKeplerName` 过滤（`Kepler.`/`_private.Kepler.` 前缀）静默丢 207 个 LA33
  private 可达节点（首跑 master TOTAL −205 假象，histogram 定位 LA33 512→305）；改用
  `bleanroot/Kepler/Text/LocalAuto33.lean` 相对路径重建后 private 名恢复
  `_private.Kepler.Text.LocalAuto33.…`，数字全一致（envM1b.log: LA33_DECLS 248 / NO_VALUE 0）。
  **sorried 记账不受影响**（LA33 的 master sorried 行全 public；M0/M1 的 2 条 private 行
  属 LA35/LocalConcl，两侧恒等）。
- 交付物：`kit-la33-w2.diff`、本文件、`Evidence.md`、`ADJUDICATION-net-plus-one.md`、
  `probes/`（full2.log=最终整文件、base.log=基线 16、probeM0r.log=主根 M0'、
  probeM1c.log=主根 M1 修正、probeax.log=axiom 面、probeax2.log=节点归因、
  probe1c.log=per-root 锥、M0r/M1c_sorried.tsv=逐行 diff 底稿）。
- 复验配方（编排者）：kit diff `git apply` 后
  `LEAN_PATH=$LP lean Kepler/Text/LocalAuto33.lean`（预期 RC=0 / 0 error / 13 sorry 警告）；
  axiom/e2e 复验须以新编译 olean 顶替影子库首位（旧 olean 遮蔽会测到基线态），且影子 olean
  构建须用包根相对路径（见上坑）。
