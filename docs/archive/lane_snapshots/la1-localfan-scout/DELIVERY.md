# DELIVERY — la1-localfan-scout（2026-10-23，基线 aff2188a）

建议立案 SF 共 3 枚（A 级 1 + B 级 2），另附 1 枚打包项。详细证据见
`la1-localfan-scout.md`；机器证据 `probeB.lean`/`probeE.lean`/`PROBE_OUTPUT.txt`。

## SF-1（P0，A 级）LA7 foundation 桩 + BGMIFTE 加无孤立前提

- 陈述变更：以下桩的 hypothesis 追加 `hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E`
  （陈述冻结豁免申请）：
  - LA7:1073 `RHO_NODE1_INJECTIVE`、:1079 `IVS_RHO_NODE1_IN_V`、
    :1084 `LOCAL_FAN_ITER_IVS_RHO_NODE_IN_V`、:1090/:1096
    `LOCAL_FAN_ORBIT_MAP_EXPLICIT(_IVS)`、:1102 `ITER_IVS_RHO_IDD`、
    :1108 `ITER_RHO_IVS_IDD`、:1114 `LOFA_IMP_ITER_IVS_RHO_NODE_ID`、
    :1120 `GENERIC_LOCAL_FAN_AZIM_POS`；
  - LA7:1741/:1749/:1757/:1764 FAN_PERIMETER 族；:1691 BGMIFTE（修复其
    结论 1/3 的证明输入；建议对 BGMIFTE 的 hypothesis 同步加 hedge）；
  - 跨文件同病：LA14:696/:704/:715、LA35:1157/:1171、LA36:805、
    LA37:222/:398（LA37:398 在弱编码下**无条件假**：孤立点给
    `{v, junk} ∈ LHS \ E`）。
- 理由：LA1 `LocalFan`（LA1:157）dart 底座缺 HOL `darts_of_hyp` 的孤立点
  自环（localization.hl:40-44/:66）；junk 顶点不受约束。机器反例链已闭合
  （ε junk-collapse 可证 + 双点见证；probeB 全绿，模一个标准 genericity
  实例存在性论证）。
- 施工路径（修复波即 W6a）：`localFan_p3.of_LocalFan_noIso`（AzimBridge:953
  已真）+ `hno_of_no_isolated`（:859）+ LA5 p2-kit。
- **打包项**：LA2:1488 与 LA7:1090 同名 `LOCAL_FAN_ORBIT_MAP_EXPLICIT`
  使 LA7 不能 import 忠实世界——建议同一 SF 内裁决改名其一，否则修复波
  只能在 LA7 同文件重建 kit。
- 影响面：全部受害者为 sorry，零已证消费者，无涟漪；w5b 已闭合两枚免疫。

## SF-2（P1，B 级）LA1 `Generic` affGt→affGe

- LA1:121-122：HOL localization.hl:103 用 `aff_ge`；LA1 用 `affGt`，前提
  严格偏弱 = 消费定理结论偏强（危险方向，有假风险）。`affGt ⊆ affGe` 严格
  （`0 ∈ affGe\affGt`，probeE 机器证）。
- 影响面：BGMIFTE/`GENERIC_LOCAL_FAN_AZIM_POS` 前提、LA14/LA31、
  `scsGeneric`→LA18/22/23/25/26/27/29/33（均 pending）、`BBsV39` 定义层。
- 注意：LA1:118 `Circular` 行的 `affGt` 忠实（HOL aff_gt），**勿连带改动**。
- 零已证消费者；修复方向安全（前提变强）。

## SF-3（P1，B 级）LA2 `circular_p2` affGe→affGt

- LA2:273：HOL localization.hl:107 `circular` 用 `aff_gt`；LA2 用 `affGe`
  （镜像误差，w5b 判断证实）。后果：`circular_p2 ↔ ¬generic_p2` 恰互否、
  丢失 HOL 开/闭非对称结构；消费者 `KCHMAMG`（LA5:5018，sorry）结论偏强。
- 连带核查已完成：LA6:473 平凡件不受影响；`lunar_p2`（= ¬circular_p2 ∧ …）
  定义内部一致随 SF 收紧；`generic_p2`（LA2:268）忠实勿动。
- 修复方向安全（circular_p2 作为前提变强）。

## 不建议立案

- wedge-相交排除引理（w5b 提议的修复路线 (b)）：只覆盖 2 处凸前提桩；
  HOL 不走此路（无孤立点是 self-pairs+dih2k 计数的内部定理）；凸世界
  junk 可满足性未排除——引理本身可能是假的。如要走需先独立 mini-侦察。
- 定义级修复（LocalFan 改 `dartOfFan`/忠实 HYP 底座）：最忠实但 blast
  radius 16 文件 + SCS 定义层，留作未来「LocalFan 孪生定义合并」大项。

## 给 W6a 的裁决

**需先修陈述，不可按现陈述开填**：LA7:1073-1128 块 7 枚不可证 + 4 枚
疑似假（机器反例模实例存在性）。SF-1 拍板后可开；不拍板则改道
（p2 世界迁移被同名冲突阻塞，wedge 路线风险自负）。
