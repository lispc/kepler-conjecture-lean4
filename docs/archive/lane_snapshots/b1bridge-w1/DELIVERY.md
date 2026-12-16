# DELIVERY — b1bridge-w1（B1 dihY 桥族 17 条 S3 内容预备）

基线：主仓 HEAD `b8085328`（开工 `git log -1` 记录；任务书基线 3e5039c1 之后）。
主仓 tracked 文件零写入；零 `lake`/`lean`/锁；shell 仅只读。全部产出在本目录。

## 1. 清单

| 文件 | 内容 |
|---|---|
| `TASK.md` | 任务书（原样） |
| `PROGRESS.md` | 两次快照（开工 ~55min / 收尾） |
| `b1-family-map.md` | 族画像（17 条表：桩锚/bank 行/case JSON 态/认证支/S3 类/阈值/S1 端点）+ 公共核清单 K0-K5 + 方法与证据链 |
| `drafts/B1Common.lean` | 公共核：K0 π 锚、K1 `iteTree_eq_atn2`（A2 逐字，任意 A S 通用）、K2 `atn2_atom_eq_dihY` 定义锚（rfl）、K3 方向收尾微件、K4 S1 常数桥（√8/2.1 全证 + 2hplus/2hmin 4 条 sorry 占位注明期望战术）、族级骨架 `glue_dihY_lt/gt` 与 `glue_gamma4_dihY`（体全证零 sorry，cert/hmem/hCore 全具名前提槽）、K5 储备核登记 |
| `drafts/B1GCKBQEA.lean` | **族首例完整展开**（含 S0/S1/S2 全坐标、S3 期望全证式、S5 norm_num 收尾、落库接线注记） |
| `drafts/B1{BIXPCGW1738910218a2, BIXPCGW7080972881a2, BIXPCGW6652007036a2, RQWUDDU}.lean` | 纯 dihY 克隆 4 条（盒/阈值/方向各异，S2 全坐标） |
| `drafts/B1QITNPEA3725403817.lean` | A2 在飞件指针登记（不重写桥；增量核验记录） |
| `drafts/B1QITNPEA{3848804089, 5814748276, 6206775865, 5653753305, 2134082733, 9939613598}.lean` | B3+B1 复合 6 条（hCore 具名前提槽形，本族侧零 sorry；3848804089 为模板首例且 161 点零差验证） |
| `drafts/B1{TEWNSCJ, PEMKWU}.lean` | B4+B1 复合 2 条（spine 常数核对；PEMKWU 含 id 漂移核对结论：PEMKWKU.json 的 id 字段 = PEMKWU，文件名漂移非内容漂移） |
| `drafts/B1{TXQTPVC, BIXPCGW7274157868a, QITNPEAv24003532128}.lean` | 「认证支无显式 dihY」3 条（S3 归 B4/B3/B2 车道的接口草案 + 本车道发现记录） |

共 18 个 .lean（公共核 1 + 逐条 17），全部文件头带 `-- DRAFT 未编译: <风险>`；
sorry 仅存于 B1Common 的 4 条 S1 桥占位（期望战术已注明）+ 各文件头注记，
无任何「硬凑」步骤。

## 2. 公共核计数

- **关键路径核 3 条（全代数）**：K0（π 锚）+ K1（iteTree↔atn2，族桥一次性
  本体）+ K2（dihY 定义锚）；辅 K3（方向收尾）与族级骨架 3 个（全证）。
  覆盖 **14/17 条**（#1-#14：6 纯 dihY + 6 B3+B1 + 2 B4+B1）。
- **K4 S1 常数桥 5 条**：√8、2.1（A2 已实测方向）、2hplus 上/下、2hmin 下，
  服务 11 条的 S1 槽。
- **储备核 2 条（0 消费）**：K5 = GiFactorization `deriv_rad2Xcomp_y1` /
  `strictMonoOn_rad2X_y1`（端点即极值）——17 条 prog 数据（atan 指纹 + 逐点
  零差）证明关键路径**无单调性/导数需求**；启用场景 = B0 校准批发现发射器
  改用单调包络（届时 MKFKQWUhalfwt 首例即校准点）。
- 3 条（TXQTPVC/BIXPCGW7274157868a/QITNPEAv24003532128）的认证支无显式
  dihY：其 S3 分别归 B4/B3/B2，TSV 的 B1 标签为保守记账（族地图 §3 表）。

## 3. 族首例选择理由

**GCKBQEA**（runbook §2 批次 2 首条）：A1 盒（S1 仅 √8 桥，最薄）；单目标
**下界向**（prog = dihY − 303/500），与 A2 的上界向互补，正好校准 K3 的
方向收尾与 `dihY_gt` 骨架；证书在盘、id 无漂移、ops=1067/ite=3 为族内最小
构建量；65 点零差已预验 S3 恒等式。

## 4. 风险（三条内）

1. **发射漂移**：全部桥以「发射 prog 与 A2 ite 树逐支同构」为前提（GCKBQEA
   头 8 指令已核）；若 emit_lean.py 版本变化改写分支形，K1 需按新树重证
   （拦截点 = 发射后 diff prog 头指令，成本小时级）。
2. **simp 集合校准**：S3 的 dsimp/simp-only 名单（Dyadic.toReal_int、
   Int.cast 系、transReal 展开）未经构建验证——B0 校准批 + GCKBQEA 实测
   一次定标；B3+B1 的 hCore 规模（~63 ite 树、20 原子 rw）是 B3 首例批
   最大实测项。
3. **签名以 B0/A2 为准**：所有陈述形状按任务书标注「以 B0 校准后签名为
   准」；A2 落地后需按第二个实证点复核具名前提槽代入形（glue-slots §5）。

## 5. 对下游的移交项

- B0 校准批：K4 的 4 条 sorry 桥（期望战术已注明）+ GlueTemplate S3 写法定标。
- B3 首例批：6 条 B3+B1 的 hCore 证明（本车道已给出精确陈述与常数）。
- B4 首例批：TEWNSCJ/PEMKWU hCore + P25 private 桥复用决策（runbook §4）。
- B2 首例：QITNPEAv24003532128 的 eta_y 桥（atan=0 证据免其 dihY 负担）。
- 编排者：B1 批发射前把族地图 §3 表与 case JSON 逐条核对（尤其 PEMKWU
  文件名漂移与 QITNPEA3725403817 在库证书复用）。
