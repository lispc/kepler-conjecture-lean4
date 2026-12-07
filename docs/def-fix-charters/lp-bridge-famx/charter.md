# DEF-FIX 章程：`lp-bridge-famx`（LP 全局桥 X 化）

> **状态：用户已明批（2026-12-07「1 批」）**；执行排在 WO-1（Phase A）→ WO-2（insts 量产）之后
> （依赖序见 `~/c17_backup/lane_snapshots/hlp-unblock-2-w1/HLP-UNBLOCK-REPORT.md` §3）。
> 草案出处：`hlp-unblock-2-w1` 收线报告 §2.3（28 条证据全 file:line）。

## 0. 背景与对象

hLP 两 BLOCKED（pin 载荷归属 / 族·下标归属）同根：我方把 HOL 单 artifact
（证书树自带 `(constraint_type = string × int list × int64 list)` 三元组，
`lp_certificate.hl:3-4,6-12`，验证时经 `get_ineqs`→`select_all`→`transform_le_ineq`→`sum_step`
解析，归属由构造成立）拆成 pin（无族名/下标）+ 空约束表两份、无定理接回语义。

本章程只覆盖**全局层（B3-b2）**；终端层（B3-b1，`TermB.sound` 带 `hpre` 假设形）
不触通道、可独立验收，走 `lp-archivecert-phaseA-w1` 施工单。

**改动对象（已落库 def）**：`LPCoverBridge.ModelSat`（79 族）、`TreeOK`/`treeWalk`、
`LpGeoCore`、`LpArchiveCertified`、`LpGraphCertified`。

## 1. 改动形状

- **新模块 `LpBridgeFix.lean` 定义 X 版**（`famIndicesX` + `ModelSatX` + `LpGeoCoreX` +
  `lpCoverBridgeX`）；旧 79 族版**原样保留作兼容层**。
- 单向加强：`LpGeoCoreX ⇒ LpGeoCore`（`mSatX_liftModel` 投影，
  `LpSemFamX.lean:535-542`）；`lpCoverBridgeX` 与旧桥同形。
- 语义对应（HOL 锚）：`insts` = HOL 三元组的 Lean 形（`FamX × Nat`，系数走 `mults`）；
  `LpSemFamX.semOfX/modelOfX/rowValidOfDatX`（已落库、146/146 族 PASS）= `find_ineqs`+
  `select_all`+`transform_le_ineq` 的合并件；`famIndicesX` = HOL `list_of_elements`
  实例集规则；`ModelSatX.toSem` = 「全模型满足 ⇒ 每个用到的实例成立」。
- 最终接线 = `Assembly.lean:222` 证明体 1 行替换（`…_of_coverX geo cert`）。

## 2. 冻结面

- `Assembly.lean:222` `lpArchiveCertificatesDebt` **签名逐字节不变**（只换证明体）。
- 旧 79 族桥不删不改（兼容层）。
- 与 LP117 边界：本章程全部工作**不触** `nliLpIneqs` 127 条（`LPCoverBridge.lean:252`，
  它仍是 `LpGeoCore` 的显式假设前提）。

## 3. 信任与验收

- 零新增 axiom/sorry/native_decide；全部新定理内核真证。
- 验收 root = `#print axioms` 探针标准三（编排者亲跑）。
- **负控**：把不在 `famIndicesX` 的实例喂给 `toSem` 必须失败。

## 4. 回滚

单 commit revert（新模块 + Assembly 1 行）。

## 5. 执行与账目

- 执行车道（派时建）：`lp-bridge-famx-w1`；预估 330–650 行 + Assembly 1 行。
- 依赖：WO-1 gate 过 + WO-2 insts 量产完成（届时 `famIndicesX` 的实例集有数据可钉）。
- 不批后果（已由用户裁决消除）：全链停在终端层（仍独立可验收）。
