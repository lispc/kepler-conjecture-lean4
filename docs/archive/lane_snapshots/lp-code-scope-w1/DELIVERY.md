# DELIVERY — `lp-code-scope-w1`

> 2026-12-05 ｜ 零 Lean、只读 ｜ 主仓 tracked 零改动 ｜ 快照
> `~/c17_backup/lane_snapshots/lp-code-scope-w1/`（0 symlink，SHA256SUMS 全备）
> 主仓开工 HEAD `6e83970d1928dbc68768c6daaf28d7b6d9a7765d`

## 判词：`LP-CODE-SCOPE-CONDITIONAL`

两个条件（满足后 8–15 周 wall、2–3 lanes 可收线）：

1. **DEF-FIX（内部接口）**：`LPCoverBridge.ModelSat` 只量化 `Fam` 79 族，
   实测 **90.9% 的 bound 终端（38,999/42,889）至少含一个 `Fam` 外的行**
   （212 个 bound 族名中 142 个 out-of-Fam；2.6% 实例）。`LpGeoCore`（79）
   与 `LpArchiveCertified`（216）类型接不上 ⇒ 需新增 `ModelSatX`
   （`FamX` 非 main 147 构造子 = 225 族；语料 216）+ `famIndicesX`，把两前提重述到 `LpVarX`/`LpPointX`；
   冻结债务语句、`Assembly.lean:222` 签名、验收根均不变。**需用户/编排者批**。
2. **Phase A 微探针**：payload 等值（`pin.lp = coreOfLit`）单条 `decide`
   ≤0.5 s；若 0.5–2 s 由编排者决定（全量 ≤24 CPU·h，会顶 150 h 上沿）；
   >2 s 或失败比例 >5% = `BUDGET_EXHAUSTED`（不是数学 NO-GO）。

**不是 NO-GO**：2 个审计 BLOCKED 均有零新公理的解（§3）；复用资产比审计
估计多（FamX/LpTerm/W6Align/LpLitP）；M-05 pin 在跑 14,750+ fail=0；
pilot 已证叶片装配 0.13 h。**不是 OK**：上述两条未满足。

## 最值得先做的 5 条

1. **批 DEF-FIX（0 机时，先做）**：按 `docs/def-fix-charters/` 立章程，
   写 `LpBridgeFix.lean`（50–150 行）把 `LpGeoCore`/`LpArchiveCertified`
   重述到 `ModelSatX`/`LpVarX`。不批，则 `LpArchiveCertified` 永远只能
   停在“终端层 + `hpre` 假设”（Phase A 可独立验收，但全链不闭合）。
2. **发 `lp-archivecert-phaseA-w1`（1.5–2.5 周，1 lean）**：`LpSoundR` +
   `LpSemR` + `LpTermB` + 1 图（`204880136538_t0000`）+ 1 chunk
   （`lpEasyIds00` 250 条）+ 5 负控 + `#print axioms`。它定标 payload 成本，
   并证明“bound 路线 = `checkDualCMTF` + 主行”可复用 `TermX` 模板。
3. **发 `lp-modelsatx-w1`（2–4 周）**：`famIndicesX`（148 族）+ `ModelSatX`
   （语料 216 / 展开 225 族）+ `ModelSatX.toSem`；与 Phase A 并行。先做 1 个 250 条 chunk 的
   `hpre` 闭合，再扩全量。
4. **`LpGeoCore` 走 3 个 checkpoint（6–10 周）**：① P 构造 + 79 族（复用
   `LpSemantics` 净 ~880–1,200 行 + TameLp y 界）；② 146 族（105 `ineq*`
   走 `LpIneqs`，41 个非 `ineq` 走定义/界）；③ `MainSat`（HOL `lnsum_ineq`
   新移植，全树无现成件）。**不要**一次发 9–18 周大车道。
5. **树层（4–7 周）但先做 1 棵**：W6Align 已给 19,715 条 `CertOf`；
   缺 `∀ L` 装配（150–350 行）+ 10 型 `bc/cg`（800–1,500 行）。先做
   1 棵 quad/pent 树（P4 的根图）验证 `TreeOK` + 叶复用 Phase A。

## 关键数字（MEASURED，本车道）

- bound/infeasible/root：**42,889 / 189 / 19,237**（root = 44.9% 的 bound，
  单终端、无 split，是 Phase A 的天然首片）。
- 族：`Fam` **79**、`FamX` **148**（inl+main+146）、全库族名 **216**
  = 212（bound）+ 4（infeasible-only：`ineq116/y9_def_neg/y9_hi/yy7`）；
  bound 里 **70 in-Fam + 142 out-of-Fam**；out-of-Fam 实例 2.6%，
  但 **90.9% 的 bound 终端**至少一条。
- 已有可复用：`LpSemFamX` 1,454 + `LpSemKitX` 216 + `LpCoreX` 280 +
  `LpTermX` 135 + `LpTermP4` 375 + `LpLitP*` 10,835 + `LpSemantics` 1,377 +
  `TameLp` 11,033 + G5 1,316 + `W6Data` 7.3 MB + `W6Align` 45k 行。
- 新证 bottom-up：**4,100–7,900 行手写**（审计 3,000–5,900 是乐观下沿；
  差在 10 型 split `extra_ineqs` + DEF-FIX/TermB 通用层）；生成数据另计
  （字面表 8.6M 行 / 紧凑编码 0.1M 行）；车道周 **14–24**（审计 9–18
  偏乐观），2–3 lanes wall **8–15 周**。
- 代码侧编译机时 ESTIMATE **≤15 CPU·h**（payload 0.1–6 h + 数据 1.4–8.7 h），
  不含已花的 pin 88 h / checker 53 h；**不改变** hLP 88.1 CPU·h 的账。

## 边界（随判词引用）

- 本 scope 只覆盖 hLP 的 42,889 bound + 189 infeasible 的语义/保真代码。
- **不含 LP117**（127 条 `nliLpIneqs`，6.8M pass 叶，HOL ≈1,136.5 CPU·h）——
  `LpGeoCore` 只消费 `LpIneqs` 作为假设；不含 `lp_main_estimate` 的 NLI 侧成本。
- 不含 585 trust-base 的任何改动；不新增 axiom/sorry/native_decide。
- pin 载荷归属的 hash 方案被**否**（哈希不单射，不能当证明）；本报告用
  `LpLitP{p}` 字面行 + 纯 Int `decide`，不需要新信任假设。
- `LpSemantics` 目前在 `lean/legacy/`，不在 `Kepler.*` glob；复用需移回
  `lean/Kepler/Text/LP/`（namespace/FQN 不变），不影响 `KeplerText` 默认锥。

## 产物

- `LP-CODE-SCOPE.md`：A 模块/接口图、B 复用三栏、C 2 BLOCKED、D 车道、E 判词。
- `Evidence.md`：E1 行数、E2 计数、E3 族普查、E4 复用 file:line、E5 BLOCKED 原文、
  E6 W6Align、E7 探针数据、E8 复跑、E9 UNRESOLVED。
- `PROGRESS.md`：1 页计划（开工时）。
- `gen/`：`measure.py`、`scan_bound_fams.py`、`scan_bound_terms.py`、
  `scan_infeas_fams.py` + 输出 TSV/JSON/TXT。
- `SHA256SUMS`：快照内全部文件；0 symlink。
