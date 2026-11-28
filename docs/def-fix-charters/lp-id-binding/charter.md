# DEF-FIX 章程 — `lp-id-binding`：LP 终端证书从索引盲到 id 索引钉定

> 状态：**用户 2026-11-28 明批方向 A（pin-target 升级；最终语句不变）**。
> 本文件是章程/实施规格；代码按阶段落（章程 → 单叶 pilot → 189 infeasible
> re-target → 42,889 bound generator）。
> **阶段 2（单叶 pilot）2026-11-28 PASS**：`PilotPin.lean` 落库；RC=0 / 0 error /
> 0 warning，`pilotPin`/`pilotPinned`/`pilotCertified` 全标准三；负向 N1–N5 与
> ERRATA E1–E5 见 §8.1、§12。
> 对象：`lean/Kepler/Text/LP/LPCert.lean:61` 的 `LpTerminalCertified`、
> `:77` 的 `LpTerminalInfeasibleCertified`，以及 LP 骨架叶
> **42,889 bound + 189 infeasible**（`LPIds.lean` 43,078 个 id）。

## 1. 为什么走 DEF-FIX 通道

本次改的是**证书谓词的定义/语义**（`String → Prop` 的体），不是某条最终定理的
陈述：

- 旧 `LpTerminalCertified (_id : String)` 的 `_id` 未进入命题；`AllLpTerminalCertified`
  的逐 id 量化退化为同一命题。任何一张合格证书可见证任意记录 ⇒ 一张证书可
  “闭合”全部 43,078 条，数量对上、内容不绑（与 `CertifiedIneqHolds` 的
  `else True` 回落同型，AGENTS §1 点名必须修）。
- 旧 `LpTerminalInfeasibleCertified (_id : String)` 同样 `_id` 盲；189 条当前
  逐条真闭，但类型不阻止跨记录套用同一 Farkas core。
- 修复形状已由 `LPSchema.lean:333` 的 `LpTerminalPin (id : String)` 给出：
  id 进类型索引，`idCanonical : id = lpRecordId graphId ti` 把 id 钉到
  “图 × DFS 终端序”。本 DEF-FIX 把它从 schema/样板升级为**叶层契约**。

按 `AGENTS.md` §2：定义改动只走 DEF-FIX 通道，本文件即章程。

## 2. 旧定义（逐字）

```lean
def LpTerminalCertified (_id : String) : Prop :=
  ∃ (lp : LPCM) (d : ℕ) (Y : List Int) (D : ℕ) (G : Int),
    checkDualCMTF lp d (ITree.ofList Y d) Y D G = true ∧
      (G : Int) < 12 * (D : Int)

def LpTerminalInfeasibleCertified (_id : String) : Prop :=
  ∃ c : LpFarkasCore, farkasCheck c = true
```

`LPCert.lean` 头注已登记该缺口（“本谓词对 `id` 不敏感……静默退化风险”），
当前防线是纪律（叶闭合只准走该记录自己的产物模块），不是类型系统。

## 3. 新定义（pin 形）

### 3.1 bound（已在 `LPSchema.lean:333`，不改）

```lean
structure LpTerminalPin (id : String) where
  graphId : String
  ti : Nat
  idCanonical : id = lpRecordId graphId ti
  lp : LPCM
  d : Nat
  Y : List Int
  D : Nat
  G : Int
  check : checkDualCMTF lp d (ITree.ofList Y d) Y D G = true
  bound : (G : Int) < 12 * (D : Int)

def LpTerminalCertifiedPinned (id : String) : Prop := Nonempty (LpTerminalPin id)
```

`LpTerminalPin.toCertified : LpTerminalPin id → LpTerminalCertified id` 已证。

### 3.2 infeasible（**已存在，直接采用**：`LPSchemaFarkas.lean:179`）

> **ERRATA E2（2026-11-28 pilot 实测）**：本节原写的裸 `c : LpFarkasCore / check`
> 版本不落地。仓内已有更强的记录级形状（abbrev 实例化同一泛型壳
> `LpInfeasPin id LpInfeasCert LpInfeasCheck`，零第二套 id 机制）：

```lean
structure LpInfeasCert where
  case : LpTerminalCase          -- 记录原案（precision/infeasible 旗标/约束/目标/界）
  core : LpFarkasCore            -- Farkas 内核核

def LpInfeasCheck (c : LpInfeasCert) : Prop :=
  c.case.infeasible = true ∧ farkasCheck c.core = true

abbrev LpTerminalInfeasiblePin (id : String) :=
  LpInfeasPin id LpInfeasCert LpInfeasCheck

def LpTerminalInfeasiblePinned (id : String) : Prop :=
  Nonempty (LpTerminalInfeasiblePin id)
```

`toCertified` / `toInfeasExists` 已在该文件证毕；pin 的 `case` 字段是
**记录原案**（比裸 Farkas core 强）。189 叶的缺口是 **`case : LpTerminalCase`
的全量字面量**（现有 `T*` 模块只有 rows/rhs/mults），不是 pin 形状。

## 4. 叶契约与最终语句

- 42,889 条 bound 骨架叶：声明目标从 `LpTerminalCertified "<id>"`
  改为 `LpTerminalCertifiedPinned "<id>"`；闭合 = 产物模块的
  `def pin : LpTerminalPin "<id>"` + 叶内 `⟨pin⟩`。数据未到的叶仍保留
  `sorry`，只是目标改为 pinned 形。
  **ERRATA E3**：单行 `LpTerminalPin.toCertified pin` 是**冻结目标**的桥，
  不是 pinned 叶的闭合；`toCertified` 只出现在片装配层的冻结转发。
- **ERRATA E1（pilot 实测，阶段 4 的硬前提）**：174 个骨架文件每个都自带
  片装配 `lpAll<Chunk> : AllLpTerminalCertified <ids>`（真实 ~250 条 `exact`
  分发，非 sorry）。旧装配末条 `· exact lpT<last>` 能过，**全靠旧谓词体不含
  id 的 defeq**；pinned 叶下该 defeq 消失。生成器必须同时发 pinned 片装配
  （`lpAll<Chunk>Pinned`，末条 `rcases hid with rfl | hnil`）与冻结桥
  `theorem lpAll<Chunk> := AllLpTerminalCertifiedPinned.toCertified lpAll<Chunk>Pinned`，
  否则 `LPAll` 全链断。模板见 `lean/scripts/lppin/pin_emit.lean.tmpl` 发件 2。
- 189 条 infeasible 叶：目标从 `LpTerminalInfeasibleCertified` 改为
  `LpTerminalInfeasibleCertifiedPinned`；用已有 Farkas core 构造 pin，
  逐条重定向（机械改写 + 编译）。
- **最终 `lpArchiveCertificates` / `lpArchiveCertificatesDebt`
  （`Assembly.lean:222/:232`）的签名与陈述逐字节不变。** `LPCert` 是
  Assembly 零 import/零被 import 的旁挂层；`AllLpTerminalCertifiedPinned.toCertified`
  推出旧注册表给 `LPAll` 消费。
- 本改动改变的是**生成骨架叶的声明类型**；最终定理陈述不变。用户
  2026-11-28 已批方向 A；骨架叶视作定义的生成视图，随定义迁移。

## 5. 迁移/生成器

1. 产物模块（`socert.py --col-major`）：在现有 `(lp, d, certY, certD, certG)` +
   `dual_check`/`gamma_lt` 之外，增发 `graphId`、`ti`、`idCanonical`（`decide`）
   与 `def pin : LpTerminalPin "<id>"`；叶文件只写 `LpTerminalPin.toCertified pin`。
2. 174 个骨架文件由生成器整批重发（不是手改 42,889 次）；`LPIds.lean` 不变。
   每个文件同时发 **pinned 叶 + pinned 片装配 + 冻结桥**（ERRATA E1）。
3. `LPAll.lean`：注册表升级为 `AllLpTerminalCertifiedPinned`（bound）+
   `AllLpTerminalInfeasibleCertifiedPinned`（infeasible），再用两条
   `toCertified` 转发到冻结注册表。
4. 189 条 `Kepler/LP/T*`：在各自 Farkas core 上补 `graphId`/`ti`/`idCanonical`，
   重定向到 infeasible pinned 目标。
5. 单叶 pilot：`PilotCM204880136538`（id `"204880136538_t0000"`，
   `LPLeafRoot00.lean:18`）先走一遍 pin + 单行闭合，量 olean/墙钟/RSS。

## 6. 信任模型与边界

- pin 保证：**见证与 id 同类型索引、id 为 `graph × ti` 规范值**
  （`idCanonical`）；跨记录借产物模块的 pin 是类型错误。
- 仍由产物模块/生成器承担：`lp` 数据 = 该记录真实族实例 LP（scout G5 的
  族线性化语义钉死，不在本层；与 `LPCert` NEEDS ② 同案）。
- 不新增 axiom/sorry/native_decide；`checkDualCMTF`/`farkasCheck` 及其
  soundness 不变；585 信任基座不动。

## 7. 影响面

- **根面无关**：`LPCert`/`LPSchema` 不在 `Kepler.Final` 锥；42,889 bound 叶
  今天 0 olean、对 `sorryAx` 贡献 0；`lpArchiveCertificatesDebt` 仍保留 1 条
  hLP `sorry`。SORRIED 48 / 根面 589 不变。
- **LP 债计数不变**：42,889 条 bound 仍按 LP-debt 记（`sorry_census` 的
  LP-debt 42,889）；本 DEF-FIX 不把任何一条算作已闭。
- **F 的压缩卡**：本 DEF-FIX 是卡 2（LP）D1 不作废的前提；不做则批量闭合是
  “假对齐”。

## 8. 验收

- 1c pilot：`LpTerminalPin "204880136538_t0000"` 构造成功；`pinned` 与
  冻结转发均 RC=0；`#print axioms` 标准三；记录 olean/墙钟/RSS；负向
  （另一 id 的类型错误 / 错误 `idCanonical`）有据。
- 189 infeasible：189/189 新目标编译 RC=0、0 error；抽检公理标准三。
- 42,889 bound：生成器重发后文件数/声明数/`sorry` 数不变；抽检 pinned 目标；
  `LPAll` 两条转发类型检查通过。LP 数据本身仍按 deferred-compute 记账。
- 全链：`lpArchiveCertificates`/`lpArchiveCertificatesDebt` 源字节不变；
  `check_acceptance_targets`/`sorry_census` 七项 pin 不变。

### 8.1 阶段 2 实测（`lp-pin-1c-w1`，2026-11-28）

- **pin 构造**：`lean/Kepler/LP/PilotCM204880136538/PilotPin.lean`（49 行）；
  `idCanonical := by decide` 一次通过；`pilotPin` / `pilotPinned` /
  `pilotCertified` 三条均 `[propext, Classical.choice, Quot.sound]`，0 error /
  0 warning / 0 sorry。
- **单价**：PilotPin 4.88 s / 5.64 GB / 19,720 B olean；从零全链（LPFarkas
  2.60 + LPCert 13.15 + LPSchema 4.18 + Data 54.51 + Assembly 44.87 + PilotPin
  4.88）124.19 s。`LPIds` 单件 118.15 s / 18.44 GB / 71.4 MB olean：阶段 4
  开工前须单槽编一次。
- **负向**：N1 错 id 直接使用 = 类型错误（`LpTerminalPin "<id0>"` vs expected
  `"<id1>"`）；N2 错 `idCanonical` = `decide` 证伪；N3 另一 graphId 的 pin
  不可互换；N4 反命题 `decide` 可证；N5 **诚实边界**：pin 只钉 id↔(graphId,ti)，
  不钉 payload 归属——`LPCert` NEEDS ②（LP 数据语义）仍在本 DEF-FIX 之外
  （**ERRATA E4**：阶段 4 验收不得据 pin 关闭 NEEDS ②）。
- **infeasible 形状**：用真实 `Kepler.LP.T161847242261t0082` 的 `rowCore` /
  `row_check` 灌 `LpTerminalInfeasiblePin`，RC=0 / 标准三（3.60 s）；缺
  `case : LpTerminalCase` 全量字面量（见 §3.2 ERRATA E2）。
- **环境**：主仓 `.lake-432/.../shadow/` 有 4 条指向 4.36 `.lake` 的符号链接，
  copy 式开池会继承；开池后应删 `pool/shadow` 并核查 `find -type l` = 0
  （**ERRATA E5**）。

## 9. 回滚

单 commit 回滚：删除 `PilotPin.lean`（阶段 2）；阶段 3/4 再随生成器回滚。
`LpTerminalCertified`/`LpTerminalInfeasibleCertified` 旧定义与 `LPAll` 转发
保持向后兼容（pin 层是加法）。

## 10. 分阶段

1. **章程**（本文件）——零 Lean。
2. **`lp-pin-1c-w1`**：单叶 pin pilot + 单价/形状/负向证据（Lean，≤1）——
   **完成 2026-11-28 PASS**（§8.1）。
3. **189 infeasible re-target**：pin + 重定向（Lean，机械）；前置 = 逐记录
   `case` 字面量。
4. **42,889 bound generator**：生成器 + 叶目标 + pinned 片装配 + 冻结桥 +
   `LPAll` 转发（Lean/生成器；LP 数据仍等重跑）。
5. **LP 数据/覆盖桥**：deferred-compute，另案。

## 11. 开放项

- 189 infeasible 的 `case : LpTerminalCase` 全量字面量不在 pin 形状内；需
  生成器从 `parse_lpcert` 解码或另立数据导出。
- 是否在 pin 上再加图/LP 数据的哈希字段（全数据绑定）——本 DEF-FIX 不做，
  留作后续；当前 pin 只钉 id/graph/ti（N5 边界）。
- 生成器物化 policy（42,889 叶是否继续 tracked）由编排者按 F 的 3 个审批点
  单独决定，不在本 DEF-FIX 内。
