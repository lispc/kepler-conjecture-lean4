# DELIVERY — `lp-pin-1c-w1`（LP 终端证书 id-binding DEF-FIX，阶段 1c 单叶 pilot）

> 基线 `e475ca69`（`git worktree` 车道树 `/tmp/lp-pin-1c-w1/tree`）。
> 章程：`docs/def-fix-charters/lp-id-binding/charter.md`。
> 对象：记录 id `"204880136538_t0000"`（`LPIds.lean:223`，`LPLeafRoot00.lean:18`）。

## 判词

**PASS（单叶 pilot）**。

- `LpTerminalPin "204880136538_t0000"` 构造成功（`pilotPin`，49 行新模块，RC=0，0 warning）；
- `pilotPinned`（pinned 目标）与 `pilotCertified`（冻结转发）均 RC=0 / 0 error，
  `#print axioms` **恰标准三**（逐字输出见 §3 与 `Evidence.md`）；
- 负向证据齐（N1 类型错误 / N2 `decide` 拒绝 / N3 跨图不可互换，精确报错在 §4）；
- 车道树内真实 `LPLeafRoot00` 目标迁移示范编译 RC=0（1781 行 / 249 条既有 sorry 不变 / 目标从
  `LpTerminalCertified` 升级为 `LpTerminalCertifiedPinned`）；
- 生成器模板成形（§6，`src/template/pin_emit.lean.tmpl`）；
- 阶段 6（infeasible pin 形状）：**可行**（真实 T* Farkas core 灌壳 RC=0、标准三，§7），
  唯一缺件 = 记录原案 `LpTerminalCase` 字面量（T* 模块不携带）。
- 新增了 **4 条 ERRATA**（§8），其中 E1/E4 影响阶段 4 的生成器与验收口径。

## 1. 改动面（主仓零改动）

| 项 | 位置 | 说明 |
|---|---|---|
| 新模块（唯一落地候选） | `lean/Kepler/LP/PilotCM204880136538/PilotPin.lean` | 49 行；`patch.diff`（`git apply --check` PASS，`a/lean/... b/lean/...` 双层头）|
| legacy Assembly 副本 | 车道树 `lean/Kepler/LP/PilotCM204880136538/Assembly.lean` | 与 `lean/legacy/.../Assembly.lean` **逐字节相同**（SHA256 `ccaf9bad…`），import/namespace 无需任何改动 |
| 叶片迁移示范 | 车道树 `lean/Kepler/Text/LP/LPLeafRoot00.lean` | **仅示范，不提交**（生成物；替换后由生成器整批重发）|
| 负向/探针 | `/tmp/lp-pin-1c-w1/neg/`、`/tmp/lp-pin-1c-w1/tree/lean/Probe*.lean` | 不参与最终编译 |

主仓 `git status --porcelain` 收线时 = **1 行**，且是**其它车道**的未跟踪产物
`?? lean/scripts/qitnpeaemit/`（本车道零写入；本车道最后一次自测时为 0 行）。开工时仅有 1 行**开工前即存在**的
未跟踪目录 `?? docs/def-fix-charters/lp-id-binding/`（章程本体，非本车道写入），该目录
期间已由编排者落库 `c313c309`）。本车道未 commit、未 push。收线时主仓 HEAD 已由
`e475ca69` 前进到 `88700aa9`（另两条与 LP 无关的 commit）；`patch.diff` 在
`e475ca69` 与 `88700aa9` 上均 `git apply --check` **PASS**（`e475ca69..88700aa9`
零个 `lean/Kepler/.../LP` 文件改动）。

## 2. pilot 模块形状（生成器第 6 件的实测样板）

```lean
def pilotPin : LpTerminalPin "204880136538_t0000" where
  graphId := "204880136538"
  ti := 0
  idCanonical := by decide          -- 内核 decide：id = lpRecordId "204880136538" 0
  lp := Kepler.LP.PilotCM204880136538.lp
  d := Kepler.LP.PilotCM204880136538.d
  Y := Kepler.LP.PilotCM204880136538.certY
  D := Kepler.LP.PilotCM204880136538.certD
  G := Kepler.LP.PilotCM204880136538.certG
  check := Kepler.LP.PilotCM204880136538.dual_check   -- 产物 dual_check（SoPlex 精确对偶）
  bound := Kepler.LP.PilotCM204880136538.gamma_lt     -- 产物 gamma_lt（G < 12·D）

theorem pilotPinned : LpTerminalCertifiedPinned "204880136538_t0000" := ⟨pilotPin⟩
theorem pilotCertified : LpTerminalCertified "204880136538_t0000" :=
  LpTerminalPin.toCertified pilotPin
```

`RHS` 全限定是刻意的：产物模块 namespace 是 `Kepler.LP.<sanitized>`，与
`Kepler.Text.LP` 的字段投影无歧义风险，生成器直接照发即可。

## 3. 验收命令与公理（完整输出）

```
$ lean ProbePilotPin.lean
'Kepler.LP.PilotCM204880136538.pilotPin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.LP.PilotCM204880136538.pilotPinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.LP.PilotCM204880136538.pilotCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

车道树叶片迁移后（`ProbeLeafRoot00.lean`）：

```
'Kepler.Text.LP.lpT204880136538t0000' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpAllRoot00'          depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpAllRoot00Pinned'    depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

片装配的 `sorryAx` = 该片其余 **249 条**仍 `sorry` 的叶（债务不变：250 → 249，
只少了 pilot 这一条）。基线文件（未改）编译同为 RC=0、**250** 条 sorry warning；
迁移后 **249** 条——逐条对账。

## 4. 负向证据（精确报错）

| # | 探针 | RC | 报错（原文） |
|---|---|---|---|
| N1 | 把 `"…t0000"` 的 pin 当 `"…t0001"` 用 | 1 | `Type mismatch: Kepler.LP.PilotCM204880136538.pilotPin has type LpTerminalPin "204880136538_t0000" but is expected to have type LpTerminalPin "204880136538_t0001"` |
| N2 | 错误 `idCanonical`（id=t0001，ti=0） | 1 | `Tactic 'decide' proved that the proposition "204880136538_t0001" = lpRecordId "204880136538" 0 is false` |
| N3 | 另一 `graphId`（`…539`）的 pin 当 `…538` 用 | 1 | `Type mismatch: otherGraphPin has type LpTerminalPin "204880136539_t0000" but is expected to have type LpTerminalPin "204880136538_t0000"` |
| N4 | 反向定理（真证明，正向对照） | **0** | `example : ¬ ("…t0001" = lpRecordId "…" 0) := by decide` 与 `lpRecordId "204880136538" 0 = "…t0000" := by decide` 均通过 |
| N5 | **边界**：同载荷换 `graphId` 造 pin | **0** | 能过类型检查（见 ERRATA E4：pin 不钉 payload 归属） |

## 5. 测量（`measurements.tsv`；`/usr/bin/time -l`，单进程串行）

| 模块 | 行 | olean B | 墙钟 s | 峰值 RSS |
|---|---|---|---|---|
| `LPFarkas` | 484 | 601,048 | 2.60 | 2.91 GB |
| `LPCert` | 89 | 15,456 | 13.15 | 5.49 GB |
| `LPSchema` | 440 | 661,160 | 4.18 | 5.68 GB |
| **`PilotPin`（新）** | **49** | **19,720** | **4.88** | **5.64 GB** |
| `Data`（pilot 载荷） | 176 | 27,249,536 | 54.51 | 7.05 GB |
| `Assembly`（pilot 证书） | 58 | 55,376 | 44.87 | 8.16 GB |
| `LPIds`（全量 id 表） | 44,528 | 71,390,816 | 118.15 | **18.44 GB** |
| `LPLeafRoot00`（迁移示范） | 1781 | 3,934,216 | 5.62 | 5.73 GB |
| `LPFarkasCM` | 247 | 355,208 | 2.42 | 2.89 GB |
| `T161847242261t0082`（T* 样本） | 293 | 55,313,200 | 512.95 | 6.35 GB |
| `LPSchemaFarkas` | 294 | 202,608 | 3.79 | 5.65 GB |

要点：

- **pin 的边际成本 ≈ 0**：`PilotPin` 4.88 s / 5.64 GB ≤ 其 import 基线（`LPSchema` 单独
  编译 4.18 s / 5.68 GB）——9 字段结构字面量 + 两个投影不引入可测增量。真正贵的是
  载荷（Data 27.2 MB olean / 54.5 s / 7.05 GB）与证书（Assembly 44.9 s / 8.16 GB）。
- **从零全链**（LPFarkas→LPCert→LPSchema→Data→Assembly→PilotPin）= **124.19 s**
  （4.32.2，本机；与 `pq` 记录的 87.03 s 同量级，差在冷缓存/并发）。
- `LPIds` 单进程峰值 **18.44 GB**、118 s、71.4 MB olean：阶段 4 之前必须单槽跑一次
  （它今天 0 olean）；护栏 24 GB 内可行但需独占窗口。
- T* 样本 512.95 s / 6.35 GB / 55.3 MB（`hard_1#0 t0082`，310 行 × 209 变元）——
  **单样本，不外推** 189 条总成本。

## 6. 生成器模板（`src/template/pin_emit.lean.tmpl`）

四发件：

1. **骨架叶**（174 文件，整批重发）：每条目标 `LpTerminalCertified "<ID>"` →
   `LpTerminalCertifiedPinned "<ID>"`；已闭合叶 = `⟨MOD.pin⟩`，未闭合叶 = `by sorry`（债不动）。
2. **片装配**（每文件 1 个，**章程漏项，见 E1**）：`lpAll<Chunk>` 升级为
   `lpAll<Chunk>Pinned : AllLpTerminalCertifiedPinned <ids>`（证明体逐字不变，只改名/类型 +
   末条单例 case 显式取 id 等式），末尾补冻结桥
   `lpAll<Chunk> := AllLpTerminalCertifiedPinned.toCertified lpAll<Chunk>Pinned`。
   ⇒ `LPAll.lean` 及下游**零改动**（已核实：叶名只被本片装配消费，`lpAllRoot00` 只被
   `LPAll.lean:274` 消费）。
3. **产物模块第 6 件**：9 行 `def pin : LpTerminalPin "<ID>"`（§2 样板，字段全部投影同模块既有定义）。
4. **infeasible 支**（阶段 3）：`LpTerminalInfeasiblePin`（已存在于 `LPSchemaFarkas:179`，
   见 E2）+ `case` 字面量（缺件，§7）。

叶片旧→新逐字 diff：`src/leaf-root00-retarget.diff`（1540 行 = 250 条签名 + import + 片装配 3 处）。

## 7. 阶段 6：infeasible pin 形状 — 可行，缺 case 载荷

`src/probes/ProbeInfeasPin.lean`：用 **真实** T* 模块 `Kepler.LP.T161847242261t0082` 的
`rowCore`/`row_check`（SoPlex/Farkas 生成物）灌 `LpTerminalInfeasiblePin "161847242261_t0082"`：

```
RC=0
'infPinned'    depends on axioms: [propext, Classical.choice, Quot.sound]
'infCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
（3.60 s / 5.49 GB，core olean 已就位）
```

**缺什么**：`LpInfeasCert = { case : LpTerminalCase, core : LpFarkasCore }`，`case` 要求
记录原案（precision/旗标/constraints/targets/bounds 全量字面量）+ `infeasible = true`。
T* 模块只发射 `rows/rhs/mults`（`core`），**不携带 `case`**；本探针的 `case` 是空壳占位
（`⟨.p3, true, [], [], []⟩`），类型通过但内容不绑定。阶段 3 的生成器须在
`gen_farkas.py --lean` 里增发 `LpTerminalCase` 字面量（parse_lpcert 解码，参考
`LPSchemaFarkas:274 realSlice` 的形状）。程序性障碍：无。

## 8. ERRATA

**E1（章程 §5 漏项，影响阶段 4）**：174 个骨架叶文件**每个都带一片装配**
`theorem lpAll<Chunk> : AllLpTerminalCertified <ids>`（真实推导，逐叶具名分发 ~250 条；
不是 sorry）。只把叶目标改成 pinned 会把该装配打断（实测：单叶 pinned + 旧装配 ⇒
`lpT204880136538t0000 has type LpTerminalCertifiedPinned … but is expected LpTerminalCertified …`）。
更隐蔽的是末条单例 case：旧证明 `· exact lpT<last>` 能过，**全靠 `LpTerminalCertified _id`
的体不含 id（defeq 盲）**；pinned 形下 id 进类型索引，该 defeq 消失，必须显式消耗
`id = 字面量`（实测报错 `has type LpTerminalCertifiedPinned "1880…" but is expected
LpTerminalCertifiedPinned id`）。模板见 §6 发件 2（本轮已在车道树编译通过）。
⇒ 章程 §5.2「174 个骨架文件整批重发」必须包含片装配升级，不只是叶签名。

**E2（章程 §3.2 落点/形状）**：`LpTerminalInfeasiblePin` **已存在**，但不在
`LPSchema.lean`，在 `LPSchemaFarkas.lean:179`，且是 `abbrev`：
`LpTerminalInfeasiblePin id := LpInfeasPin id LpInfeasCert LpInfeasCheck`，其中
`LpInfeasCert = { case : LpTerminalCase, core : LpFarkasCore }`、`LpInfeasCheck c :=
c.case.infeasible = true ∧ farkasCheck c.core = true`；转发件
`LpTerminalInfeasiblePin.toCertified`/`…Pinned.toCertified`/`AllLpTerminalInfeasiblePinned`
全套已在。⇒ 章程 §3.2 的裸 `c : LpFarkasCore` 描述与代码不符（代码更强：多了 case 对账）；
阶段 3 直接复用现成件，无需新增结构。

**E3（模板措辞）**：章程 §4/§5.1「叶闭合 = 单行 `LpTerminalPin.toCertified pin`」只适用于
**保留冻结目标**的叶；本 pilot 采用章程 §4 主口径（叶目标升级为 pinned），其闭合是
`⟨pin⟩`（`Nonempty.intro`），而 `toCertified` 是**片装配层**的冻结桥。两者本轮都实测通过
（`pilotPinned` = `⟨pin⟩`、`pilotCertified` = `toCertified pin`），但生成器不能混用。

**E4（pin 的诚实边界，验收口径须记账）**：pin 只钉 `id ↔ (graphId, ti)`，**不校验 payload
归属**——N5 实测：拿 pilot 的 `(lp,d,Y,D,G)` 为 `"204880136539_t0000"` 造 pin，类型检查通过、
标准三。与章程 §6 一致（"数据=该记录真实族实例 LP"仍由生成器/scout G5 承担），但阶段 4
的验收不得据此声称关闭 `LPCert` 的 NEEDS ②。

**E5（环境）**：主仓 `.lake-432/build/lib/lean/shadow/` 有 4 条指向 **4.36** `.lake` 的
oleans 符号链接（历史探针残留）。copy 式开池继承了它们；本车道已删除 `pool/shadow`
（开池后 `find pool -type l | wc -l` = 0）。若别的车道把 `pool/shadow` 放 LEAN_PATH 会
混入 4.36 olean（版本不兼容），建议开池后一律删 `shadow/`。

## 9. 未做 / 边界

- 未改主仓、未 commit/push、未 `lake build`、未跑证书农场、未 LP 重跑、未做 189 批量、
  未做 42,889 批量。
- 未新增 axiom/sorry/admit/native_decide；未改任何既有陈述/定义（`LPCert`/`LPSchema`/
  `LPSchemaFarkas` 一行未动；`Assembly.lean` 为逐字节副本）。
- 车道树的 `LPLeafRoot00.lean` 改动**仅供示范**，不是提交候选（生成物）。
- 车道 worktree 注册在 `/tmp/lp-pin-1c-w1/tree`（基线 `e475ca69`）；清理用
  `git worktree remove --force /tmp/lp-pin-1c-w1/tree`。

## 10. 复现

```bash
# 池（复制式；开池后 symlink 必须为 0）
cp -Rc <repo>/lean/.lake-432/build/lib/lean/. /tmp/lp-pin-1c-w1/pool/
rm -rf /tmp/lp-pin-1c-w1/pool/shadow      # 见 E5
find /tmp/lp-pin-1c-w1/pool -type l | wc -l   # => 0
export LEAN_PATH="$(cat /tmp/lp-pin-1c-w1/leanpath.txt)"   # pool + 432 packages + 4.32.2 toolchain
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean

cd /tmp/lp-pin-1c-w1/tree/lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/Text/LP/LPFarkas.olean Kepler/Text/LP/LPFarkas.lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/Text/LP/LPCert.olean   Kepler/Text/LP/LPCert.lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/Text/LP/LPSchema.olean Kepler/Text/LP/LPSchema.lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/LP/PilotCM204880136538/Data.olean     Kepler/LP/PilotCM204880136538/Data.lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/LP/PilotCM204880136538/Assembly.olean Kepler/LP/PilotCM204880136538/Assembly.lean
nice -n 19 $LEAN -o /tmp/lp-pin-1c-w1/pool/Kepler/LP/PilotCM204880136538/PilotPin.olean Kepler/LP/PilotCM204880136538/PilotPin.lean
nice -n 19 $LEAN ProbePilotPin.lean        # => 标准三
nice -n 19 $LEAN ProbeLeafRoot00.lean      # 需先编 LPIds 与迁移后的 LPLeafRoot00
```

## 11. 建议的下一步

1. **阶段 3（189 infeasible）**：直接复用 `LPSchemaFarkas` 的 pin 全套；先给
   `gen_farkas.py --lean` 增发 `LpTerminalCase` 字面量（唯一缺件，见 §7）。
2. **阶段 4（42,889 bound）**：生成器按 §6 四发件重发；**发件 2（片装配）不可省**（E1）。
   预算基线：pin 本身 ~5 s/记录（RSS ≤ 6 GB）；载荷 54.5 s + 证书 44.9 s 是主成本。
3. **LPIds**：阶段 4 前单槽编一次（118 s / 18.44 GB / 71.4 MB）。
4. **验收记账**：pin 不关闭 NEEDS ②（E4），`lpArchiveCertificates(Debt)` 源字节不动。
