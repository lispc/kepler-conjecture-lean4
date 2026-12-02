# LP 接口与状态（INTERFACES-LP）

> 状态：**DRAFT / 接口文档**（2026-11-27）。不是账本；实时数字以
> `docs/priority-queue.md` 文件头/§1/§8 为准。
> 用途：让下一个 LP 车道（未来农场重启、b2 车队化、覆盖桥）**从这一页就能接手**：
> 数据在哪、API 是什么、缺什么、先跑什么、哪里必须停。
> 来源：`lp-hLP-scout-w1`（2026-11-27，只读）、`lp-packed-single-leaf-w2`
> （2026-11-19，b2 单叶 bounded GO）、`formal-lp-verify-scout`
> （2026-10-12）、`lp-w6-coverage-scout`（2026-10-23）、`lp-dual-representation-audit-w1`
> （2026-11-18）。

> **2026-12-02 更新（LP 生产路径；数字以 pq/快照为准）**：
> - **落库（2026-12-02 完成）**：LP 栈 5 层 **42 文件**已落库——LP-SEM 16 `c3f532d2f`、lp-packed 5 `b81f75cba`、data-leaf 5 `541f15ea4`、generic-sound 2 `4c8d95843`、align-share 14 `ac9690975`；每层模块岛编全 rc=0，关键 `_sound`/`soundSp`/`soundRM2` 均标准三，根面 589 行 sha `b2b6ebff…` 逐字节不变，atlas `--check` PASS（367+3=370、496=325+171）。**最终 P7 叶 = generic-sound（data-leaf 压缩数据 + `TermX.soundSp`）**；`alignRM2`/`soundRM2` 为 standalone，尚未接入 P7；未接线 `nliLpIneqs`/hLP，SORRIED 370 不变。
> - **数据来源**：原版 `formal_lp` 39 个 `.dat`（423.7 MB = 19,715 图/43,078 终端）可直导；`lp-dat-direct-w1` 1,134/1,134 抽样 PASS，bound 终端零求解 + lnsum 行。
> - **检查器**：`lp-sparse-packed-checker-w1` O(nnz) 稀疏 + 单 `Nat` packed，4 终端 5.9–58.4× wall / 37–145× olean；全库投影 **41–55 CPU·h / 1.8–2.2 GB**（`lp-dat-fleet-w1` 实测投影 51.3 CPU·h，全量 2,774/42,889 暂停）。
> - **语义桥**：`lp-semantic-bridge-full-w1` **146/146 桥外族** PASS（不是 62）；7 终端 p3–p6 PASS；p7/MED/H7 由 `lp-packed-bridge-p7-w1` packed 闭合（`decide` 7.8–8.1 s/6 GB；证明叶 60–72 s/12–14 GB/61 KB）；p7 终端级 dense 仍 RESOURCE-PAUSED。
> - **数据叶压缩（新层，正交于 b2/稀疏 checker）**：`lp-data-leaf-pack-w1` 方案 C，P7 数据叶 **11.53 MB→45,888 B（Data）/86,952 B（Core+Data）**；全库 **5.82 GB 数据侧 / 9.21 GB 含证明叶**（现状 494 GB；b2 后的 17 GB 口径是证书层，不含语义元数据）。b2 单叶 49×、稀疏 checker 与数据叶压缩是三层，可叠加。
> - **通用 sound + 瘦叶（`lp-generic-sound-w1`，正交于下一条的共享 align）**：`TermX.soundSp` 参数化 packed 终端 soundness + `LpPackedP7` 104 行/olean 50,376 B（旧叶 79,088 B，−36.3%）；`P7_sound` 标准三、零 sorryAx。但 wall ≈0（85.96/88.79 s）：**成本 78% 在 align 68.9 s**，根因内核 `getD` ≈72 µs/cons 步、`alignOkF` ≈10k 访问；全字面数据 align 仍 69.4 s 且 ≈283 GB 不可量产 ⇒ ≤15 s 方法层未达，需单趟 align。落库时本件替换 data-leaf-pack 的 `LpPackedP7.lean`（同 FQN/陈述）。
> - **共享 align（`lp-align-share-w1`，与上一条正交）**：**1,130 模板行（226×5）** + 单趟/分块 `alignRM`/`alignRM2` + `TermX.soundRM`/`soundRM2` 标准三、零 sorryAx；P7 align **66.99→23.47 s（net 18.2，3.4×，RSS 13.28→7.06 GB）**，`P7_sound_share2` 24.20 s；≤15 s 差 ~3 s（row variables ≈12 s 主导，datum-cache 模板预计 8–11 s）。全库投影：仅 align 18.2 s/终端 ≈216 CPU·h；**per-graph 19,715 行/数据共享后 ≈10–12 s ≈119–143 CPU·h（≤200 达标）**；literal chunked cols 1.56 MB/终端 ⇒ 67 GB FAIL，须 pack 21 `Nat`（≈0.9 GB，解码桥未做）。落库时与 generic-sound 的 `LpPackedP7` 合并：align→`alignRM2`、`_sound`→`soundRM2`，可选 drop `sp_check`/`rhs_align` 再省 ~10 s。
> - **未接线**：`nliLpIneqs`/hLP 未动，SORRIED 不变；下一步 = 189 infeasible + 42,889 bound generator（pinned 片 + 冻结桥）+ LP id-binding。

---

## 1. LP 在主定理里的位置

`Assembly.lpArchiveCertificatesDebt`（`lean/Kepler/Assembly.lean:7141`）：

```lean
theorem lpArchiveCertificatesDebt (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V := by
  sorry
```

- 它是 48 条收工义务里的 **hLP**；消费链
  `lpArchiveCertificates := lpArchiveCertificatesDebt` →
  `linearProgrammingResults`；`LpIneqs`/`lp_main_estimate` 是接口前提。
- 它对应 HOL `formal_lp` 的 `verify_all` / `lp_certificate` 链：
  每张 archive 图的终端 LP 树 → per-record 证书 → 覆盖桥 → `¬Contravening V`。

---

## 2. 数据流（从 Flyspeck 数据到 Lean）

```
reference/flyspeck/formal_lp/glpk/binary/{easy,hard}_*.dat
        │  parse_lpcert.py（在库；只 import 它，不要重写 parser）
        ▼
19,715 图 / 43,078 终端记录 = 42,889 bound + 189 infeas
        │  socert.py --col-major（SoPlex 精确模式；socert 已内置强对偶不受信校验）
        ▼
Lean 产物模块：Data.lean（cs/certY/b 字面量）+ Assembly.lean
  （`bound` / `bound_lt` 等，`by decide` + `checkDualCMTF_split`）
        ▼
Kepler.LP.ColMajor（928 行，零 sorry 零 native_decide）
  `checkDualCMTBase` :338 · `checkDualCMTBaseFlat` :764 · `checkDualCMTF` :773
        ▼
Kepler.Text.LP.LPAll
  `lpAllInfeas` :190（189）· `lpTerminalBoundAll` :553（42,889）
        ▼
Assembly.lpArchiveCertificatesDebt（hLP）
```

生成器/工具链：`pipeline/lp/{parse_lpcert,socert,gen_farkas}.py`、
`lean/scripts/gen_lp_skeleton.py`。产物模板：`Kepler/LP/T<id>/` +
`PilotCM204880136538`（915v×3882r×8056nnz；见 `lp-packed-single-leaf-w2`）。

---

## 3. 模块与公开 API（先看这些）

| 模块 | 作用 | 关键声明 | 当前状态 |
|---|---|---|---|
| `lean/Kepler/LP/ColMajor.lean` | 内核 LP 对偶 checker（928 行） | `checkDualCMTBase` :338、`checkDualCMTF` :773、`checkDualCMTF_split` :777 | 零 sorry / 零 native；`checkDualCMTF` 验上界形 |
| `lean/Kepler/Text/LP/LPCert.lean` | 证书语义 | `LpTerminalCertified`（**id 不敏感**，:~61）、`LpTerminalInfeasibleCertified`（Farkas 存在形，:~77） | bound 谓词仍 id 不敏感；infeasible 已真化 |
| `lean/Kepler/Text/LP/LPSchema.lean` | 记录 ↔ 产物模块钉定 | `LpTerminalPin`（:333/358/362 一带）；`toCertified` | schema 已落库；`LPAll:553` **未接** |
| `lean/Kepler/Text/LP/LPAll.lean` | 全局总量 | `lpAllInfeas` :190、`lpTerminalBoundAll` :553 | 189 已闭；42,889 是量化装配，叶仍 sorry |
| `lean/Kepler/Text/LP/LPIds.lean` | 43,078 记录清单 | `lpTerminalBoundIds` 42,889、`lpInfeasIds` 189 | 唯一、零缺零重 |
| `lean/Kepler/Text/LP/` 叶 | 174 个 `LPLeaf*` + 10 其它 | 每叶 `lpT<id>` | 43,078 枚 sorry（骨架） |
| `LPCoverage.lean`（快照 `~/c17_backup/lane_snapshots/lpw6/`） | per-record → 接口覆盖桥 | 267 行、10 条真证、2 条归约 | **未入仓**（import `Assembly` 成环；顶层 1 处占位） |

`LPCert.LpTerminalCertified` 的 id 不敏感是**在案保真缺口**：语义上
“任何合格证书见证任何记录”。防线是闭合纪律：每叶只准转发它自己的
`Kepler.LP.T<id>` 产物模块的 `bound`，不得跨记录借用见证；钉定接线后缺口归零。

---

## 4. 当前状态（2026-11-27）

| 项 | 值 | 来源 |
|---|---:|---|
| 证书数据 | **39 文件 / 423,745,951 B / sha256 全备** | `lp-hLP-scout-w1/inventory.tsv` |
| 图 / 终端 | **19,715 / 43,078** | 在库 `parse_lpcert.py` 全量重放 |
| 单终端图 | **19,237** | 同上 |
| bound 终端 | **42,889** | `lpTerminalBoundIds_length` |
| infeasible 终端 | **189（已闭）** | Farkas checker + 189 模块 + 标准三，`7ba6b5b7b` |
| **bound 叶闭合** | **0 / 42,889** | `lpTerminalBoundAll` 仍是量化骨架 |
| 覆盖桥 | 267 行快照，**未入仓** | `lp-w6-coverage-scout` |
| id 钉定 | schema 已落，`LPAll` 未接 | `LPSchema` / `LPAll:553` |
| LP 池 | `Kepler/LP` 仅 6 olean；`Text/LP` 空；`T*.olean` 0；无副本 | scout |
| 单记录 pilot | **87.03 s / 27.3 MB olean / 标准三 / 0 sorryAx** | `PilotCM204880136538` |

**注意**：27.3 MB 是**旧 A0/PilotCM** 形态；b2 packed 形态是 **395,784 B**
（见 §6）。做成本模型必须用 b2，不要用 A0。

---

## 5. 四个缺口（当前真实形态）

| # | 缺口 | 现状 | 下一步 |
|---|---|---|---|
| a | 189 infeasible | **已闭**（Farkas `LpFarkas` + `LpTerminalInfeasibleCertified` 真语义 + 189 模块） | 无 |
| b | 记录 ↔ 产物钉定 | `LPSchema.LpTerminalPin` 已落；`LPAll` 仍走 id 不敏感谓词 | 把 `LPAll:553` 切到 `pin.toCertified`；1 周 |
| c | 覆盖桥 | `LPCoverage.lean` 267 行在快照；import `Assembly` 成环；顶层 1 处开放占位 | 拆环（共享类型下沉）后入仓；再补 HOL `formal_lp` 语义（§7） |
| d | 42,889 bound 叶 | **0 闭合**；只有量化骨架 | b2 车队化 + 数据波（§8） |

---

## 6. b2 packed 表示（尺寸优化，已做过的结论）

来源：`~/c17_backup/lane_snapshots/lp-packed-single-leaf-w2/`（2026-11-19，
单叶 bounded GO；**未车队化**）。

| 项 | A0（PilotCM） | b2 packed |
|---|---:|---:|
| olean | 19,404,032 B | **395,784 B = 2.04% / 49.0×** |
| wall/A0 | 1.00× | **1.055×**（编排者同窗两轮）/ **1.213×**（车道自测） |
| 字段/公理 | — | 六声明逐字节同；`cs/b/certY` 字段等价内核 `decide`；0 新公理 |
| RSS | — | 8.25 GB |
| 机制 | — | 双流条目打包 + hex 发射 + 单趟解码（`gen_arm2.py` + `b2/`） |

- **外推**：42,889 × 0.396 MB ≈ **17–26 GB**（不是 987 GB/1 TB；915v 大记录按
  0.4–0.6 MB 估）；`#print axioms` 闭包可行。
- **caveat**：单叶结果；`cs=5,565` 与元数据 `3,202 nnz` 的口径未解释；
  49× 不保证逐叶精确；车队化需重新校准大/小记录分布。
- **车队化**：把 `gen_arm2.py` 的解码器/发射器接进 `socert.py --col-major`
  产物模板，42,889 叶统一形态；估 **2–4 周**，需用户另批 generator 车道。

---

## 7. 覆盖桥（真正的研究缺口）

- HOL 侧：`prove_flyspeck_lp.hl`（1,066 行）+ `lp_ineqs_proofs-compiled.hl`
  （3,162）+ `lp_main_estimate-compiled.hl`（2,179）+
  `lp_ineqs_proofs2-compiled.hl`（1,396）≈ **8,700 行**证明机器。
- Lean 侧：`LPCoverage.lean` 已把“每图终端树 → 每记录 id → 全局 42,889+189”
  的**组合层**真证（10 条引理，纯组合 `[propext, Quot.sound]`）；
  缺的是**终端 LP 语义**：HOL 的族名+下标+整数系数线性组合 ↔
  `socert` 列主序精确对偶的等价性，库内没有定理。
- 估 **2,500–5,000 Lean 行**（中值 4,000），8–13 车道周。
- 起点：`lp-w6-coverage-scout.md` 的子引理表 S1–S12 + `LPCoverage.lean`；
  **不要**从 `prove_flyspeck_lp_step1`/`compute_all` 起手（依赖 127 族不等式库）。

---

## 8. 未来农场重启路径（不做本次收工，但接口已留）

### P0 池恢复（1 天）

- 事故：`lp-packed-single-leaf-w2` 的 `ln -sfn` 穿透，主仓
  `.lake/.../Kepler/LP/` 969 个自指链接；受损 **193 个 olean**
  （189 T* + 4 顶层：`HelloChecker`/`LpVocabW6B`/`W6Align`/`W6AlignRoots`）。
- 源全 tracked（`git ls-files lean/Kepler/LP` = 1,150）；无副本；
  copy-only 不存在；串行重编 **4–6 h / 5.2 GB**；`find .lake -type l` = 7 全无害。
- 产出：193 个 olean + 元数据；不要重建 42,889 叶。

### P1 b2 车队化（2–4 周）

- 接 `gen_arm2.py` 解码器/发射器；42,889 叶统一 packed 形态；
  逐叶 `bound`/`bound_lt` 标准三、陈述 hash 不变；先 3–5 叶端到端，
  再做 100 叶切片，再全量。

### P2 42,889 叶数据波（750–1,250 CPU·h / 2 车道 16–26 天）

- `socert.py --col-major` 从 `.dat` 重放；每叶 `by decide` + `checkDualCMTF`；
  b2 形态；34–100 叶/片；磁盘 17–26 GB；`#print axioms` 每片 `[propext]`/标准三。
- 判据：每叶 `bound` 标准三、0 `sorryAx`、0 `native_decide`；失败叶保留最小日志。

### P3 覆盖桥（2,500–5,000 行 / 8–13 车道周）

- 先拆环入仓 `LPCoverage`；再补终端 LP 语义（HOL ~8,700 行）；
  最后 `lpArchiveCertificatesDebt` 的证明体接 `LPCoverage` 归约。

### P4 钉定 + LPAll（1 周）

- `LPAll:553` 切到 `LpTerminalPin.toCertified`；`LpTerminalCertified` 的
  id 不敏感缺口收敛；`lpTerminalBoundAll` 的每叶只转发自己的产物。

### P5 根面 / 信任类（决策）

- 全关后根面 import 闭包约 **17–26 GB**（b2 形态），`#print axioms` 可行；
  但仍是 42,889 个内核叶 + 覆盖桥。
- 若不想跑全量：把 LP 证书层按 **Flyspeck 同信任类别（LCF/求值）** 进基座，
  根面变 585 + 48 + 标准三 = **636** 条（改契约，需用户明批）。
- **部分关减 `sorryAx` 恒为 0**（全有全无），不要做“先关一半”的无效功。

---

## 9. 停止条件（硬）

- 任一叶 `bound` 出现 `sorryAx`/`native_decide`/`ofReduceBool` → 停，保日志。
- 数据缺/重/格式漂移 → 停，先修 parser/数据，不要自己重写 parser。
- 覆盖桥语义对不上（HOL 族名/下标/系数 ↔ 列主序）→ 标 `UNRESOLVED`，不硬证。
- 不要把 42,889 叶 `native_decide` 顶上（会新增 42,889 条公理）。
- 不要跨记录借用见证（id 不敏感缺口）；不要用 A0 的 27.3 MB 做成本模型。

---

## 10. 复现 / 证据入口

```bash
# 数据重放（零 Lean）
python3 -I pipeline/lp/parse_lpcert.py ...   # 见 lp-hLP-scout-w1/inventory.tsv
# 单记录 pilot（旧 A0；勿用于成本模型）
#   PilotCM204880136538：87.03 s / 27.3 MB / 标准三
# b2 单叶（packed；49×）
ls ~/c17_backup/lane_snapshots/lp-packed-single-leaf-w2/{DELIVERY.md,gen_arm2.py,b2/}
```

- `~/c17_backup/lane_snapshots/lp-hLP-scout-w1/`：`LP-SCOUT.md`、
  `cost-model.md`、`inventory.tsv`、`SHA256SUMS`。
- `~/c17_backup/lane_snapshots/lp-packed-single-leaf-w2/`：`DELIVERY.md`、
  `ORCHESTRATOR_CHECK/AUDIT.md`、`INCIDENT.md`、`gen_arm2.py`、`b2/`。
- `~/c17_backup/lane_snapshots/lpw6/LPCoverage.lean`：覆盖桥 267 行。
- 文档：`docs/nli-campaign.md`（LP 条目）、`docs/priority-queue.md` §3/§8
  （LP E8、池恢复）、`docs/wrapup-plan.md` §9。

---

## 11. 未决 / 口径

| 项 | 状态 |
|---|---|
| b2 49× 能否逐叶外推 | UNRESOLVED（单叶；cs/nnz 口径差未解释） |
| 覆盖桥终端语义等价性 | UNRESOLVED（HOL 8,700 行未移植） |
| 42,889 叶的 b2 总磁盘 | [EST] 17–26 GB（不是 987 GB/1 TB） |
| 全关的 `#print axioms` 闭包 | [EST] 17–26 GB，可行；未实测 |
| 636 信任类版 | 未批（改 `AGENTS.md` §1 验收式） |
