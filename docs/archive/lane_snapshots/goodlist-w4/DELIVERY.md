# DELIVERY — lane `goodlist-w4`（第二次发起；2026-11-09 完成）

基线：`60d0f544`（patch 相对此 HEAD 生成）。任务：消掉树里最后 2 条 `native_decide` 证明体（`Kepler.Graphs.hex_top_replay`、`Kepler.Graphs.pent_top_replay`），照波三 Quad 模式（`gen_top_shards.py` 输出 + `decide +kernel` 分片 + `all_of_take_drop_b`/`all_drop_of_split_b` 符号链）。

**HEAD 漂移说明**：会话中途并发 jcajydu 车道落库两笔（`0c520618` TameSpine/JcajyduShell + `5b2481d6` docs），现 HEAD=`5b2481d6`。与本 patch 文件集完全不相交；`git apply --check` 对 `60d0f544` 与 `5b2481d6` 均通过（后者为收尾实测）。

## 结果（一句话）

88 个新模块（Hex 55 分片 + Pent 31 分片 + 2 组合器）+ 2 个改证明体的 Cert 文件；陈述逐字未动（每文件 diff 恰好 = 1 行 import + 证明体换名）；两定理 `#print axioms` = `[propext, Quot.sound]`（标准三之子集，零 `Lean.ofReduceBool`、零 `sorryAx`）；`git apply --check` @`60d0f544` RC=0。

## 交付物（本目录）

- `patch.diff` — 90 files changed：88 new（`TopReplayHexShardS000–S054`、`TopReplayPentShardS000–S030`、`TopReplayHex.lean`、`TopReplayPent.lean`）+ 2 modified（`CertHex.lean`、`CertPent.lean`）。已对真仓 `git apply --check` 通过。
- `Evidence.md` — 90 模块逐个墙钟/峰值内存/axioms 表。
- `logs/` — 每模块 `.out`（含编译内联 `#print axioms` 输出）与 `.time`（`/usr/bin/time -l`）。
- `gen/` — 生成器原始输出；`tools/gen_shards_hp.py` — `gen_top_shards.py`@`60d0f544` 的窄化副本（只裁 KINDS/CLASSES/slice；ReshardDefs 输出与仓库已落库版逐字节一致）；`tools/compile_batch.sh` — 串行编译驱动（内存门禁 + 回灌）。
- `Kepler/Graphs/` — 工作区源（= patch 内新文件 + Cert 两副本）。

## 验收明细

1. 分片：86/86 rc=0。每片 25 项（Hex 末片 13、Pent 末片 4），单片 `decide +kernel`，无 `native_decide`。片内 `#print axioms` 全部 `[propext, Quot.sound]`。
2. 组合器 `topReplayHexAll`（55 片链）/`topReplayPentAll`（31 片链）rc=0（1.1s），axioms `[propext, Quot.sound]`。
3. `CertHex` 副本 rc=0（2.97s，峰值 1.7 GB）；`CertPent` 副本 rc=0（2.63s，1.6 GB）。
4. 岛协议探针（纯 lake LEAN_PATH，读回灌 olean）：
   - `Kepler.Graphs.hex_top_replay` → `[propext, Quot.sound]`
   - `Kepler.Graphs.pent_top_replay` → `[propext, Quot.sound]`
   注：任务书预期"标准三"；实际只用到 propext + Quot.sound（choice 不需要），是标准三的**子集**，更干净。
5. 纪律：`grep -rn '^axiom [A-Za-z_]' lean/Kepler/` 工作树 6 处 = HEAD `60d0f544` 同样 6 处（`LocalConcl.lean`×2、`PackingConcl.lean`×4，全部为折行注释文本，非声明，本车道零新增）。新文件零 `sorry`/`admit`，证明位置零 `native_decide`。主仓 tracked 文件零改动。

## 编译机制（岛协议实测结论，给后来车道/编排者）

- Lean 4.32 单文件出 olean 必须 `lean --root=<岛根> -o ...`，否则默认 root=cwd 报 "input file must be contained in root directory"。
- `lake env` 会**覆盖**外部 `LEAN_PATH`；岛路径必须手工拼：`LEAN_PATH="$(lake env printenv LEAN_PATH)"` 直接调 `lean`。
- **新发现（建议记 pit）**：`LEAN_PATH` 扫描在第一个"拥有"该模块目录前缀的条目短路——岛目录一旦含 `Kepler/` 子目录，排在前面的仓库模块（如 `Kepler.Graphs.ReshardDefs`）会全部解析失败（实测：岛在前→ReshardDefs 找不到；岛在后→岛模块找不到；岛不含 `Kepler/`→一切正常）。故本车道不走"岛目录进 LEAN_PATH"，改走 AGENTS.md §4 的 **olean 回灌**：`-o` 到 /tmp、rc=0 后 `cp` 进 `.lake/build/lib/lean/Kepler/Graphs/`（git-ignored），后续编译/探针用纯 lake `LEAN_PATH`。

## 分片大小选择（实测依据）

50 项/片（Quad 波三参数）先行试片：Hex S000 14.6 GB / 53s（首片固定成本大）；乱序探尾片 Hex S026 11.9 GB 尚可，但 **Pent S014 24.2 GB / 105s**、随后 **Hex S008 26.9 GB**——50/片超内存风险实锤，按任务预案两类全部降到 **25 项/片** 重生成重编（Hex 55 + Pent 31）。最终方案最重单片 **Pent S013 = 616.95s / 25.5 GB**（该项区间 [325,350) 有极端单条项），其余 ≤20.2 GB；总墙钟 2773 s。全程严格串行、每片前 `free+inactive ≥ 10 GB` 门禁（实际观测 24–28 GB），零 OOM。

## `.lake` 副作用（编排者须知）

1. 回灌了 88 个新 olean（`TopReplayHexShard*`、`TopReplayPentShard*`、`TopReplayHex`、`TopReplayPent`）：岛协议下新鲜构建并逐个验证；无 `.olean.hash` sidecar，patch 落库后 lake 会按源重建，无残留风险。
2. **覆盖了** `.lake/.../CertHex.olean`、`CertPent.olean`（Sep 29 的旧物）为"已打补丁源"的岛构建——当前与仓库树内源（仍是 native_decide 版）**不匹配**。`.hash` sidecar 仍是旧哈希 → patch 应用后 lake 会强制重建这两个模块；但在 patch 应用前，勿把这两个 olean 当作仓库源的真表示读。
3. `TopReplayPentShardS031–S125`（含 sidecar）是 **2026-11-06 19:06 某未落库方案的孤儿 olean**（仓库树无对应源，非本车道产物）。与我的链路无交集（组合器只 import S000–S030）。建议编排者清理，我未动它们。

## UNRESOLVED / 未做（按任务书边界）

- **根面 Δ=2（587→585）未验** —— 需重编 Assembly，归编排者。我交付的是两定理的岛协议 `#print axioms` 证据。
- 未跑 `auto_gate.sh`、未动地图仪器、未重编任何 `CertData/*`/`GoodList*Data`（按内存纪律，只 import 既有 olean）。
- `docs/priority-queue.md` 对表（§1/§8）由编排者落库时一并处理（车道不改 tracked 文件）。
- 会话中途真仓 index 出现一条非本车道的 staged 文件 `lean/Kepler/Text/TameSpine/JcajyduShell.lean`（并发 worker 所留）；我的 patch 不含它，`git apply --check` 在其存在时亦通过。
