# DELIVERY — 车道 `sf-hslp-box-w1`（SF 111 实施）

日期：2026-11-18。预算 6 h，实际约 20 min（08:30–08:50，含等待地图仪器让出唯一 lean 槽 ~14 min）。
工作区 `/tmp/sf-hslp-box-w1`；快照 `~/c17_backup/lane_snapshots/sf-hslp-box-w1/`。
**主仓 tracked 文件零改动**（`git status --porcelain` 空）；patch 基线 = 文件内容 @ `3f3b404d`
（车道期间编排者另有 docs-only commit，`lean/` 树 `3f3b404d..234b0dec` 零差异；
最终 HEAD `234b0dec` 上 `git apply --check` **14/14 PASS**）。

---

## 0. 结论

SF 111 全量落地：**387 处前提**（349 `hsl` + 38 `hslp`）只加不加地插入了
`(∀ j : Fin 6, y j ∈ Set.Icc (bNlo j) (bNhi j)) →`，其中 gate 档 184 槽
（A 40+8 / B 41+7 / C 45+3 / D 39+1）、链档 184 个 `chain_idxN` 的 `hsl`、
劈分档 19 个 `chain_split_idxN` 的 `hslp`。结论、槽名/顺序、量化形状、
S5 对位形状**零改动**（脚本断言 387/387 结论逐字一致）。

14 个模块（12 目标 + 2 个承载新引理的 kit）逐个直编：
**RC=0 / error=0 / 462 条 `#print axioms` 全部恰 `[propext, Classical.choice, Quot.sound]`**；
联合探针 47 条 `#print axioms` 同（含 `chain_idx41b2`/`chain_idx46b2` 这两个
文件内审计缺口件）。零新增 `axiom`/`sorry`/`admit`/`native_decide`。

---

## 1. 方法选择（Task A 结论）

用 s3 快照现有生成器在 /tmp 副本重生成 12 个文件（`emit_gate.py` 四档 +
`emit_split.py gates` 后处理 + `emit_chain.py` 3–6 + `emit_split.py chains`）：

| 文件 | 基线可复现 |
|---|---|
| GateBatchA/B/C/D | **逐字节一致** |
| ChainBatch3/4/5/6 | **逐字节一致** |
| ChainSplit1/2 | **逐字节一致** |
| ChainBatch1 | **不可复现**（nogate-w1 旧发射器：`boxNlo` 命名族 + header 不同） |
| ChainBatch2 | **不可复现**（早期 emit_chain：header 不同，且它定义 `b1..b11`；现脚本 `PREDEF` 跳过 1..11） |

⇒ 按工单 A 的判定：**任一不一致 → 统一 in-place 变换**。全 12 文件走
`scripts/apply_sf111.py` 的统一文本变换（纯插入前提 + 步骤引理换名 + 盒前提参数）。

**双路线交叉验证**：同时修订三个生成器（`scripts/emit_{gate,chain,split}_sf111.py`），
对 10 个可复现文件重生成，输出与 in-place 变换产物 **逐字节一致**
（`cmp` 10/10 MATCH）。ChainBatch1/2 无生成器路线，单走 in-place。
生成器修订 diff：`generator_revision.diff`（93 行，仅模板/文档串）。

**为什么新增两个引理（方法选择二）**：原步骤引理
`hstep_of_shifted_concave`（Chain3）与 `hstep_split_m`（ChainSplitKit）的 `hsl`
参数是**无界**量词；链体在任意 `y` 处消费它（`hsl i` / `hsl m ... y`），
无法用「盒内 hsl」直接实例化（盒外 `y` 无盒子证明）。两者实际只在**盒内点 `x`/固定 `y`**
处使用该假设，故新增**箱化变体**（纯新增、零旧陈述改动）：
- `hstep_of_shifted_concave_box`（`Ox3q1hChain3.lean`，+40 行）
  —— 与原引理同证明，仅 `hsl x` 变为 `hsl i x hx`；
- `hstep_split_m_box`（`Ox3q1hChainSplitKit.lean`，+75 行）
  —— 同 `hstep_split_m` 归纳，`hybox` 只喂给唯一的 `hsl` 应用点。
原有两个引理及其它消费者（Chain3 的旧 pilot 实例链）**一字未动**。

**与工单「单链一个局部 helper（`Function.update` 逐坐标 `fin_cases`）」的偏差说明**：
精读消费点后确认，`hstep_of_shifted_concave` / `hstep_split_m` **只在盒内基点**
（`hstep_of_shifted_concave` 的 `x`，`hstep_split_m` 的固定 `y`）消费 `hsl`，
其 `hsl` 的 `y` 量词是「切片的基点」，**不是** `Function.update y i t`。
故不需要逐链构造 `Function.update` 的盒成员证明（那是多虑的绕路），
最小正解 = 一个全局箱化变体 + 链体传 `hx`/`hybox`。这也让 184 条链体保持「一行调用」，
不引入任何局部 `have`/`fin_cases` 噪声。

---

## 2. 每文件计数 / 编译 / axioms

| 文件 | hsl 槽 | hslp 槽 | RC | error | `#print axioms` 条数 | 全部标准三 |
|---|---|---|---|---|---|---|
| Ox3q1hGateBatchA.lean | 40 | 8 | 0 | 0 | 60 | 是 |
| Ox3q1hGateBatchB.lean | 41 | 7 | 0 | 0 | 60 | 是 |
| Ox3q1hGateBatchC.lean | 45 | 3 | 0 | 0 | 60 | 是 |
| Ox3q1hGateBatchD.lean | 39 | 1 | 0 | 0 | 50 | 是 |
| Ox3q1hChainBatch1.lean | 16 | – | 0 | 0 | 16 | 是 |
| Ox3q1hChainBatch2.lean | 32 | – | 0 | 0 | 32 | 是 |
| Ox3q1hChainBatch3.lean | 32 | – | 0 | 0 | 32 | 是 |
| Ox3q1hChainBatch4.lean | 32 | – | 0 | 0 | 32 | 是 |
| Ox3q1hChainBatch5.lean | 32 | – | 0 | 0 | 32 | 是 |
| Ox3q1hChainBatch6.lean | 40 | – | 0 | 0 | 40 | 是 |
| Ox3q1hChainSplit1.lean | – | 10 | 0 | 0 | 20（10 链 + 10 feas） | 是 |
| Ox3q1hChainSplit2.lean | – | 9 | 0 | 0 | 18（9 链 + 9 feas） | 是 |
| Ox3q1hChain3.lean（kit，新增引理） | – | – | 0 | 0 | 7 | 是 |
| Ox3q1hChainSplitKit.lean（kit，新增引理） | – | – | 0 | 0 | 3 | 是 |
| **合计** | **349** | **38** | 14×0 | 14×0 | **462** | **是** |

槽总数 349+38 = **387**（gate 184 = 48+48+48+40；链 184；劈分 19）。

**编译命令**（严格串行、单 lean、护栏等待；脚本 `scripts/build_seq.sh`）：

```
cd <repo>/lean
nice -n 19 lake env lean -R /tmp/sf-hslp-box-w1/mirror \
  -o .lake/build/lib/lean/Kepler/Text/<Mod>.olean \
  /tmp/sf-hslp-box-w1/mirror/Kepler/Text/<Mod>.lean
```

`-R` 镜像保证 olean 的模块名 = `Kepler.Text.<Mod>`（AGENTS §7.1-9 的岛协议同款；
oleans 先备份、跑完已**原样回灌**，见 §7）。日志：`logs/C_build_<Mod>.log`。

**编译成本**（wall clock，oleans 已就绪的非冷启动）：
Chain3 4s、SplitKit 4s、ChainBatch1–6 各 4–5s、Split1 9s、Split2 8s、
GateBatchA 24s、B 27s、C 28s、D 23s；**合计 ≈163s**。全程 `pgrep -x lean ≤1`、
pressure=1（地图仪器 `e2e_reach_map` 先占槽 ~14 min，护栏等到 08:42:08 开跑）。

**两遍独立编译**：
- pass 1 = `scripts/build_seq.sh`（自写护栏：lean==0 ∧ pressure<2 ∧ lean RSS<20GB）；
- pass 2 = `scripts/build_seq2.sh`，**`source ~/c17_backup/orch_guard.sh` + `guard_wait`**
  （`GUARD_LEAN_MAX=0`、`GUARD_MEM_MAX_GB=20`，工单要求口径），日志 `logs/C2_*`。
  两遍均 **14/14 RC=0 / 0 error / 462 条 axioms 全标准三**。
- 峰值内存实测（`/usr/bin/time -l`，最重档 GateBatchA 全编）：
  **6,823,165,952 B = 6.35 GiB**，real 23.47s / user 177.9s；日志
  `logs/C3_measure_gateA.log`。串行单进程 ⇒ 总 lean RSS < 20 GB 约束天然满足
  （与工单预估 6–8 GB 一致）。

**`#print axioms` 原文（代表）**：

```
'Kepler.Text.c1_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.c41_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.c216_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.chain_idx41b2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.chain_idx46b2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.chain_split_idx216' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hstep_of_shifted_concave_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.hstep_split_m_box' depends on axioms: [propext, Classical.choice, Quot.sound]
```
全量 462 行见 `logs/C_build_*.log`；联合探针 47 行见 `logs/C_probe_axioms.log`
（覆盖每文件 ≥2 代表件 + 全部 19 劈分链 + 3 个 feas + 2 新引理；填补
ChainBatch2 文件内 `#print axioms chain_idx41/46` 指到 Chain3 旧 pilot 的审计缺口）。

---

## 3. 陈述 diff 审阅表（结论逐字未变）

- `logs/C_statement_audit.tsv`：387 行，逐槽「new 槽 − 插入前提行 == old 槽」全过；
- `logs/C_statement_diff_table.tsv`：逐文件 `theorems / slots / hsl / hslp /
  conclusions_identical`，**387/387 结论行逐字节相同**；
- 额外两条独立断言（脚本一次跑过）：
  1. 387 个槽的盒名与**该定理自己 `hx` 的盒名**逐一相符（0 mismatch）；
  2. 387 个槽的盒号与 `corner184/CONJ_TABLE.tsv` 的 `box_id` 逐一相符（0 mismatch）。
- 变换后全 14 文件 `error` 计数 0、`sorry|admit|native_decide` 仅在既有 header 注释、
  注释深度配平（`/-` 数 == `-/` 数）。
- 唯一「非前提」文本改动：链体把 `hstep_of_shifted_concave` 换成 `_box` 变体、
  `(hsl i)` → `hsl`（184 处）；劈分体 `hstep_split_m` → `_box`、lambda 加 `hbox`、
  调用加 `hybox`（114 处）。均为**证明体**，不触及任何陈述行。

---

## 4. 交付物清单（快照根）

| 路径 | 内容 |
|---|---|
| `patches/patch_Ox3q1h*.diff`（14 个） | 双侧 `a/lean/... b/lean/...`；**14/14 `git apply --check` PASS**（最终 HEAD `234b0dec`）；apply 到临时树后与成品 **14/14 逐字节一致** |
| `lean/Kepler/Text/*.lean`（14 个） | 重生成成品（12 目标 + Chain3 + ChainSplitKit） |
| `lean/ProbeSF111.lean` | 联合 axioms 探针 |
| `scripts/apply_sf111.py` | 统一 in-place 变换（含 387 槽 premise-only 审计） |
| `scripts/emit_{gate,chain,split}_sf111.py` | 生成器修订版（模板加盒前提 + `_box` 步骤引理） |
| `scripts/build_seq.sh` | 串行护栏编译序列 |
| `scripts/make_patches.sh` / `verify_statements.py` | patch 生成 / 陈述审计 |
| `generator_revision.diff` | 生成器修订 unified diff（对照 s3 快照原件） |
| `logs/A_baseline_repro.txt` / `A_repro_sha256.txt` | Task A 复现记录与哈希 |
| `logs/C_build_*.log`（14） | 每文件 RC/error/全量 axioms 原文 |
| `logs/C_probe_axioms.log` | 47 条代表件 axioms |
| `logs/C_guard.log` | 护栏等待/放行记录 |
| `logs/C_statement_audit.tsv` / `C_statement_diff_table.tsv` | 陈述 diff 审阅表 |
| `b/START.md` | 开工落盘 |

---

## 5. 已知事项 / 给编排者

1. **patch 面 14 ≠ 工单「12」**：多出的 2 个是承载箱化步骤引理的
   `Ox3q1hChain3.lean` / `Ox3q1hChainSplitKit.lean`（纯新增引理 + 1 行 `#print axioms`，
   零旧陈述改动）。这是工单 B 中「链体 hsl 应用点补盒前提」的必需件：
   原步骤引理无界量词，无法用盒内 hsl 实例化。若只落 12 个 patch，链体不会通过类型检查。
2. **`ChainSplitKit.hstep_split_m` 被消费 → 同批处理**：按工单 B 的口径，我们**没有改**
   原引理（它的陈述仍是无界形、仍可用），而是**新增** `hstep_split_m_box` 并让 19 条
   劈分链改用它；如编排者更希望「改原引理签名」，语义等价但会波及演示实例，现方案更小面。
3. **ChainBatch2 的审计缺口（既有，不是本次引入）**：其文件尾
   `#print axioms chain_idx41` / `chain_idx46` 解析到 Chain3 的旧 pilot 定理，
   没有覆盖 `chain_idx41b2` / `chain_idx46b2`。本次联合探针已显式覆盖二者（标准三）。
   建议后续单开一笔修正（不在 SF 111 范围内，未动）。
4. **`chain_idxN` 的 hsl 盒名**：链自身 `hx` 已用的 `bNlo/bNhi`（Batch1 用
   `boxNlo/boxNhi`），与 `CONJ_TABLE box_id` 对齐（387/387 断言过）；
   劈分行 idx41/46/76 的 `b2K41`/`b2B41`/`b3K76` 只是 **K/B/R 定义前缀**，
   盒仍是 b5/b5/box14（与 `S4_MAP.tsv` 实况一致）。
5. **落库顺序**：14 个 patch 互相只经 import 关联；建议 apply 顺序
   Chain3 → SplitKit → ChainBatch1–6 → ChainSplit1/2 → GateBatchA–D，
   然后三件套闸：① 逐模块 `lake build <单模块>`；② 岛协议 `lean -o` RC=0；
   ③ 编排者亲跑 `#print axioms`（本车道日志可对表：462 条）。
6. **oleans 状态**：编译期间写入的 14 个新 olean 已用 `olean_backup` **原样回灌**，
   `.lake` 与 HEAD 源一致（回灌前已跑完全部审计/探针）。
7. **零新增信任**：无 `axiom`/`sorry`/`admit`/`native_decide`；新引理 axioms = 标准三。
