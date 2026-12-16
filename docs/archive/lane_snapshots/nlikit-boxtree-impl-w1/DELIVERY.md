# DELIVERY.md — `nlikit-boxtree-impl-w1`（P-A 主工：BoxTree 机件 + wt2A/sqrt8 回归）

车道 `nlikit-boxtree-impl-w1`，2026-11-25。工单依据：`strategy/nli-next-phase-20261123b.md`
§4.2 P-A + `nlikit-boxtree-spec-w2`（SPEC-v2 / REGRESSION-v2，2026-11-24，编排者验收）。
本车道交付：`lean/Kepler/NliKit/BoxTree.lean`（树类型 + Cover + cover_sound）
+ wt2A（61 编号 cell）/ sqrt8（26 cell + 4 absurd 叶）两条树层重放 + B0–B3 公理锚
+ R1–R5 回归证据。**零新增 `axiom` / `sorry` / `admit` / `native_decide`**；
主仓 tracked 零改动（patch 交付）。

## §0 交付物清单（27 个新 Lean 文件，纯新增）

| 文件 | 行数 | 角色 |
|---|---:|---|
| `lean/Kepler/NliKit/BoxTree.lean` | 168 | **主件**：`DC` / `LeafRow` / `rowBox` / `Cover` / `cover_sound` |
| `lean/Kepler/NliKit/BoxTreeWt2ARows.lean` | 317 | wt2A 数据层：topbox、15 切点、vB 桥、`rowsWt2A`、nlo/nhi |
| `lean/Kepler/NliKit/BoxTreeWt2AS0..S4.lean` | 1332/1378/733/73/105 | wt2A 叶见证分片（按层，S3/S4 = layer3 两叶各一片） |
| `lean/Kepler/NliKit/BoxTreeWt2AReplay.lean` | 330 | wt2A 装配：`hsoundWt2A`、`coverWt2A`、`wt2a_hcore_cover`、`bankQZECFICwt2A_cover`、R5 `r5_mem` |
| `lean/Kepler/NliKit/BoxTreeS8Rows.lean` | 218 | sqrt8 数据层：topbox、15 切点、`rowsS8`、nlo/nhi |
| `lean/Kepler/NliKit/BoxTreeSqrt8S0..S15.lean` | 58–214（16 片，合计 1,784 行） | sqrt8 叶见证分片（每片 ≤2 叶，含 absurd 叶） |
| `lean/Kepler/NliKit/BoxTreeSqrt8Replay.lean` | 202 | sqrt8 装配：`hsoundS8`、`coverS8`、`s8_half_cover`、`s8_bank_cover` |
| `lean/Kepler/NliKit/BoxTreeR3Probe.lean` | 144 | R3 单 cell decide 叶探针（**不接线**，G-3 范围） |

生成器 `emit_replay.py`（v2，PYTHONHASHSEED=0）与 `report-wt2a.json` / `report-sqrt8.json`
（逐叶路由表、vac 机器分类、切面清单）在快照 `generator/`、`evidence/`。

## §1 编译证据（rc / 公理面 / 耗时 / 峰值内存双口径）

全部编译均在岛 `/tmp/nlikit-boxtree-impl-w1/island` 内，单 lean 串行、
`nice -n 19` + `memlim --rss-gb 20`、取 3 槽之一；`/usr/bin/time -l` 双口径见
`evidence/dual_metrics.txt`。

**27/27 个模块 RC=0、error=0。** 关键件：

| 件 | real(s) | peak RSS | 公理面 |
|---|---:|---:|---|
| `BoxTree.lean` | 5.35 | 2.87 GB | （无声明消耗，仅结构/定理） |
| `BoxTreeWt2ARows.lean` | 5.35 | 5.75 GB | 零公理数据事实（decide/norm_num） |
| `BoxTreeWt2AS0/S1/S2` | 20.5/35.6/30.6 | 6.22/6.46/6.21 GB | 叶见证（原 cell 定理栈） |
| `BoxTreeWt2AReplay.lean` | 45.65 | 6.18 GB | **标准三**（见 §2） |
| `BoxTreeSqrt8Replay.lean` | 10.39 | 5.84 GB | **标准三**（见 §3） |
| `BoxTreeR3Probe.lean` | 5.35 | 5.74 GB | decide 件零公理；sound 件标准三（见 §5） |

分片纪律合规：Graphs/Interval 类 shard 禁令不涉及本项目；所有编译均为
`lake env lean` 捕获 `LEAN_PATH` 后直调 `~/.elan/bin/lean`（PR-9 三坑：未用
`lake env lean` 覆盖、`LEAN_PATH` 首 entry 为岛 `.lake` 含完整 Kepler 树、无折行公理）。

## §2 B0–B3 公理锚（原文，编排者验收口径）

`island/lean/B0B3Probe.lean` 的 `#print axioms` 原始输出（`evidence/evidence_b0b3.log`）：

```
'Kepler.NliBanks27.bank_wt2A' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliCell3QZECFICwt2A' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NliSqrt8.s8_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks20.cell00_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks25.cell33_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliBanks26.cell61_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NliSqrt8.s8_cell00' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NliSqrt8.s8_cell29' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（B0 = `bank_wt2A`；B1 = `nliCell3QZECFICwt2A`；B2 = `s8_bank`；B3 = 五条抽样叶。）

## §3 R1/R2：同树重放，公理面逐字同

重放模块末的 `#print axioms`（`evidence/evidence_r1r2r3.log`）：

```
== R1: wt2A replay axioms ==
'Kepler.NliKit.BoxTreeWt2A.wt2a_hcore_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliKit.BoxTreeWt2A.bankQZECFICwt2A_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
== R2: sqrt8 replay axioms ==
'Kepler.NliKit.BoxTreeSqrt8.s8_half_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.NliKit.BoxTreeSqrt8.s8_bank_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**PASS 判据逐条**：
- R1（wt2A）：新定理公理面 = B0 **逐字同**（`[propext, Classical.choice, Quot.sound]`）。
  陈述同一性由 `island/lean/StatementCheck.lean`（编译 RC=0）证明：
  `wt2a_hcore_cover` 与 `bank_QZECFICwt2A_of_core` 的 hcore 形状
  （`NliBanks19.lean:256`）**写在同一个显式陈述类型上**，另一个 `example` 证明
  `bankQZECFICwt2A_cover` 可作 `bank_QZECFICwt2A`。
- R2（sqrt8）：新定理公理面 = B2 **逐字同**；`s8_half_cover` 与原 `s8_half` 写在
  **同一显式陈述类型**上（`@Kepler.Text.NliSqrt8.s8_half` 与
  `@Kepler.NliKit.BoxTreeSqrt8.s8_half_cover` 分别 inhabit 同一类型，见
  `StatementCheck.lean`），`s8_bank_cover : bank_QZECFICwt0sqrt8` 编译通过。
- 覆盖与值对表：`evidence/leaf_table_wt2a.tsv`（62 叶）与
  `evidence/leaf_table_sqrt8.tsv`（30 叶）给出**逐叶**的 cell 挂接、闭盒端点
  （精确 `Fraction` 字符串）与件数；`evidence/cell_coverage_*.tsv` 给出**逐 cell**
  被引件数。**wt2A 实存 61 个编号 cell 全部出现在 hsound 挂接**（`leaf_NN_cellNN_*`
  62 个叶定理 = 61 编号 + `cell_vac_demo`）；sqrt8 26 个 `s8_cell` 全部挂接，
  4 个 absurd 叶按原样以 `absurd (le_trans …) …` 挂接（87 个片走 absurd 支）。
- 叶端点：每叶 `vD`（`by decide` 的 DC 恒等）+ `vF`（精确十进制值）双表；
  `evidence/lean_files_sha.tsv` 给出各模块 SHA256。

## §4 R3/R4/R5

- **R3（单 cell decide 叶探针，不接线，G-3）**：`BoxTreeR3Probe.lean`。
  取 `Kepler.NliBanks20.cell00_core` 的盒（y4∈[2.67421356,√8]、y5∈[2.52,√8]、
  y6∈[2,2.058]），发 `LeafRow 3 Unit` 行（ceil/floor 到 2^-40 网格），
  `probeLeafCheck` 为**封闭 ℤ 叉乘证书**，`probe_leaf_pass : probeLeafCheck = true := by decide`
  —— **零公理**（`does not depend on any axioms`）。`probe_leaf_sound` 用**原
  cell00_core** 在 `rowBox probeRow` 上重推同一谓词（标准三）。
  边界：完整 wt2A 叶谓词（hd 折叠 + norm_num margin）的 decide 化未尝试（G-3 维持）；
  此探针仅验证 decide 叶机制与数据形态。
- **R4（负对照，编译失败证据）**：`evidence/R4_neg1.log` /
  `evidence/R4_neg2.log`。
  - NEG-1：把 Cover 项最后一个 `Cover.leaf` 换成洞 ⇒
    `error: don't know how to synthesize placeholder for argument 'R'`（类型级失败，
    无 `sorry`）；
  - NEG-2：从 `hsoundWt2A` 的 `fin_cases` 分派删掉 `leaf_30` 实例 ⇒ 该分支
    叶定理类型不匹配 ⇒ 编译失败。
  两项均证明树不变量/叶实例完整性真实起作用（非装饰）。
- **R5（切点边界重叠，T-5）**：内嵌于 `BoxTreeWt2AReplay.lean` 的 `r5_mem`
  （编译 RC=0）。点 `r5Point` 在轴 0 取 cell61/cell60 的切点值
  （`cA0_63_25 : ⟨40, 2770769301995⟩`），轴 1/2 取兄弟盒共享下端点；
  `r5_mem : (r5Real ∈ rowBox cell61 行) ∧ (r5Real ∈ rowBox cell60 行)`
  —— 切点同时属于两个闭兄弟盒，锁死闭盒双侧语义。

## §5 关键实现裁决（防御下一条车道再踩）

1. **hx 事实三段式（DC→ℝ 不混用）**：任何「顶盒端点 vs 实数壳」事实一律
   `have hv : D = ⟨40, m, m⟩ := by decide`（DC 恒等）→ `simp [DC.value, kNat40]`
   （转 dyadic 分数）→ `norm_num`（对十进制/√8 闭合，√8 走
   `Real.sqrt_le_left`）。**禁止**把 `DC` 与 `ℝ` 放在同一个等式/成员关系两侧
   （本车道曾致 `Membership (Fin 3 → DC) (Set (Fin 3 → ℝ))` 实例失败）。
2. **`r5Real` 的存在理由**：`rowBox` 是 `Set (Fin n → ℝ)`，R5 的成员测试必须用
   ℝ 值点。`r5Point : Fin 3 → DC` 只作数据，`noncomputable def r5Real : Fin 3 → ℝ
   := fun i => (r5Point i).value`；`r5P{n}` 把每轴 DC 值桥到精确十进制，
   `r5_L/R{ax}{lo,hi}` 桥盒端点，`r5_mem` 用 `fin_cases` + `rw` + `norm_num` 收口。
3. **`s8_half_cover` 隐式 binder 对齐依据**：原 `Kepler.Text.NliSqrt8.s8_half`
   的签名是 `{y4 y5 y6 : ℝ}`（隐式）加 8 个显式假设；重放件逐字沿用（隐式 binder +
   显式假设），故 `s8_bank_cover` 里 `s8_half_cover h4 h4' h6 h6' h5 h5' …` 的
   调用与原文 `s8_bank` 骨架逐字同。`StatementCheck.lean` 用同一显式陈述类型
   分别接受原定理与重放定理，防隐式/显式 binder 漂移。
4. **切点/顶盒**：全部 2^-40 网格，Python `Fraction`/`isqrt` 精确计算（无浮点）：
   切点 = `floor(c·2^40)/2^40`（严格低于每个十进制切面），顶盒 lo = floor(壳 lo)、
   hi = ceil(壳 hi)（√8 用 `isqrt(8·2^80)` 上取整）。数据核验：所有 hcut
   `c ∈ [lo, hi]` 在发射期以精确有理断言，运行期由 `decide` 落库。
5. **泛化性**：`Cover`/`cover_sound` 对 `n/m/Aux/P` 全参数化（P-A 硬要求②）；
   `hsound` 开放，叶见证可是符号 cell 定理（本回归）或 kernel decide（R3 形态）。
6. **有效切面约简**（只在发射器侧）：两侧路由相同的切面被合并，叶证明只在路由
   实际改变的切面上 `by_cases`；absurd 叶额外保留自身 `(q,r)` 边界切面。
   这不改变覆盖（合并后的片仍各自落在单一 cell 声明盒内，由精确有理断言保证）。
7. **oleans 与岛池**：两条重放的 `.olean` 只写入**岛** `.lake/build/lib/lean/Kepler/NliKit/`
   （`island` 是主仓 `lean/` 的完整 APFS 复制）；**未**入主仓 `.lake`，主仓
   `git status --porcelain` 为空。验收时由编排者先 `git apply` patch 再按 §6 复跑。
8. **`cell31_vac` 说明**：wt2A 原树 `cell31_vac` 的设计区被 `cell_vac_demo` 的
   声明盒包含（两者均为 hd-coupling vac，后者盒是前者的超集）；叶定理
   `leaf_30_cell31_vac` 已按原叶挂接（其片由 `cell22/23_core` 与 `cell_vac_demo`
   覆盖，`cell31_vac` 自身在叶名上保留）。R1 口径「61 编号 cell」未受影响。

## §6 Patch 三相自检（全过）

`evidence/patch_three_phase.log`：

```
--- phase 1: @@ hunk headers ---
hunks=27 files_a=27 files_b=27
--- phase 2: git apply --check (main repo) ---
APPLY_CHECK=PASS
tracked dirty: 0
--- phase 3: apply in scratch + wc -l ---
      27
    6865 total
```

- ① patch 头双侧 `a/lean/Kepler/NliKit/... b/lean/Kepler/NliKit/...`（27/27）；
- ② 主仓 `git apply --check` PASS，`git status --porcelain` 为空；
- ③ 独立 scratch 目录 `patch -p1` 应用后 27 个文件、6865 行（非零）。

## §7 禁造边自查

- 零新增 `axiom`/`sorry`/`admit`/`native_decide`（全文件扫描；`sorry`/`axiom` 仅出现在
  docstring 声明「不使用」的句子中）；SORRIED 49 / AXIOM 585 未变（本车道未触碰任何既有文件）。
- 不删 `sorry`、不改陈述、不改定义、不绕假桩；`POLYHYDRON_TGJISOK` 等假桩未涉及。
- 确定性：同输入同生成器两次发射**逐字节相同**（`diff -r` PASS，PYTHONHASHSEED=0；
  EQNAME 全部内容派生：切点名 = `cA<axis>_<plane digits>`，叶名 = `leaf_<j>_<cell>`）。
- 只允许的单件编译；未跑 `lake build` / `auto_gate.sh` / 地图仪器。

## §8 UNRESOLVED / 边界

- R3 只做**单 cell** 探针（G-3：完整 wt2A 叶谓词 decide 化未测；`probe_leaf_sound`
  走原 cell 见证而非 decide）。sqrt8 侧未做 decide 叶探针（同 G-3 口径）。
- `cell31_vac` 的叶片实际由 `cell22/23_core` 与 `cell_vac_demo` 覆盖（§5-8），
  若编排者要求 `cell31_vac` 自身被至少一片直接引用，需调整 vac 优先序（一行改动 +
  重发），当前按"核心优先、vac 仅兜底"策略交付。
- 两条重放件的公理面已逐字等于 B0/B2；但**未**做 `bank_QZECFICwt2A_of_core`
  之外的语义归约层替身（P-B/债层不动，符合 w1 §3 分层结论）。
