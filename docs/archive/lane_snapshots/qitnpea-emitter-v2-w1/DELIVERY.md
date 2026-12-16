# DELIVERY — `qitnpea-emitter-v2-w1`（QITNPEA 发射器 v2 + 单叶三探针复验）

日期 2026-11-28。车道工作树 `/tmp/qitnpea-emitter-v2-w1`；池 `/tmp/qitnpea-emitter-v2-w1/pool`
（`cp -Rc` 复制 `lean/.lake-432/build/lib/lean`，开池后 `find -type l` = 0；删除了池内
4 条指向主仓 `shadow/` 的自指链，同 D 车道）。主仓 **tracked 零改动**
（`git status --porcelain` = 0 行，收线前实测）。不 commit / 不 push / 不 `lake build` /
不跑全树 / 不跑证书农场 / 不跑 LP / 未新增任何 axiom/sorry/admit/native_decide /
六维 kit 源逐字节未动（SHA256 见 `logs/kit_probe_sha256.txt`）。

## 0. 判词

**emitter v2 完成；case 13031 / N13 的同一个叶（SAFE-CSE 首叶，416 节点 jet）用 v2
重发：0 error，`#print axioms` 标准三。三探针机制在 v2 叶内全部落地并通过。**

| 项 | 结果 |
|---|---|
| D 三探针基线复现 | 正向 3/3 PASS（ProbeHev / ProbeHw6Fix / ProbeSlack：RC=0、0 error、标准三）；负向孪生 3/3 失败且**错误数逐项相同**（ProbeHevNeg 3、ProbeHw6 3、ProbeSlackNeg 2） |
| emitter v2 | `jet6_v2.py`（kit 语义镜像）+ `emit_leaf_v2.py`（逐节点字面量发射器） |
| 叶（case 13031 / N13） | 416 jet 节点 / 30,171 条 lemma / 932 个 def / 12,125 次 `floor_div_eq_of` + 12,125 次 `ceil_div_eq_of`；**0 error**；`case13031_n13_pass_v2` = `[propext, Classical.choice, Quot.sound]` |
| soundness 自检 | 11,648 条通道字面量 + 44 条 unary box 值字面量 **逐条等于 kit 语义值**（0 mismatch）；v54 == D 的 `litKit` **逐位相同**；slack 字面量 **≤ v1 发射值** 且 **≤ D 的 kit 参考值** |
| restart gate | **PASSED for ONE leaf (case 13031/N13)**。仍不宣称 case/bank/债闭合 |

## 1. 三探针复现 vs 修正后（对照）

| 探针 | D 基线（按现状） | D 最小修法（复现确认） | v2 叶内对应件 | v2 结果 |
|---|---|---|---|---|
| `hev`/`heb` | FAIL：字面量 = 未取整镜像（lo +326/2^256、hi −338/2^256，方向不 sound）；`rfl` 内核不可归约 | `ProbeHev` PASS（54 节点逐节点 `floor_eq_of`/`ceil_eq_of`，3.21 s / 3.05 GB，标准三） | 全 416 节点的 `jN_v/g*/eL*` 字面量引理 + 44 个 comp 的 `uNc_vlit/uNc_flit/uNb_flit/uNb_slit` + `jN_VBr`（= roundOut VBq6 的盒包含） | **PASS**：全部 `floor_div_eq_of`/`ceil_div_eq_of` + `norm_num`，无一 `rfl` 依赖 |
| `hw6` | FAIL 3/6（`linarith` 在 cast-rational 原子上的同原子消去） | `ProbeHw6Fix` PASS 6/6（`neg_le_neg`/`sub_le_sub_right`） | `hw6`（v2 叶内同一模板，逐轴） | **PASS 6/6** |
| `slack6` | FAIL：`rfl` 不可行 + 字面量 = 发射器镜像值 | `ProbeSlack` PASS（最小尺寸 `slack6 J = qB z`，2.13 s / 3.13 GB） | `leafJet_slackQ`（真叶 28 通道闭式）+ `hslack`（`exact_mod_cast`） | **PASS**：`slack6 leafJet` = `1925136390…733709 / 9485687950…000000` = **+2.0295168891597635e-3 > 0** |

复现日志：`logs/repro_probe_hev.log`、`repro_probe_hw6fix.log`、`repro_probe_slack.log`、
`repro_probe_hevneg.log`、`repro_probe_hw6.log`、`repro_probe_slackneg.log`。
v2 侧独立探针：`lean/ProbeHevV2.lean`（54 节点 v 通道，kit 语义 qB 字面量）、
`lean/ProbeHw6V2.lean`（同箱 hw6 单独成件）、`lean/ProbeSlackV2.lean`（D 的最小 jet，
v2 字面量）。日志 `logs/probe_hev_v2.log`、`probe_hw6_v2.log`、`probe_slack_v2.log`。

## 2. emitter v2 相对 v1 的改动（diff 摘要）

`src/jet6.py` → `src/jet6_v2.py`（镜像）：
1. **每个节点所有通道都过 `round_out`**（rat/coord/cst_named/neg/add/sub/mul/comp）——
   kit 的 `hRat6/hCoord6/hCst6/hNeg6/hAdd6/hSub6/hMul6/hComp6` 全部 `roundOut`；
   v1 在 base 与 comp 节点漏掉，正是 `hev` 字面量比 kit 更窄的根因。
2. **atn unary box**：value 用 kit 的 `atnValueLo/atnValueHi` 符号分支（`atanLoQ/atanHiQ`）
   并 `roundOut`；first/second 亦 `roundOut`；`r2/R2/R` 参数用紧值
   （`r2 = 0` 跨零否则 `min(a²,b²)`、`R2 = max(a²,b²)`、`R = max(|a|,|b|)`）。
3. **sqrt unary box**：值盒 `V` 由**精确整数 isqrt** 在**取整后的输入**上算
   （`V.lo² ≤ I.lo`、`I.hi ≤ V.hi²` 逐条断言），取代 v1 的 float sqrt + `assert`。
4. `Ib`（comp 的 VB 盒）取 `round_out(VBq6 child)`（v1 取未取整 VB）。
5. `VBq6/PBq6` 作为**未取整有理字面量**暴露（mul/comp 的 e 通道直接使用）。

`src/emit_leaf.py` → `src/emit_leaf_v2.py`（生成器）：
1. 字面量一律 **`qB z` 形状**（`z / 2^256`，即 kit `roundOut` 值）。
2. 证明改为**逐节点逐通道字面量引理**：`show <构造子体> = ⟨qB a, qB b⟩` →
   `simp only [子通道引理, roundOut, QInterval.*]` → `QI_eq_of` →
   `floor_div_eq_of` / `ceil_div_eq_of` + `norm_num [roundB, qB]`（**无 `rfl`**）。
   每节点：1 v + 6 g + 21 e（canonical）+ 15 eL（翻转，经 `eL6_comm`）+ 7 VB/PB + VBr。
3. `hComp6` 的盒包含不再 `by rfl`：`hvincl` 由子节点 v 字面量引理给出，
   `hbincl` 由 `jC_VBr`（`roundOut (VBq6 jC) = ⟨qB..⟩`）+ `mem_roundOut` 给出。
4. `hw6` 换**分支界模板**（`neg_le_neg` / `sub_le_sub_right`），不再 `max` 等式 + linarith。
5. `hslack`：`leafJet_slackQ`（28 通道闭式，ℚ 等式）+ `exact_mod_cast`。
6. 新增通用件：`QI_eq_of`、`qB`、`floor_eq_of`/`ceil_eq_of`/`floor_div_eq_of`/
   `ceil_div_eq_of`、`roundOut_idem`、`wQv0..5`/`cQv0..5`（逐坐标字面量）。
7. 一元盒侧条件：`sqrt` 的 `hVmem` 在**取整后端点**上重证（ℚ 事实 + `exact_mod_cast`，
   避开 ℝ 上 2^-256 尺度比较的 norm_num 不可靠域）；`atn` 的 `hr2/hR2/hR` 用
   `sq_mem_Icc` + `rw [show sqLo/sqHi …]`（`if_pos/if_neg` 显式选支 + `min_eq_left/right`
   + `max_eq_left/right` + `exact_mod_cast`）；`inv` 仅符号 `Or.inl/Or.inr`。
8. 因内存（见 §6），叶按 **4 个 module** 发射（`Q6N13V2_P1..P4`，每段 ~104 节点）。

## 3. 叶的实测（case 13031 / N13 首叶）

| 项 | 值 |
|---|---|
| jet 节点 | 415 DAG 节点 + 1 `hNeg6` 根 = **416**（rat 49 / mul 146 / coord 17 / neg 48 / add 101 / sqrt 12 / inv 26 / cst_named 5 / sub 5 / atn 6） |
| 声明 | 30,171 条 `lemma`（其中 12,125 对 floor/ceil）+ 932 个 def/abbrev + 19 条 theorem |
| 源码字节 | 4 parts 共 10,942,461 B（单文件版 `QITNPEA13031_N13_V2.lean` 10,941,852 B 亦保留（与 4 段同源、同字面量；**未编译**——单文件 416 节点实测 >19.5 GB，见 §6）） |
| 编译 | 4 parts 串行，全部 RC=0 / 0 error；总 444 s；峰值 RSS 9.55 GB（单模块） |
| `#print axioms` | `case13031_n13_pass_v2` = `[propext, Classical.choice, Quot.sound]`（`logs/leaf_v2_p4.log`） |

### 3.1 编译（4 parts 串行）

| part | nodes | src bytes | RC | real | max RSS | olean bytes |
|---|---|---|---|---|---|---|
| `Q6N13V2_P1` | 1–104 | 2,451,707 | 0 | 100.48 s | 8,322,564,096 | 81,336,984 |
| `Q6N13V2_P2` | 105–208 | 2,805,996 | 0 | 110.38 s | 9,303,785,472 | 117,905,368 |
| `Q6N13V2_P3` | 209–312 | 2,872,940 | 0 | 120.75 s | 9,549,529,088 | 127,038,472 |
| `Q6N13V2_P4` | 313–416 (+ root/slack/theorem) | 2,811,818 | 0 | 112.50 s | 9,419,472,896 | 118,541,592 |
| 合计 | 416 | 10,942,461 | 0 | 444.11 s | 峰值 9.55 GB | 444,822,416 |

串行（同一时刻 1 个 lean），`nice -n 19`，pressure=1。`#print axioms`（P4 尾部）：

```
'Kepler.Text.TaylorSecond.Q6N13V2.case13031_n13_pass_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. soundness 自检（逐项差）

`src/soundness_check.py` → `out/soundness.json`（全部精确有理数，无 float 依赖）：

| 检查 | 规模 | 结果 |
|---|---|---|
| 通道字面量 == kit 语义值（v/g/eL） | 11,648 条 | **0 mismatch** |
| unary box 值字面量（`uNc_vlit`） | 44 条 | **0 mismatch** |
| `VBq6/PBq6` 字面量 | 415×7 = 2,905 条 | **0 mismatch** |
| sqrt 值盒 sound（`V.lo² ≤ I.lo`、`I.hi ≤ V.hi²`） | 24 盒（12 节点 × c/b） | min 余量 **+1.734e-12** / **+2.014e-13**（均 > 0） |
| comp 的 `Ib ⊇ VBq6 child` | 44 | min 余量 **0.0 / 0.0**（`Ib = roundOut VB`，端点即 grid，非负） |
| atn `|t| ≤ 1` | 6 | min 余量 **0.1899**（max|t| = 0.8101） |
| inv 符号 | 26 | 全部 `0 < I.lo` 或 `I.hi < 0`（逐条记录） |
| `v54` vs D 的 `litKit` | 1 | **逐位相同**（Δlo = Δhi = 0.0）——独立交叉验证 kit 镜像 |
| slack 字面量 vs v1 发射值 | 1 | `2.0295168891597635e-3` vs `2.0295396809705967e-3`，**Δ = −2.279e-8 ≤ 0** |
| slack 字面量 vs D 的 kit 参考 | 1 | vs `2.0295396809705698e-3`，**Δ = −2.279e-8 ≤ 0** |

结论：**发射字面量不比 kit 窄**（本质是逐位相等）；唯一主动放宽处是 sqrt 值盒的
1e-12 十进制网格（外包围，余量为正）与 `Ib = roundOut VB`（外包围，余量 ≥ 0），
两者都以 slack −2.28e-8 的代价换取可证性，slack 仍为 +2.03e-3。

## 5. 全叶重发所需剩余项

1. **309 case 的叶数据**：本叶是 `qitnpea-safe-cse-leaf-w1` 的 SAFE-CSE **重建首叶**
   （原 azure 跑没有持久化每叶盒），恢复的是「同一确定性重建叶」，不是原 309 的认证成员。
   全 case 覆盖需要 azure 侧的 per-leaf box/path 导出或另立重建章程。
2. **每个叶的发射成本**（本例实测）：416 节点 ≈ 30k lemma；须按 ≤~110 节点/模块切分
   （单文件 19.5 GB 且仍在涨，见 §6）。
3. **glue / case / bank / Assembly**：未做，不需要本车道（且 Assembly 级 `lake build` 永久禁止）。
4. **emitter 入库提案**（不在本车道落）：把 `jet6_v2.py` + `emit_leaf_v2.py` +
   `soundness_check.py` 作为工具件落 `scripts/` 或新 lane 资产，并在
   `docs/nli-campaign.md §10.4` 记录「单叶可重发」的 restart-gate 证据；
   建议同时把「qB 字面量 + floor/ceil 逐节点 + 分支界 hw6 + 精确 isqrt」写成
   叶发射规范（新叶/量产共用）。

## 6. 资源、事故与 ERRATA

- **内存事故（本车道实测）**：单文件 416 节点在 188 s 时 RSS 已 **19.5 GB**（100 节点
  7.4 GB、416 节点仍在涨），按趋势会越过 §4 的 24 GB 护栏 ⇒ **主动 kill**（exit 143），
  改为 4 模块切分。教训：叶发射必须分模块；单模块 ≈ 104 节点 ≈ 8 GB。
- **ERRATA（对 D 车道结论的补充，不改其判词）**：
  1. D 记录「发射器镜像未取整 ⇒ 更窄」正确；本车道进一步确认：**修好后 v54 与
     D 的 `ProbeHev` `litKit` 逐位相同**，即 D 的 kit 语义镜像与 v2 独立实现一致。
  2. D 记录「`atn`/`inv` 侧条件未逐一复核 UNRESOLVED」：本车道已逐一落地并通过
     （atn 6 个、inv 26 个、sqrt 12 个）。
  3. **新负结果**：atn 的「平凡 sound 参数」`r2 = 0, R2 = R = 1` 虽可证且 sound，
     但使叶 slack 从 +2.03e-3 变为 **−5.42e-3**（`out/soundness_loose_atn.json` 记录
     loose 版本实测），因此**必须用紧参数**（`min/max` 端点）。这是「侧条件好证」
     与「slack 保真」之间的真实权衡，值得写进叶发射规范。
  4. **新坑（本车道自踩）**：`Fraction` 打印时不能拿 `numerator` 配「原分母」——
     `Fraction(844941232810, 10**12)` 会约分成 `84494123281/10**11`，导致 sqrt 值盒
     的 hi 变成 1/10（不 sound）。本车道的 soundness 自检（字面量 vs kit 值）
     正是为抓这类错而写；修法：`frac()` 一律用 `numerator/denominator`。
  5. ℝ 上 2^-256 尺度的 `norm_num` 比较**不可靠**（`ProbeSqrtSide`：同一不等式在 ℚ
     可过、在 ℝ 变成 `⊢ False`）；一律改为 ℚ 事实 + `exact_mod_cast`。

## 7. 合规

- 单文件 `lean -o`、`nice -n 19`、同一时刻 1 个本车道 lean；起编前查
  `kern.memorystatus_vm_pressure_level` = 1；峰值 RSS 见 §3.1（单模块 ≤ 8 GB，
  未接近 24 GB 总闸；单文件版 19.5 GB 时已 kill）。
- 未跑 `lake build` / 全树 / 地图仪器；未动 certtm / 585 / landed 文件。
- 主仓 `git status --porcelain` = **0 行**（收线前实测）。

## 8. 交付物

`src/`：`jet6_v2.py`、`emit_leaf_v2.py`、`soundness_check.py`、`gen_probe_hev_v2.py`、
`gen_probe_slack_hw6_v2.py`、`expr.py`、`f200.py`、`jet6.py`（v1 原样，对照）、
`emit_leaf_v1.py`（v1 原样，对照）、`QitnpeaKit6.lean`/`QitnpeaTaylor6.lean`（kit 源副本）。
`lean/`：`Q6N13V2_P1..P4.lean`（叶）、`QITNPEA13031_N13_V2.lean`（单文件版，与 4 段同源；未编译，内存超护栏）、
`ProbeHevV2.lean`、`ProbeHw6V2.lean`、`ProbeSlackV2.lean`（v2 探针）、
`ProbeHev.lean`/`ProbeHw6.lean`/`ProbeHw6Fix.lean`/`ProbeSlack.lean`/`ProbeHevNeg.lean`/
`ProbeSlackNeg.lean`（D 探针逐字节副本，复现用）、`ProbeMicro*.lean`/`ProbeVB*.lean`/
`ProbeChange*.lean`/`ProbePlumb.lean`/`ProbeSqrtSide.lean`/`ProbeParse.lean`/`ProbeIdem.lean`
（形状/雷区探针）、`SmokeV2.lean`（12 节点形状冒烟，0 error）、`Part100.lean`（前 100 节点）。
`out/`：`soundness.json`、`d_ref.json`、`const_literals.json`、`first_pass_leaf.json`。
`logs/`：见清单。
