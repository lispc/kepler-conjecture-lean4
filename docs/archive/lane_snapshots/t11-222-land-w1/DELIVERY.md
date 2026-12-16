# DELIVERY — lane `t11-222-land-w1` (W3) · P0

**判词：`P0-OK`** — P0-A/B/C/D 四门禁全过。桥（Route C，C1–C4）已真证并落成 6 个新模块；
main 叶端到端 **3.93 s/叶**（硬门禁 ≤6 s）`；#print axioms` 标准三、零 `sorryAx`、零新增
`axiom`/`native_decide`；主仓 tracked 文件零改动（`patch.diff` `git apply --check` PASS）。

> **本交付 = P0（桥）**。P1/P2/P3（模板/AlignP/55 cell/超树/Nli.lean 替换）未做，见 §6。

## 1. 判词与数字表

| 门禁 | 目标 | 实测 | 判词 |
|---|---|---|---|
| P0-A（C1 切片编译） | 新桥模块 RC=0 | 6 模块 1,781 行全部 RC=0（含 tag 0/1/2/3/4/5/6/7/11 全量，超出工单要求的切片） | PASS |
| P0-B（407 节点 FoldPS） | elaboration ≤ 120 s、无 maxHeartbeats | `FoldPS fStepPS sp0 []` kernel 求值 **344 ms**（`isSome = true` ∧ `length = 407`） | PASS |
| P0-C（硬门禁） | main 叶端到端 ≤ 6 s/叶 | `hpacked`（`decide +kernel`）+ 桥应用 = **3.93 s/叶** 类型检查；`#print axioms` = 标准三 | PASS |
| P0-D（RSS） | ≤ 10 GB | 25 叶批 **8.94 GB** 峰值 RSS；98.2 s 类型检查（3.93 s/叶） | PASS |

| 指标 | 值 | 出处 |
|---|---|---|
| 直证路线（对照） | `checkNLI6 … := by decide +kernel` = **49.8 s/叶**、8.33 GB | `logs/P0C_L01572.err`（L01572） |
| 桥路线（主方案） | **3.93 s/叶**（= packed 3.79–3.93 s + 桥 ≈ <0.05 s） | `logs/P0C_End2End_01572.err`、`logs/P0D_Batch_MA021.err` |
| 加速比（直证/桥） | **12.7×** | 49.8 / 3.93 |
| 新模块 | 6 个 / 1,781 行（Guards 284、Atan 456、Ops 239、Fold 519、Term 119、LeafKit 164） | `wc -l` |
| 桥定理公理 | 23/23 = `[propext, Classical.choice, Quot.sound]` | `logs/P0_Audit.out` |
| patch | `patch.diff`：**7 模块**（6 桥 + `PackedToNLI6Template755`）+ `PackedToNLI6Audit.lean`，2,777 行；`git apply --check` PASS | 本目录 |

## 2. 桥的结构（与施工图的差异，均为必要扩展）

施工图估 5 模块 ~880 行；实际 **6 模块 1,781 行**。差异与原因：

1. **`PackedToNLI6Atan`（新增，456 行）= 施工图 §3.3 的 C1-e（估 70 行）实际需要 ~400 行。**
   施工图漏掉的事实：`atanValueWide` 的四个分片在 `q = ±1` 处**不单调**（分片边界下跳
   ~0.79，因 19/17 阶 Taylor 窗口在 1 处条件数最差）。全局 `covers_dAtanWide` 因此**为假**。
   补救（已实现并真证）：packed checker 自己的 `pAtanValOK`（`-1 < lo`, `hi < 1`）把两侧
   值盒都压进 `(-1,1)`；该区间只剩 `atanNLoQR`（`q ≥ 0`）与 `atanNHiQR`（`q < 0`）两支，
   在 `0` 处连续，且各自单调（`deriv_atanNLo_nonneg` / `deriv_atanNHi_nonneg` +
   `monotoneOn_of_deriv_nonneg`）。精确侧是 packed 侧的 `coversJet` 子集，故 guard 免费继承。
2. **`PackedToNLI6LeafKit`（新增，164 行）**：字面量表改为**按字面量自身有效性守卫**
   （`lit7P755 nd = if nd.op = 7 then (if wfJetB nd.lit then some (packJet nd.lit) else none)
   else none`）。理由：`pCheckFuseSym_nliCheck` / `pRuleSym_sound` 的字面量前提是**全局**
   （`∀ nd Rp`），而 `wfJet nd.lit` 对任意 `NNode` 不可证；加 `wfJetB` 守卫后
   `hLit`/`hwfLitP`/`hcovE`/`hwfE` 全部全局可证，且对 755 数据无语义代价（3 个 tag-7
   节点的字面量均有效）。
3. C3（`dSlackOk_of_covers`）与 C4 合并进 `PackedToNLI6Term`（施工图拆 2 模块，行数
   ~50+110 → 实际 119）；`evalStep_covers_of_rule` 与 `evalStep_fold_of_pFuseNodesSym`
   合在 `PackedToNLI6Fold`。
4. 新增 `wfJetB` + `wfJetB_sound`（Guards）、`covers_roundQI_mono`、`coversJet_trans`、
   `idxGetG_cons_new/old/exists`（Fold）等索引/传递性基础设施。

## 3. 每叶调用形态（P0 实测版）

```lean
theorem hpacked_L01572 : pCheckFuseSym lit7P755 (wp755 L01572) L01572 = true := by
  decide +kernel                                        -- 3.9 s kernel

theorem leafCheck_L01572 : checkNLI6 preC L01572 = true :=
  checkNLI6_of_packed755 L01572
    (by intro i; fin_cases i <;> norm_num [...])        -- 6 个 wq 非负
    (by decide +kernel) (by decide +kernel) (by decide +kernel)  -- preC / 无 tag-10 / box
    hpacked_L01572
```

`#print axioms leafCheck_L01572` = `[propext, Classical.choice, Quot.sound]`
（`logs/P0C_End2End_01572.out`）。

## 4. 负控 / 语义核对

- 桥结论是 `checkNLI6 preC cert = true`，即 pilot 链 `AlignKit.leaf_ff_pos` 的**同一个**
  `hchk`；`AlignKit`/`Common`/`Sound` 一字未改（`PackedToNLI6*` 只加新定理）。
- task-11 守卫取自 packed 规则**自己的** `pAtanValOK`（`pRuleSym_atanGuard`），不是新假设。
- tag 5/6 的 `dInvOK`/`dSqrtOK` 传递是 `PackedExt.dInvOK_mono`/`dSqrtOK_mono`。
- tag 10 用假设 `nd.op ≠ 10` 排除（755 树无 tag-10；`decide +kernel` 在每叶证）；
  tag 8/9 由 `hvocab` 排除。
- 直证路线 49.8 s/叶 的实测**否证**了施工图对 tag-10 的 24.1 s 外推作为 tag-11 单价
  （tag-11 wide-atan 的精确数据折叠更贵）。

## 5. 偏离工单处（全部为必要扩展，非妥协）

| # | 工单/施工图 | 实际 | 原因 |
|---|---|---|---|
| 1 | C1-e ~70 行 | ~400 行（`PackedToNLI6Atan`） | `atanValueWide` 分片不单调（数学事实），须走 packed guard 区间 |
| 2 | 5 模块 ~880 行 | 6 模块 1,781 行 | 上述 + LeafKit + 基础设施 |
| 3 | 字面量表按 `a ∈ {0,1,2}` 选中常量 | 按 `wfJetB nd.lit` 守卫 | 使 `hLit`/`hwfLitP` 全局可证（见 §2.2） |
| 4 | C3/C4 分两模块 | 合为 `Term` | 省一次编译轮 |
| 5 | P0 的叶用"参数化 84 QR 证书" | 用 tree2 车道的字面量数据模块（`T2D_MA021`） | 参数化模板是 P1 工作；P0 门禁只测桥的 kernel 单价，数据来源不影响该单价（同一 `cert` 内容） |

## 6. 未做（P1/P2/P3）

- P1：`T755`/`Shape755`（6 形状 + `shape755Main := rfl`）、6 F-chain、6 AlignP
  （407/55×3/7×2，U2 的 `sp*`/`hfoldPS` 规模风险仍在）、`SB755`、cell 19 端到端。
- P2：55 cell × (CT/RT) + 231 叶批（main 25/批，c 100，s 150–200）。
- P3：`CT755Top`/`RT755Top` + `Nli.lean:3989` 一行替换 + 岛协议（编排者跑根面验收）。
- 并发口径：main 25 叶批 8.94 GB ⇒ **同时最多 2 个 main 车道**（3×8.94 > 24 GB 护栏）。

**P1 前置已验证（附加交付 `PackedToNLI6Template755.lean`，912 行）**：主分支参数化模板
（`P755Main`：24 盒端点 + 15 sqrt 括号 = 84 QR/叶）；
`cert755Main_01572 : cert755Main p01572 = T11Tree2.L01572 := rfl` ⇒ 参数化证书与字面量
数据**同一数据**（deq 相等）；`shape755Main : ∀ p, (mkNodes755Main p).map nodeShape =
templateShapes755Main := rfl`（407 项 `rfl` 可行 ⇒ 每叶 `leafShape` 免费，U2 的 map 侧已解）；
`hpacked_param = by decide +kernel` = **3.9 s**（与字面量路线同价 ⇒ 参数化无 kernel 代价）。
借此可把每叶 424 行数据降到 ~19 行（施工图 §5.3 的 1/7–1/9 预期成立）。

## 7. 文件

- `patch.diff` — 7 个新模块（6 桥 + 参数化模板）+ `PackedToNLI6Audit.lean`（`git apply --check` PASS）。
- `logs/STATUS.md` — 12 checkpoint + 判词 + 下一步。
- `logs/P0{Audit,B,C,D,C_*}.{out,err}` — 每阶段的 RC、`--profile`、RSS、`#print axioms` 原文。
- `Evidence.md` — 逐条证据（命令 + 原文摘录）。
- `gen/` — P0-B/C/D 探针源（生成器 `gen_probes.py` 说明 P0-B 的节点解析口径）。
- `src/` — 车道工作树（含探针与 pool 编译输入）。
