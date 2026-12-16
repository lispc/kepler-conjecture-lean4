# DELIVERY — lane `829-root-bridge-scout-w1`（2026-12-04）

> 零 Lean 侦察车道（编排者接手 829 后派发）：产出 829 根桥（`lpIneqStatement_099`
> ↔ Hess829 语义）的逐引理施工图。**只读**主仓，`lean/` tracked 零改动；
> 工作区 `/tmp/829-root-bridge-scout-w1/`；快照本目录（0 symlink + SHA256SUMS）。

## 0. 交付物

| 文件 | 内容 |
|---|---|
| `ROOT-BRIDGE-MAP.md` | **主报告**：两端对象清单（file:line）、L0–L8 逐引理（现状/策略/依赖/风险/行数）、最终组装形状、`nliLp_8293089898` 接口、风险 R1–R10、UNRESOLVED 5 条 |
| `EVIDENCE.md` | 证据原文摘录 E1–E40（逐条 file:line + 原文代码块）+ E41–E44（三段机器验证输出） |
| `out/subbox_split_tree.json` | 333 子盒的精确重建 split tree（332 splits，axis + exact cut） |
| `out/verify_tables.out` | 表 ↔ `deltaX/deltaX4` 精确有理核对（22/10 项、42 采样点） |
| `out/verify_bridge_numeric.out` | L1/L2/L5/L6 端到端数值核对（float64，56 个受 guard 点） |
| `out/verify_cover.out` | 根盒/体积/不交/split-tree/scan 普查/float 漂移 |
| `scripts/*.py` | 上述验证脚本 + `gen_evidence.py`（全部可 replay；只读主仓/快照） |
| `SHA256SUMS` | 快照清单 |

## 1. 一句话结论

**根桥数学上是"小分析 + 大代数"，本体（不含叶场）约 600–900 行新 Lean、全标准三；
唯一分析输入 `atn2` 桥已有公共定理。真正的问题是叶场的精确性与内核经济学：**
(a) L3 `const1r = const1` 必需但只有 ~10–15 行胶水（公共 `const1_eq_arctan` +
`sol0r_eq`）；(b) f2 叶必须显式携带 `GoodAll`（新增 ~15 行 `checkLeaf_guard`）；
(c) 333 子盒是精确的 332-split 任意割树（体积比恰 1、两两不交），MTree 模式可复用；
(d) **引擎 float 叶盒不是精确子盒的 cover**（332/333 有向内 1-ulp 端点，最坏
8.6e-16）⇒ 叶场必须精确有理重放；(e) 224,317 叶 × 实测内核单价 ⇒ ~1,200 CPU·h 量级，
超 HOL 457–598 CPU·h，需与根桥分期并另找降本杠杆。

## 2. 逐问回答（摘要；全文见 ROOT-BRIDGE-MAP.md §2/§4）

1. **L1 dih**：`dihF i (sq y) = dihY(perm_i y)`（σ = `(ax,slotY2,slotY3,slotP,slotQ1,slotQ2)`
   = 引擎 `ROTS`）。`dihXf` 的 `atn2(√P)(−d4)` 与 `dihF` 的 `π/2+arctan(−d4/√P)`
   由公共 `atn2_eq_arctan`（`T11Pilot/Common.lean:34`；`Part02:721` 版无 4.32 olean）
   连接；**域条件只有 `P>0`**（`Δ>0 ∧ y1>0`），不需要 `|d4|<√P`（`A>0` 时 atn2
   四支都等于 `arctan(B/A)`）。需新证 L1a/L1b/L1c/L1d ≈150–250 行。
2. **L2 rho**：`rhoF (y*y) = (1+const1r) − const1r*ly y`，`ly` 体直接给
   `1 − (y−2)*25/13`；需 `0<y`。需新证 ~15 行。
3. **L3 const1**：`HOL26.const1r = const1` **必需**（f2F 用 c1、taum 用 const1）。
   已有 `sol0r_eq`（`QitnpeaKit6.lean:511`）+ 公共 `const1_eq_arctan`
   （`Common.lean:106`）；10–15 行胶水。私有副本：LA19:435/LA21:184/LA22:5230/LA38:747。
4. **L4 poly**：`Poly6.eval deltaT = deltaX`（22 项）、`Poly6.eval (d4T i) =
   deltaX4 ∘ σ_i`（10 项×3）。表↔引擎（f1mirror compare）、表↔SphereKit（本车道
   精确有理 42 点）双端核对。需新证 ~60–100 行（`ring`）。
5. **L5 f1**：`f1F (sq y) = 4*x1DeltaY − 0.833*delta4SquaredY`，纯 `ring`，
   `delta4SquaredX = deltaX4²`、`x1DeltaX = x1*deltaX` 是定义/rfl。~15–25 行。
6. **L6 f2**：`GoodAll (sq y) → f2F (sq y) = −taum y − 0.026`；用 L1+L2+L3，
   `solY` 三项与 `dihF 0/1/2` 逐项同参数。数值 2.3e-15。~40–70 行。
7. **L7 域映射**：`6.3504=2.52²`、`9.0601=3.01²`、`15.21=3.9²` 精确；根盒 =
   `[4,3969/625]^4 × [90601/10000,1521/100] × [4,3969/625]`；模板
   `C549StmtBridge.xBoxMem_sq:53`。~40–60 行。
8. **cover/接口**：333 子盒精确重建为 332-split 树（任意割；`MTree` 同款 `okB`/
   `covers_point` 可直接泛化）；每子盒内引擎 B&B 叶（224,317 = 87,483 f1 + 136,834 f2）；
   叶给 `f1F<0 ∨ (f2F<0 ∧ GoodAll)`；域映射后 y→x。`nliLp_8293089898` **不需要
   implication 形式**，接线形状与 `nliLp_5490182221`（`Nli.lean:5383`）逐字同款；
   LP 链无其它缺口。
9. **风险**：R1 叶场内核经济性（~1,200 CPU·h 量级）；R2 float 盒漂移（必须精确重放）；
   R3 f1 checker 强度（raw 叶不闭，一刀 x4；全量放大系数未知）；R4 guard 暴露；
   R5 L1 的 Δ>0 域；R6 池新鲜度（Common olean 早于源 3.5 h；Part02 无 olean）；
   R7 ring elaborator；R8 字面形；R9 闭包增长；R10 精确树未重放验证。

## 3. 关键机器证据（可复跑）

```bash
cd /tmp/829-root-bridge-scout-w1
python3 -I scripts/verify_tables.py          # 表 ↔ deltaX/deltaX4（精确有理）
python3 -I scripts/verify_bridge_numeric.py  # L1/L2/L5/L6 端到端数值
python3 -I scripts/verify_cover.py           # 根盒/不交/体积/split-tree/漂移/普查
python3 -I scripts/gen_evidence.py           # 重新生成 EVIDENCE.md
```

- 333 子盒：两两正体积重叠 **0**；体积和/根体积 **= 1（精确）**；332 splits / 333 leaves。
- scan333：224,317 叶（f1 87,483 + f2 136,834），open=0。
- float 漂移：**332/333** 子盒 ≥1 个内舍端点；max |float(q)−q| = **8.555e-16**；
  `Leaf0.leafBox` hi 比 subbox0 高 2.4e-16。
- L1 数值（56 受 guard 点）：max|diff| ≤ 1.8e-15；L2 ≤ 2.2e-16；L5 = 0；L6 ≤ 2.3e-15。

## 4. 纪律与偏差

- 侦察期间主仓 HEAD 由 `df75e830e` 前进到 `0c3201b89`（仅 `docs/priority-queue.md`
  变化；`git diff --name-only df75e830e..HEAD` = 1 个 docs 文件，`lean/` 零变化）——
  ROOT-BRIDGE-MAP/EVIDENCE 的全部 file:line 仍逐字有效。

- 零 Lean / 零 lake / 零 auto_gate / 零地图仪器；**主仓 tracked 零改动**
  （`git status --short` 为空）；零新 axiom/sorry/native_decide（纯侦察）。
- 未触碰 certtm / Mono* / D 证书层 hold。
- 偏差/勘误：无。额外发现 1 条（float 盒漂移，R2）已入报告与 UNRESOLVED。
- 快照 0 symlink；`SHA256SUMS` 见下。

## 5. 建议下一步（给编排者）

1. **立即**：开池探针 `#check Kepler.Text.TaylorSecond.NLI6.T11Pilot.const1_eq_arctan`
   （决定 L3 走复用还是本地重证）。
2. **根桥车道**（可单车道收线）：L1a/L1b/L1c → L1d → L2 → L3 → L6 → L5 → L7，
   按 ROOT-BRIDGE-MAP.md §3 的模块布局落 `Hess829/RootBridge.lean`；
   先给一个"假定 cover"的 `lpIneqStatement_099` 接口定理（不依赖叶场）。
3. **叶场 pilot**（零/低 Lean）：sub0/3/4/278 的全部引擎叶用**精确有理重放** +
   `checkF1`/`checkLeafF` 精确镜像重闭，量 (a) 叶数放大系数 (b) 单叶成本；
   再决定 R1 的降本路线（polysafe / 重放反射 / 分批 decide）。
4. **333 树物化**：用 `out/subbox_split_tree.json` 生成 `MTree829` + `okB`
   （一次 `decide +kernel`），与叶场解耦、可先落。
