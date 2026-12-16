# DELIVERY — lane `829-f1-checker-w1` (2026-12-04)

## 交付物总览

8293089898 的 **f1 分支（x-space：`4·x₁·Δ − 0.833·Δ₄²`）Lean 检查器 + 一张真实
f1 叶端到端证明 + 负控**，零新增公理、零 sorryAx，全部关键定理
`#print axioms` = `[propext, Classical.choice, Quot.sound]`。

- `patch.diff`：**3 个新文件，281 行**，全部位于
  `lean/Kepler/Text/TaylorSecond/Hess829/`：
  - `CheckF1.lean`（119 行）：`f1F`、`checkF1`、`checkF1_sound`；
  - `LeafF1_0.lean`（72 行，生成物）：真实 f1 叶 `leafF1Box` +
    `leafF1_check` / `leafF1_cert` / `leafF1_sound`；
  - `NegCtlF1.lean`（90 行，生成物）：3 个负控 + 符号见证。
  对基线 `6d0d0f0ee` 的 `git apply --check` **PASS**（实测于主仓 HEAD
  `8a206bd84`，其后无 Hess829 改动）；**主仓 tracked 零改动**（全程只读）。
- 成本：`CheckF1` 4.44 s/5.34 GB；`LeafF1_0` 19.97 s/6.42 GB；
  `NegCtlF1` 26.71 s/6.51 GB（单次 `checkF1` 内核重放 ≈ 7.5–7.8 s / +1.1 GB，
  见 Evidence §4）。三件均可单窗口串行编译，无需特殊处理。

## 模块与定理（陈述原样）

| 内容 | 陈述 |
|---|---|
| `f1F x := 4 * x 0 * Df x - (833/1000) * (d4f 0 x)^2` | 引擎 `f1.F1AST` 的 x-space 语义（Df = Cayley Δ，d4f 0 = 基础旋转 Δ₄） |
| `checkF1 bx : Option QI` | `D := pevT1 bx deltaT`，`D4 := pevT1 bx (d4T 0)`，`X1 := ⟨bx.lo 0, bx.hi 0⟩`，`v := qsub (qmul (qmul (qconst ⟨4,0⟩) X1) D) (qmul (qconst (qrat (833/1000))) (qmul D4 D4))`，`v.hi.lt ⟨0,0⟩` 才 `some v` |
| `checkF1_sound` | `(hpos) (hne) (h : checkF1 bx = some v) : ∀ x ∈ bx.set, f1F x < 0`（`pevT1_sound` ×2 + `mem_qmul/qsub/qconst` + `toQ_lt`） |
| `leafF1_check` | `(checkF1 leafF1Box).isSome = true`（`decide +kernel`） |
| `leafF1_cert` | kernel 证书端点 = 精确有理镜像端点（`decide +kernel`，逐位对表） |
| **`leafF1_sound`** | **`∀ x ∈ leafF1Box.set, f1F x < 0`** |
| `negctlF1_f2leaf` | f2 闭叶 `leafBox`（引擎 f1 失败）→ `checkF1 = none` |
| `negctlF1_rawleaf` | 原始引擎 f1 闭叶（未切）→ `checkF1 = none`（dependency 证据） |
| `negctlF1_positive` | 平移到 f1 变正区的盒 → `checkF1 = none` |
| `negctlF1_positive_pt` / `_witness` | 该盒内含点，`0 < f1F pt`（真变号，非“证不出”） |

## 叶数据来源

- 引擎树：sub **3**（`facet`，path `LLLLLFFF`）的 m4b widest 树，DFS 序**第一张
  f1 闭叶**：depth 13，引擎 `f1_hi = -195.3987`（`bb_m4.f1_hi`）。
  **注**：sub 0 的树 124 叶全为 f2（0 张 f1），工单的「sub0」不可满足；
  按 sub 序 0..332 扫描，sub 3 是第一个有 f1 闭叶的 sub（Evidence）。
- **一次 x4 对半（取下半）**得到 certified 盒（depth 14）：
  镜像 `checkF1` 给出 `v = [-2303.49, -277.39]`（上界 < 0），引擎 `f1_hi = -508.46`。
  切 x4 的原因：`Δ₄` 对 x4 强变化，`x₁·Δ` 的 Taylor-1 dependency 主要来自 x4。
- 盒 = 精确有理数（引擎 float 端点的精确值），`leafF1Box_pos/ne` 由 `decide +kernel`。

## 与任务书的偏差/说明（全部有机器证据）

1. **sub 0 无 f1 叶**：`f2_closed_leaves(0)` = 124 叶全是 f2。改用「sub 序第一个有
   f1 叶的树」= sub 3；其 DFS 第一张 f1 叶即工单要求的“第一张 f1-closed 叶”。
2. **规定形状的 checker 不能直接闭原始引擎 f1 叶**：原始叶上镜像
   `v.hi = +28.06`（`negctlF1_rawleaf` 为此立证），原因是 `4·X1·D` 分别取区间再
   相乘丢掉 `x₁` 与 `Δ` 的相关性（真值该盒 ≤ -195，区间乘上界 +2418）。
   这不是系数/tables 差异（逐项 MATCH），也不是 2⁻²⁵⁶ vs float 圆整（~2⁻²⁵⁰）。
   **处理**：沿 x4 对半一次即闭（镜像 -277.39），未改 checker 定义、未放宽检查、
   未改引擎口径。certified 盒是真实 829 子盒（深度 +1）。
3. **`v.hi.lt ⟨0,0⟩`**：`QI` 无 `lt`，用 `QR` 级比较（与 `checkLeaf` 的
   `(v.hi.add …).lt ⟨0,0⟩` 同款形状）；判定语义 = 上端点 < 0。
4. **`qconst ⟨4,0⟩` / `qconst (qrat (833/1000))`**：`QR` 是 `n/(d+1)` 任意有理表示，
   `4 = ⟨4,0⟩`、`833/1000 = ⟨833,999⟩` 均精确，无 float 参与。
5. **探针不入 patch**（“只测，不扩量”）：`ProbeF1a/b/c` 与 `ProbePos` 只在快照
   `src/` 与 `logs/`，成本数据见 Evidence §4。

## 落库建议（编排者）

1. `git apply --check` 已 PASS；应用后按 §5 跑闸：三个新文件各自
   `cd lean && lake build Kepler.Text.TaylorSecond.Hess829.{CheckF1,LeafF1_0,NegCtlF1}`
   （或岛协议单文件），再**亲跑** `#print axioms` 复核：
   `checkF1_sound` / `leafF1_check` / `leafF1_cert` / `leafF1_sound` /
   `negctlF1_*` 全部应为标准三。
2. `LeafF1_0`（~20 s/6.4 GB）与 `NegCtlF1`（~27 s/6.5 GB）含内核 decide，
   建议与 LP 车道错峰；三者均无 `lake build` 全树触发需求（纯新增文件）。
3. 文档对表：pq §1/§8 记一笔；`docs/nli-campaign.md` 或 829 相关 handoff 若要引用，
   数字以本 DELIVERY/Evidence 为准（`(实测 2026-12-04, 车道 829-f1-checker-w1)`）。

## 复现

```bash
# 池：主仓 .lake/build/lib/lean 的 cp -Rc CoW 克隆（14,360 oleans）
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.CheckF1
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.LeafF1_0
bash scripts/compile.sh Kepler.Text.TaylorSecond.Hess829.NegCtlF1
python3 scripts/f1mirror.py compare        # 系数逐项核对
python3 scripts/f1mirror.py emit 3 0       # 叶 + 镜像闭合（greedy 切分）
python3 scripts/gen_leafF1.py && python3 scripts/gen_negctl.py
```
