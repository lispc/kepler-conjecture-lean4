# DELIVERY — `t11-deriv-cert-channel-w1`（A2 导数通道证书 · 1 张 T11 叶 pilot）

> 车道：`t11-deriv-cert-channel-w1`（2026-12-02；Lean 4.32.2，单 lean，异步长任务）。
> 对象：`Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0`（7881254908，149 节点；
> 基线 = `certkit-pilot-w1` 的 packed 证书，本机复测 kernel **17.3 s**）。
> 主仓 tracked 零改动；零 `lake build`；零新增 `axiom/sorry/admit/native_decide`；
> 不改陈述/定义/FQN。池 = 主仓 `.lake/build/lib/lean` 的 APFS 克隆（`cp -Rc`，0 symlink）。

---

## §0 判词（预注册目标：kernel 3–10×；诚实报 D2/D4）

**成本侧 GO：完整 A2 验证 = kernel ≈ 2.6–3.2 s vs 基线 17.3 s = **5.5–6.8×**（3–10× 目标带内）。**

**紧度侧 NO-GO（限本叶、当前一阶区间表示）：A2 证书在本叶不通过终端**——
root 值盒 `V.lo = −0.3464`（需 `> 0`；真命题成立，当前 landed 证书的 margin 仅
**0.0389**）。定量根因：该叶的 margin 是**二阶（Hessian）效应**，一阶均值形式
（证书只带 `cv/V/P` 三个通道）在 149 节点链上丢失 0.57 的裕度；二阶 row-sum
松弛更差（root `V.lo = −1.547`）。⇒ 闭本叶必须携带**逐元素 Hessian 通道**，
而验证该通道的成本 = 当前 checker 的 17.3 s（见 §6 的可复算论证）。

> 按 AGENTS §7.2：这是「**当前表示 / 当前定义圈内 A2 的边界**」，不是数学 NO-GO，
> 不判 T11 分量表、不判叶的数学真值（该叶已有 landed 真证）、不外推其它叶。

### §0.1 关键数字（本机同日实测，`--profile`，`/usr/bin/time -l`）

| 指标 | 基线（packed，landed checker） | A2 variant | 判定 |
|---|---:|---:|---|
| kernel / type checking | **17.3 s** | **1.5 s（数据 fold，149/149）+ 1.3 s（soundness 实例化）= 2.8 s** | **5.5–6.8×（目标带内）** |
| wall（单模块） | 22.23 s | 8.96 s（含 **两次** 全 fold：计数探针 + 终端） | 目标带外（见 §3） |
| import | 3.05 s | 3.57 s | — |
| RSS | 7.59 GB | 6.11–6.17 GB | −1.4 GB |
| olean（叶） | 546,144 B | **623,640 B** | **D4 +14%（变差）** |
| 源（叶） | 7,622 B | 8,162 B | +7% |
| 证书数据（打包字） | 149×24 bit + 70×88 bit = **1,217 B** | 149×24 bit + 60×88 bit = **1,107 B** | **D2 −9%** |
| 公理面 | `[propext]`/`[propext]`/标准三 | `[propext]`/`[propext]`/标准三（见 §5） | 同 |
| 终端 | `checkNLI6 = true`（sound） | **`iaCheck = false`（不通过）** | **紧度 NO-GO** |

---

## §1 基线（本机复测 `logs/base_prof.*`）

- 源：`certkit-pilot-w1/src/T11PackedLeaf.lean`（SHA 见 SHA256SUMS；逐字节同快照）。
- `--profile`：`import 3.05 s / elaboration 49.3 ms / type checking **17.3 s**`；
  wall 22.23 s，RSS 7,590,264,832 B；olean `546,144 B`。
- `#print axioms` 原文：
```
'Kepler.Text.TaylorSecond.NLI6.T11Packed.leafCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Packed.leafShape' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Packed.target_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- 说明：certkit 快照记 14.3 s kernel；本机同模块复测 **17.3 s**（同机同日、单 lean、
  pressure=1）。本文所有倍数以本机 17.3 s 为分母，并同时给出对 14.3 s 的倍数（12.0× 上限）。

## §2 A2 variant（新增 `T11DerivCert` 域，6 个 kit 模块 + 叶 + 探针）

**设计（`IaKit`→`IaFold`）**：证书只携带每节点三个通道 —— 中心值盒 `cv`、全盒值盒
`V`、6 个梯度盒 `P i`（= 任务要求的 `dPB/dVB` 数据化）；Lean 侧新 checker
`iaStep`：纯 `QI` 区间算术 + `roundQI`（2⁻²⁵⁶ 外向取整），每节点 O(n) 次有理运算，
**不再重建 28 通道 jet / Hessian DAG**。soundness 用**一阶均值定理**
（`meanValueN_upper/lower`，新增，~90 行）：`V = cv ± Σ wᵢ·max|Pᵢ|`。
- 语义载体 `IFn`（f, cv, V, P, hcv, hV, hbox, hP, hC）；
- 逐 op 语义镜像：add/sub/mul（乘积法则 + 区间乘）、inv（`invUnaryBox.first_mem`）、
  sqrt（`sqrtUnaryBox.first_mem`，V1 证中心、V2 证全盒导子）、atan
  （`atanValue_mem` + `atanFirst_mem`）、const/coord/lit；
- `iaStep_sound`（逐节点：数据步成功 ⇒ 语义步同三盒同函数，且 f = `fStepS` 镜像）；
- `iaFold_sound` + `iaCheck_sound`（fold + 终端 `0 < V_root.lo` ⇒ `∀x∈D, 0 < ff x`）。
- 关键 API 复用：`partial1_add/sub/mul/comp`、`partial1_coordN`、
  `taylorN` 家族未动；`fStepPS`/`posOkS`（AlignKit）原样。

**A2 证书数据**：与基线同一 DAG（op,a,b + const p0 + ⽅根 4 个 bracket），区别：
1. sqrt 的 V1/V2 bracket 由 emitter 按 **A2 盒子**重算（`gen/emit_a2.py`，280-bit
   isqrt 后外向圆整到 1e-12；V1 对中心盒、V2 对全盒）；
2. tag-7 常数不再需要 lit 字段（`a=0/1` 决定 π/const1）⇒ extras 70→60 字。

## §3 费用分解（A/B）

| 阶段 | 基线 | A2 | 说明 |
|---|---:|---:|---|
| import | 3.05 s | 3.57 s | A2 叶多 import kit 链 |
| elaboration | 0.05 s | 0.08 s | |
| kernel：数据检查 | 17.3 s（`decide checkNLI6`） | **1.24 / 1.83 s**（两次独立全 fold，`iaCountB_eq` / `iaCheckFalse`） | 149/149 节点均消耗（`iaCountB=true`） |
| kernel：soundness 实例化 | （已含在上面） | **1.32 s**（`soundProbe` = `iaFold_sound` 全叶实例化） | 若证书通过，这是额外成本 |
| **验证合计** | **17.3 s** | **2.56–3.15 s** | **5.5–6.8×** |

wall 注意：A2 叶模块做了**两次**决定（计数探针 + 终端）⇒ 8.96 s；一次检查的等价
wall ≈ 3.57（import）+ 1.5（kernel）+ 1.3（soundness）+ 0.08 ≈ **6.5 s**，对基线
22.23 s 为 3.4×。若只算检查器本身（不计 import），A2 = 2.8 s vs 17.3 s。

## §4 D2 / D4

- **D2（证书单位）**：从「28 通道 jet（43 QI/节点）」降为「3 通道 8 QI/节点」
  （cv,V,P₁..P₆）。打包后 1,107 B vs packed 基线 1,217 B（**−9%**）、vs 字面证书
  827,264 B（−99.9%）。emitter 完全确定性（`gen/emit_a2.py` + `gen/pack_a2.py`，
  Fraction 精确算术）。
- **D4（olean）**：叶 olean **623,640 B** vs 基线 546,144 B = **+14%（变差）**。
  原因是 A2 叶多带 `qroOf/extraAt/decNodes` 解码器 + BxCtx 端点证明 + 两条
  `decide` 的证明项；数据本身变小，但 proof-term 地板未降。kit 另计（
  IaKit 209 KB / IaStep 472 KB / IaOp 148 KB / IaOp2 197 KB / IaStep2 1.09 MB /
  IaFold 330 KB，一次性，跨叶共享）。
- **D3（源）**：叶 8,162 B vs 7,622 B（+7%）；kit 源 ≈ 49 KB（6 文件，一次性）。

## §5 soundness 定理与 `#print axioms` 原文

```
'Kepler.Text.TaylorSecond.NLI6.T11DerivCert.iaStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11DerivCert.iaFold_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.T11DerivCert.iaCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'…Leaf0A2v2.iaCountB_eq' depends on axioms: [propext]
'…Leaf0A2v2.iaCheckFalse' depends on axioms: [propext]
'…Leaf0A2v2.soundProbe' depends on axioms: [propext, Classical.choice, Quot.sound]
'…ToyTest.hchk' depends on axioms: [propext]
'…ToyTest.toy_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
零 `sorryAx`（全链 grep `sorryAx` 计数 0；见 Evidence）。

## §6 为何本叶不通过（可复算的边界，不是 NO-GO）

**数值事实**（`gen/ia_exact.py` / `gen/emit_a2.py`，与 Lean 检查器逐式同构：`roundQI`
2⁻²⁵⁶、`dRad=Σwᵢ|Pᵢ|`、`meanV`、`dSqrtOK`、`atanValue`）：

| 方案 | root 值盒 `V.lo` | 判定 |
|---|---:|---|
| landed（二阶 Taylor：v ± (Σw|g|+err/2)） | **+0.0389**（slack 0.0389/0.2915 infl ≈ 12%） | PASS |
| A2 一阶均值（本 lane 实现） | **−0.3464** | FAIL |
| A2′ 中心 g + Hessian row-sum（Python 试算，未落 Lean） | **−1.547** | FAIL |

**机理**：本叶的通过裕度只有 infl 的 12%；把 `e_ij` 换成 row-sum 粗界（A2′）或
完全去掉（A2）都会把 infl 放大 4–6×。**任何**闭本叶的 sound 证书都必须携带足
够精确的二阶信息；而「验证逐节点 Hessian」就是当前 `dMul/dInv/dSqrt/dAtan` 的
O(n²) 工作量（17.3 s 的主体，见 proof-share 解剖：99.5% 在 42 个导数通道）。⇒
在「证明侧/证书侧」无法把这块成本外移；唯一的下一步是**换验证对象**（如
Bernstein/LP 型非线性界证书），不是本 lane 的表示改动。

## §7 负控与正控

1. **全 fold 完成**：`iaCountB_eq : iaCountB = true`（`Fold` 结果长度 = 149，
   无早退 `none`）——排除"检查器短路"的假阳性/假阴性。
2. **终端失败**：`iaCheckFalse : iaCheck bx cert.nodes = false`——A2 证书在本叶
   如实判否（与 Python 的 −0.346 一致）。
3. **正控（ToyTest）**：4 节点 DAG `x₀*x₀ + 1`、盒 `[−2/5,2/5]⁶`：
   `iaCheck = true`（kernel）+ `iaCheck_sound` + `FoldPS fStepPS` 镜像 ⇒
   `toy_pos : ∀x∈盒, 0 < x₀*x₀+1`，标准三、零 sorry。证明管线非空。
4. **数据一致性**：emitter（Python）与 Lean 解码 `gen/dbg_packed.py` 逐节点对拍
   （op/a/b/p0/brackets），149/149 一致；sqrt 预条件与终端数值两边一致。

## §8 HOL parity（D1–D6 口径，`docs/hol-parity-gate.md`）

- **D1**（义务数/单位）：不变（149 节点 1 叶；cert 仍 1 个单位）。
- **D2**：−9%（打包）——见 §4。
- **D3**：叶 +7%（源），kit 一次性 49 KB。
- **D4**：+12~14%（olean，变差）。
- **D5**（计算成本）：**5.5–6.8× 内核收益**（若证书闭）；本叶因紧度不闭，收益未兑现。
- **D6**（信任类别）：标准三 / `[propext]`，零 sorryAx；无 native_decide。
- **STRUCTURAL-DIFF**：HOL 无同对象（`BENCHMARK.md` T11 = STRUCTURAL/NO-COUNTERPART），
  本 lane 的 kernel 倍数只对本仓基线成立，不与 HOL 比较。

## §9 UNRESOLVED / 偏差

- **U1（紧度闭合）**：本叶 A2 不通过。两条可能路线（未做）：(a) 逐元素 Hessian
  通道的「局部验证」——成本回到当前 17.3 s，无收益；(b) 换证书数学（非线性 LP/
  Bernstein），超出本 lane 范围。**不**写成数学 NO-GO（叶已有 landed 真证）。
- **U2（A2′ 未落 Lean）**：二阶 row-sum 方案只在 Python 试算（−1.547），未写 Lean
  证明；结论只作方向判据。
- **U3（wall 含两次决定）**：A2 叶模块为测量做了两次 `decide`（计数 + 终端）；
  「一次检查」的 wall ≈ 6.5 s 为推算值（import+单 kernel+elab），非直接实测。
- **U4（池）**：本机 `.lake` 60 GB，用 `cp -Rc` APFS 克隆 `build/lib/lean` 全树为
  `lib432`（14 GB 逻辑、CoW），**删除克隆中的 `shadow/`（含 4 条主池预存 symlink）**
  后 0 symlink；主池只读。新鲜度锚：HEAD `e4881c84`；`AlignP.olean` sha256
  `1809ece8…d4c0` 与主池逐字节相同。
- **U5（emitter 的 sqrt bracket）**：A2 的 V1/V2 由 emitter 按 A2 盒重算（不是
  landed 的 p0..p3）；这是 A2 证书格式的一部分，不是陈述改动（`nodeShape` 只在
  op=0 读 p0，`hshape` 仍成立）。
- **U6（baseline 口径）**：certkit 快照 14.3 s 与本机 17.3 s 差 1.21×；本表用本机
  值，并在 §1 给出对 14.3 s 的换算上限（12.0×）。

## §10 交付物

- `src/Kepler/Text/TaylorSecond/NLI6/T11DerivCert/`：`IaKit/IaStep/IaOp/IaOp2/IaStep2/IaFold`
  （kit，标准三）+ `Leaf0A2v2.lean`（全 fold 叶）+ `ToyTest.lean`（正控）+
  `SoundProbe.lean`（soundness 实例化）+ `Leaf0A2.lean`（早期的短 fold 变体，保留作对照）。
- `gen/`：`extract_leaf0.py`（DAG 抽取）、`ia_feasibility.py`（一阶试算）、
  `ia_exact.py`（逐式镜像 Lean 的精确试算）、`ia2_feasibility.py`（二阶 row-sum 试算）、
  `emit_a2.py`（A2 bracket 重算）、`pack_a2.py`（打包）、`dbg_packed.py`（解码对拍）。
- `logs/`：全部编译 `.out/.time`（含 `--profile`）。
- `patch.diff`：**新增文件**（不应用；主仓 tracked 零改动），见文件头。
- `SHA256SUMS`：全部文件逐字节；快照 0 symlink（`find -type l | wc -l = 0`）。
