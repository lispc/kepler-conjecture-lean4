# DELIVERY — 车道 `ejrcfjd-dw-FR-residue-w1`（F 车道 split 槽逐 dart 残差供出）

日期：2026-10-28　基底：合并基底 M1（`/tmp/la35split/LA35Sfx31u.M1.lean`，9,208 行）
交付文件：`LA35Sfx31u.final.lean`（9,494 行 = M1 + 纯文末追加 286 行）
`head -9208 final | cmp - M1` ✓ 纯追加；主仓 tracked 文件零改动；未用任何 `lake` 子命令。

## 1. 终态验证

- 终态探针：`$S/probe.log` —— `lean -M 14000`（单进程串行、nice 19、pty）**EXIT=0、0 error**
  （仅基底既有 warning；本块零 warning 需求已用 `linter.unusedVariables false in` 局部关闭）。
- 公理检查：`$S/axcheck.log` —— 检查副本（final + 4 行 `#print axioms`，另存于
  `lane_FR/axcheck_fr.lean`，不进交付件）编译 **EXIT=0**，四件全部仅依赖标准三公理：
  `frSplitResidueOfCore_p35 / frSplitResidueU_p35 / frSplitResidueW_p35 / frSplitAsmCheck_p35`
  → `[propext, choice, Quot.sound]` ✓
- 禁词：本追加块无 `sorry` / `admit` / `native_decide` / `open Classical` / `maxHeartbeats` ✓
- diff：`$S/kit-dw-FR.diff`（对 M1，292 行）；patch 正向应用 = final **IDENTICAL**、
  反向应用 = M1 **IDENTICAL** ✓

## 2. 件清单（全部 `fr` 前缀 + `_p35`，纯追加，块标 `lane FR (ejrcfjd-dw-FR-residue-w1)`）

| 件 | 签名（逐字，省略联类型包裹） |
|---|---|
| `frSplitResidueOfCore_p35` | `{V E FF HS} {a b : V3} (N : ℕ) (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a) {d : V3 × V3 \| ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n+1] a)} ∧ (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) : ∀ p ∈ HS.face (a, rhoNode1 FF a), p = (a, rhoNode1 FF a) ∨ p = (b, a) ∨ p ∈ FF ∧ p.1 ∉ ({a, b} : Set V3) ∧ EE_p3 p.1 (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a))) = EE_p3 p.1 (E ∪ {{a, b}})` |
| `frSplitResidueU_p35` | 同上取 `(a, b) := (v, w)`：`{v w} {N} {HS} (hfan) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) (hEE2) (hcore : HS.face (v, rhoNode1 FF v) = insert (w, v) {d \| ∃ n < N, d = ((ρ)^[n] v, (ρ)^[n+1] v)} ∧ (ρ)^[N] v = w ∧ ∀ n < N, (ρ)^[n] v ≠ w) : ∀ p ∈ HS.face (v, ρv), p = (v, ρv) ∨ p = (w, v) ∨ p ∈ FF ∧ p.1 ∉ ({v, w}) ∧ EE_p3 p.1 (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, ρv))) = EE_p3 p.1 (E ∪ {{v, w}})`（ρ = rhoNode1 FF，下同） |
| `frSplitResidueW_p35` | 对角端点换序：`hcore : HS.face (w, ρw) = insert (v, w) {d \| ∃ n < N, d = ((ρ)^[n] w, (ρ)^[n+1] w)} ∧ (ρ)^[N] w = v ∧ ∀ n < N, (ρ)^[n] w ≠ v) : ∀ p ∈ HS.face (w, ρw), p = (w, ρw) ∨ p = (v, w) ∨ p ∈ FF ∧ p.1 ∉ ({w, v}) ∧ EE_p3 p.1 (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, ρw))) = EE_p3 p.1 (E ∪ {{w, v}})` |
| `frSplitAsmCheck_p35` | `EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35` 全签名 + `NU NW : ℕ` + `hEE2` + `hcoreU/hcoreW`，结论逐字同装配定理（见 §4） |

三者结论形与 `W4_SPLIT_RED_p35` 的 `hres` 槽（U 面 `E' := E ∪ {{v, w}}`、d = `(v, ρv)`；
W 面 `E' := E ∪ {{w, v}}`、d = `(w, ρw)`）逐字同形。

## 3. 接口前提逐条（编排者对接点）

1. **`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`**（编排者裁定根将 EVOLUTION 加此件，栈草稿先行；
   本车道全部用作显式前提）使用点：
   - `lfVertKit_p35 hfanL hEE2`：二邻分解 `EE_p3 u E = {ρu, ιu}` + `ρu ≠ ιu` + `ιu ∈ V`
     + `ρ(ιu) = u`（hKey 的 ⊇ 向、hVtwo 的矛盾收口）；
   - `kchIterInV_p35 hfanL hEE2`：ρ-迭代留 V（轨道 dart ∈ FF 的事实来源）；
   - `kchOrbitMapV_p35 hfanL hEE2`：`orbitF_p3 ρ u = V`（hVtwo 折回排除）；
   - `kchRhoDet_p35 hfanL hEE2`：`ρ q.1 = q.2`（折回前提 ρ²u = u）；
   - 直接使用：hVtwo 内 `hEE2 u hu`（ιu = u 支的 ncard 1 ≠ 2 矛盾）。
2. **`hcore`（本车道按 F2 面结构自拟，DELIVERY 逐字列出；合龙时与 F2 的
   `f2FaceCore_p35` 对接，形差由编排者加桥）**：三合取
   `(H1) HS.face (a, ρa) = insert (b, a) {d | ∃ n < N, d = (ρ^[n] a, ρ^[n+1] a)}`
   （F2 的核心等式逐字；U 面 (a,b) := (v,w)，W 面 (a,b) := (w,v)）
   `(H2) ρ^[N] a = b`（N = 轨道首次命中 b 的下标之「命中」半）
   `(H3) ∀ n < N, ρ^[n] a ≠ b`（首命中之「最小」半；H2/H3 本证明体只消费 H3，
   H2 保留以忠实 F2 的「首次命中」语义、零成本）
   使用点：面成员分解（`horbmem`：轨道截段 dart 落面；`hfv` rw：插入分解）。
3. **根其余前提**（仅 `hfan : ConvexLocalFan V E FF`，取 `.1 : LocalFan` 供栈件）：
   `hv/hw/hwv` 进入 U/W 签名作对角端点；`hsub` 楔前提、`hfanAug`、`hstep/hvisit`、
   `hdV/hdW`、`hHS` **均不需要**（内核纯组合：`sliceEE_char_p35`/`faceCycleParam_p35`
   /`diagNotEdge_p35` 皆未消费）——F 槽的 sector-placement 几何全数留在
   `W4_SPLIT_RED_p35` 内部，本车道不重复承担。

## 4. 消费形（装配行，参数序已按 `EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35` 核对）

装配定理显式参数序：`V E FF v w hfan hv hw hwv hsub HS hHS hfanAug hdV hdW
hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW hdUU hdWU hdUW hdWW hresU hresW`；
`{dU dW dU' dW'}` 为隐式。本车道一行装配形（已在 `frSplitAsmCheck_p35` 真证核验，
dart 实例化 `dU := (v, ρv)`、`dW := (w, v)`、`dU' := (w, ρw)`、`dW' := (v, w)`）：

```lean
EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
  hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW hdUU hdWU hdUW hdWW
  (frSplitResidueU_p35 hfan hv hw hwv hEE2 hcoreU)
  (frSplitResidueW_p35 hfan hv hw hwv hEE2 hcoreW)
```

窗口槽 `hdUU/hdWU/hdUW/hdWW` 与 kch 槽按装配签名原样透传（与 `dU := (v, ρv)` 等
实例化一致）。合龙时根只需再供：`hEE2`、`hcoreU/hcoreW`（来自 F2 面结构）、
以及既有根前提束。

## 5. 证明骨架（供合龙审查）

- 面成员按 hcore 分解：`p = (b, a)` → 第二析取支；`p = (ρ^[n] a, ρ^[n+1] a)`：
  n = 0 → 基 dart（第一支）；n ≥ 1 且 ρ^[n] a = a → 折回恰是基 dart（第一支）；
  否则 u := ρ^[n] a ∉ {a, b}（≠a 折回已排除、≠b 由 H3）。
- 内核 `hKey`：面 dart p = (u, ρu) ∈ FF（`lfVertKit_p35.1`）+ 入边 dart
  q = (ρ^[n-1] a, u) ∈ FF ⟹ ⊇ 向：`{u, ρu}`、`{u, q.1}`（= {q.1, q.2} 经
  `kchDartInE_p35` 落 E ⊆ E'）∈ `ePrime_p3 E' fv`；⊆ 向：ePrime 边 ∈ E ∪ {{a,b}}，
  对角边 `{u, z} = {a, b}` 与 u ∉ {a,b} 矛盾。二邻 `EE_p3 u E = {ρu, ιu}` 收口：
  q.1 ∈ EE_p3 u E ⟹ q.1 = ρu（折回：ρ²u = u ⟹ V = {u, ρu}（hVtwo，纯迭代奇偶）
  ⟹ ιu ∈ {u, ρu} 与 `lfVertKit_p35` 两相异/hEE2 矛盾）或 q.1 = ιu ✓。

## 6. 预算自报（2×）

- 调用：约 30 次 → 2× ≈ **60 次**（≤110 ✓）
- 墙钟：约 45 分钟 → 2× ≈ **1.5 小时**（≤2h ✓）
- 探针轮次：4 轮终态编译（3 轮修错 + 1 轮 EXIT=0）+ 1 轮 axioms 检查，全部单进程
  串行、nice 19、`-M 14000`，与 F2/NC 车道探针互斥等待（协议 ✓）。
