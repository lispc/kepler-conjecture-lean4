# DELIVERY — 车道 `ejrcfjd-dw-F2-face-w1`
**抽象面结构（HOL DETERMINE_FV 移植）+ hvisit 窗口参数化供给**
2026-10-31｜基底：合并基底 M1（`/tmp/la35split/LA35Sfx31u.M1.lean`，9208 行，纯文末追加 450 行 → 9658 行）

## 0. 状态
**全闭交付**（无 sorry / 无 admit / 无 native_decide / 无新增 open Classical / 未提 maxHeartbeats）。
终态探针：`lane_F2/probe.log` EXIT=0、0 error（9658 行全文件编译）。
axioms：`#print axioms` 三件全 `[propext, choice, Quot.sound]`（`lane_F2/axioms.log`，含 f2TransKit_p35 以私有名 mangled 报出）。

## 1. 件清单与签名（全部新件，`f2` 前缀 + `_p35`；主件名按任务书）

### 1a. `f2RhoInjOnV_p35`（private，ρ-单射性）
```lean
private theorem f2RhoInjOnV_p35 {V : Set V3} {FF : Set (V3 × V3)}
    {v : V3} (hv : v ∈ V)
    (horb : ∀ z ∈ V, orbitF_p3 (rhoNode1 FF) z = V)
    {p : ℕ} (hp0 : 0 < p) (hp : (rhoNode1 FF)^[p] v = v)
    (hwinj : ∀ i j : ℕ, i < j → j < p → (rhoNode1 FF)^[i] v ≠ (rhoNode1 FF)^[j] v)
    {x y : V3} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : rhoNode1 FF x = rhoNode1 FF y) : x = y
```
轨道点模 p 归约（`kchPeriodMod_p35`）+ `kchOrbitCycle_p35` 窗口两两相异的三分法论证。无几何前提。

### 1b. `f2FirstHit_p35`（private，HOL `LOOP_SET_DETER_FIRTS_ELMS` local_lemmas.hl:3161 的 Nat.find 形）
```lean
private theorem f2FirstHit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) :
    ∃ N : ℕ, 0 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      ∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w
```

### 1c. `f2TransKit_p35`（private，几何清单 + 三迁移件）
```lean
private theorem f2TransKit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    ∃ N : ℕ, 1 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      (∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w) ∧
      (∀ n : ℕ, ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)
        ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V) ∧
      (w, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V ∧
      (∀ n : ℕ, n + 1 < N →
        ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)
          = ((rhoNode1 FF)^[n + 1] v, (rhoNode1 FF)^[n + 1 + 1] v)) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[N - 1] v, w) = (w, v) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) (w, v) = (v, rhoNode1 FF v)
```
内含：`1 < N`（N=1 ⟹ `{v,w} ∈ E` 矛盾 hdiag）、`N < p`（p = ρ-周期；`N ≠ p-1` 由 `w ≠ ivsρ v` 即 hdiag）、窗口 dart/折返 dart 的增广载体成员、T1（内点步，二邻居消耗）/T2（折返步）/T3（对角穿出步）。

### 1d. `f2FaceCore_p35`（**public，FR 车道消费**，HOL `DETERMINE_FV` local_lemmas1.hl:2672 抽象形）
```lean
theorem f2FaceCore_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS) :
    ∃ N : ℕ, 1 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      (∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w) ∧
      HS.face (v, rhoNode1 FF v)
        = insert (w, v)
            {d | ∃ n : ℕ, n < N ∧ d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)}
```
面 = ρ-轨道窗口 `n < N` + 折返 dart `(w, v)`；闭步 `ff (w, v) = (v, ρ v)` 回基 dart。

### 1e. `F_PRIME_ABSTRACT_p35`（**public 主件**，B 车道 DELIVERY §3 F2 陈述逐字 + 显式 `hEE2`）
```lean
theorem F_PRIME_ABSTRACT_p35 (V E FF v w) (hfan : ConvexLocalFan V E FF)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ (k k' r : ℕ) (vv : ℕ → V3), 0 < k ∧ 0 < k' ∧ k' < k ∧ Periodic vv k ∧
      (∀ i j : ℕ, i < k → j < k → i ≠ j → vv i ≠ vv j) ∧
      Set.range (fun i : ℕ => (vv (i % k' + r), vv ((i + 1) % k' + r)))
        = HS.face (v, rhoNode1 FF v)
```
注：∃-binders 取可 elaborable 读法 `∃ (k k' r : ℕ) (vv : ℕ → V3)`（任务书速记 `∃ k k' r vv : ℕ → V3` 会把 k,k',r 也绑成 ℕ→V3，`0 < k` 无法 elaborable；与模板 `F_PRIME_EQ_F_vv_p35` 及 `hvisitSlotOfParam_p35` 的 `(k k' : ℕ)` 一致）。

## 2. 见证构造（消费形）
`(k, k', r, vv) = (p, N + 1, 0, fun i => (rhoNode1 FF)^[i % p] v)`，其中
- `p` = kchOrbitCycle_p35 给出的 ρ-周期（= card V），
- `N` = ρ-轨道自 v 首次命中 w 的下标（f2FaceCore 存在量给出）。
- `k' < k`（即 `N + 1 < p`）的判据：`w ≠ ivsRhoNode1 FF v`（hs3DiagNe_p35，即 hdiag）排除 `N = p-1`。
- `Periodic vv p`：`(i + p) % p = i % p`；注入性：kchOrbitCycle 窗口两两相异。
- 面等式：`i % k'` 的两分支（< N 窗口 dart / = N 折返 dart (w,v)）。

## 3. 接口前提逐条
主件前提 = F2 陈述**逐字**（hfan/hv/hw/hwv/hsub/hdiag/HS/hHS/**hfanAug**/**hdV**）+ 追加 **hEE2**。
- **hEE2**（唯一新增前提）：使用点 = f2FirstHit（kchOrbitMapV）、f2TransKit（lfVertKit_p35、diagPlace_p35、eeAugThree_p35、hs3DiagNe_p35、kchOrbitMapV_p35+kchOrbitCycle_p35、kchIterInV_p35、kchNoTwoV_p35）、F_PRIME（同上经两件传递）。**hdV 可由 `slotE_ofEE2_p35 hfanL hEE2 hv` 导出**（本车道未消费，逐字保留）。**hfanAug 未消费**（逐字保留）。
- **hnc 不需要**：非共线五件（hnc1/hncp/hsp/hsv/hvp + hnca/hpos/hlt）全部由 `diagPlace_p35`（hEE2+hsub+hdiag 全闭）+ `kchDartNonColl_p35`/`dartNonColl2_p35`/`lfVertKit_p35` 从 hEE2 闭出。
- **W 面**（HS.face (w, rhoNode1 FF w)）：同一 `f2FaceCore_p35` 以角色对换实例化即得（`(hw, hv, Ne.symm hwv, hsubW, hdiagW)`；`hsubW/hdiagW` 由 `Set.pair_comm` 逐字构出，载体换序即 `w4rAugPairComm_p35`，T2/T3 内部已按 {{w,v}} 载体处理）。

## 4. HOL 行号链
- `DETERMINE_FV`（local_lemmas1.hl:2672）→ M1 `DETERMINE_FV_p35`（面 = ff-迭代集，两正则渲染）＋本车道窗口刻画。
- `LOOP_SET_DETER_FIRTS_ELMS`（local_lemmas.hl:3161）→ `f2FirstHit_p35`（Nat.find 首中性）。
- `FACE_MAP_AT_TURNING_DART`（local_lemmas1.hl:2233）→ M1 `FACE_MAP_AT_TURNING_DART_p35`（折返步 T2）。
- `FACE_MAP_SLICING_HYP_TRANS_POINT`（local_lemmas1.hl:2443）→ M1 `FACE_MAP_SLICING_HYP_TRANS_POINT_p35`（穿出步 T3；内点步 T1 为其二邻居消耗形，`ffDart_p35`）。
- ρ-轨道：`kchOrbitMapV_p35`（hEE2 闸住）→ `kchOrbitCycle_p35`（最小周期 p/窗口相异/轨道覆盖）。

## 5. 依赖的既有栈件（M1/LA35Pre，grep 复核签名后消费）
`lfVertKit_p35`、`kchDartInE_p35`、`kchIterInV_p35`、`kchNoTwoV_p35`、`kchPeriodMod_p35`、`kchOrbitMapV_p35`、`kchOrbitCycle_p35`、`ffDart_p35`、`diagPlace_p35`、`eeAugThree_p35`、`eeAugNe_p35`、`hs3DiagNe_p35`、`dartNonColl2_p35`、`w4rAugPairComm_p35`、`slotE_ofEE2_p35`（未消费，备查）、`DETERMINE_FV_p35`、`FACE_MAP_*_p35`。

## 6. 验收自检
- 纯追加 cmp：`head -9208 LA35Sfx31u.lean | cmp - LA35Sfx31u.M1.lean` ✓
- 终态探针：probe.log EXIT=0 / 0 error ✓（9658 行）
- axioms：f2TransKit_p35 / f2FaceCore_p35 / F_PRIME_ABSTRACT_p35 全 `[propext, choice, Quot.sound]` ✓
- 禁词：追加块 0 sorry / 0 admit / 0 native_decide / 0 open Classical / 0 maxHeartbeats ✓
- `kit-dw-F2.diff`：diff -u 对 M1；patch 正向（M1+diff=final，cmp IDENTICAL）与反向（final -R diff=M1，cmp IDENTICAL）双验 ✓

## 7. 预算自报（2×）
- 探针/编译轮次：6 轮全量编译 + 4 轮诊断编译；工具调用合计约 50（≤110 ✓）。
- 耗时约 75 min（自报 2× ≈ 150 min ≤ 4 h ✓）。
- 主要耗时点：`f2TransKit_p35` 内联 Collinear3 转换的 isDefEq 烧心跳（首次 5M 超时）——定位后以 lambda 包装（`fun hc => kchDartNonColl_p35 hfanL kitw.1 hc`，把 Collinear3→ℝ 的强制走廉价方向）+ kit/核心件拆分解决。
