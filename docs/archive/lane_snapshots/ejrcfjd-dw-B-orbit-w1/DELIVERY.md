# DELIVERY — 车道 `ejrcfjd-dw-B-orbit-w1` — EJRCFJD 深水攻坚（最深件）轨道槽波

- 日期：2026-10-31　|　基线：`/tmp/la35split/lane_B/LA35Sfx31u.lean`（= stack31u 12694–19076 逐字 + 10 行头，6393 行；基线探针 0 error，`probe_baseline.log`）
- 产出：`kit-dw-B.diff`（**单 hunk 末尾纯追加 +275 行**，`@@ -6391,3 +6391,278 @@`，ROUNDTRIP=IDENTICAL 实测）；文件终态 6668 行；**公开件 8 + 探针 #print 段（终态已移除，log 留档）**
- 自报预算：**工具调用 ≈55/110（硬上限 ≤110；2× 口径 = ~110，触顶收尾）**；**墙钟 ≈60 min（18:31–19:31），2× 口径 ≈2h**——按条款提前收尾
- 纪律实测：主仓 tracked 零改动（全部工作在 `/tmp/la35split/lane_B/`）；零 lake 子命令；未触 `lean/.lake/`；探针串行（`cd /tmp/la35split/lane_B && LEAN_PATH=/tmp/la35split:$(cat /tmp/leanpath.txt) nice -n 19 lean -M 12000 LA35Sfx31u.lean`）；新增件**零 sorry / 零 admit / 零 native_decide / 零 open Classical**（axioms 实测背书）；warning 与基线逐位一致（0 新增，diff=0）

## 0. 裁定（诚实账）

**四槽整体未闭合。** 交付形态 = 「**封闭归约件 + 显式前提化的前沿**」：
- **hstep（双面）** 归结为 `hstepSlotOfPred_p35` 的两条前提：`h2`（增广邻域 ≥2 元）与 `hpred`（方位环前驱存在性）。`h2` 在非对角顶点已由本波**真闭**（`twoNbrOfUnio_p35`，纯根前提）；`hpred` 是本车道**前沿 F1**；对角端点的**角点支**是真反例风险面（见 §3，非「未证」而是「可能为假需根几何排除」）。
- **hvisit（双面）** 归结为 `hvisitSlotOfParam_p35` 的抽象窗口参数化前提 `hF`——即 scs 世界 `F_PRIME_EQ_F_vv_p35` 的抽象根对应物（**前沿 F2**）。
全部 8 件 axioms = `[propext, choice, Quot.sound]` 标准三，`probe_axioms.log` 逐行实测。

## 1. 件清单（`kit-dw-B.diff`，均 `Kepler.Text` 内、公开 `theorem`）

| 件 | 内容 | 前提 |
|---|---|---|
| `azimCycleNeSelf_p35` | **B4（纯，闭）**：`azimCycle_p3 W 0 u p ≠ p`（W 有限、`p ∈ W`、∃y∈W y≠p）——ε-谓词可满足性经两段 argmin（`Set.exists_min_image`：方位主序 + 轴投影范数次序），兼退 if_neg 非退化支 | 无（纯） |
| `twoNbrOfDart_p35` | **B1（闭，cardff-re `re_block.lean` 移植，陈述逐字）**：FF-dart 尾 `1 < (EE_p3 d.1 E).ncard`——`azimInFan ≤ π` 的 else 支 = 2π | `hconv`（ConvexLocalFan 第二合取） |
| `fstCoverOfUnio_p35` | **B2（新，闭）**：`u ∈ ⋃₀ E → ∃ d ∈ FF, d.1 = u`——Graph 边二元（`exists_other_p35`）+ Dih2k 联合恒等式（dart = face ∪ nodeMap''face）+ nodeMap 首坐标稳定（`hypermapOfFan_node_apply_p35`；`@`-实例钉 = instDecidableEqProd） | `hfanL : LocalFan V E FF` |
| `twoNbrOfUnio_p35` | **B3（新，闭）**：`u ∈ ⋃₀ E → 1 < (EE_p3 u E).ncard`（B2 ∘ B1）——**根级供给：无需 hEE2**（gap E 的「度 2」在本波以「度 ≥2」弱形绕过） | `hfan : ConvexLocalFan V E FF` |
| `eeFiniteOfAugFan_p35` | **B8（闭）**：`⋃₀ E' ⊆ V → V.Finite → (EE_p3 u E').Finite`（EE ⊆ ⋃₀E' ⊆ V） | hfanAug.1 + fan1 |
| `faceDartEEne_p35` | **B5（新，闭）**：面 dart 的次坐标邻域非空——ordpair 支直取 `p.1 ∈ EE_p3 p.2 E'`；selfpair 支经**不动点传播**杀灭：ff p = p ⟹ `f^[k] d = f^[k] (f d)`（`kchPermPowIterate_p35` 桥 + `Equiv.injective`）⟹ `d = ff d` ⟹ `d.1 = d.2` ⟹ Graph 杀单边支 / hdEE 杀 selfpair 支 | `hgraph`（=hfanAug.2.1）、hHS、hd、hdEE |
| `hstepSlotOfPred_p35` | **B6（闭，前提化 hstep 槽形）**：`∀ p ∈ HS.face d, ∃ c, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ c ≠ p.1`——ff 展开取 `c := ivsAzimCycle_p3 (EE_p3 p.2 E') 0 p.2 p.1`；`c ≠ p.1` = `Classical.epsilon_spec`（前驱存在）+ B4（前驱非自身） | `hgraph`、hHS、hd、`hdEE : EE_p3 d.2 E' ≠ ∅`、`hfin`、`h2`（前沿的 h2 支）、`hpred`（**前沿 F1**） |
| `hvisitSlotOfParam_p35` | **B7（闭，前提化 hvisit 槽形）**：`Set.InjOn Prod.fst (HS.face d)`——`HVISIT_HALF_CIRCLE_p35` 的窗口算术体（`hvisitWindow_p35` 消费形）在抽象层逐行重闭合（等值 ⟹ `i%k'=j%k'` ⟹ `(i+1)%k'` 传递 ⟹ dart 相等） | hHS（签名对齐，体未消费）、窗口数据 `hF`（**前沿 F2**） |

## 2. 四槽实例化配方（下游消费形）

设 `E' := E ∪ {{v, w}}`、`hgraph := hfanAug.2.1`、`hVf := hfanAug.2.2.1.1`（fan1）、`hfinE := eeFiniteOfAugFan_p35 hfanAug.1 hVf`：
- **hdEE 的根级推导（闭）**：`hdV : (v, ρv) ∈ dartsOfHyp_p3 E' V` 的 selfpair 支要求 `EE_p3 v E' = ∅`，但对角边给出 `w ∈ EE_p3 v E'`（`hwv`）⟹ 矛盾 ⟹ ordpair 支 `{v, ρv} ∈ E'` ⟹ `hdEE' : EE_p3 (ρv) E' ≠ ∅ := ⟨v, _⟩`。W 面同型（`hdW`/`v ∈ EE_p3 ρw E'`，经 `w4rAugPairComm_p35` 换序）。
- **hstepU** := `hstepSlotOfPred_p35 hgraph HS hHS hdV hdEE' hfinE h2E hpredE`；**hstepW** 同型（`hdW` 面 + 换序桥）。其中 `h2E` 的非对角支 = `twoNbrOfUnio_p35 hfan`（闭）∪ 对角端点支（见 §3 角点）；`hpredE := ∀ u ∈ ⋃₀ E', ∀ z ∈ EE_p3 u E', azimCyclePred_p35 (EE_p3 u E') u z`（F1）。
- **hvisitU** := `hvisitSlotOfParam_p35 HS hHS hdV k k' 0 hk'0 hlt vv r hper hinj hF`（F2）；**hvisitW** 同型。

## 3. 前沿陈述（精确 Lean 形 + HOL 行号 + 为何栈件搬不动）

### F1（hstep 残余）——方位环前驱存在性（纯引理）
```lean
theorem azimCyclePred_p35 {W : Set V3} {u z : V3} (hWf : W.Finite) (hzW : z ∈ W)
    (h2 : ∃ y ∈ W, y ≠ z) :
    ∃ x ∈ W, azimCycle_p3 W (0:V3) u x = z
```
证法路线：取 `x := W \ {z}` 上 (azim 0 u z ·, ‖projection (·−0) (u−0)‖) 的 **lex-argmax**（对合 2π−α 翻序），则从 x 看 z 是方位最小者——需要 azim 补角恒等式 `azim 0 u x z + azim 0 u z x = 2π`（非共线支）与共线同支的退化处理；本波 B4（`azimCycleNeSelf_p35`）已把「ε-谓词可满足 + 值 ≠ 自身」的 argmin 机制闭出，F1 只剩 argmax 构造这半边。
- HOL 对应：无独立引理——`ivs_azim_cycle` 的 ε 前驱在 chapter 2 体内经 sigmaFan 有限邻域隐式使用（local_lemmas1.hl:2233 `FACE_MAP_AT_TURNING_DART` 体内的 `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` + `UNIQUE_SIGMA_FAN` 链）。
- **为何栈内搬不动**：栈上仅有 2-元表（`azimCycle2_p35` LA35Pre:4022、`ivsAzimDart_p35` :9677）与 3-元表（`sigmaTableDiag_p35` :4293 族）；一般 ≥2 元前驱件全 import 面不存在（`SphereKit.lean` 只有 def；grep 实测）。抽象根处面顶点邻域只知 **≥2 元**（本波 B3 弱形），尺寸不钉死为 2/3，表件不适用。

### F1-角点（对角端点 h2 支；诚实账：**真反例风险**）
`ρv ≠ w` 支闭（`{v, ρv} ∈ E'` ordpair + 对角 ⟹ 两元）。**角点支** `ρv = w ∧ v ∉ ⋃₀ E`：则 `EE_p3 v E' = {w}` 单元，基 dart `p = (v, ρv) = (v, w)` 处 `c = ivsAzimCycle_p3 {w} 0 w v = w = p.1`——**hstepU 在该支为假**。排除它需要根几何（`hsub` 楔强制 `v ∈ ⋃₀ E` 或 ring 非退化）= gap C/E 接口（PROVE_THE_SLICE_ASSUMPTION 面），非本车道预算。下游若不能从根排除角点，装配的 hstepU/hstepW 槽形本身需按 §3 角点加防御前提。

### F2（hvisit 残余）——抽象窗口参数化供给
```lean
theorem F_PRIME_ABSTRACT_p35 (V E FF v w) (hfan : ConvexLocalFan V E FF)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V) :
    ∃ k k' r vv : ℕ → V3, 0 < k ∧ 0 < k' ∧ k' < k ∧ Periodic vv k ∧
      (∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j) ∧
      Set.range (fun i : ℕ => (vv (i % k' + r), vv ((i + 1) % k' + r)))
        = HS.face (v, rhoNode1 FF v)
```
（B7 消费此件的末三合取支即可闭 hvisitU；W 面经 `w4rAugPairComm_p35` 对称。）
- HOL 对应：`DETERMINE_FV`（local_lemmas1.hl:2672）——`fv = (w,v) INSERT {(ITER n ρ v, ITER (n+1) ρ v) | n | ∀ m < n+1, ITER m ρ v ≠ w}`（即 U 面 = ρ-轨道窗 [0, N) dart + 收尾折返 dart (w, v)），供给链 = `LOOP_SET_DETER_FIRTS_ELMS`（local_lemmas.hl:3161）+ `FACE_MAP_SLICING_HYP_TRANS_POINT`（:2443，内点 ff 步沿 ρ）+ `FACE_MAP_AT_TURNING_DART`（:2233，折返 dart 对角穿出 (x,v) ↦ (v,w)）+ `PROVE_THE_SLICE_ASSUMPTION`（local_lemmas1.hl:5647，非共线面）。
- **为何栈内搬不动**：`F_PRIME_EQ_F_vv_p35`（LA35Pre:4641）焊接在 `ScsV39 + vv + BBsV39` 载体上，其 sector-placement 供给（`TECOXBMv2_p35`/`wedgeDiagAzim_p35`/`sigmaTableDiag_p35`）全部 scs 世界专用；抽象根的两条供给通道 (a) ρ-轨道覆盖 `kchOrbitMapV_p35`/`kchOrbitCycle_p35`（LA35Pre:12234/10816）被 **hEE2 前提闸住（gap E，不在本车道接口前提内）**，(b) 增广面步级联被 **F1 + hsub 楔 sector-placement（gap C/F）** 双头闸住——这正是 w4splice DELIVERY §5 缺口 B 的深水本体。

## 4. axioms 实测（`probe_axioms.log`，EXIT=0，0 error）

| 件 | axioms |
|---|---|
| `azimCycleNeSelf_p35` / `twoNbrOfDart_p35` / `fstCoverOfUnio_p35` / `twoNbrOfUnio_p35` / `eeFiniteOfAugFan_p35` / `faceDartEEne_p35` / `hstepSlotOfPred_p35` / `hvisitSlotOfParam_p35` | 全部 `[propext, choice, Quot.sound]`（标准三 ✓） |

终态 `LA35Sfx31u.lean`（6668 行）无 `#print`，全文件直译 **EXIT=0 零 error**（`probe.log`），51 条 warning 与基线**逐位一致**（diff=0）。新增件零 sorry（grep 实测：全文 sorry 命中均为既有基线注记行）。

## 5. 接口前提使用账（逐件）

- 根五前提 `hfan/hv/hw/hwv/hsub`：**封闭件内仅 `hfan` 被消费**（B1/B2/B3 的 LocalFan 分解 + Dih2k 联合 + azimInFan 合取）；`hv/hw/hwv/hsub/hdiag` 只经前沿 discharger（§3 角点 / F2 供给）进入——如实报。
- `hfanAug`：hgraph（B5/B6）、hVE+hVf（B8、hfinE）。
- `hHS`：B5/B6/B7 的 fvSubsetDarts / faceMap 等式。
- `hdV/hdW`：hdEE 推导（§2 配方，闭）。
- `hdiag`：hdV-ordpair 支的换序确认（{v,ρv} ≠ {v,w} 支）；角点支不含它（诚实：角点在 hdiag 成立时仍可构造）。

## 6. 迭代账 + 留档

- 全文件直译探针 6 轮（baseline + dev 快探×5 内含 + 全文件 3 轮：axioms-print 两轮 + 终态一轮），全 EXIT=0；关键修：`@Hypermap.darts` 实例钉（dartDecEq3 vs instDecidableEqProd）、`kchPermPowIterate_p35` 桥替代 pow_succ'、rcases 消费假设、`Prod.mk.injEq` 为 Eq 型非 Iff、ε-spec 实参序、`absurd` 结果型推断。
- 留档：`kit-dw-B.diff`（单 hunk +275，ROUNDTRIP=IDENTICAL）、`LA35Sfx31u.lean.final`（终态）、`probe.log`（终态）、`probe_axioms.log`（含 #print 行）、`probe_baseline.log`（基线对照）、`Bdev.lean`（开发沙盒，含 B0 自足副本版）。
- 下游交接：四槽闭合 = 闭 F1（~100-200 行，argmax + azim 补角）+ 供 F2（= gap C/E/F 联合章，估 300-600 行，与 w4splice DELIVERY §5 缺口 B/C/E 同账）+ 角点排除（gap C/E 内）。
