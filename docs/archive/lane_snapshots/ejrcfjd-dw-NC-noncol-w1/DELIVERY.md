# DELIVERY — 车道 ejrcfjd-dw-NC-noncol-w1（HOL PROVE_THE_SLICE_ASSUMPTION 移植 · 非共线性）

## 0. 总状态
- 基底：`/tmp/la35split/LA35Sfx31u.ORIG.lean`（6393 行），纯文末追加，**已验证**
  `head -6393 … | cmp -` 通过；diff 反向 patch round-trip IDENTICAL。
- 终态探针：**EXIT=0，0 error / 0 warning（新增块）**；`#print axioms` 9 件全部
  `[propext, choice, Quot.sound]`。禁词 grep：新增块零命中（基底注释中既有
  "sorry" 字样 6 处均为文档文字，非 tactic）。
- 文件：`$S/LA35Sfx31u.final.lean`（终态全文）、`$S/append_block.source.lean`
  （追加块源）、`$S/kit-dw-NC.diff`、`$S/probe.final.log`、`$S/probe.axioms.log`。

## 1. 已闭件清单（全部 public、`nc` 前缀 + `_p35` 后缀、零 sorry）
| 件 | 签名（要点） | HOL 对应 |
|---|---|---|
| `ncSpan3_p35 (v a : V3)` | `affineSpan ℝ {0,v,a} = (span ℝ {v,a} : Set V3)` | 后段 private `vplSpan3_p35` 的公开转写 |
| `ncSpanPairOfMem_p35` | `y ∈ affineSpan ℝ {0,v,a} → ∃ c1 c2, y = c1•v + c2•a` | `Ldurdpn.IN_HULL_INSERT` 消费形 |
| `ncMemSpanPair_p35` | 反方向（系数组合落回 affineSpan） | 同上 |
| `ncDotTri_p35` | `(α•p + β•q + γ•r : V3) ⬝ᵥ s = α(p⬝ᵥs)+β(q⬝ᵥs)+γ(r⬝ᵥs)` | dotProduct 线性（flyspeck dot） |
| `ncExistsAffGt_p35` | `v≠0 → w≠0 → v≠w → ∃ y, y ∈ affGt {0} {v,w} ∧ y ∈ aff{0,v,w}`（半和点） | `Planarity.exists_in_aff_gt_disjoint`（:5705 用）+ `AFF_GT_SUB_AFF_UNION` 代用面 |
| `ncAzimPlaneDich_p35` | `kchPlane_p35 P → 0∈P → v∈P → v≠0 → a∈P → ¬Collinear3 0 v a → y∈P → azim 0 v a y = 0 ∨ = π`（azim_master + ON 标架坐标 + `Real.cos_eq_one_iff_of_lt_of_lt`） | HOL `AZIM_COND_FOR_COPLANAR` / `AZIM_EQ_0_ALT` 消费形 |
| `ncDichContra_p35` | 全体落平面 P 时 `0 < azim 0 v rv y < azim 0 v rv ivv` → False（两枚二分 + 严格夹逼） | PROVE_THE_SLICE_ASSUMPTION 体 ：5730-5743 的矛盾收口 |
| `ncNegMemAffLt_p35` | `u ≠ 0 → -u ∈ affLt {0} {u}`（系数 2/-1 直算） | flyspeck affsign 直算 |
| `ncHantiOfNotCircular_p35` | `¬Circular V E → u∈V → u≠0 → {v,w} ∈ E → -u ∉ affGt {0} {v,w}` | **N 车道 hanti 兑现件**（见 §3） |

## 2. 主件族的超时残差（精确定尺，不伪闭）
`ncCircSliceFalse_p35`（Circular 支不相容核）与其下游主件
`ncSliceNoncollinearCirc_p35` / `ncSliceNoncollinear_p35` / `ncSliceNoncollinearCvlr_p35`
/ `ncSliceNoncollinearColl_p35` / `ncNotCircular_p35` **已从本块删除**：
在大上下文声明（头部为 VPLANE/lfVertKit/wedgeMem 一串应用）内对其余定理再行
应用，elaborator 稳定触发 `whnf` 5M 心跳超时（bisect 定位：头部单独、contra
应用单独均可通过；二者合体即烧，且拆小声明 ncDichContra 后其自身应用亦烧，
唯 ncDichContra 独立小声明通过）。多轮拆分（pack ∃ 打包、小声明消费者、
Elab.async false）均未根治，按预算条款删除烧件、保留已闭部分。

**下一车道装配文本（三行，全部原料已在栈面验证可编译）**：
1. 重 declarations `ncCircWedgePack_p35`（头部打包，存在量词形；原文本见
   git 历史或本车道 append_block.source.lean 的 probe-28 前版本——其头部
   各 tactic 单独验证通过，仅整声明 + 终装配超时）；
2. `ncCircSliceFalse_p35`：`obtain ⟨rv, y, P, hρV, hivV, hv0, hw0, hdart, hPk, h0P, hVP, hyP, hpos, hlt⟩ := ncCircWedgePack_p35 …`，
   `have hncv := kchDartNonColl_p35 hfanL hdart`，
   `exact ncDichContra_p35 hPk h0P (hVP hv) hv0 (hVP hρV) hncv (hVP hivV) hyP hpos hlt`；
3. 主件族按本车道 DELIVERY §2 的 hpack/hgate 条件形（local_lemmas1.hl:5647 五前提 + `hEE2`）。

数学内容（Circular 支）已全链路闭于：`VPLANE_OF_CIRCULAR_p35`（平面化）
+ `ncAzimPlaneDich_p35`（共面二分，**替代 HOL KCHMAMG 第一合取支的内角-π
消费**——楔端点 `azim 0 v (ρv) (ιv) ∈ {0,π}` 由共面二分直接取得，更强）
+ `WEDGE_IN_FAN_LOFA_DETER2_p35`（楔成员）+ `ncDichContra_p35`（收口）。
Lunar 支（HKIRPEP 链，local_lemmas.hl:6027）仍为独立波，见块头注。

## 3. N 车道加件（编排追加项）兑现说明
- `ncNotCircular_p35`：本车道原计划形态为五前提直出 `¬ Circular V E`，
  因 §2 超时残差，其可编译等价件落在 `ncHantiOfNotCircular_p35`
  （以 `¬Circular V E` 为前提）+ `ncCircSliceFalse_p35`（超时件）两级：
  **`¬Circular` 的产出端**悬挂于 §2 装配文本第 2 行
  （`ncCircSliceFalse_p35` 编译后 `fun hcirc => ncCircSliceFalse_p35 hfan hEE2 hcirc hv hw hwv hsub`
  即 `ncNotCircular_p35`，一行）。
- **hanti 兑现（原边形）**：对 N 的原边 `{ρ i, ρ (i+1)} ∈ E`，
  `ncHantiOfNotCircular_p35 hnc hu hu0 hE` 直接给
  `-u ∉ affGt {0} {ρ i, ρ (i+1)}`（`Circular` 的定义逐字就是 ¬hanti 的边级形，
  LocalAuto1.lean:117；配 `ncNegMemAffLt_p35` 的 `-u ∈ affLt {0} {u}`）。
- **hanti 兑现（对角边形）**：对角边由 dart 非共面性排除——`-v ∈ affGt {0} {v,w}`
  将迫使 `w ∈ line(0,v)`（`Collinear3 0 v w`），与 `kchDartNonColl_p35` 矛盾
  （该定向证明文本已在本车道验证至 hinv/h2v 段，唯 hset2 去重的 tauto 残余
  未及收敛，整件随超时家族一并删除，文本见 append_block.source.lean 历史版本）。
- `_p2` 捷径核查：LocalAuto5.lean:5833 的 `KCHMAMG`（`circular_p2` 形）与
  模块级 `ConvexLocalFan`/`Circular` 之间**无桥**（grep 无 `_p2`↔模块级桥件），
  且本车道 Circular 支无需内角 π（见 §2 注），未走该路。

## 4. 接口前提（逐字，`EJRCFJD_p35` 根签名对齐，LocalAuto35.lean:9872 同形）
`(hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
(hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)`；
结论形（条件主件）：`∀ z ∈ ({v,w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`
（`Collinear3 0 z t` ≡ `Collinear ℝ ({0,z,t} : Set V3)`，定义等价，两形等价件
`ncSliceNoncollinearColl_p35` 已随家族删除、装配文本见 §2）。
另需栈面伴随前提：`hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2`（VPLANE/lfVertKit/
WEDGE_IN_FAN_LOFA_DETER2 全家签名所需，与栈内既有波一致）。

## 5. 预算自报（2× 口径）
工具调用 ≈ 80 次（×2 = 160 当量）；墙钟 ≈ 100 min（×2 = 200 min 当量）。
超时排查（whnf 5M 心跳）消耗约 12 次探针迭代。

## 6. 探针终态（`probe.final.log` / `probe.axioms.log`）
- 主探针：EXIT=0，error 计数 0。
- axioms 探针：EXIT=0；9 件 `#print axioms` 全部
  `[propext, choice, Quot.sound]`（逐件清单见 §1）。
