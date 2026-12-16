# DELIVERY — lane `ejrcfjd-dw-N-nowrap-w1`（hnowrap 直供 + NOWRAP 装配）

日期：2026-10-28。交付文件：`$S/LA35Sfx31u.final.lean`（= ORIG 6393 行纯文末追加 +449 行，共 6842 行）。
主仓 tracked 文件零改动；工作区 `/tmp/la35split/lane_N/`（LA35Sfx31u.lean、nw_block.lean、probe.log、probe_ax.log）。

## 0. 终态探针（未编译 = 未验证）
- 文件：`$S/probe.log`（主探针）、`$S/probe_ax.log`（axioms 审计探针）。
- 主探针：**EXIT=0 / error = 0 / warning 62（其中基底既有 51，新增区 11——全部为
  `Variable name … not explicitly referenced` / `simp argument is unused` 风格警告，
  与基底同类；新增区警告行号 6424/6437/6462/6464/6699+，无 error）**。
- axioms（三件全部干净）：
  - `Kepler.Text.nwCornerKill_p35` : `[propext, choice, Quot.sound]`
  - `Kepler.Text.nwNoWrapOfWindow_p35` : `[propext, choice, Quot.sound]`
  - `Kepler.Text.EJRCFJD_W4_ASSEMBLY_NOWRAP_p35` : `[propext, choice, Quot.sound]`
- 纯追加验证：`head -6393 … | cmp - LA35Sfx31u.ORIG.lean` ✓（既有行含空行零改动）。
- diff：`$S/kit-dw-N.diff`（455 行）；`patch` 正向应用后 `cmp` 与交付文件 IDENTICAL，
  反向（`patch -R`）后与 ORIG IDENTICAL ✓。
- 禁词检查（追加区）：`sorry` / `admit` / `native_decide` / `open Classical` / `Classical.em`
  / `maxHeartbeats` 均零出现 ✓（基底头部既有 `set_option maxHeartbeats 5000000` 未触碰；
  新块未提升任何 heartbeat）。单轮探针 ≤2 min，串行 `nice -n 19`，每次发探针前查过
  `ps aux | grep 'bin/lean '` 无他道探针。

## 1. 新件清单（行号 = 交付文件行号；`nw` 前缀防撞名；private 件同文件可见）
| 件 | 行 | 可见性 | 内容 |
|---|---|---|---|
| `nwAffsignMono_p35` | 6411 | private | `Affsign (0 <) s t z → Affsign (0 ≤) s t z`（同见证，符号单调） |
| `nwAffGeEmptyEq_p35` | 6418 | private | `z ∈ affGe {0} ∅ → z = 0`（fan7 交零的消费形，AFF_GE 空带号集） |
| `nwMemAffGeSingle_p35` | 6431 | private | `0 ≤ c → 0 ≠ u → c • u ∈ affGe {0} {u}`（单点基/单点带号闭射线成员， witness 手工构造） |
| `nwEdgeOfDart_p35` | 6459 | private | `(a,b) ∈ dartsOfHyp_p3 E V → a ≠ b → {a,b} ∈ E`（ord_pairs 直读 / self_pairs 由 a≠b 排除） |
| **`nwCornerKill_p35`** | 6475 | **public** | 件 1 角点杀（见 §2） |
| `nwWindowBody_p35` | 6603 | private | `W4AsmWindowSlot_p35` 的 `∃ c k ρ` 体逐字平铺 def |
| `nwSlotIff_p35` | 6620 | private | `W4AsmWindowSlot_p35 V E' fv p ↔ ∃ c k ρ, nwWindowBody_p35 …`（同体互转） |
| **`nwNoWrapOfWindow_p35`** | 6635 | **public** | 件 2 窗口无回卷（见 §3） |
| **`EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`** | 6697 | **public** | 件 3 去 kch/hsgn NOWRAP 装配（见 §4） |

## 2. 件 1 `nwCornerKill_p35`（角点杀，fan7 直供）
签名（前提逐条）：
```
{V : Set V3} {E' : Set (Set V3)} {u b x y : V3}
(hu0 : u ≠ 0) (hb : ¬ Collinear3 0 u b)
(hx : ¬ Collinear3 0 u x) (hy : ¬ Collinear3 0 u y)
(hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) (hncxy : ¬ Collinear3 0 x y)
(hpi : azim 0 u b x = Real.pi) (hze : azim 0 u b y = 0)     -- 回卷角点
(huV : u ∈ V) (hxyE : {x, y} ∈ E')                          -- 增广边
(huxy : u ∉ ({x, y} : Set V3))
(hfan7 : Kepler.Text.Fan.fan7 0 V E')                        -- 增广扇 FAN 的末合取支
(hanti : (-u) ∉ affGt ({(0:V3)} : Set V3) ({x, y} : Set V3)) -- 对径前提（§5）
⊢ False
```
机制（HOL `MONO_AZIM_AS_BTA_I`，`lean/scripts/local/local_lemmas.hl:6687–6850`）：
- `y`-侧：`monoStepRender0_p35`（ORIG :3994）⟹ `y = sy•u + ty•b, ty > 0`（HOL
  AZIM_EQ_0_ALT 支）。
- `x`-侧：`pmRenderPi_p35`（前段 :2165，HOL AZIM_EQ_PI 伴生渲染）⟹ `x = sx•u + tx•b`；
  `tx = 0` 由 `hx` 排除、`tx > 0` 经 `azim_eq_zero_iff_alt`（AZIM_EQ_0_ALT）反证
  ⟹ `tx < 0`。
- 穿点：`α = ty/d, β = -tx/d, d = ty - tx > 0`：`z := α•x + β•y = c0•u`（b-系数
  `α*tx + β*ty = 0` 相消，即 HOL OPPOSITE_SIDES_IMP_INTER 的穿轴事实，此处以
  系数形式内联），且 `z ∈ affGt {0} {x,y}`（`triMemAffGt_p35`，CONV02 开锥）。
- 正射线支（`c0 ≥ 0`）：`z ∈ affGe {0} {u} ∩ affGe {0} {x,y}`；fan7 于 `e1 = {u}`
  （**单射边自动入边域**：Lean `Kepler.Text.Fan.fan7` 的边域为
  `E ∪ {s | ∃ v ∈ V, s = {v}}`，与 flyspeck fan7 同——故无需 `{u} ∈ E'`）
  与 `e2 = {x,y}`：交 = `affGe {0} ({u} ∩ {x,y}) = affGe {0} ∅ = {0}`
  （CONV_SUBSET_AFF_GE/AFF_GE_EQ_AFFINE_HULL/AFFINE_HULL_SING 的 Lean 等价）⟹
  `z = 0` ⟹ `x = -(β/α)•y` ⟹ `Collinear3 0 x y`（`collinear3_iff_smul`）矛盾。
- 负射线支（`c0 < 0`）：`-u = (α/-c0)•x + (β/-c0)•y ∈ affGt {0} {x,y}`，被
  `hanti` 排除——**见 §5 诚实定尺**。

## 3. 件 2 `nwNoWrapOfWindow_p35`（窗口无回卷）
签名：
```
{V E' fv p c k ρ}
(hfanAug : Kepler.Text.Fan.FAN 0 V E')            -- fan7 取 .2.2.2.2.2；⋃₀ ⊆ V 取 .1
(hsub' : fv ⊆ dartsOfHyp_p3 E' V)                 -- 载体（件1 边前提之源）
(hp : p ∈ fv)                                     -- 基 dart ∈ 面（⟹ p.1 ∈ V, {p.1,p.2} ∈ E'）
(hb : nwWindowBody_p35 V E' fv p c k ρ)           -- 全支窗口体（槽 ∃ 体逐字）
(hanti : ∀ i, i + 1 < k → (-p.1) ∉ affGt {0} {ρ i, ρ (i+1)})   -- 逐 dart 对径前提
⊢ ∀ i, i + 1 < k → ¬(azim 0 p.1 p.2 (ρ i) = π ∧ azim 0 p.1 p.2 (ρ (i+1)) = 0)
```
（即冻结 `hnowrap` 形，与 `w4pWindowData_p35` 末合取支逐字同形。）
证：`i = 0` 平凡排除（`ρ 0 = p.1` 落轴 `azimAxis_p35` ⟹ 0 ≠ π）；`i ≥ 1` 时直接
调 `nwCornerKill_p35`（`u := p.1, b := p.2, x := ρ i, y := ρ (i+1)`；hxy/hncxy 出
`hdart`；hxyE 出 `nwEdgeOfDart_p35 ∘ hsub' ∘ hstep`；huV 出
`dartsOfHyp_ends_V_p35 ∘ hsub' ∘ hp`）。**不走 `monoStepOrbit_p35` 析取**（该件的
左支在此消费形中无用，直用右支的角点前提更短）——ORIG `monoStepOrbit_p35`/`monoStepCore_p35`
等既有件未动。

## 4. 件 3 `EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`（去 kch/hsgn 装配）
- 签名 = `EJRCFJD_W4_ASSEMBLY_p35`（ORIG :6244）逐字**去** `eU eW hkchU hkchW
  hsgnUU hsgnWU hsgnUW hsgnWW`，四窗口前提保持 `W4AsmWindowSlot_p35` 形 + 新增：
```
hnwUU : ∀ c k ρ, nwWindowBody_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU c k ρ →
        ∀ i, i + 1 < k → ¬(azim 0 dU.1 dU.2 (ρ i) = π ∧ azim 0 dU.1 dU.2 (ρ (i+1)) = 0)
```
（hnwWU/hnwUW/hnwWW 同形于 dW/dU'/dW'，w-面用 `E ∪ {{w, v}}`。）
  **逐字换算说明**：任务书建议形 `∀ c k ρ, <WindowSlot 对 c,k,ρ 的体> → <hnowrap 形>`
  中的「WindowSlot 体」以 `nwWindowBody_p35`（槽 ∃ 体逐字平铺 def，`nwSlotIff_p35`
  桥回，ORIG :6170 逐字）给出——与逐字形可直接互转，零信息差。
- 体内四窗口束：`obtain` 17 元槽体 → `refine ⟨hpc,…,hdart, hnwXX c k ρ ⟨…⟩⟩`
  重打包为 `w4pWindowData_p35`（13 元 + hnowrap 由 hnw 直供；hrV/hstep 弃用）——
  即任务书的 `⟨c, k, ρ, h, hnw c k ρ h⟩` 装配（因匿名构造子不展开 def，改为
  逐合取支显式重打包，语义相同）。
- **根体逐字内联**：`EJRCFJD_W4_ROOT_p35` 的 `hkchU/hkchW` 槽原样传给
  `EJRCFJD_W4_SKELETON_p35`，而 SKELETON 的 `hkch` 前提为**死前件**（其证体
  `COVEX_OF_HAFL_p35 + covexSandwichOfCore_p35 + hsplit 三支`从不消费它——本波
  复核确认）。故 NOWRAP 形不经 ROOT/直调 SKELETON 均需绕开 kch 槽位；本件把
  SKELETON 证体逐字内联（`refine ⟨HS, hHS, ?_, ?_⟩` 后两支
  `COVEX_OF_HAFL_p35 hlfU hparamU.1 / covexSandwichOfCore_p35 hsubU hparamU hfinU /
  hsplit 三支 w4pSandwichDiag_p35/w4pSandwichInterior_p35`），kch 槽零出现。
  其余（hVE/hfinG/hgraph/hAugW/hHSw/hgraphW/hfanAugW/hVEW/hfinGW/hdWw/hsubU/
  hparamU/w4rSliceHypermap/hselfU/HAFL 链/W 半扇换序桥）逐字照抄原装配体（:6354–6393）。
- 结论与 `EJRCFJD_W4_ASSEMBLY_p35` 逐字同形（∃ HSx, IsHypE ∧ ConvexLocalFan ×2）。
- 一键替换形见件 docstring。

## 5. 诚实定尺：GATE-B 残差（负射线支 / `hanti`）
任务书机制的 fan7 杀只覆盖**正射线**穿点支。HOL（local_lemmas.hl）在
`AFF_IN_TWO_PARTS` 后半——穿点落 `(0,u)` 轴**负**射线——由 KCHMAMG 平面化
（ll:6790–6927：全轨道落 ⊥ee 面 + sin 符号夹逼）闭合；该机制正是本波裁定要
绕开的 kch 路线。**纯 fan7 前提下负射线支不被排除**：显式反例 u = e₁,
b = e₂, x = -u-b, y = -2u+b 满足角点杀的全部其余前提（对径方位、开半平面、
非共线、fan7 交 {0} 相容），此时 `-u ∈ affGt {0} {x,y}`。故件 1/件 2/装配的
hnw 接口携带显式对径前提 `hanti`（`-u ∉ affGt {0} {x,y}`，逐 dart 形）——即
「轨道无点落 `-p.1` 射线锥」的原扇凸性消费接缝，须由消费端更深层的原扇理论
（KCHMAMG 残差的替代供给）兑现。除 `hanti` 外零条件件、零 sorry。

## 6. 消费端一键用法
```
exact EJRCFJD_W4_ASSEMBLY_NOWRAP_p35 V E FF v w hfan hv hw hwv hsub HS hHS
  hfanAug hdV hdW hstepU hvisitU hstepW hvisitW
  hdUU hdWU hdUW hdWW hnwUU hnwWU hnwUW hnwWW hsplitU hsplitW
```
（四 dart 隐参由窗口槽面成员定位；合成失败则 `(dU := …)` 钉死。）
hnw 的证明入口：`nwNoWrapOfWindow_p35`（供 fanAug/hsub'/hp/槽体/hanti）。

## 7. 预算自报（2× 口径）
工具调用 ≤60（实报约 52）；墙钟 ≈70 min，按 2× 口径 ≈ 2.3 h——**超 2 h 上限的
2× 自报约 0.3 h，诚实申报**。探针 10 轮（串行、nice -n 19、-M 12000、每轮 ≤2 min）
+ axioms 审计 1 轮。

## 8. 产物路径
- 最终件：`$S/LA35Sfx31u.final.lean`
- diff：`$S/kit-dw-N.diff`（patch 正/反向 cmp 均 IDENTICAL）
- 探针日志：`$S/probe.log`、`$S/probe_ax.log`
- 工作区：`/tmp/la35split/lane_N/`（LA35Sfx31u.lean = final 同内容、nw_block.lean 追加块源）
