# DEF-FIX 章程（草案）— `hlp-geocore-quad`：y7 几何量 + `LpVarX.y7` 模型列

> **状态（编排者裁决 2026-12-10）**：
> - **Part A 已批（GO）**：纯新增 `y7Fan` + `y7_lo/y7_hi/y8_lo/y9_lo`，零 DEF-FIX，车道立即施工。
> - **Part B（`LpVarX.y7` 模型列）方向已由用户批准**（2026-12-10「hLP 都批，按你建议来」，
>   即 S0 结论「y7 走 DEF-FIX 加模型列」）；**落库与 405 模块池刷新暂缓（DEFER）**——
>   机器核查确认零 rows/零证书侧消费者，定位为表示层预留；排到编排者窗口或出现真实
>   消费者时执行（届时本文件 §4 的三 hunk diff 直接可用）。**批准落库前不动任何定义。**
> 本文件只出章程与机器证据；不写 Lean、不改主仓 tracked 文件。
> 草案原文 sha256 `0c8159d7…`（`hlp-geocore-quad-w1` 快照 `CHARTER-DRAFT.md`，逐字节同源）。
>
> 立案：2026-12-10。拟案：车道 `hlp-geocore-quad-w1`（用户 2026-12-10 02:1x
> 「hLP 都批，按你建议来」，其中「y7 走 DEF-FIX 加模型列」）。
> 读取 HEAD：`aab166bfe`（S0 收线 HEAD `a86804587` 之后仅 2 个 docs commit，
> `lean/Kepler/Text/LP/GeoCore/`、`lean/Kepler/Text/TameLp/Part02.lean`、
> `lean/LpSemKitX.lean`、`lean/Kepler/Text/LP/GeoCore/LpGeoPoint.lean`
> `git diff --stat a86804587..aab166bfe` 全部为空）。
> 输入：`hlp-geocore-scope-s0-w1` REPORT §0.3-5/§5.1（`y7Fan`/`y7_lo/y7_hi`/
> `y8_lo`/`y9_lo` 全树零命中；`dart_std4` 盒必需）；`hlp-cert2-scope-m0-w1`
> Evidence §0/§1（V1 4-bound 盒选型；V1b 全 9 分量盒在 D1 `FEASIBLE_MIP`）；
> `hlp-cert2-bridge-m1-w1` 落库 `3f9c4a900`（`dartStd4Box` = y5,y6,y8,y9 ≤ 2.52）。

---

## §0 一句话与裁决建议

两件事被混在一个「y7」名下，本草案把它们拆开计价：

- **Part A（几何，零 DEF-FIX，本车道现在就做）**：新增 `y7Fan` 几何定义
  （HOL `y7_fan` 逐字）与 `y7_lo/y7_hi/y8_lo/y9_lo` 四条界定理。这四条是
  quad 块（`ineq118/119/120` 的 `dart_std4` / `dart4_diag3_b` 盒）和
  `dart4_yf_eq`/`y78_eq` 的**真实硬依赖**，且全部可由已落 y-kit 三行证出。
- **Part B（表示，DEF-FIX，批准后才动）**：给 `LpVarX` 增构造子
  `y7 (d : Nat × Nat)`，并在 `lpGeoPoint`/`nonnegX` 两个（且仅两个）穷尽
  match 上补臂。**机器核查结论：当前 hLP/R2 设计里没有任何行、任何证书侧
  守卫消费该列**（`.dat` 语料无 y7 列；M0 已判全 9 分量盒不能做证书侧守卫）；
  该列是**表示层预留**，供全形 shape 盒（`dart_std4` 9 分量 / `dart4_diag3_b`
  9 分量）以 `P (.y7 d)` 形式被陈述与探针，不带来证明力，也不改变任何既有陈述。
  其代价是一次 **405 模块**（含 `Kepler.Assembly`/`Kepler.Final`）的池刷新，
  **必须由编排者另排窗口**，不是本车道能做的事。

**建议裁决**：Part A 立即批（纯新增、零陈述改动）；Part B 批**方向**但把落库
与池刷新排到编排者窗口（或等出现真实消费者再落）。若用户要求 Part B 与本车道
同落地，本条车道只交 diff + 岛链探针，主仓池刷新由编排者执行。

---

## §1 对象与 HOL 锚

| 对象 | HOL | 位置 | Lean 现状（机器核查） |
|---|---|---|---|
| `y7_fan` | `norm (FST ((inverse (f_fan_pair_ext (V,E)) POWER 2) x))` | `reference/flyspeck/formal_lp/hypermap/ineqs/lp_ineqs_defs.hl:35-36` | **不存在**（全树 `y7Fan`/`y7_fan` 零命中） |
| `y7_lo` | `&2 <= y7_fan (V,E) d` | `lp_ineqs_proofs.vhl:1306-1311` | **不存在** |
| `y7_hi` | `y7_fan (V,E) d <= #2.52` | `lp_ineqs_proofs.vhl:1312-1317` | **不存在** |
| `y8_lo` | `&2 <= y8_fan (V,E) d` | `lp_ineqs_proofs.vhl:1318-1320` | **不存在**（`y8_hi_std` 已落，Part02:426） |
| `y9_lo` | `&2 <= y9_fan (V,E) d` | `lp_ineqs_proofs.vhl:1321-1323` | **不存在**（`y9_hi_std` 已落，Part02:431） |
| `LpVarX` | — | `lean/LpSemKitX.lean:36-45`（21 列：15 landed + `azim2/azim3/rhazim2/rhazim3/y8/y9`） | 无 `y7` 列；`lpGeoPoint` 解释 21 列（`LpGeoPoint.lean:118-138`） |
| `dart_std4` 盒 | `[2,y1,2h0]…[2.52,y4,4.37]…[2,y9,2h0]`（9 分量，含 y7） | `reference/flyspeck/text_formalization/nonlinear/ineq.hl:1863-1877` | 无 9 分量形；M1 只落了 4-bound `dartStd4Box`（`LpModelSatR2.lean:100-105`） |
| `dart4_diag3_b` 盒 | 9 分量，含 `y7 ∈ [2,2.52]` | `ineq.hl:2591-2605` | 同上 |

`y8Fan`/`y9Fan` 的 Lean 定义（`Kepler/Text/TameLp/Part02.lean:204-213`）与
`yk_*` y-kit（Part02:280-350）已落，本草案只按同一模板补 y7。

---

## §2 缺陷（机器证据）

1. **起点缺失**：`y7Fan`、`y7_lo`、`y7_hi`、`y8_lo`、`y9_lo` 在
   `lean/`（含 `legacy/` 之外）零命中（`rg -n "y7Fan|y7_fan|y7_lo|y7_hi|y8_lo|y9_lo" lean`）。
2. **quad 块硬依赖**：`dart4_yf_eq`（`lp_ineqs_proofs.vhl:1818-1834`）的**陈述**
   含 `y7_fan` 8 处；`y78_eq`（:1622-1633）、`y9_eq`（:1634-1645）、
   `dart4_f_fan_pair_ext_power2` 链是 `dart4_tauVEF_eq_tauq`（:1905-1920）的前置，
   而 `dart4_tauVEF_eq_tauq` 是 `ineq119_tauVEF`/`ineq120_tauVEF` 的第一条改写。
   `ineq119_tauVEF` 的 HOL 证明对 `y7_fan d` 直接取 `y7_lo/y7_hi`
   （`lp_ineqs_quads.vhl:86-95`），`ineq120_tauVEF` 同（:150-157）。
3. **盒必需**：`quad_4240815464_a` 与 `quad_3862621143_revised(_wlog)` 的量化域
   是 `dart_std4 y1..y9`（9 变量，含 y7 ∈ [2,2.52]）；`ineq_tau4_diag3` 的
   `JEJTVGB_quad_diag_concl` 域是 4 点 fan（无 y7 列），但它消费的
   `dart4_diag3_b` 形状（`ineq.hl:2591`）含 y7——纯几何侧。
4. **模型列缺失的现状**：`.dat` 行语料只有 21 个量（`LpVarX` 21 构造子；
   `hlp-cert2-scope-m0-w1` Evidence §0「y7（行镜像无该列——fan 恒等式）」）。
   ⇒ 加 `y7` 列**不会**让任何行变得可发射；`modelOfX`/`rowOfDatX`/`emitRowDatX`
   的输入输出空间里没有它。
5. **证书侧不能消费它**：M0 的 V1b（全 9 分量盒作 119/120 守卫）在 D1 上
   `FEASIBLE_MIP`——y7（与 `y4 ≥ 2.52`）不被 root97 行蕴含，守卫可被
   `P (.y7 d) = 0` 躲开 ⇒ 全盒守卫只能使证书半边更弱（更多图无法关门）。
   故 `famGuard2` 的 quad 守卫**必须**保持 V1 4-bound；`.y7` 不得进入证书侧守卫。

---

## §3 Part A：几何定义与界（纯新增，零 DEF-FIX）

### 3.1 新定义（`lean/Kepler/Text/TameLp/Part02.lean`，紧邻 `y8Fan`/`y9Fan`）

```lean
/-- HOL `y7_fan`（`lp_ineqs_defs.hl:35`）：
`norm (FST ((inverse (f_fan_pair_ext (V,E)) POWER 2) x))`。
Lean 折算：`inverse ↦ Function.invFun`、`POWER 2` ↦ 两次 `invFun`、
`norm (FST ·) ↦ ‖·.1‖`（与 y3Fan 同折算，`yk_invFunFFanPairExt_apply` 已落）。 -/
noncomputable def y7Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d)).1‖

/-- HOL 语义等式（定义即得，`rfl`）：`y7_fan d = y3_fan (inverse f d)`。 -/
theorem y7Fan_eq_y3Fan_inv (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    y7Fan V E d = y3Fan V E (Function.invFun (fFanPairExt 0 V E) d) := rfl
```

### 3.2 四条界（同文件 §9d bounds 区；HOL `lp_ineqs_proofs.vhl:1306-1323`）

```lean
/-- HOL `y7_lo`（lp_ineqs_proofs:1306）：`y7_fan` = `y3_fan (inv f d)`。 -/
theorem y7_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y7Fan V E d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan (yk_ifd_in hfan hd))).1).1

/-- HOL `y7_hi`（lp_ineqs_proofs:1312）。 -/
theorem y7_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y7Fan V E d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan (yk_ifd_in hfan hd))).1).2

/-- HOL `y8_lo`（lp_ineqs_proofs:1318）：`y8 = y5 ∘ inv f`，`pack_dist`。 -/
theorem y8_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y8Fan V E d :=
  yk_pack_dist hfan hpack (yk_ifd_in hfan hd)

/-- HOL `y9_lo`（lp_ineqs_proofs:1321）：`y9 = dist (f d)`，`pack_dist`。 -/
theorem y9_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y9Fan V E d :=
  yk_pack_dist hfan hpack (yk_fd_in hfan hd)
```

（`y8Fan`/`y9Fan` 的展开由 `show`/`simpa` 收口；实现时以 `#check` 对
`yk_ifd_in`/`yk_fd_in`/`yk_norm_v`/`yk_pack_dist` 的实签名逐一对表。）

### 3.3 Part A 的陈述保真与消费者

- 纯新增：不改任何既有声明、不改任何陈述、零 `axiom/sorry/admit/native_decide`。
- 消费者：本车道的 `dart4_yf_eq`/`y78_eq`/`y9_eq`/`ineq119TauVEF`/`ineq120TauVEF`/
  `ineqTau4Diag3*`；下游 `KcQ3/Q4PerDart`（`Kepler.Nli.Kc.QuadIneqBridge`）。
- 池影响：`Part02.lean` 只增声明，既有常量名/类型不变；旧 olean 消费者不换体，
  只需重编 `Part02` 与**使用新名字**的模块（无 405 模块问题）。

---

## §4 Part B：`LpVarX.y7` 模型列（DEF-FIX，批准后才动）

### 4.1 旧定义（逐字）

`lean/LpSemKitX.lean:36-45`：

```lean
inductive LpVarX where
  | inl (v : LpVar)
  | azim2 (d : Nat × Nat)
  | azim3 (d : Nat × Nat)
  | rhazim2 (d : Nat × Nat)
  | rhazim3 (d : Nat × Nat)
  | y8 (d : Nat × Nat)
  | y9 (d : Nat × Nat)
  deriving DecidableEq, Repr
```

`lean/Kepler/Text/LP/GeoCore/LpGeoPoint.lean:118-138`（`lpGeoPoint`）与
:160-236（`nonnegX`）是**全树仅有的两处**对 `LpVarX` 构造子的穷尽 match
（机器核查：`rg -n "\| \.azim2 |\| \.y8 d |\| \.y9 d" lean` 只命中这两处；
其余全部经 `P : LpVarX → ℝ` 抽象使用）。

### 4.2 新定义（精确 diff）

```diff
 inductive LpVarX where
   | inl (v : LpVar)
   | azim2 (d : Nat × Nat)
   | azim3 (d : Nat × Nat)
   | rhazim2 (d : Nat × Nat)
   | rhazim3 (d : Nat × Nat)
   | y8 (d : Nat × Nat)
   | y9 (d : Nat × Nat)
+  | y7 (d : Nat × Nat)
   deriving DecidableEq, Repr
```

`LpGeoPoint.lean`：

```diff
   | .y8 d => y8Fan V E (g d)
   | .y9 d => y9Fan V E (g d)
+  | .y7 d => y7Fan V E (g d)
```

```diff
   | .y9 d =>
       show 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
       exact dist_nonneg
+  | .y7 d =>
+      show 0 ≤ ‖(Function.invFun (fFanPairExt 0 V E)
+        (Function.invFun (fFanPairExt 0 V E) (g d))).1‖
+      exact norm_nonneg _
```

（无其它改动。`LpVarX.dummy` 不变；`Fam`/`FamX`/`modelOfX`/`mulOfX`/`rowOfDatX`/
`emitRowDatX`/`famIndicesX` 零改动。）

### 4.3 陈述保真义务（逐条，须在落库时机验）

1. **零行消费**：`rg -n "LpVarX\.y7" lean/LpSemFamX.lean lean/LpSemKitX.lean
   lean/Kepler/Text/LP/LPRecipeG5Bridge.lean lean/LpFamIdx.lean` 必须为空
   （即 `.y7` 不进入任何 model row / 发射 / 索引）。`.dat` 语料 21 列口径不变。
2. **旧值不变**：对旧构造子，`lpGeoPoint`/`nonnegX` 的值与改前 defeq 相同；
   探针 `example : lpGeoPoint V E hfan g h gd (.inl (.y1 d)) = y1Fan (g d) := rfl`
   （逐列抽 3 个代表：`.inl (.tau i)`, `.y8 d`, `.y9 d`）。
3. **语句面不变**：`git diff` 只含 §4.2 三处 hunk；任何既有 `theorem`/`def`
   的语句字节不动（可用 `git diff -U0 | rg "^[-+]"` 人工核对）。
4. **证书守卫不变**：`famGuard2Var`/`dartStd4Box` 零编辑（V1 4-bound 保持；
   `.y7` 不进证书侧，理由见 §2-5）。

### 4.4 消费者与池影响（关键风险）

- 直接消费者：`LpGeoPoint.lpGeoPoint`（+:1 臂）、`LpGeoPoint.nonnegX`（+:1 臂）。
- 类型面：`LpVarX` 的构造子集变化 ⇒ 递归子 `LpVarX.rec/cases` 元数 +1；
  **405 个传递 importer**（脚本：`lean/` 全树 import 图闭包，HEAD `aab166bfe`）
  含 `Kepler.Assembly`、`Kepler.Final`、58 个 `LpTerm*/LpLit*/LpPacked*/U2Asm*`。
  PR-74 口径：陈旧 olean 会静默换体 ⇒ **必须由编排者做整池刷新**
  （precompile 口径，估计 10–40 CPU·h，含 10 GB 级峰值），否则新旧 `LpVarX`
  分裂脑（同名常量两体）会毁掉池。
- 本车道只允许单文件岛编译：可交「新 olean 链 + 探针」，**不承诺**主仓池刷新。

### 4.5 信任影响

- 零新 `axiom/sorry/admit/native_decide`；`LpVarX` 是数据类型，不参与任何
  Prop 陈述的语义；`lpGeoPoint`/`nonnegX` 的总函数延拓只增新点，旧点值不变。
- 根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 的 589 项**不因本改**变化
  （无任何根面声明语句改动；`Assembly.lean:222` 零触碰）。
- 若未来有人在证书侧守卫里消费 `.y7`：必须重跑 M0 两变体 sweep 并重新裁决
  （V1b 已判 D1 可躲）。

### 4.6 测试 / 负控 / 回滚

- **岛链编译**：`LpSemKitX.lean` → `LpSemR.lean`/`LpSemFamX.lean` →
  `LpFamIdx.lean` → `LpGeoPoint.lean`（单文件 `nice -n 19 lake env lean -j 1
  --threads=1`，3 槽信号量，≤1 lean）rc=0、error=0。
- **axioms 探针**：`#print axioms lpGeoPoint` / `nonnegX` / `.y7` 解释等式
  = 标准三。
- **正控**：`example : lpGeoPoint … (LpVarX.y7 d) = y7Fan … := rfl`。
- **负控1（列非行约束）**：`Pbad := fun _ => 0`；`example : Pbad (LpVarX.y7 d) = 0 := rfl`
  且 `example : ¬ (2 ≤ Pbad (LpVarX.y7 d)) := by norm_num`——文档化
  「`.y7` 不被任何行约束 ⇒ 不能做证书侧守卫」。
- **负控2（守卫必要性）**：`example : ¬ mSatRX (fun _ => 0) (modelOfReal g .ineq119 i)`
  （`norm_num` 内核证）——quad 供给定理的守卫/前提是载荷，不是装饰。
- **负控3（改前不可引用）**：批前在探针文件写 `#check LpVarX.y7` 必须报
  unknown；批后通过（此条只作记录，不入 patch）。
- **回滚**：Part A = 删除新增 def/4 定理；Part B = revert 两文件 diff 的单一
  commit（无数据/manifest/pin 依赖）。回滚后池刷新一遍即可复原。

---

## §5 与 y7 无关但须钉死的边界

- 本草案**不**把 9 分量盒升为 `famGuard2` 守卫（M0 已判证书侧不可用）。
- 本草案**不**改 `ModelSatX`/`ModelSatR2` 的族清单（`hlp-modelsatx` 章程另行）。
- 本草案**不**碰 `Assembly.lean:222`、585 信任基座、certtm hold。
- `ineq118` 的 `dart4_diag3_b` 盒中 `y7` 只以**几何**方式（`y7_lo/y7_hi`）
  进入 quad 供给，不要求列。

---

## §6 批准清单（编排者勾选）

1. [x] Part A 批（纯新增几何定义 + 4 界；本车道立即施工）。— 编排者 2026-12-10
2. [x] Part B 批方向；落库/池刷新窗口：□ 编排者另排　□ 本车道交 diff 待并
       ☑ defer 到出现消费者。— 用户 2026-12-10 批方向；编排者 2026-12-10 裁决 defer
3. [ ] 若 Part B 批准：（暂缓）接受 405 模块刷新成本与「`.y7` 零行消费、零证书守卫」口径。
4. [x] 若 Part B defer：本车道按 Part A 完成 quad 块，`.y7` 列为 UNRESOLVED-预留。
