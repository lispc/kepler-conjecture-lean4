# DELIVERY — vasgate-w2（VASYYAU 2b 尾段 kit）

车道：`vasgate-w2` ｜ 日期：2026-11-13 ｜ 工作区 `/tmp/vasgate-w2-wt` ｜
基线：HEAD `5fbfe863`（`f8adecea` 之后仅 `LocalAuto19.lean` 变动，本车道消费面零变化）｜
改动：**仅新增** `lean/Kepler/Text/VasArcKit.lean`（411 行）｜
patch：`patch.diff`（new file，411 行，`a/lean/… → b/lean/…` 形，`git apply --check -p1` RC=0）｜
文件 sha256：`7702f6bd343ebe0969e71d647870ecb522207b5e38bd30ecd97792dc3cdb727d`

## 0. 判词

**GO**：2b 尾段两分支全部真证 + 装配 wrapper 就位。六个新声明
`#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）；
岛编 **RC=0 / error 0**；零 `axiom`/`sorry`/`admit`/`native_decide`；零既有文件改动。

| 声明 | HOL | 形态 | axioms |
|---|---|---|---|
| `vasArcKit_arcV_eq_acs` | `arcVarc` + `arclength_xrr`（捷径） | 公共桥 | 标准三 |
| `vasArcKit_affGt_sub_affGe` | `AFF_GT_SUBSET_AFF_GE` | 公共桥 | 标准三 |
| `vasArcKit_annulus` | `WL_IN_BALL_ANNULUS` / `in_ball_annulus` | 公共桥 | 标准三 |
| `vasArcKit_2b_norm_ne` | `VASYYAU.hl:2601-2663`（norm ≠ 2 支） | 两条距离等式 | 标准三 |
| `vasArcKit_2b_norm_eq` | `VASYYAU.hl:2667-2844`（norm = 2 支） | **`False`** | 标准三 |
| `vasArcKit_2b` | `:2594-2844` 全尾段 | 两条距离等式（= VASYYAU_concl 结论逐字） | 标准三 |

## 1. HOL 语义判定（SCOUT 标签 ERRATA）

**判定依据（机器证据）**：`text_formalization/general/prove_by_refinement.hl:62-72`
是 `rev_itlist (fun tac gs -> by tac gs) tacl gstate`，而 `by` 在
`azure/hol-light-nat/tactics.ml:802` 定义为只作用于 `hd gls`（first goal），
新子目标前插。⇒ 整个 VASYYAU 证明是「逐 first-goal 应用」的 tactic list，
**不是** `THEN` 作用于全部 goal。

由此，norm 分裂（`:2594-2596`）后的执行流：

| goal | 元素 | 内容 |
|---|---|---|
| G1 = `~(&2 = norm (v p))` | `:2601-2663` | `AZIM_COND_FOR_COPLANAR`（azim=π）+ `coplanar_aff_gt_simple`@p+3（楔）+ `CONDTION_A_LT_B`，**由 `IMJXPHRv2` 直接闭**（其前提就含 `~(&2=norm …)`） |
| G2 = `norm (v p) = &2` | `:2667-2844` | 完全不用 azim：`WL_IN_BALL_ANNULUS`×4 + `arcVarc`×4 + `KEITDWB` + `scs_is_str` 展开 + 同款 azim/楔（为 `ARCV_ADD_AFF_GE`）+ 解析尾（`DIST_IMP_UPS_X_POS`×4 / `arclength_xrr`×4 / `xrr_*` / `ACS_MONO_*` / `REAL_ARITH`）⇒ **矛盾** |

⇒ **SCOUT 的标签是反的**：`2b-i`（:2601-2675）实际是 **norm ≠ 2**（IMJXPHRv2 支），
`2b-ii`（:2680-2844）是 **norm = 2**（弧链矛盾支）。本 lane 按实际代码施工。

**第二个 ERRATA（入口上下文）**：2b 的真实入口是 2a 的**内支 `2 < scs_a_v39 s (p+3) p`**
（HOL `:2565` 的 `MP_TAC(REAL_ARITH`&2 < … p (p+1) /\ &2 < … (p+3) p ==> …`)`），
**不是** `a(p+3) p = 2`：后者在 `:2558` 已被 `NUXCOEAv2` 闭，根本到不了 norm 分裂。
故 `vasArcKit_2b` / `vasArcKit_2b_norm_eq` 的入口前提是
`h2a : 2 < s.a p (p+1)` **与** `h2b : 2 < s.a (p+3) p`。

**结论是 False 的确定依据**：`:2840-2844` 是 `DICH_TAC 0`×4 + `REAL_ARITH_TAC`，
即把四个 `ACS_MONO_*` 结论移回前件后用线性算术闭 —— 其余（弧不等式）仍在假设表中，
四式合取本身线性矛盾（`γ1≤β1<α1`、`γ3≤β3<α3` 与 `α1+α3≤γ1+γ3`），
与主结论（两条距离等式）无关 ⇒ 该支是**反证**。因此 `vasArcKit_2b_norm_eq : … → False`，
wrapper 用 `exfalso` 收口（符合编排者 21:2x 第②条要求）。

## 2. 引理清单（陈述逐字）

```lean
theorem vasArcKit_arcV_eq_acs (a b : V3) (ha : a ≠ 0) (hb : b ≠ 0) :
    arcV 0 a b = Real.arccos (1 - xrr ‖a‖ ‖b‖ (dist a b) / 8)

theorem vasArcKit_affGt_sub_affGe (s t : Set V3) : affGt s t ⊆ affGe s t

theorem vasArcKit_annulus (s : ScsV39) (v : ℕ → V3) (hv : v ∈ MMsV39 s)
    (i : ℕ) : 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2 * h0

theorem vasArcKit_2b_norm_ne (s : ScsV39) (v : ℕ → V3) (p : ℕ)
    (his : isScsV39 s) (hbasic : scsBasicV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s)
    (hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j)
    (hstr : scsIsStr s v p)
    (hnc : ¬ Collinear3 0 (v (p + 1)) (v (p + 3)))
    (haff : v p ∈ affGt {0} {v (p + 1), v (p + 3)})
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v1 : V3),
      V = Set.range v → E = (Set.range fun i : ℕ => {v i, v (i + 1)}) →
        ¬ Lunar v1 (v p) V E)
    (hnorm : ‖v p‖ ≠ 2) :
    dist (v p) (v (p + 1)) = s.a p (p + 1) ∧
      dist (v p) (v (p + 3)) = s.a p (p + 3)

theorem vasArcKit_2b_norm_eq (s : ScsV39) (v : ℕ → V3) (p : ℕ)
    (his : isScsV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s)
    (hval : ∀ i : ℕ, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
    (h2a : 2 < s.a p (p + 1)) (h2b : 2 < s.a (p + 3) p)
    (h12 : dist (v (p + 1)) (v (p + 2)) = 2)
    (h23 : dist (v (p + 2)) (v (p + 3)) = 2)
    (haff : v p ∈ affGt {0} {v (p + 1), v (p + 3)})
    (hnorm : ‖v p‖ = 2) : False

theorem vasArcKit_2b (s : ScsV39) (v : ℕ → V3) (p : ℕ)
    (his : isScsV39 s) (hbasic : scsBasicV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s)
    (hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j)
    (hval : ∀ i : ℕ, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
    (hstr : scsIsStr s v p)
    (h2a : 2 < s.a p (p + 1)) (h2b : 2 < s.a (p + 3) p)
    (hnc : ¬ Collinear3 0 (v (p + 1)) (v (p + 3)))
    (haff : v p ∈ affGt {0} {v (p + 1), v (p + 3)})
    (hlunar : ∀ (V : Set V3) (E : Set (Set V3)) (v1 : V3),
      V = Set.range v → E = (Set.range fun i : ℕ => {v i, v (i + 1)}) →
        ¬ Lunar v1 (v p) V E)
    (h12 : dist (v (p + 1)) (v (p + 2)) = 2)
    (h23 : dist (v (p + 2)) (v (p + 3)) = 2) :
    dist (v p) (v (p + 1)) = s.a p (p + 1) ∧
      dist (v p) (v (p + 3)) = s.a p (p + 3)
```

`vasArcKit_2b` 的结论与 `VASYYAU_concl`（LA1:5303）结论**逐字同形**
（`dist (v p) (v (p + 1)) = s.a p (p + 1) ∧ dist (v p) (v (p + 3)) = s.a p (p + 3)`）。

## 3. 前提 → 生产者 对表

### 3.1 `vasArcKit_2b_norm_ne`（norm ≠ 2 / IMJXPHRv2 支）

| 前提 | 生产者（已证 Lean 件 / 来源） |
|---|---|
| `his hbasic hk hv hdiag hstr` | `VASYYAU_concl` 自身前提（LA1:5303） |
| `hnc : ¬ Collinear3 0 (v(p+1)) (v(p+3))` | HOL `:2632-2647`：`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（LA14:4277）取 u=v(p+3), v=v(p+1)（LocalFan 来自 BBs，`Generic` 来自 `JKQEWGV2` 的 `scsGeneric` 产物，LA22:2513-2560 同款） |
| `haff : v p ∈ affGt {0} {v(p+1), v(p+3)}` | HOL `:2651`：`coplanar_aff_gt_simple_p18`（LA18:1144）@ i=p+3；其 `hcp` 由 `AZIM_COND_FOR_COPLANAR`（LA6:6480）`.mpr` + `hstr` 供，`hcol` 同上件；周期性改写 p+4→p、p+5→p+1 |
| `hlunar` | HOL `:2608-2619`：`CIZMRRH` 三分（LA3:2734）+ `JKQEWGV2_p23`（LA23:4760）+ `MMS_IMP_BBPRIME_p28`（LA28）+ `NOT_EXISTS_THM`；第一分支出 `Generic` ⇒ ¬Lunar |
| `hnorm : ‖v p‖ ≠ 2` | 分支条件（HOL `:2594-2596` 的 `SET_RULE` 分裂） |

内部派生（无需外部前提）：`haz := hstr`（`scsIsStr` 展开即 `azim … = π`）；
`hdiag1 := fun i hi => (hdiag p i hi).2.2`；
`hdiag2 := fun i hi => lt_of_le_of_lt (hdiag p i hi).1 (hdiag p i hi).2.1`（VASYYAU 的 diag 前提直接给 `a ≤ cstab < dist`）；
`hJ := fun i => BASIC_IMP_NOT_J_p25 s hbasic p i`（LA25:2400）。

### 3.2 `vasArcKit_2b_norm_eq`（norm = 2 / 弧链支）

| 前提 | 生产者 |
|---|---|
| `his hk hv hval` | `VASYYAU_concl` 前提（LA1:5303） |
| `h2a : 2 < s.a p (p+1)` | 外层 2 支（HOL `:2395-2397`，`SCS_A_2_p27` LA27:272 给 `2 ≤`） |
| `h2b : 2 < s.a (p+3) p` | 内层 2a-≠2 支（HOL `:2485-2487`；`=2` 支于 `:2558` 由 `NUXCOEAv2` 闭） |
| `haff` | 同 3.1（HOL `:2687-2723` 复用的同一楔产物） |
| `hnorm : ‖v p‖ = 2` | 分支条件（HOL `:2594-2596`） |
| `h12 : dist (v(p+1)) (v(p+2)) = 2` | HOL `:2575-2584`：`B_LE_2h0_2_SCS_M_4_p25`（LA25:2320）+ `PRO_ADD_NOT_IN_SCS_M_p25`（LA25:2503）+ `B_LE_2h0_IMP_B_p25`（LA25:2441）+ `NOT_STR_IN_CASES_4_p25`（LA25:2463）+ `YEBWJNG_kit`（YebwjngKit:36）@ p+1 |
| `h23 : dist (v(p+2)) (v(p+3)) = 2` | 同上 @ p+2 |

内部派生（**不**需要外部前提）：两条相邻边的 `a = 2h0 / b = cstab`
（`A_NOT_EQ2_IMP_B_p25` LA25:2431 + `Periodic2` + `s.a`/`s.b` 对称），
以及从 `hval` 的注册表得到的全部 `a ≤ dist ≤ b` 区间界（BBs）。

## 4. 2b-ii 的证明结构（Lean ↔ HOL 对照）

记 `n1=‖v(p+1)‖, n2=‖v(p+2)‖, n3=‖v(p+3)‖, d1=dist(v p)(v(p+1)), d3=dist(v p)(v(p+3))`。

| Lean 步 | HOL |
|---|---|
| (0) `a=2h0, b=cstab` on p / p+3 | `:2565-2572` `A_NOT_EQ2_IMP_B` |
| (1)(2)(3) `2h0 ≤ d ≤ cstab < 4`、annulus `2 ≤ ‖·‖ ≤ 2h0 < 4` | `:2730-2752` `REAL_ARITH` 大块 |
| (4) 顶点非零 | `:2719-2724` 的 `~(v=u)` 前提 |
| (5) `0 < upsX` ×4 | `:2753/2762/2771/2777` `DIST_IMP_UPS_X_POS` |
| (6) `0 < xrr` 且 `< 16` ×4 | `:2793/2794/2800/2801` + `:2802-2827` `xrr_bounds_2` |
| (7) `xrr 2 n1 2 < xrr 2 n1 d1`、`xrr 2 n3 2 < xrr 2 n3 d3`、`xrr n1 n2 2 ≤ xrr 2 n1 2`、`xrr n2 n3 2 ≤ xrr 2 n3 2` | `:2783/2784/2790-2792` `xrr_increasing`×2 / `xrr_sym` / `xrr_decreasing`×2 |
| (8) `arcV 0 P1 P0 + arcV 0 P0 P3 ≤ arcV 0 P1 P2 + arcV 0 P2 P3` | `:2724` `ARCV_ADD_AFF_GE` + `:2675` `KEITDWB` |
| (9) 四条 `arcV = arccos(1 - xrr/8)` | `:2671-2674` `arcVarc` + `:2758/2767/2776/2782` `arclength_xrr` |
| (10) `arccos` 四不等式 | `:2828-2839` `ACS_MONO_LT`×2 / `ACS_MONO_LE`×2 |
| (11) `linarith` 收口 | `:2840-2844` `REAL_ARITH_TAC` |

**与 V1 交付的差异（有意，非缺口）**：本 kit **未**消费 `arclength_xrr_p22`，
改用更短的 `vasArcKit_arcV_eq_acs`（15 行，`arcV` 定义 + 余弦律）：
Lean 的 `arcV` 直接定义为 `arccos(dot/(‖v-u‖‖w-u‖))`，无需经过 HOL 的
`atn2`/`arclength` 中转（那条路要复证 PA22 私有的 `p22w5_atn2_arccos`，~60 行）。
`arclength_xrr` 的**内容**仍被消费：其右端 `acs (1 - xrr/8)` 正是本桥的右端。
`xrr` 单调性件（V1 的 `xrr_decreasing_p22` + 既有 `xrr_increasing_p22`/`xrr_bounds_p22`/`xrr_sym_p22`）照常消费。

## 5. 装配说明（VASYYAU_concl 未来如何拆 case）

```
VASYYAU_concl h s v p his hbasic hk hv hdiag hval hstr
  have h0 := SCS_A_2_p27 s his p            -- 2 ≤ s.a p (p+1)
  by_cases h1 : s.a p (p+1) = 2
  · -- 1 支（HOL :2400-2469）
    -- PWEIWBZ_p25 h … h1 : dist(vp,v(p+1)) = 2
    -- NUXCOEAv2_p28 s 4 v p (p+1) : 两条等式（前提 hnc/haff/hlunar 同下）
    …
  · -- 2 支: h2a : 2 < s.a p (p+1)
    by_cases h3 : s.a (p+3) p = 2
    · -- 2a（HOL :2490-2562）
      -- PWEIWBZ_p25 @ p+3 + NUXCOEAv2_p28 s 4 v p (p+3) : 两条等式
      …
    · -- 2b（HOL :2594-2844）: h2b : 2 < s.a (p+3) p
      exact vasArcKit_2b s v p his hbasic hk hv hdiag hval hstr h2a h2b
        hnc haff hlunar h12 h23
```

装配面尚需自产的 5 个早期产物（生产者全部已证，见 §3；HOL `:2565-2657` 的移植，
EST ~150-250 行）：`hnc`、`haff`、`hlunar`、`h12`、`h23`。
1 支 / 2a 支所需的 `PWEIWBZ_p25` / `NUXCOEAv2_p28` / `SCS_A_2_p27` 均为已证公共件。

## 6. 行数 / 禁项 / 验证

- 文件 411 行（`wc -l`），其中声明体 ~340 行；单件 < 450 行纪律满足。
- 禁项扫描（新文件）：`axiom` 0 / `sorry` 0 / `admit` 0 / `native_decide` 0
  （`decide` 字面 0 次）。
- 岛编：`logs/compile9_final_time.log` → **RC=0，error 0**，5.28 s / max RSS 5.91 GB
  （严格 1 个 lean，`orch_guard` PASS；未跑 `lake build`/`auto_gate`/地图仪器）。
- 探针：`logs/probe_axioms_final.log`（`b/ProbeAxioms.lean`）—— 6 个新声明 +
  12 个被消费既有件 **18/18 标准三**，零 `sorryAx`。
- `patch.diff`：`git apply --check -p1` **RC=0**（干净 HEAD worktree），
  `git apply` 后与交付文件 **逐字节相同**（`b/VasArcKit.final.lean`，sha256 同上）。
- 主仓 tracked 零改动、零 commit/push；worktree 只含未跟踪新文件。

## 7. 未决项 / 风险

- **UNRESOLVED（装配层，不在本 lane 范围）**：`hnc/haff/hlunar/h12/h23` 五个早期产物的
  Lean 装配未做（生产者齐备，见 §3）。风险：`hlunar` 需要 `JKQEWGV2_p23` 的
  `taustar < 0` 前提（由 `MMs` 的 BBprime2 索引最小性供），HOL 用 `CIZMRRH`+`NOT_EXISTS_THM`；
  已在 LA22:2513-2560 有同款模板可抄。
- **与任务书的偏差（已核）**：2b 入口是 `2 < a(p+3) p`（不是 `=2`）；2b-i/ii 的 norm
  归属与 SCOUT 相反。均以 HOL 代码 + `prove_by_refinement` 语义为准，见 §1。
- `vasArcKit_2b_norm_eq` 的结论是 `False`（2b / norm=2 支整体不可满足）；
  这不是"空洞化"——它与 HOL 相同（`REAL_ARITH` 反证），且 wrapper 的 norm≠2 支
  仍给出真实等式，故 `vasArcKit_2b` 的结论是实义的。
