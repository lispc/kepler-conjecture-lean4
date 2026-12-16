# DELIVERY — 车道 `rrcwnsj-p26`（`Kepler.Text.RRCWNSJ_p26`）

- 开工/收工 HEAD：`59229e30483f1d7171255528ddeb24d4f8f99a03`（`git rev-parse HEAD`，飞行中未推进；`git diff --stat 59229e30..HEAD -- lean/Kepler/Text/LocalAuto26.lean` 为空，见 `head_at_pack.txt`）
- 施工目录 `/tmp/rrcwnsj-p26/`（src 影子副本 + shadowlib olean 软链树）；**本车道对主仓 tracked 文件零写入**（收工时 `git status --porcelain` 中 `lean/Kepler/Text/LocalAuto26.lean` 不在列；在列的 `Assembly/GoodList*`、`Text/LocalConcl.lean`、`scripts/gen_goodlist_shards.py` 属其它车道，本车道未触碰）
- 纪律：只跑独立 `nice -n 19 lake env lean <单文件>`，并发 = 1；未跑 `lake build` / `auto_gate.sh` / 地图仪器 / `git commit`；自有 lean 2-strike = 0

---

## 0. 一句话结论

**判 `BLOCKED`，`patch.diff` 为零字节（本车道不落库）。** `RRCWNSJ_p26` 的**前置面确实零红**（37 条前置引理 + 目标自身，共 38 条 `#print axioms` 实测；37 条全标准三，唯一带 `sorryAx` 的就是目标），`CIZMRRH` 三分中的 **generic / circular 两支已用 ~25 行脚手架真证关闭**（机器实测，残余目标已捕获，见 `Evidence.md §5`）。但 **lunar 分支的 4 条事实里有 2 条（两条 "ear" 析取式）在本仓库不存在任何引擎**，而且 HOL 自己的因式分解也把它们当假设（`LocalAuto22.RRCWNS_WEAK_p22` 的 `hl` 前提就是它们）。这是新的几何内容，不是搬运工作。**阻塞点唯一：B1。**

---

## 1. 任务与实测基线

| 项 | 值 |
|---|---|
| 目标声明 | `lean/Kepler/Text/LocalAuto26.lean:833` `RRCWNSJ_p26` |
| 基线 axioms | `[propext, sorryAx, Classical.choice, Quot.sound]`（`#print axioms` 原文，`Evidence.md §2`） |
| 基线编译 | `nice -n 19 lake env lean Kepler/Text/LocalAuto26.lean` → **RC=0，0 error，3 条 `declaration uses sorry`**（`:833` `RRCWNSJ_p26`、`:2040` `TAU_FUN_LE_p26`、`:2071` `NOT_CIRCULAR_SY_p26`） |
| HOL 源 | `lean/scripts/local/RRCWNSJ.hl`，陈述 `:235-246`，证明 `:248-861` = **614 行 tactic bash** |

> 注：HOL 里 `RRCWNSJ` 的证明体量按 `prove_by_refinement` 的 script 行算 614 行（`let RRCWNSJ = prove_by_refinement(` 在 248，收口 `]);;` 在 861）。

---

## 2. HOL 引用面复核（含勘误）

对 `RRCWNSJ.hl:248-861` 做 token 扫描，得 **27 个外部引用**（完整表见 `Evidence.md §4`）。两条关键结论：

1. **勘误成立（已逐行复核）**：`JCYFMRP` / `JLXFDMJ` 在 **整个 `RRCWNSJ.hl`（878 行）里出现 0 次**，更不在本证明区间内。旧侦察的这条是错的。
2. 真实引用面里，**27/27 在 LA26 的 import 闭包内且实测标准三**（含 `SYNQIWN_p22`、`CARD_V_EQ_SCS_K1_p31`，两条链路均已用探针实测解析；见 §4 B2 的勘误留痕）。

---

## 3. 实际证明结构（HOL 的真实骨架）

HOL 证明不是「`MMS_IMP_BBPRIME` → `lunar_split` → `generic_close`」形状。真实骨架是 **`CIZMRRH` 三分**（HOL `:263`）：

```
goal: Generic V E   (V = range v, E = range (λi. {v i, v (i+1)}))
├─ 支 1  generic_p3   → 直接关闭（definitionally = Generic）
├─ 支 2  circular_p3   → 与 JKQEWGV2 的 ¬Circular 矛盾（HOL :259）
└─ 支 3  lunar_p3      → 反证：设 Lunar v' w V E，导出 False   ← 全部体量在这里
```

lunar 支内部（HOL 行号）：

| 步 | 内容 | HOL 行 |
|---|---|---|
| L1 | `AXJRPNC` 给出 `s.k = 6 ∧ v j = v (i+3)` | 273-276 |
| L2 | `‖v(i+1)‖ = 2 ∨ dist(v i)(v(i+1)) = 2`（"ear" A） | 282-341 |
| L3 | `‖v(i+5)‖ = 2 ∨ dist(v(i+5))(v i) = 2`（"ear" B） | 534-608 |
| L4 | 非相邻的严格 `a` 界（供 `ODXLSTCv2`） | 291-338 / 550-608 |
| L5 | `¬Lunar (v₁, v(SUC x))`、`¬Lunar (v₁, v(x+k-1))` | 341-401 / 611-679 |
| L6 | 两个 `azim … = π`（`HKIRPEP` + `BB_RHO_NODE_IVS`） | 419-435 / 697-728 |
| L7 | 两个 `¬collinear {0, ·, ·}` | 436-459 / 729-753 |
| L8 | 两个 `v(·) ∈ aff_gt {0}{·,·}`（喂 `IMJXPHRv2` 的 `haff`） | 460-510 / 754-800 |
| L9 | `IMJXPHRv2` ⇒ 两条边 `dist = 2` | 511-529 / 801-805 |
| L11 | `cstab ≤ dist(v(i+1))(v(i+5))`（diag 前提 + 索引算术） | 806-820 |
| L13 | 由 L2/L3 的 4 种组合拼出 `SYNQIWN` 的 `hears` | 806-830 |
| L14 | `he1/he2` ← `B_LE_2h0*` / `DIST_LE_2h0*`；`SYNQIWN` ⇒ `π/2 < azim`；`JKQEWGV3` + `BB_RHO_NODE_IVS` ⇒ `interiorAngle1 < π/2`；矛盾 | 822-860 |

**关键结构事实**：`Generic` 与 `¬Circular` 只差「边界」一项。按 `Affsign`（`Kepler/Geom/Aff.lean:32`）展开，`affGe {0}{v,w} \ affGt {0}{v,w}` = **线段 `[0,v] ∪ [0,w]`**（某个系数取 0、另一系数归一到 1）。而 `affLt {0}{u}` = 开射线 `{-λ u : λ > 0}`。两者相交 ⇒ `-λ u = μ v`，`μ ≥ 0` ⇒ `u = t·v` 且 `t ≤ 0`；`t = 0` 与 `‖u‖ ≥ 2` 矛盾，故 `t < 0`，即 **`u` 与边端点 `v` 反平行**。而 `¬Circular ∧ {v,u} ⊆ V ∧ v ≠ u ∧ Collinear {0,v,u}` 正是 `Lunar`。**所以 lunar 支 ≡ 反平行顶点对的不可能性**，这就是它为什么必须硬算，不能靠 `¬Circular` 收掉。（`Generic` 不是 `¬Circular` 的推论：正六边形 `‖v i‖ ≡ 2` 是 `¬Circular` 却非 `Generic`，因为每对对角顶点反平行且落在边界线段上。）

---

## 4. 卡点（止损理由，AGENTS §7）

### B1（主因，不可绕过）：两条 "ear" 析取式在全仓库无引擎

**先把因式分解说清（这是本次侦察最大的收获）。** Flyspeck 自己把 RRCWNSJ 的 lunar 分支拆成了两段，第二段有名字：

- `RRCWNS_WEAK`（HOL `OCBICBY.hl:2651`，证明 `:2651-2723` ≈ **73 行**）的陈述把 4 条 lunar-local 事实**当作前提**收下：

  ```
  !i w. lunar(vv i,w) V E ==>
      dist(vv i, vv(SUC i)) <= &2*h0 /\
      dist(vv i, vv(i + k - 1)) <= &2*h0 /\
      (norm (vv (SUC i)) = &2 \/ dist(vv i, vv(SUC i)) = &2) /\
      (norm (vv (i + k - 1)) = &2 \/ dist(vv i, vv(i + k - 1)) = &2)
  ```

  其证明体（73 行）只有装配：`¬circular` + `CIZMRRH` → `¬∃lunar`；设 `lunar (v,w)`；`JKQEWGV3` 给 `interior_angle1 0 FF v < π/2`；`INTERIOR_ANGLE1_AZIM` 把它换成 `azim 0 (vv i) (vv(SUC i)) (vv(i+k-1))`；用 `hl` 喂 `SYNQIWN` 得 `π/2 < azim`；`MESON` 收口。**这段是廉价装配，引擎全在闭包内（`JKQEWGV3_p23`、`SYNQIWN_p22`、`BB_RHO_NODE_IVS_p26`、`CIZMRRH`）。**
  Lean 孪生 `RRCWNS_WEAK_p22` 在 `LocalAuto22:2055`，**目前是 `sorry`**（LA22 可达，见 §4 B2 勘误），所以这一步要么在 LA26 内以 private 名重证，要么在 LA22 内闭合。

- 于是 **`RRCWNSJ` 的 lunar 支全部残余 = 生产那 4 条 lunar-local 事实**。其中前两条（`dist ≤ 2h0`）在 k=6 是**免费**的：`B_LE_2h0_A_EQ2_IN_CASES_6_p26` 给 `s.b l (l+1) ≤ 2*h0`，`DIST_LE_2h0_IN_CASES_6_p26` 给 `‖v l - v(l+1)‖ ≤ 2*h0`，而 `i+k-1 = i+5` 与 `i+1` 都是相邻边（k=6）。**真正要证的只有两条 "ear" 析取式**：

```
earA : ‖v (i+1)‖ = 2 ∨ dist (v i) (v (i+1)) = 2
earB : ‖v (i+5)‖ = 2 ∨ dist (v (i+5)) (v i) = 2
```

- 这两条就是 HOL `:282` 与 `:534` 两个 `SUBGOAL_THEN`，也是 `SYNQIWN` 的 `hears` 的唯一来源（4 种组合全落在 `hears` 的 6 个析取项里）。
- **本仓库没有它们的任何生成器**：LA22/LA26/LA28/LA23/LA33 里没有任何 `norm … = 2 ∨ dist … = 2` 形状的定理；`LocalAuto22:2055` 的 `RRCWNS_WEAK_p22` 与 `LocalAuto22:2062` 命中的都是**陈述**（把这两条当假设/结论），不是证明源；`SYNQIWN_p22` 内部对 `hears` 的再包装也是消费，不是生产。
- 这不是索引簿记问题，是**新几何**：6 点环在 annulus `[2, 2.52]`、边距 `[2, 2.52]`、对角 `> 3.01`、且 `taustar < 0` 的约束下，lunar 顶点处必有 "ear"。可用数值工具（`arclength222h0_p26`、`arclength_2h0_cstab_p26`、`PPBTYDQ_p26`、`arcV`/`arcLength`）都在闭包内，但 `DIST_LE2_BB_CASSE_6` **不存在**（全树只有 `_4`/`_5`，LA26:978/1002），而 `isScsV39` 在 k=6 时对角 `s.b` 完全不受限（末合取 `ncard + s.k ≤ 6` 只约束相邻边）。HOL 恰在此处改走 `aff_gt` + `IMJXPHRv2` 路线（HOL 460-529 / 754-805）。
- HOL 这两个 `SUBGOAL_THEN` 的证明块（282-341、534-608）**不可机械翻译**：`prove_by_refinement` 把 script 逐条施于所有开放子目标，`SUBGOAL_THEN` 造出的子目标与主目标被后续同一条 tactic 同时推进，`DICH_TAC (35-24)` / `THAYTHES_TAC (34-9)` / `REPLICATE_TAC (49-36) (REMOVE_ASSUM_TAC)` 这类"假设编号"簿记**无法从文本恢复**指的是哪一条假设。要 1:1 还原必须重跑 HOL Light，本机无该环境。

### B2（已排除，此处为勘误留痕）：`SYNQIWN` **在** LA26 的 import 闭包内

我最初据 LA26 的直 import 列表判定 `SYNQIWN_p22`（LA22:1815）不可达。**实测推翻**：探针 `#print axioms Kepler.Text.SYNQIWN_p22` 解析成功（RC=0，输出标准三）。真实链路：

```
LA26 → LA27 → LA24 (:47 import LocalAuto20) → LA20 (:53 import LocalAuto22) → LA22
```

同理 `CARD_V_EQ_SCS_K1_p31`（LA31:2082）也**可达**：`LA26 → LA28 (:68 import OdxlstcBridge) → OdxlstcBridge (:37 import LocalAuto31) → LA31`。两条均由 `#check` / `#print axioms` 探针实测解析成功（见 `Evidence.md §4` 第 13、19 行）。**因此 B2 不构成阻塞，无需改 import DAG。**

### B3（顺序，机械）：`AXJRPNC_p26` 声明在目标之后

`AXJRPNC_p26` 在 `LocalAuto26.lean:1311`（Section B），目标 `RRCWNSJ_p26` 在 `:833`（Section A）⇒ 前向引用不成立。两条路：(a) 把 Section B 的 `AXJRPNC_p26` 前移；(b) 用文件内既有的 `private w5sg3b_axjrpnc_p26`（`LocalAuto26.lean:692`，在目标之前），但它多一个前提 `helim : ∀ p, ¬ Lunar (v p) (v (p+2)) V E`（由同文件 `w3sg_helim_p26:1278` 供给）。

---

## 5. 已实测通过的部分（可直接复用，非交付代码）

三分中 **generic / circular 两支真证关闭** 的脚手架（在 `LocalAuto26.lean` 的 `by` 内、`intro` 之后），机器实测只在这两支之外报错：

```lean
  intro _hmnt s v hs hbasic hv hk3 _hd4 hdiag hb1
  have hBB : BBsV39 s v := w5sg_mms_bbs_p26 s v hv
  have hta : taustarV39 s v < 0 := w5sg_mms_taustar_neg_p26 s v hv
  have hclf : ConvexLocalFan (Set.range v)
      (Set.range fun i : ℕ => ({v i, v (i + 1)} : Set V3))
      (Set.range fun i : ℕ => (v i, v (i + 1))) :=
    w5sg_bbs_convexlocalfan_p26 s s.k v hk3 rfl hBB
  have hlf3 : localFan_p3 (Set.range v)
      (Set.range fun i : ℕ => ({v i, v (i + 1)} : Set V3))
      (Set.range fun i : ℕ => (v i, v (i + 1))) := by
    obtain ⟨-, -, -, -, -, h2reg⟩ := hclf.1
    exact localFan_p3.of_LocalFan_noIso hclf.1 (w5sg_hedge_p26 h2reg)
  rcases CIZMRRH hlf3 with ⟨hgen, -⟩ | ⟨hcirc, -⟩ | ⟨hlun, -⟩
  · simpa only [generic_p3, scsGeneric, Generic] using hgen
  · have hnc : ¬ Circular (Set.range v)
        (Set.range fun i : ℕ => ({v i, v (i + 1)} : Set V3)) := by
      have h := JKQEWGV2_p23 s v hs hk3 hBB hta
      simpa [Set.image_univ] using h
    exact absurd (by simpa only [circular_p3, Circular] using hcirc) hnc
  · -- 支 3（lunar）：residual goal，见 Evidence.md §5
    obtain ⟨v', w, hlun'⟩ := hlun
    obtain ⟨-, hsub, -, -⟩ := (w5sg_lunar_p3_p26).mp hlun'
    obtain ⟨i, hi⟩ := hsub (by simp)
    obtain ⟨j, hj⟩ := hsub (by simp)
    -- 到这里 Lean 报的唯一剩余目标就是 `⊢ scsGeneric v`，上下文含
    --   hlunar : Lunar (v i) (v j) (Set.range v) (Set.range fun l => {v l, v (l+1)})
```

注意 `w5sg_lunar_p3_p26`（LA26:565）负责 `lunar_p3 (v',w)` ↔ `Lunar v' w` 的搬运，别漏。

---

## 6. 预算核算与止损判定

按 §4 的 `RRCWNS_WEAK` 因式分解重排（weight 只在 ear 上）：

| # | 块 | HOL 行 | 估计 Lean 行 | 引擎 | 判定 |
|---|---|---|---|---|---|
| S0 | 装配 + 三分 + circular 支 | 248-280 | ~30（**已实测闭合**） | `CIZMRRH`/`JKQEWGV2_p23`/`w5sg_*` | ✅ |
| S1 | L1 `AXJRPNC`（`k=6 ∧ w=v(i+3)`） | 273-276 | ~10 | 前移 `AXJRPNC_p26`，或用 `w5sg3b_axjrpnc_p26`(LA26:692) + `w3sg_helim_p26`(LA26:1278) | ✅ 机械（B3） |
| S2 | `RRCWNS_WEAK` 装配段（`¬∃lunar` ⇒ generic） | OCBICBY:2651-2723 (73 行) | ~90 | `CIZMRRH`/`JKQEWGV3_p23`/`SYNQIWN_p22`/`BB_RHO_NODE_IVS_p26`/`scsDiag` 算术 | ✅ 可行（**建议做成具名子引理**） |
| S3a | 两条 `dist ≤ 2h0`（lunar-local，k=6 免费） | — | ~15 | `B_LE_2h0_A_EQ2_IN_CASES_6_p26` + `DIST_LE_2h0_IN_CASES_6_p26` + `Periodic` 折 `i+5≡i-1` | ✅ |
| **S3b** | **`earA` / `earB`** | 282-341, 534-608 | **≥250（需新数学）** | **无** | ❌ **B1** |
| S3c | L4 严格 `a` 界（喂 `ODXLSTCv2`） | 291-338, 550-608 | ~80 | `w5sg_diag_lt_dist_p26` + `CHANGE_A_SCS_MOD*_p28` + `CHANGE_W_IN_BBS_MOD_IS_SCS_p28` | ⚠ 可行但重 |
| S3d | L5 ¬lunar（两处） | 341-401, 611-679 | ~60 | `J_EMPY_CASES_6_p26`/`ODXLSTCv2_p28`/`HKIRPEP`/`JKQEWGV3_p23`/`LUNAR_COMM` | ✅ |
| S3e | L6 `azim = π`（两处） | 419-435, 697-728 | ~40 | `HKIRPEP` + `BB_RHO_NODE_IVS_p26` | ✅ |
| S3f | L7 `¬collinear`（两处） | 436-459, 729-753 | ~25 | `LOCAL_CONVEX_NOT_COLLINEAR_p37` + `BB_F_SUC_PRE_p26` | ✅ |
| S3g | L8 `aff_gt` 成员（两处） | 460-510, 754-800 | ~120 | `CARD_V_EQ_SCS_K1_p31`/`VV_SUC_EQ_RHO_NODE_PRIME_p35`/`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`/`AFF_IVS_RHO_NODE_EQQ`/`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`/`decomposition_planar_by_angle_fan`/`POINT_IN_AFF_GE_IMP_IN_EDGE` | ⚠ 可行但重 |
| S3h | L9 `IMJXPHRv2`（喂 `dist = 2`） | 511-529, 801-805 | ~20 | `IMJXPHRv2_p28` | ✅ |

合计 **≈ 500-650 行新增 Lean**。其中 **S3b（≥250 行）是"无引擎的新几何"**，其余 250-400 行可行但含 200 行的 HOL 假设编号重构。按 **AGENTS §7（单件 >~450 行或 3 轮结构性卡死即止损）**：判定 **BLOCKED**，不硬凑。

> 与初版估计的差异：初版把"装配"估成 ~450 行，因为没发现 HOL 自己已把它抽成 `RRCWNS_WEAK`（73 行）。按实际因式分解，**`RRCWNSJ` 的全部债务收敛为 `earA`/`earB` 一条**。

---

## 7. 交付物清单

| 文件 | 内容 |
|---|---|
| `patch.diff` | **零字节**。本车道不改主仓。`git apply --check --allow-empty -p1` 通过；直接 `git apply --check` 会因"空输入无补丁"报 `No valid patches in input`（这是 git 对空文件的既定行为，不是校验失败） |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 机器证据：基线 axioms、38 条前置引理 axioms 审计、HOL 引用面全表、残余目标原文、编译 RC |
| `logs/baseline_lean.log` | 基线 `lake env lean Kepler/Text/LocalAuto26.lean` 原始输出（RC=0，0 error） |
| `logs/axiom_audit.log` | 38 条 `#print axioms` 原始输出 |
| `logs/exp_residual.log` | 脚手架实验的 `trace_state` + 残余目标原文 |
| `logs/exp_scaffold_src.txt` | §5 脚手架在文件内的原始文本 |
| `logs/leanpath_base.txt` | `lake env printenv LEAN_PATH` 原文 |
| `head_at_pack.txt` | 打包时 HEAD |

---

## 8. 给下一手的建议（按性价比排序）

1. **不要碰 import 面**：`SYNQIWN_p22` 与 `CARD_V_EQ_SCS_K1_p31` 都已在闭包内（LA27→LA24→LA20→LA22；LA28→OdxlstcBridge→LA31），我用探针实测过。曾有（包括我自己的第一版）判断说这两个不可达，是错的。唯一机械前置是 B3（`AXJRPNC_p26` 声明顺序）。
2. **按 `RRCWNS_WEAK` 的形状切三件**（这才是 HOL 的真实分解，不是分诊建议的 `mms_imp_bbs / lunar_split / generic_close`）：
   - 件 1 `rrcw_generic_of_trichotomy_p26`：`ConvexLocalFan` + `¬Circular` ⇒ `Generic ∨ ∃lunar`（`CIZMRRH`），**约 30 行，已实测**（§5 脚手架去掉 lunar 支即得）。
   - 件 2 `rrcw_weak_p26`（= HOL `RRCWNS_WEAK`）：`¬Circular` + `(lunar ⇒ 4 条 lunar-local 事实)` ⇒ `scsGeneric`，**约 90 行，引擎齐全**。建议**现在就做**：它是 `RRCWNSJ` 与 `SCS_4I1_IMP_SCS_4I2_p33` / `SCS_5M2_IMP_SCS_5T1_p29` 共享的骨架，而且做完之后 `RRCWNSJ` 的残余只剩一件。
   - 件 3 `rrcw_ear_p26`：`earA` / `earB`（**唯一真阻塞**）。
3. **件 3 不要硬翻译 HOL**。已知的负面结果（我确证过，能省下后续车道的时间）：
   - 直线距离上界路线**不可能**成立：反平行对距离 `= ‖A‖+‖D‖ ∈ [4, 5.04]`，与 annulus / cstab / `4h0 < b` 全部相容，**不是矛盾**；这正是 k=4 的 `w3sg_antiparallel_branch`（LA33:1184）无法搬到 k=6 的原因，也是为什么 `DIST_LE2_BB_CASSE_6` 在 Flyspeck 里根本不存在。
   - 想用 `HKIRPEP` 的「其余 4 顶点内角 = π」推出「`A,B,C,D` 共线且 `dist(A,D) ≥ 6 > 5.04`」——**不成立**：`azim = π` 只约束垂直于轴的分量，不强制共线/介于（`azim` 的 `zOf` 极表示见 `Kepler/Geom/AzimLemmas.lean:117`）。这条路我推演到底后放弃了，别重走。
   - 已确证可用、且是 Flyspeck 原路线的原料：`arclength222h0_p26 : arcLength 2 2 (2*h0) < π/2`、`arclength_2h0_cstab_p26`、`PPBTYDQ_p26`、`BBsV39` 的 `ConvexLocalFan`。k=4 的 `w3sg_d2_kill_p26`（LA26:1093）是这套原料的可用范式。
4. **件 3b（`aff_gt` 成员，~120 行）** 是第二重的块，但 8 个引擎全在闭包内且全部实测标准三，属"可攻但超预算"，不是阻塞。
5. 若时间只够做一件事：做件 2（`rrcw_weak_p26`），并把 §5 脚手架一起落；这样后续任何 `ear` 引擎一落地，`RRCWNSJ_p26` 只剩十几行装配。
