# DELIVERY — lane `pweiwbz-w18`（VASYYAU 闸族 V18）

工作区 `/tmp/pweiwbz-w18-wt`（detached `git worktree` @ `e24de5e9`，起点段见 `b/`）。
主仓 tracked 零改动（车道结束时 `git -C ~/repos/kepler-conjecture-lean4 status --short` = 空）。
本车道未 commit / 未 push。文件头行号基于 `reference/flyspeck/text_formalization/local/VASYYAU.hl`
（= `lean/scripts/local/VASYYAU.hl`，两文件逐字节同）。

---

## 0. 判词

**DONE（首叶 + C-prep，且 `str p` 支 `a30=2` 组三叶一次覆盖）**：PWEIWBZ `str p ∧ ¬str(p+1)` 支
（HOL `:1161-1783`）的 C-prep（HOL `:1173-1306`）与 `a(p+3)p = 2` 组
（HOL `:1308-1391` / `:1394-1499` / `:1501-1607`）已在
`lean/Kepler/Text/VasMasterKit.lean` 用**一个私有结构 + 两个私有引理**真证：

- `PweiwbzPrep`（私有 `Prop` 结构，C-prep 事实包）；
- `pweiwbz_prep`（C-prep 生产件，返回 `PweiwbzPrep s v p`）；
- `pweiwbz_B_a30eq2`（首叶：`dist (v p) (v (p+1)) = 2`）。

`pweiwbz_prep` 与 `pweiwbz_B_a30eq2` 的 `#print axioms` 均为
**`[propext, choice, Quot.sound]`**（标准三）。岛编 **RC=0 / error 0 / `uses sorry` 0**；
patch **+376 / −0** 单文件（385 行 diff 文本）；clean-HEAD `git apply --check -p1` **RC=0**，
apply 后源文件 md5 与开发副本逐字节同（`8a4817d0…`），clean 独立重编 olean 与开发产物**逐字节同**
（`e781b249…`）。**未加** `PWEIWBZ_kit` 本体（按工单）。

### 0.1 ERRATA（普通性：Lean 陈述比 HOL 叶子更强，三叶合一）

工单把 `:1308-1391`（a30=2）、`:1394-1499`（a23=2）、`:1501-1607`（a23=2h0）列为「三叶」。
**在 Lean 陈述层面三者是同一个目标**：前提面（V17 勘定）完全相同（LA1:5291 七 premise +
`hns1/hns3/hs1/hn/ha/ha30`），结论同为 `dist (v p) (v (p+1)) = 2`。HOL 脚本里的差别只是
`a(p+2)(p+3)` 值标签（:1389-1391 的 `TUAPYYU_IMP_CASES @ p+2` 之后紧跟 :1394/:1501 两块，
各自以 `LEMMA_PWE2 @ p` + `CUXVZOZ @ p+3` 收口）。
本车道的 `pweiwbz_B_a30eq2` 陈述**不带** `a12 = 2` / `a23` 任何假设，证明内部自行穷举
(`a12 = 2` ∨ `≠ 2`) × (`dist(v(p+1),v(p+2)) = 2h0` ∨ `= cstab`)。因此，**任何前提面为上述六条件
（+ 七 premise）、结论为 ``dist (v p) (v (p+1)) = 2`` 的片——包括工单的「三叶」——都是它的
直接实例**，下一车道无需再立其中任一件（详见 §4.3）。`str p` 支的 `a30 ≠ 2` 组
（HOL `:1611-1783`）**不在本件范围**，见 §8。

---

## 1. 交付物

| 件 | 内容 |
|---|---|
| `patch.diff` | 相对 `e24de5e9`，单文件 `lean/Kepler/Text/VasMasterKit.lean`，**+376/−0**（385 行 diff，md5 `343a1b48…`） |
| `b/VasMasterKit.lean.start` | 起点（HEAD `e24de5e9`）原文，331 行，md5 `f0584e3f…` |
| `b/VasMasterKit.lean.V18` / `.delivered` | 交付原文，707 行，md5 `8a4817d09c0bd30c9d3bfb0fa2a43c67` |
| `Evidence.md` | 机器证据（命令 / RC / 日志 / 探针 / md5 / 装债闸） |
| `STATUS.md` | 一页状态 |
| `logs/` | `island_v1..v5` / `island_clean` / `probe_infile` / `probe_infile_final` / `probe_check` / `probe_consumers` + 探针源 |

**无新增 import**（依赖全部经既有 import 闭包可达；`git diff` 中 `+import` 行数 0）。
文件行数 331 → **707**（+376，软线 450 之内）。

---

## 2. 陈述（交付原文）

### 2.1 `PweiwbzPrep`（`:346-389`）

```lean
private structure PweiwbzPrep (s : ScsV39) (v : ℕ → V3) (p : ℕ) : Prop where
  gen : scsGeneric v
  bbs : BBsV39 s v
  per : Periodic v 4
  pa4 : Periodic2 s.a 4
  pb4 : Periodic2 s.b 4
  rho : ∀ j, rhoNode1 (Set.range fun i => (v i, v (i + 1))) (v j) = v (j + 1) ∧
    ivsRhoNode1 (Set.range fun i => (v i, v (i + 1))) (v j) = v (j + 3)
  ia : ∀ j, azim 0 (v j) (v (j + 1)) (v (j + 3)) =
    interiorAngle1 0 (Set.range fun i => (v i, v (i + 1))) (v j)
  angLe : ∀ j, azim 0 (v j) (v (j + 1)) (v (j + 3)) ≤ Real.pi
  iaLt : ∀ j, ¬scsIsStr s v j →
    interiorAngle1 0 (Set.range fun i => (v i, v (i + 1))) (v j) < Real.pi
  ns2 : ¬scsIsStr s v (p + 2)
  ns5 : ¬scsIsStr s v (p + 5)
  diagLt : ∀ i j, scsDiag 4 i j → s.a i j < dist (v i) (v j)
  diag3 : ∀ i j, scsDiag 4 i j → 3 ≤ dist (v i) (v j)
  diagB : ∀ i j, scsDiag 4 i j → 4 * h0 < s.b i j
  diagP2P : scsDiag 4 (p + 2) p
  diagP1P3 : scsDiag 4 (p + 1) (p + 3)
  valLt : ∀ i, s.a i (i + 1) < s.b i (i + 1)
  b01 : s.b p (p + 1) = 2 * h0
  a34 : s.a (p + 3) (p + 4) = 2
  b34 : s.b (p + 3) (p + 4) = 2 * h0
  bp3p : s.b (p + 3) p = 2 * h0
  a45 : s.a (p + 4) (p + 5) = 2
  b45 : s.b (p + 4) (p + 5) = 2 * h0
  a14 : s.a (p + 1) (p + 4) = 2
  b14 : s.b (p + 1) (p + 4) = 2 * h0
  a56 : s.a (p + 5) (p + 6) = s.a (p + 1) (p + 2)
  b56 : s.b (p + 5) (p + 6) = s.b (p + 1) (p + 2)
  a63 : s.a (p + 6) (p + 3) = s.a (p + 2) (p + 3)
  b63 : s.b (p + 6) (p + 3) = s.b (p + 2) (p + 3)
  wk : ¬(dist (v (p + 2)) (v (p + 5)) = cstab ∧ dist (v (p + 2)) (v (p + 3)) = cstab)
  nc1 : ¬Collinear ℝ ({0, v (p + 1), v (p + 2)} : Set V3)
  nc2 : ¬Collinear ℝ ({0, v (p + 1), v p} : Set V3)
  nc3 : ¬Collinear ℝ ({0, v (p + 3), v p} : Set V3)
  nc4 : ¬Collinear ℝ ({0, v (p + 3), v (p + 2)} : Set V3)
  az1 : azim 0 (v (p + 1)) (v (p + 2)) (v p) = dihV 0 (v (p + 1)) (v (p + 2)) (v p)
  az3 : azim 0 (v (p + 3)) (v p) (v (p + 2)) = dihV 0 (v (p + 3)) (v p) (v (p + 2))
```

**声明说明**：全部字段都是**真命题**（无 `True`、无空量化、无自由变量之外的参数）；
`diagP2P`/`diagP1P3` 是两个具体 `scsDiag` 判定，`ns2`/`ns5` 是两个具体 `¬str` 事实，
`wk` 是 `WKZZEEH @ p+2` 的完整结论，`az1`/`az3` 是 `azim` 与 `dihV` 的等式桥。

### 2.2 `pweiwbz_prep` 与 `pweiwbz_B_a30eq2`（`:391-566` / `:568-707`）

```lean
private theorem pweiwbz_prep (h : main_nonlinear_terminal_v11) (s : ScsV39)
    (v : ℕ → V3) (p : ℕ) (his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s)
    (hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j)
    (hval : ∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
    (hns1 : ¬scsIsStr s v (p + 1)) (hns3 : ¬scsIsStr s v (p + 3)) (hs1 : scsIsStr s v p)
    (hn : norm (v p) = 2) (ha : s.a p (p + 1) = 2) (ha30 : s.a (p + 3) p = 2) :
    PweiwbzPrep s v p
```
```lean
private theorem pweiwbz_B_a30eq2 (h : main_nonlinear_terminal_v11) (s : ScsV39)
    (v : ℕ → V3) (p : ℕ) (his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s)
    (hdiag : …) (hval : …)
    (hns1 : ¬scsIsStr s v (p + 1)) (hns3 : ¬scsIsStr s v (p + 3)) (hs1 : scsIsStr s v p)
    (hn : norm (v p) = 2) (ha : s.a p (p + 1) = 2) (ha30 : s.a (p + 3) p = 2) :
    dist (v p) (v (p + 1)) = 2
```
前 7 个 premise 与 `LocalAuto1.PWEIWBZ_concl`（LA1:5291-5299）逐字同序，其后是
V17 勘定的六条件前提面（工单 §0），顺序 `hns1 / hns3 / hs1 / hn / ha / ha30`。

---

## 3. HOL ↔ Lean 对照

### 3.1 分支归属（机器证据）

- `:1161` `MRESAL_TAC NOT_STR_IN_CASES_4[p;s;v]`：其 HOL 定义（`:1004-1030`）前提
  `scs_is_str s v p` ⇒ 本支 = `str p`；同时给出 `¬str(p+1) ∧ ¬str(p+2) ∧ ¬str(p+3)`。
- `:1255` norm 二分；`:1259` `IMJXPHRv2 @ p` 在 `norm(v p) ≠ 2` 侧直接给
  `a p (p+1) = dist(v p)(v(p+1))`（配 `ha` 即收口），故 `hn` 侧是本叶前提。
- `:1262` a12 二分；`:1267-1292`（a12=2 侧）用 `YEBWJNG@p+1` + `CQAOQLR@p` 收口；
  `:1296-1306`（a12≠2 侧）用 `A_EQ2_IMP_B`、`STR_MOD_EQ`、`WKZZEEH@p+2`、
  `PRO_ADD_NOT_IN_SCS_M[p+1]`，`:1305` 再按 `a(p+3)p = 2` 二分。
- 读法：`:1308-1607` 位于 **(a12≠2, a30=2)**；`:1394/:1501` 的 e-call 紧随
  `:1389-1391` `TUAPYYU_IMP_CASES @ p+2` 之后，两块各自以 `LEMMA_PWE2 @ p` +
  `CUXVZOZ @ p+3` 收口（「a23=2 / a23=2h0」标签即该值）。
  **无论其精确 e-call 归属如何**，三片的前提面（工单 §0 六条件 + LA1:5291 七 premise）
  与结论完全相同，故 §0.1 的「陈述层面三叶合一」成立。

### 3.2 C-prep（HOL `:1173-1306`）→ `pweiwbz_prep` 字段

| HOL | 内容 | Lean |
|---|---|---|
| `:1143` `GSXRFWM` | 一般位置 | `gen` |
| `:1144` `MMS_IMP_BBS` | `BBs_v39` | `bbs`（`per`/`pa4`/`pb4` 从其 `Periodic` 与 `is_scs` 投影） |
| `:1145-1147` `BBS_IMP_CONVEX_LOCAL_FAN` + `CVLF_LF_F` | 凸局部扇 | `pweiwbz_prep` 内部 `clf`/`clf2`（`w15_clf2`） |
| `:1189/:1194` `BB_VV_FUN_EQ` | `v(p+4)=v p`、`v(p+5)=v(p+1)` | `per`（调用方 `hv4`/`hp4`/`hp5`） |
| `:1199` `AZIM_COND_FOR_COPLANAR` + `:1207-1217` 共面/共线分析 | 非共线 | `nc1`-`nc4`（`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` + `hvne`） |
| `:1220` `coplanar_aff_gt_simple @ p+3` | `affGt` 成员 | **本件未消费**（该链服务 `NUXCOEAv2` 路线，见 §5 注） |
| `:1226` `CONDTION_A_LT_B` | 相邻边 `a<b` | `valLt` |
| `:1237-1247` `dist(v(p+3),v p) < b(p+3)p` | 对角上界 | `b34`/`bp3p`（经 `a34` + `A_EQ2_IMP_B`） |
| `:1251` `NUXCOEAv2 @ p` | 边等式 | **本件未消费**（同上） |
| `:1255` norm 二分 | `norm(v p) = 2` | premise `hn`（调用方分支传入） |
| `:1259` `IMJXPHRv2 @ p` | `¬(norm=2)` 侧收口 | **本件未消费**（该侧不在前提面内） |
| `:1281-1286` `YEBWJNG@p+1` / `A_EQ2_IMP_B` | `dist(p+1,p+2)=2`、`b01=2h0` | §3.3 Case A + `b01` |
| `:1287-1292` `CQAOQLR@p` + `DIST_SYM` | 邻边搬运 | §3.3 Case A |
| `:1296-1306` `A_NOT_EQ2_IMP_B` / `STR_MOD_EQ` / `WKZZEEH@p+2` / `PRO_ADD_NOT_IN_SCS_M` | a12≠2 侧事实 | `ns5`（`STR_MOD_EQ_p25`）、`wk`（`WKZZEEH_kit @ p+2`） |
| `:1310-1312` `TUAPYYU@p+1` | 值表二择 | §3.3 split |
| `:1315-1339` `LEMMA_PWE1@p` + `BB_RHO_NODE_IVS` + `IN_V_IMP_AZIM_LESS_PI` + azim 整理 | `hcase` 第一析取 | `az1`/`nc1`/`nc2`/`angLe` + `LEMMA_PWE1_p23`（§3.3 B1） |
| `:1320-1360` `CJBDXXN@p+1` | 对角→邻边 | §3.3 B1 |
| `:1362-1381` `CHANGE_A/B_SCS_MOD` ×4 + `REAL_ARITH` | `ha12/hb12/h2/hdc` 值搬运 | `a14`/`b14`/`a34`/`b34`（prep 内 `Periodic2` 搬运） |
| `:1394-1607` `LEMMA_PWE2` + `CUXVZOZ@p+3` + `CQAOQLR@p+3` | a23 两片 | §3.3 B2（被本件一次覆盖） |

### 3.3 `pweiwbz_B_a30eq2` 证明骨架（HOL 对照）

数学路线：先按值表在 `p+1` 处穷举 `a12 ∈ {2, 2h0}`；再在 `a12 = 2h0` 内按
`dist(v(p+1),v(p+2)) ∈ {2h0, cstab}` 穷举。三条收口路径：

- **Case A**（`a(p+1)(p+2) = 2`，HOL `:1281-1292`）：`YEBWJNG @ p+1` 给
  `dist(v(p+1),v(p+2)) = 2`；`CQAOQLR @ p`（`b01 = b12 = 2h0`，`a23/b23` 与 `a31/b31` 严格）
  给 `dist(v p,v(p+1)) = 2 ↔ dist(v(p+1),v(p+2)) = 2`，收口。
- **Case B1**（`a12 = 2h0` 且 `dist(v(p+1),v(p+2)) = 2h0`，HOL `:1310-1360`）：
  `LEMMA_PWE1 @ p`（其 `hd` 恰为 `2h0 ≤ 2h0`）给 `π/2 < dihV 0 (v(p+1)) (v(p+2)) (v p)`；
  `az1`+`nc1/nc2`+`angLe` 把它搬到 `hcase` 第一析取；`CJBDXXN @ p+1` 给
  `dist(v(p+1),v(p+4)) = 2`，周期回到目标（`DIST_SYM`）。
- **Case B2**（`a12 = 2h0` 且 `dist(v(p+1),v(p+2)) = cstab`，HOL `:1394-1607` 的路线）：
  此时 `LEMMA_PWE1` 的 `dist ≤ 2h0` 前提不可得（`b12 = cstab`），改走对偶：
  `WKZZEEH @ p+2` 排除 `dist(v(p+2),v(p+3)) = cstab`（因 `dist(v(p+2),v(p+1)) = cstab`），
  `TUAPYYU @ p+2` + 值表得 `dist(v(p+2),v(p+3)) ≤ 2h0`；
  `LEMMA_PWE2 @ p` 给 `π/2 < dihV 0 (v(p+3)) (v p) (v(p+2))`（`az3`+`nc3/nc4` 搬到 `hcase`）；
  `CUXVZOZ @ p+3` 给 `dist(v(p+3),v(p+4)) = 2`；
  `CQAOQLR @ p+3`（`a34=2`、`b34=2h0`、`a45=2`、`b45=2h0`、`a56/a63` 严格）搬到目标。

**偏差声明（相对工单 §2.4 的件单）**：工单给的
`TUAPYYU_kit@p+1 + LEMMA_PWE1 + CJBDXXN + CQAOQLR` 覆盖 Case A + Case B1；
Case B2 必须换引擎（`LEMMA_PWE1` 前提在该子情形为假），本件用
`WKZZEEH_kit@p+2 + TUAPYYU_kit@p+2 + LEMMA_PWE2_p23 + CUXVZOZ_p21@p+3 + CQAOQLR_p16@p+3`，
与 HOL `:1394-1607` 两片的实际招法一致（`LEMMA_PWE2` 的 `hd` 恰由
`a23 ∈ {2, 2h0}` 提供）。所有新消费件均过 §5 装债闸。

---

## 4. 前提 ↔ 生产者表（供最终 `PWEIWBZ_kit` 组装直接复用）

### 4.1 `pweiwbz_prep` / `pweiwbz_B_a30eq2` 的 13 个 binder

| premise | 生产者（组装车道） |
|---|---|
| `h : main_nonlinear_terminal_v11` | `PWEIWBZ_kit` 的 binder |
| `his : isScsV39 s` | PWEIWBZ premise 1（LA1:5292） |
| `hb : scsBasicV39 s` | premise 2 |
| `hk : s.k = 4` | premise 3 |
| `hv : v ∈ MMsV39 s` | premise 4 |
| `hdiag`（`scsDiag 4` 三分） | premise 5 |
| `hval`（值表两分） | premise 6 |
| `ha : s.a p (p+1) = 2` | premise 7 |
| `hns1 : ¬scsIsStr s v (p+1)` | 外层三分（HOL `:1150-1151`）的 `str p` 支内、由 `NOT_STR_IN_CASES_4[p]`；Lean 侧等价：`¬str(p+1)` 由 `hns1` 直给（或由 `hs1` + `pweiwbz_str_uniq` 反推，因 `(p+1)%4 ≠ p%4`） |
| `hns3 : ¬scsIsStr s v (p+3)` | 同上；Lean 侧：`pweiwbz_str_uniq h s v his hk hv (p+3) p` + `omega`（`(p+3)%4 ≠ p%4`）即可从 `hs1` 生产 |
| `hs1 : scsIsStr s v p` | 外层三分第三支（HOL `:1150-1151`）的 case 假设 |
| `hn : norm (v p) = 2` | HOL `:1255` norm 二分的 `=2` 侧（`≠2` 侧由 `IMJXPHRv2 @ p` 直接收口，不需要本件） |
| `ha30 : s.a (p+3) p = 2` | HOL `:1305` a30 二分的 `=2` 侧；本件只覆盖该侧 |

### 4.2 `PweiwbzPrep` 字段的原子生产者（复核用，全部在 prep 内闭环）

`gen←GSXRFWM_p33`、`bbs←MMS_IMP_BBS_p28`、`per←bbs.2.1+hk`、`pa4/pb4←isScsV39` 第 8/11  conjunct、
`rho←BB_RHO_NODE_IVS_p26`、`ia←INTERIOR_ANGLE1_AZIM_p22`、`angLe←IN_V_IMP_AZIM_LESS_PI`、
`iaLt←angLe+ia+¬str`、`ns2←pweiwbz_str_uniq`、`ns5←STR_MOD_EQ_p25`、
`diagLt←SCS_DIAG_A_LE_DIST_p27`（等价于 `hdiag` 的 `a≤cstab<dist`）、`diag3←hdiag.2.1+cstab=3.01`、
`diagB←hdiag.2.2`、`valLt←CONDTION_A_LT_B_p25`、`b01←A_EQ2_IMP_B_p25`、
`a34←Periodic2 a (p+3,p) + ha30`、`b34←A_EQ2_IMP_B_p25 (p+3)`、`bp3p←b34+Periodic2 b`、
`a45/b45←Periodic2 (p+4,p+1)`、`a14/b14←Periodic2 (p+1,p)+对称性`、
`a56/b56/a63/b63←Periodic2 移位`、`wk←WKZZEEH_kit @ p+2`、
`nc1-nc4←PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、`az1/az3←AZIM_DIHV_SAME_STRONG`。

### 4.3 下一车道复用（必读）

1. **`str p` 支 `a30=2` 组已全绿**：HOL `:1394-1499`（a23=2）与 `:1501-1607`（a23=2h0）
   是 `pweiwbz_B_a30eq2` 的直接实例（陈述不含 `a12`/`a23` 假设，证明已穷举）。
   下一车道**不需要**再为这两片立引理；若要 HOL-逐片对账，直接
   `exact pweiwbz_B_a30eq2 h s v p his hb hk hv hdiag hval hns1 hns3 hs1 hn ha ha30` 即可。
2. `PweiwbzPrep` 的字段即为两片所需的全部中间事实（`a34/b34` 是 `CUXVZOZ @ p+3` 的锚、
   `a45/b45/a56/b56/a63/b63/valLt` 是 `CQAOQLR @ p+3` 的值前提、`az3/nc3/nc4` 是 `hcase` 桥、
   `diag3/diagLt/diagB` 是 `general_482` 的对角槽、`wk` 是 `WKZZEEH @ p+2`）。
3. 剩余 `str p` 支 = **`a30 ≠ 2` 组（HOL `:1611-1783`，两片）**，需另立件（`LEMMA_PWE3` 路线）；
   `pweiwbz_prep` 除 `a34/b34`（依赖 `ha30`）外的大部分字段可复用（届时 `ha30` 取反，
   `a34` 改由 `A_NOT_EQ2_IMP_B` 给 `a(p+3)(p+4) = 2h0`）。

---

## 5. 依赖 axioms（装债闸，逐件 `#print axioms`，见 `Evidence.md` §4）

被消费件（32 条全表见 `logs/probe_consumers.log`；**全部标准三**）：
`GSXRFWM_p33`、`MMS_IMP_BBS_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、`w15_clf2`、
`BB_RHO_NODE_IVS_p26`、`IN_V_IMP_AZIM_LESS_PI`、`INTERIOR_ANGLE1_AZIM_p22`、
`AURSIPD_p18`、`STR_MOD_EQ_p25`、`FINITE_SET_STR_p25`、`CONDTION_A_LT_B_p25`、
`A_EQ2_IMP_B_p25`、`A_NOT_EQ2_IMP_B_p25`、`WKZZEEH_kit`、`BB_VV_FUN_EQ_p26`、
`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、`AZIM_DIHV_SAME_STRONG`、`YEBWJNG_kit`、
`CQAOQLR_p16`、`TUAPYYU_kit`、`LEMMA_PWE1_p23`、`LEMMA_PWE2_p23`、`CJBDXXN_p21`、
`CUXVZOZ_p21`，以及 in-file 的 `pweiwbz_str_uniq`。

**因带债而未消费**（HEAD 实测 `[propext, sorryAx, choice, Quot.sound]`）：
`TUAPYYU_IMP_CASES_p25`（本件改用 `TUAPYYU_kit` + `WKZZEEH_kit` 反推 a23 上界）、
`WGDHPPI_concl` / `WGDHPPI_p25` / `NOT_STR_IN_CASES_4_p25` / `NOT_STR_IN_CASES_4_1_p25`
（`¬str` 用 in-file `pweiwbz_str_uniq` 就地推）。

交付件 axioms（文件内探针，`logs/probe_infile_final.log`）：
`pweiwbz_prep` = `[propext, choice, Quot.sound]`；`pweiwbz_B_a30eq2` = 同；
既有 `WKZZEEH_kit` / `TUAPYYU_kit` 重探不变。

---

## 6. 验证（编排者可复跑）

| 项 | 结果 |
|---|---|
| 岛编（交付原文，`LEAN_PATH`=主仓 olean 树，`-o /tmp`） | **RC=0**，`error` 0，`uses sorry` 0，wall 4.31 s，峰值 RSS **5.93 GB** |
| clean-HEAD worktree `git apply --check -p1` | **RC=0**；apply 后源文件 md5 = `8a4817d0…`（= 开发副本） |
| clean 独立重编 | **RC=0**，error 0，sorry 0；olean md5 `e781b249…` = 开发产物**逐字节同** |
| 文件行数 | 331（HEAD）→ **707**（+376） |
| 禁项扫描 | `axiom` / `sorry` / `admit` / `native_decide` **各 0**；无 `error` 行 |
| 既有声明改动 | **0**（纯追加：1 个私有结构 + 2 个私有 theorem；import 未变） |
| 主仓 | `git status --short` 空；池内 `VasMasterKit.olean` md5 `914b4830…` 未变（未装池） |

---

## 7. 行数 / 禁项 / 约束

- **+376 行**（软线 450）；单文件、纯追加。
- 新增 `axiom`/`sorry`/`admit`/`native_decide`：0；文件零 `sorry`。
- 未改任何既有陈述/定义；未走 SF / DEF-FIX 通道（不需要）。
- 编译纪律：`guard_wait`（`GUARD_LEAN_MAX=2`、`GUARD_MEM_MAX_GB=20`）后单 lean 串行；
  未跑 `lake build` / `auto_gate.sh` / 地图仪器。

---

## 8. UNRESOLVED

1. **`str p` 支 `a30 ≠ 2` 组（HOL `:1611-1783`）未做**：两片
   （`a23 = 2` 的 `:1611-1699` 与 `b12 = cstab` 的 `:1703-1774`）。件单：
   `YEBWJNG @ p+2`（需 `B_LE_2h0_2_SCS_M_4_1` + `B_LE_2h0_IMP_B @ p+2` 先给 `a23 = 2`）、
   `LEMMA_PWE3_p23 @ p`、`CJBDXXN_p21 @ p+1`、`CQAOQLR_p16 @ p+3` 路线；
   `pweiwbz_prep` 的 `gen/bbs/per/rho/ia/angLe/iaLt/diag*/valLt/a45/b45/az*` 可直接复用
   （`a34/b34/bp3p` 依赖 `ha30`，需换 `A_NOT_EQ2_IMP_B` 版本）。
2. **`str(p+1)` 支剩余 5 叶**（HOL `:1955-2345`）与 **PWEIWBZ 两散叶**（`:1154-1158` 双非 str；
   `:1161-1170` `str p ∧ str(p+1)` 矛盾支）仍未做（与 V17 §8 一致）。
3. **HOL 脚本 vs Lean 路线的两处差异**（已在 §3.2/§3.3 记档，不是债）：
   (a) C-prep 的 `coplanar_aff_gt_simple @ p+3` / `NUXCOEAv2 @ p` 链在本件路线中未消费
   （它们服务 `a30 ≠ 2` 与 `norm ≠ 2` 侧；本件前提面不含这两侧）；
   (b) Case B2 的引擎从 `LEMMA_PWE1` 换成 `LEMMA_PWE2`（前提不可得，见 §3.3）。
4. `pweiwbz_prep` 的部分字段（`rho`、`diagP1P3`、`angLe`、`nc1` 的 `V3` 型）在本件未被消费，
   是给下一车道 `a30 ≠ 2` 两片预留的公共面（`linter.unusedVariables` 已关，无警告影响）。
