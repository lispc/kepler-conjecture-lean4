# DELIVERY — lane `pweiwbz-w20`（VASYYAU 闸族 V20）

工作区 `/tmp/pweiwbz-w20-wt`（detached `git worktree` @ `0293f95a`，起点段见 `b/`）；
干净对照 `/tmp/pweiwbz-w20-clean`（同 HEAD + `git apply`）。
主仓 tracked 零改动（`lean/Kepler/Text/VasMasterKit.lean` 在主仓仍 md5
`abf670df…` = HEAD 内容、`git status --short --` 该文件为空；主仓另有他车道
`LocalAuto19.lean`/`LocalAuto38.lean` 的**先前既有**改动，与本车道无关，见
`logs/git_status_main_w20.log`）。本车道未 commit / 未 push。
HOL 行号基于 `reference/flyspeck/text_formalization/local/VASYYAU.hl`
（`lean/scripts/local/VASYYAU.hl` 同文）。

---

## 0. 判词

**DONE（`str(p+1)` 支 `a(p+3)p ≠ 2` 的 C-prep + `a12 = 2` 组全闭合）**：
在 `lean/Kepler/Text/VasMasterKit.lean` 纯追加 **+432 / −0**（单文件、单 hunk），
新增 5 个私有件、全部 `#print axioms` = **`[propext, Classical.choice, Quot.sound]`**：

| 件 | 行 | 内容 | HOL |
|---|---|---|---|
| `PweiwbzC2Prep`（private structure，34 字段） | :952-995 | `str(p+1)` 支 `a30≠2` 的 C-prep 事实包 | `:1784-1896` + `:1928-1953` |
| `pweiwbz_Cprep2` | :999 | C-prep 构造器 | 同上 |
| `pweiwbz_C_a12eq2` | :1160 | 叶：`dist(v(p+3),v(p+4)) ≤ 2*h0` ⇒ 目标 | `:1955-2037` |
| `pweiwbz_C_a23le` | :1218 | 叶：`dist(v(p+2),v(p+3)) ≤ 2*h0` ⇒ 目标 | `:2040-2196`（两标签合一） |
| `pweiwbz_C_a12` | :1317 | **调度**：`TUAPYYU @ p+3` / `TUAPYYU @ p+2`+`WKZZEEH @ p+3` 穷举，闭合整个 `a12 = 2` 组 | `:1955-2196` |

四个定理件的 `#print axioms`（in-file 探针，见 `Evidence.md` §3）全部 = 标准三、零 `sorryAx`。
岛编 **RC=0 / error 0 / `uses sorry` 0**；clean-HEAD `git apply --check -p1` RC=0，
apply 后与开发副本逐字节同（md5 `18173602…`），clean 独立重编 olean 与开发产物
**逐字节同**（md5 `57596587…`）。**无新增 import**。

因此 PWEIWBZ 的 `str(p+1)` 支现状：
`a(p+3)p = 2` 组 = V17 的 `pweiwbz_C1`（已成）；
`a(p+3)p ≠ 2` 组 = C-prep（本件）+ `a12 = 2` 组（本件，:1955-2196 全闭合）
+ `a12 ≠ 2` 组（HOL `:2199-2345`，**UNRESOLVED**，见 §7）。

---

## 1. 交付物

| 件 | 内容 |
|---|---|
| `patch.diff` | 相对 `0293f95a`，单文件 `lean/Kepler/Text/VasMasterKit.lean`，**+432/−0**（441 行 diff 文本，md5 `b203be93…`，`index 04a61036..8bded7b4`） |
| `b/START_HEAD.txt` | `0293f95ad2b1283284aa35f45dcc92776e18c0b0` |
| `b/VasMasterKit.lean.start` | 起点原文（V19 交付件），922 行，md5 `abf670dff8a6f71fa3949a8a60016edf` |
| `b/VasMasterKit.lean.w20` | 交付原文，1354 行，md5 `18173602de8179611b9383bb44881f75` |
| `Evidence.md` | 机器证据（命令 / RC / 日志 / 探针 / md5 / 装债闸） |
| `STATUS.md` | 一页状态 |
| `logs/` | `island_v6` / `island_clean` / `probe_infile` / `probe_consumers` / `island_base` + 探针源 + `leanpath.txt` + git status |

文件行数 922 → **1354**（+432，工单软线 450 之内）。

---

## 2. 新件陈述（签名摘要）

四个定理件的**前 11 个前提逐字同**（= PWEIWBZ_concl 七 premise + `ha01` + `hstr1`
+ `hn1` + `ha30`）：

```lean
(h : main_nonlinear_terminal_v11) (s : ScsV39) (v : ℕ → V3) (p : ℕ)
(his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s)
(hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4*h0 < s.b i j)
(hval : ∀ i, (s.a i (i+1) = 2 ∧ s.b i (i+1) = 2*h0) ∨ (s.a i (i+1) = 2*h0 ∧ s.b i (i+1) = cstab))
(ha01 : s.a p (p+1) = 2) (hstr1 : scsIsStr s v (p+1))
(hn1 : norm (v (p+1)) = 2) (ha30 : s.a (p+3) p ≠ 2)
```

在此之上：

```lean
-- 叶 A（HOL :1955-2037）
(ha12 : s.a (p+1) (p+2) = 2) (hd34 : dist (v (p+3)) (v (p+4)) ≤ 2 * h0)
  : dist (v p) (v (p+1)) = 2
-- 叶 B（HOL :2040-2196）
(ha12 : s.a (p+1) (p+2) = 2) (hd23 : dist (v (p+2)) (v (p+3)) ≤ 2 * h0)
  : dist (v p) (v (p+1)) = 2
-- 调度（HOL :1955-2196 全闭合，无标签前提）
(ha12 : s.a (p+1) (p+2) = 2) : dist (v p) (v (p+1)) = 2
```

`PweiwbzC2Prep` 的 34 字段：`gen/bbs/per/pa4/pb4/rho/ia/angLe/iaLt/ns0/ns2/ns3/ns4/ns6/
diagLt/diag3/diagB/diagP1P3/valLt/b01/a30/b30/a34/b34/a14/b14/mem3/wk/nc1/nc3/nc23/nc21/az1/az2`
（每个字段对应 HOL 的哪一段见 §3）。

### 2.1 证明骨架

* `pweiwbz_Cprep2`：`GSXRFWM_p33`（generic）+ `MMS_IMP_BBS_p28`（BBs）+ 周期
  （`hk ▸`）+ `BBS_IMP_CONVEX_LOCAL_FAN_p34`/`w15_clf2` + `BB_RHO_NODE_IVS_p26`
  （rho/ivs）+ `IN_V_IMP_AZIM_LESS_PI`（`azim ≤ π`）+ `INTERIOR_ANGLE1_AZIM_p22`
  （`azim = interiorAngle1`）+ `pweiwbz_str_uniq`（`¬str p/p+2/p+3/p+4/p+6`，
  **不用**带 `sorryAx` 的 `NOT_STR_IN_CASES_4(_1)_p25`）+ `A_EQ2_IMP_B`/`A_NOT_EQ2_IMP_B`
  + `PRO_ADD_NOT_IN_SCS_M` + `WKZZEEH_kit @ p+3` + `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`
  + `AZIM_DIHV_SAME_STRONG`（两条 `azim = dihV` 桥）。
* 叶 A：`LEMMA_PWE2_p23 @ p+1`（`hd` 由 `hd34` 经周期/移位给出）→
  `π/2 < dihV 0 (v p) (v (p+1)) (v (p+3))` → 经 `az1` 桥成 `CUXVZOZ_p21 @ p` 的
  `hcase` 第一支 → `CUXVZOZ @ p` 直接给出目标。
* 叶 B：`LEMMA_PWE1_p23 @ p+1` → `π/2 < dihV 0 (v (p+2)) (v (p+3)) (v (p+1))` →
  经 `az2` 桥成 `CJBDXXN_p21 @ p+2` 的 `hcase` 第一支（第二支是 str(p+1)，必假，
  故用 `Or.inl`）→ `CJBDXXN @ p+2` 给 `dist(v(p+2),v(p+5)) = 2` →
  `CQAOQLR_p16 @ p` 的 ear-reciprocity iff + 周期 `v(p+5) = v(p+1)` 落到目标。
  `h2`/`hdc`（`2 ≤ dist(v(p+3),v(p+2)) ≤ cstab`）由 BBs 上下界 + value table 原地给出。
* 调度 `pweiwbz_C_a12`：`by_cases dist(v(p+3),v(p+4)) = cstab`；
  `≠ cstab` 分支：`TUAPYYU_kit @ p+3` 的 disjunction ∈ `{a34 = 2*h0, b34 = cstab}`，
  第二支被 `≠ cstab` 杀掉 ⇒ `hd34`，调叶 A；
  `= cstab` 分支：`wk`（`WKZZEEH @ p+3`）杀 `dist(v(p+2),v(p+3)) = cstab`，
  `TUAPYYU_kit @ p+2` 的 disjunction ∈ `{a23, b23}`（`a23 ∈ {2, 2*h0}`、
  `b23 ∈ {2*h0, cstab}`）⇒ `hd23`，调叶 B。
  **值标签全部在件内穷举，陈述不带标签**（V18/V19 先例）。

---

## 3. HOL ↔ Lean 对照

| HOL `VASYYAU.hl` | HOL 内容 | Lean 对应 |
|---|---|---|
| `:1789` | `NOT_STR_IN_CASES_4_1 @ p`（带 `sorryAx`，禁） | `pweiwbz_str_uniq @ (p,p+1)/(p+2,p+1)/(p+3,p+1)/(p+4,p+1)/(p+6,p+1)` ⇒ `ns0/ns2/ns3/ns4/ns6` |
| `:1793-1797` | `BBs_v39` 面 | `bbs`（`MMS_IMP_BBS_p28`） |
| `:1801-1802` | `MMS_IMP_BBPRIME` + `JKQEWGV2` | `gen`（`GSXRFWM_p33`） |
| `:1803-1813` | `CIZMRRH`（`~lunar`） | **未打包**（见 §7，本组不消费） |
| `:1816-1818` | `BB_VV_FUN_EQ`（mod-4 搬运） | `hvne`（`BB_VV_FUN_EQ_p26`） |
| `:1819-1841` | `AZIM_COND_FOR_COPLANAR` + `PROPERTIES_GENERIC` | `nc1/nc3/nc23/nc21`（`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`） |
| `:1842-1851` | `coplanar_aff_gt_simple`（`affGt`） | **未打包**（本组不消费，见 §7） |
| `:1852-1856` | `CONDTION_A_LT_B` | `valLt` |
| `:1863-1878` | `NUXCOEAv2 @ p+1`（`a = dist`） | **未打包**（本组不消费，见 §7；其 `norm = 2` 面以 `hn1` 前提出现在两叶） |
| `:1881-1889` | `IMJXPHRv2 @ p+1`（`norm (v(p+1)) ≠ 2` 支，同结论） | 同上 |
| `:1897` | `a(p+3)p = 2` 分叉 | `ha30 : … ≠ 2` 前提（`= 2` 支 = V17 `pweiwbz_C1`） |
| `:1936` | `A_NOT_EQ2_IMP_B @ p+3` | `a34/b34` + 周期搬运 ⇒ `a30/b30` |
| `:1948-1950` | `WKZZEEH @ p+3` | `wk` |
| `:1951` | `PRO_ADD_NOT_IN_SCS_M @ p+3` | `mem3` |
| `:1952` | `a(p+1)(p+2) = 2` 分叉 | `ha12` 前提（`≠ 2` 支 = §7 UNRESOLVED） |
| `:1958-1960` | `TUAPYYU @ p+3` | `pweiwbz_C_a12` 第一分支 |
| `:1967-1973` | `LEMMA_PWE2 @ p+1` | 叶 A `hPWE` |
| `:1974-1984` | `CUXVZOZ @ p` | 叶 A 收口 |
| `:1986-2005` | `IN_V_IMP_AZIM_LESS_PI`/`SCS_DIAG_4_ADD2` | `hang`/`hd`（`iaLt`/`diag3`） |
| `:2009-2020` | `AZIM_DIHV_SAME_STRONG` | `az1` |
| `:2030-2037` | `TUAPYYU_IMP_CASES @ p+2`（带 `sorryAx`，禁） | `TUAPYYU_kit @ p+2` + `wk`（等价拆分，免债） |
| `:2043-2049` | `LEMMA_PWE1 @ p+1` | 叶 B `hPWE` |
| `:2050-2067` | `CJBDXXN @ p+2` | 叶 B `hCJ` |
| `:2100-2106` | `AZIM_DIHV_SAME_STRONG` | `az2` |
| `:2109-2116` | `CQAOQLR @ p` | 叶 B `hif` + `hd12` |
| `:2118-2196` | "CASES 2 3 = 2*H0"（`PWE1`+`CJBDXXN`+`CQAOQLR`，同路线） | 叶 B（陈述只要求 `≤ 2*h0`，两标签一并吸收） |
| `:2199-2345` | "CASES a 1 2 NOT = 2"（`PWE4`+`CUXVZOZ`） | **UNRESOLVED**（§7） |

---

## 4. 前提 ↔ 生产者表

| 前提 | 生产者 / 说明 |
|---|---|
| `h : main_nonlinear_terminal_v11` | 调用方（PWEIWBZ 装配件）传入 |
| `his/hb/hk/hv/hdiag/hval` | PWEIWBZ_concl 七 premise（`LocalAuto1.lean:5291`） |
| `ha01 : s.a p (p+1) = 2` | PWEIWBZ 陈述自带前提（HOL `:1133`） |
| `hstr1 : scsIsStr s v (p+1)` | 分支假设（HOL `:1784`） |
| `hn1 : norm (v (p+1)) = 2` | HOL `:1881` 的 `norm = &2` 面（`NUXCOEAv2` 支）；**`LEMMA_PWE1/2_p23` 的 `hn` 接口要求**，装配件需先建此标签（`≠ 2` 面 = `IMJXPHRv2`，本件不建，见 §7） |
| `ha30 : s.a (p+3) p ≠ 2` | 本组分支假设（HOL `:1897` 的 `¬` 支） |
| `ha12 : s.a (p+1) (p+2) = 2` | HOL `:1952` 的 `= &2` 支 |
| `hd34 : dist(v(p+3),v(p+4)) ≤ 2*h0`（仅叶 A） | `TUAPYYU @ p+3` 的 `a34 = 2*h0` 支（调度件内自动取得） |
| `hd23 : dist(v(p+2),v(p+3)) ≤ 2*h0`（仅叶 B） | `TUAPYYU @ p+2` + `WKZZEEH @ p+3`（调度件内自动取得） |

---

## 5. 依赖 axioms（装债闸）

新件 in-file 探针（`logs/probe_infile.log`）：

```
'_private.ProbeInfileW20.0.Kepler.Text.pweiwbz_Cprep2'    depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.ProbeInfileW20.0.Kepler.Text.pweiwbz_C_a12eq2'  depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.ProbeInfileW20.0.Kepler.Text.pweiwbz_C_a23le'   depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.ProbeInfileW20.0.Kepler.Text.pweiwbz_C_a12'     depends on axioms: [propext, Classical.choice, Quot.sound]
```

既有私有件重探不变（`pweiwbz_str_uniq` / `pweiwbz_C1` / `pweiwbz_prep` /
`pweiwbz_B_a30eq2` / `pweiwbz_B_a30ne2`）以及 `WKZZEEH_kit` / `TUAPYYU_kit`
全部标准三。28 条消费件（含 `LEMMA_PWE1/2_p23`、`CUXVZOZ_p21`、`CJBDXXN_p21`、
`CQAOQLR_p16`、`AURSIPD_p18`、`STR_MOD_EQ_p25`、`FINITE_SET_STR_p25` 等）
全部标准三、零 `sorryAx`（`logs/probe_consumers.log`）。

**未消费**（`sorryAx`，禁项）：`WGDHPPI_concl`、`WGDHPPI_p25`、
`NOT_STR_IN_CASES_4_p25`、`NOT_STR_IN_CASES_4_1_p25`、`TUAPYYU_IMP_CASES_p25`。

---

## 6. 禁项 / 卫生

- 纯追加 **+432/−0**，未改任何既有声明；无新增 `import`。
- 无新增 `axiom` / `sorry` / `admit` / `native_decide`；`grep sorry` = 2 行，均为
  **既有注释**（`:215`、`:250` 的 `sorryAx` 说明文字）。
- 未改陈述、未走 SF；未动定义（无 DEF-FIX 需求）。
- 未跑 `lake build` / `scripts/auto_gate.sh` / 地图仪器；shell 检索只用
  `~/.kimi-code/bin/rg`；单 lean 串行 + `orch_guard.sh`（`GUARD_LEAN_MAX=2`、
  `GUARD_MEM_MAX_GB=20`，峰值 RSS 5.99 GB）。
- 未 commit / 未 push；主仓 tracked 零改动（本件）。

---

## 7. UNRESOLVED / 后续

1. **HOL `:2199-2345`（`a12 ≠ 2` 组，两叶）**：`A_NOT_EQ2_IMP_B @ p+1` +
   `PRO_ADD_NOT_IN_SCS_M @ p+1` + `B_LE_2h0_2_SCS_M_4_1 @ p` + `B_LE_2h0_IMP_B @ p+2`
   + `YEBWJNG @ p+2` + `TUAPYYU @ p+3` + **`LEMMA_PWE4_p23 @ p+1`** + `CUXVZOZ @ p`；
   以及 `:2282-2344` 的 "0 3 = cstab" 子叶（`LEMMA_PWE4 @ p+1` + `CUXVZOZ @ p`）。
   C-prep 已备好其所需面（`a30/b30/a34/b34/mem3/wk/ns*/diag*/valLt/nc*/az1`）。
2. **C-prep 中本组未消费的三块**（HOL `:1803-1813` `CIZMRRH ~lunar`、
   `:1842-1851` `coplanar_aff_gt_simple` → `affGt`、`:1863-1889`
   `NUXCOEAv2`/`IMJXPHRv2` → `a(p+1)(p+2) = dist`）：留给 `a12 ≠ 2` 组
   （`LEMMA_PWE4` 面需要 `affGt`/`lunar`）。`NUXCOEAv2_p28`/`IMJXPHRv2_p28`/
   `coplanar_aff_gt_simple_p18` 已在 V17-V19 探过标准三，可直接取用。
3. **`hn1 : norm (v (p+1)) = 2`**：本件按 `LEMMA_PWE1/2_p23` 的接口作为前提接收；
   装配件必须建立该标签（HOL `:1881` 面），否则 `str(p+1)` 支的 `a12 = 2` 组
   只对 `norm = 2` 子情形成立。这是本件**唯一的外置前提义务**。
4. PWEIWBZ 本体组装（`str p` 支三件 + `str(p+1)` 支 `C1` + 本件 + `a12≠2` 组）。

---

## 8. 装债闸与验收命令（供编排者复核）

```bash
cd lean && LEAN_PATH="$(cat ../lane/logs/leanpath.txt)" \
  lean --root=$PWD -o /tmp/out/VasMasterKit.olean Kepler/Text/VasMasterKit.lean   # RC=0 / err 0
# 探针：交付原文 + 文末 11 行 #print axioms（logs/ProbeInfileW20.lean）
```
