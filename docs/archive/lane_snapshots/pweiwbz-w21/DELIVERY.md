# DELIVERY — lane `pweiwbz-w21`（VASYYAU V21 / PWEIWBZ `str(p+1)` 支 `a12 ≠ 2` 组）

工作区 `/tmp/pweiwbz-w21-wt`（detached `git worktree` @ `c895e028`；代码面 = V20 `40ce8799`）；
干净对照 `/tmp/pweiwbz-w21-clean`（同 HEAD + `git apply`）。
主仓 tracked 零改动（`git status --short` 空；`lean/Kepler/Text/VasMasterKit.lean` 在主仓仍
md5 `18173602…` = V20 内容；池内 olean md5 `57596587…` = V20 产物，本车道未装池）。
本车道未 commit / 未 push。
HOL 行号基于 `reference/flyspeck/text_formalization/local/VASYYAU.hl`
（`lean/scripts/local/VASYYAU.hl` 同文）。

---

## 0. 判词

**DONE（`str(p+1)` 支 `a(p+3)p ≠ 2` 且 `a(p+1)(p+2) ≠ 2` 组全闭合）**：
在 `lean/Kepler/Text/VasMasterKit.lean` 纯追加 **+107 / −0**（单文件、单 hunk，
`git diff --numstat` = `107 0`），新增 1 个私有件，`#print axioms` =
**`[propext, Classical.choice, Quot.sound]`**：

| 件 | 行 | 内容 | HOL |
|---|---|---|---|
| `pweiwbz_C_a12ne2`（private theorem）+ 文档块 | :1354-1459（文档 :1354-1371，定理 :1372-1459） | `a12 ≠ 2` 组：两标签（`a34 = 2*h0` / `b34 = cstab`）合一，目标 `dist (v p) (v (p+1)) = 2` | `:2199-2345` |

文件 1354 → **1461** 行（+107）；append 位置 = `pweiwbz_C_a12` 之后、`end Kepler.Text` 之前
（:1461）。**未改**任何既有声明、**未扩** `PweiwbzC2Prep`（34 字段原样够用）、
未改 `pweiwbz_Cprep2` 调用面。

因此 PWEIWBZ `str(p+1)` 支现状（本件落地后）：
`a(p+3)p = 2` 组 = V17 `pweiwbz_C1`；`a(p+3)p ≠ 2` 组 = C-prep（V20）+ `a12 = 2` 组（V20）
+ **`a12 ≠ 2` 组（本件）** ⇒ **该支的 HOL 分叶全部有 Lean 件**（尚缺的只是分支调度件与
`hn1 : norm (v (p+1)) = 2` 的标签生产者，见 §7）。

---

## 1. 定理陈述（前提面与 `pweiwbz_C_a12` 的 diff）

与 `pweiwbz_C_a12`（:1317-1326）**逐字同形**，唯一差异是最后一个前提：

```diff
-    (ha12 : s.a (p + 1) (p + 2) = 2) :
+    (ha12ne : s.a (p + 1) (p + 2) ≠ 2) :
     dist (v p) (v (p + 1)) = 2
```

即前 11 个前提（`h / s / v / p / his / hb / hk / hv / hdiag / hval / ha01 / hstr1 / hn1 / ha30`）
逐字相同；结论相同。C-prep 复用同一条：

```lean
let P := pweiwbz_Cprep2 h s v p his hb hk hv hdiag hval ha01 hstr1 ha30
```

（`P : PweiwbzC2Prep s v p`，34 字段未动。）

---

## 2. HOL 行号映射与两叶归属（实测 case-split 依据）

### 2.1 归属判定：`CASES 0 3= cstab` 是 `a12 ≠ 2` 组**内**的 split，不是兄弟叶

**结论**：`:2199-2281`（"CASES a 1 2 NOT = 2"）与 `:2282-2344`（"CASES 0 3= cstab"）
是同一个 `TUAPYYU @ p+3`（`:2210-2214`）**析取的两个值标签叶**，两者共享全部前缀，
因此按 V18/V19 先例**泛化成一式**（`rcases hTU with he | he`），不需要 `by_cases`，
也不需要单独的调度件。

实测依据（机器可见的脚本结构，不依赖标签文字）：

1. `PWEIWBZ` 是 `prove_by_refinement(tm, [tac1; tac2; …])`：列表项按 `e` 次序作用于
   **首个未决子目标**；分叉只能发生在 `MP_TAC` 一个析取 + `RESA_TAC`（或 `STRIP_TAC`
   拆合取/`ONCE_REWRITE` 后重新分叉）处。
2. `a12` 分叉在 `:1952-1953`
   （`MP_TAC(SET_RULE`scs_a_v39 s (p + 1) (p+2) = &2 \/ ~(… = &2)`) THEN RESA_TAC;`）
   ——二元析取，恰好 2 个目标：`=2` 目标由 `:1955-2196` 收口（V20 `pweiwbz_C_a12`），
   `≠2` 目标由 `:2199-2345` 收口。**不存在第三个顶层叶**，故 "0 3 = cstab" 不可能是
   与 `a12=2 / a12≠2` 平级的兄弟叶。
3. `a12≠2` 叶内**唯一的析取引入**是 `:2210-2214` 的
   `MP_TAC TUAPYYU THEN RESA_TAC THEN THAYTHEL_TAC 0[`s`;`v`;`p+3`][IN];`：
   `TUAPYYU @ p+3` 的结论是 `dist(v(p+3),v(p+4)) = scs_a … \/ = scs_b …`，
   C-prep 已固定 `a34 = 2*h0`、`b34 = cstab`（`P.a34`/`P.b34`）。
   ⇒ 该 `e` 项把目标裂成两叶：**叶 1 = `2*h0` 标签**（`:2216-2278` 收口），
   **叶 2 = `cstab` 标签**（`:2282-2344` 收口）。
4. 叶 2 的化简表 `ASM_REWRITE_TAC[scs_is_str;REAL_ARITH`&2 * #1.26 <= #3.01`;h0;cstab]`
   比叶 1 的 `ASM_REWRITE_TAC[scs_is_str;REAL_ARITH`a<=a`]` 多出的正是
   `2*h0 ≤ cstab`（`&2 * #1.26 <= #3.01`）——这是 `dist(v(p+3),v(p+4)) = cstab`
   标签下推 `2*h0 ≤ dist(v(p+4),v(p+3))` 所需的唯一算术事实；`2*h0` 标签下该式是
   `2*h0 ≤ 2*h0`，不需要任何数值展开。这与"叶 1/叶 2 = `2*h0` / `cstab` 两个标签"
   完全吻合。
5. 叶 2 开头（`:2286-2293`）只重放 `CHANGE_A_SCS_MOD` + `LEMMA_PWE4 @ p+1`，**不重放**
   `A_NOT_EQ2_IMP_B`/`PRO_ADD_NOT_IN_SCS_M`/`B_LE_2h0_2_SCS_M_4_1`/`B_LE_2h0_IMP_B`/
   `YEBWJNG`——这些事实在 `:2199-2208` 已进入目标假设，被两叶**共同继承**，
   正是"同一父目标先加事实、后分叉"的形态。
6. 标签语义："0 3" = 下标对 `(p+0, p+3)`：由周期 `v(p+4) = v p`，
   `dist(v(p+3),v(p+4)) = cstab ⇔ dist(v p,v(p+3)) = cstab`。同一命名法见 `a12=2`
   组的 "CASES 2 3 = 2 / 2*H0"（其 `TUAPYYU @ p+2` 的 `(p+2,p+3)` 对）。

### 2.2 逐步映射

| HOL `VASYYAU.hl` | HOL 内容 | Lean 对应（`pweiwbz_C_a12ne2` 内） |
|---|---|---|
| `:2210-2214` | `TUAPYYU @ p+3` 的析取（`a34 = 2*h0` / `b34 = cstab`） | `have hTU := TUAPYYU_kit h s v (p + 3) … P.ns3 P.ns4` + `rcases hTU with he \| he`（`:1411-1418`） |
| `:2202` | `A_NOT_EQ2_IMP_B @ p+1` ⇒ `a12 = 2*h0`、`b12 = cstab` | `obtain ⟨ha12, hb12⟩ := A_NOT_EQ2_IMP_B_p25 s (p + 1) hval ha12ne`（:1395） |
| `:2203` | `PRO_ADD_NOT_IN_SCS_M @ p+1` ⇒ `(p+1)%4 ∈ scsM` | `hmem1`（:1396-1397） |
| `:2204` | `B_LE_2h0_2_SCS_M_4_1 @ p`（用 `{(p+1)%4,(p+3)%4} ⊆ scsM`，`(p+3)%4` 来自 C-prep `mem3`）⇒ `b(p+2)(p+3) ≤ 2*h0` | `hsub` + `hb23le`（:1398-1405） |
| `:2205` | `B_LE_2h0_IMP_B @ p+2` ⇒ `a(p+2)(p+3) = 2` | `obtain ⟨ha23, hb23⟩ := B_LE_2h0_IMP_B_p25 s (p + 2) hval hb23le`（:1406） |
| `:2206-2208` | `YEBWJNG @ p+2` ⇒ `dist(v(p+2),v(p+3)) = 2` | `hY2`（:1407-1408） |
| `:2216-2222` | `CHANGE_A_SCS_MOD`（`(p+4,p+1)` 搬到 `(p,p+1)` 面）+ `LEMMA_PWE4 @ p+1` 的 `ha30` | `ha30' : s.a (p + 4) (p + 1) = 2 :=` `(hsym (p+4) (p+1)).trans P.a14`（:1421；`P.a14 = s.a (p+1)(p+4) = 2` 与 `CHANGE_A_SCS_MOD` 同值） |
| `:2223-2226` | `LEMMA_PWE4 @ p+1`：`hns1 = ¬str(p+2)`、`hns3 = ¬str(p+4)`、`hs1 = str(p+1)`、`hn = norm(v(p+1)) = 2`、`ha30 = s.a(p+4)(p+1) = 2`、`ha01 = s.a(p+1)(p+2) = 2*h0`、`hd1 = dist(v(p+3),v(p+2)) = 2`、`hd2 = 2*h0 ≤ dist(v(p+4),v(p+3))` ⇒ `π/2 < dihV 0 (v(p+4)) (v(p+1)) (v(p+3))` | `hPWE`（:1423-1434）；`hd2` 即 §2.1 的两标签合一（:1412-1418），`hd1` 由 `hY2` 经 `dist_comm`（:1429-1432） |
| `:2228-2241` | `CUXVZOZ @ p`（`hd = 3 ≤ dist(v(p+3),v(p+1))`、`ha`、`hb`、`hang`、`hcase`、`ha12 = a01`、`hb12 = b01 ≤ 2*h0`、`h2`、`hdc`） | `hPWE'`（`P.per p` 把 `v(p+4)` 拉回 `v p`，:1435-1437）+ `hcase1`（`P.az1` 桥，:1439-1442）+ `hang`/`hd`/`h2`/`hdc`（:1443-1456）+ `CUXVZOZ_p21 h s FF 4 p v …`（:1458-1459） |
| `:2243-2255` | `IN_V_IMP_AZIM_LESS_PI` + `azim ≤ π ∧ ≠ π ⇒ < π` | `hang`（`P.iaLt p P.ns0`，HOL 同义） |
| `:2257-2262` | `SCS_DIAG_4_ADD2` ⇒ `3 ≤ dist`（`cstab > 3`） | `hd`（`P.diag3 (p+1) (p+3) P.diagP1P3`，C-prep 已含 `cstab > 3` 夹逼） |
| `:2264-2278` | `BB_VV_FUN_EQ` + `PROPERTIES_GENERIC` + `AZIM_DIHV_SAME_STRONG` ⇒ `az1` 桥 | `P.az1`（V20 C-prep 已建） |
| `:2282-2344` | "CASES 0 3= cstab" = `b34` 标签叶（同路线，多 `2*h0 ≤ cstab`） | 同一件的 `he` 第二支（`rw [… he, P.b34]; norm_num [h0, cstab]`） |
| `:2345` | 分支收口 | 件末 `CUXVZOZ_p21 …` |

**未消费**：HOL `:2230-2235` 的 `MATCH_DICH_TAC`/`ASM_SIMP_TAC[A_EQ2_IMP_B]` 面在 Lean 侧
由 `P.b01`/`le_of_eq` 直接给出；`DICH_TAC(76-17)`/`THAYTHES_TAC(78-5)` 的假设编号机关
不逐字复刻（语义等价：`IN_V_IMP_AZIM_LESS_PI` + `SCS_DIAG_4_ADD2`）。

### 2.3 证明骨架（8 步）

1. C-prep：`P := pweiwbz_Cprep2 …`（`ns0/ns2/ns3/ns4/mem3/diagLt/diag3/diagB/a30/b30/a34/b34/a14/b01/az1/ia/iaLt/per/bbs/gen`）。
2. `hsym`：`isScsV39` 的 `a`-对称字段（供 `ha30'`）。
3. `A_NOT_EQ2_IMP_B @ p+1` ⇒ `a12 = 2*h0`（`ha12`）。
4. `PRO_ADD_NOT_IN_SCS_M @ p+1` + `P.mem3` ⇒ `hsub`；`B_LE_2h0_2_SCS_M_4_1 @ p` ⇒ `b23 ≤ 2*h0`；
   `B_LE_2h0_IMP_B @ p+2` ⇒ `a23 = 2`；`YEBWJNG @ p+2` ⇒ `hY2`。
5. `TUAPYYU @ p+3` 两标签 ⇒ `hd2 : 2*h0 ≤ dist (v (p+4)) (v (p+3))`（`2*h0` 标签直接；
   `cstab` 标签用 `2*h0 ≤ cstab`）。
6. `ha30' : s.a (p+4) (p+1) = 2`（`a`-对称 ∘ `P.a14`）。
7. `LEMMA_PWE4 @ p+1` ⇒ `π/2 < dihV 0 (v (p+4)) (v (p+1)) (v (p+3))`；经 `P.per p`
   （`v (p+4) = v p`）与 `P.az1`/`P.ia` 桥成 `CUXVZOZ @ p` 的 `hcase` 第一支。
8. `CUXVZOZ @ p`（`hd`/`ha`/`hb`/`hang`/`h2`/`hdc` 全部取自 C-prep）⇒ 目标。

---

## 3. 编译 / 探针（原始输出摘要）

命令模板（每次单 lean，先 `source ~/c17_backup/orch_guard.sh && export GUARD_LEAN_MAX=2
GUARD_MEM_MAX_GB=20 && guard_wait`）：

```bash
cd /tmp/pweiwbz-w21-wt/lean && LEAN_PATH="$(cat logs/leanpath.txt)" \
  /usr/bin/time -l nice -n 19 lean --root=/tmp/pweiwbz-w21-wt/lean \
  -o /tmp/pweiwbz-w21/out/VasMasterKit_<tag>.olean Kepler/Text/VasMasterKit.lean
```

| tag | 源 | RC | error | `uses sorry` | wall | 峰值 RSS |
|---|---|---|---|---|---|---|
| v1 | 首稿（`obtain … := his'` 吃掉 `his'` → 4× unknown identifier） | 1 | 4 | 0 | 5.35 s | 5.85 GB |
| v2 | **交付稿**（`hsym` 改为在子证明内 `obtain his` 副本 + `(hsym …).trans`） | **0** | **0** | **0** | 4.91 s | 6.01 GB |
| clean | clean-HEAD worktree + `git apply` | **0** | **0** | **0** | 4.92 s | 6.00 GB |

- **olean 逐字节同**：`md5 VasMasterKit_v2.olean = VasMasterKit_clean.olean =
  a4ca3646642c97484e60f77ff3fa031d`。
- **in-file 探针**（`logs/ProbeInfileW21.lean` = 交付原文 + 文末 13 条 `#print axioms`）：
  新件 `pweiwbz_C_a12ne2` 与 `pweiwbz_C_a12` / `pweiwbz_C_a12eq2` / `pweiwbz_C_a23le` /
  `pweiwbz_Cprep2` / `PweiwbzC2Prep` / `pweiwbz_str_uniq` / `pweiwbz_C1` /
  `pweiwbz_prep` / `pweiwbz_B_a30eq2` / `pweiwbz_B_a30ne2` 全部
  **`[propext, Classical.choice, Quot.sound]`**；`WKZZEEH_kit` / `TUAPYYU_kit` 同。
  （探针 RC=0 / error 0。）
- **公共消费探针**（`logs/ProbeConsumersW21.lean`，主仓池）：`LEMMA_PWE4_p23`、
  `LEMMA_PWE1_p23`、`LEMMA_PWE2_p23`、`CUXVZOZ_p21`、`CJBDXXN_p21`、`CQAOQLR_p16`、
  `YEBWJNG_kit`、`TUAPYYU_kit`、`WKZZEEH_kit`、`A_NOT_EQ2_IMP_B_p25`、`A_EQ2_IMP_B_p25`、
  `B_LE_2h0_IMP_B_p25`、`B_LE_2h0_2_SCS_M_4_1_p25`、`PRO_ADD_NOT_IN_SCS_M_p25`、
  `CONDTION_A_LT_B_p25` —— 15/15 标准三，RC=0 / error 0。
- **根面探针**（本车道亲跑，`logs/root_probe.log`）：`#print axioms
  Kepler.the_kepler_conjecture_e2e` = **589 条** = 585 `native_decide` shard
  + `propext` + `Classical.choice` + `Quot.sound` + `sorryAx`（解析见 Evidence §5）。
  `logs/root_probe.log` md5 `3251faaa…`（本车道原始日志；账本 `root.txt` 的 md5 口径
  未经本车道复刻——该文件不在 repo 内，见 §5 说明）。

---

## 4. 禁项 / 卫生

- 纯追加 **+107/−0**（`git diff --numstat` = `107\t0`）；单 hunk；无 `-` 行
  （patch 里唯一 `-` 开头是 `--- a/…` 头）。
- 新增行 grep `\baxiom\b|\badmit\b|\bnative_decide\b|\bsorry\b` = **0**。
- 无新增 `import`（`grep -E "^[+-]import" patch.diff` 空）。
- 未改陈述、未动定义、未扩 `PweiwbzC2Prep`；无 SF / DEF-FIX 需求。
- 未跑 `lake build` / `scripts/auto_gate.sh` / 地图仪器；shell 检索只用 `rg`。
- 单 lean 串行（每次 `[guard] go (lean=0 … p=1)`），峰值 RSS ≤ 10.83 GB（根面探针）
  / ≤ 6.01 GB（本模块编译）。
- **注释保留状态**：V20 的段落注释（:948-951 "The `a(p+1)(p+2) ≠ &2` group
  (HOL `:2199-2345`) is not covered here."）**未改**——为保持删除面 0 的纯追加形态；
  该句是 V20 交付时的范围说明，本件的新文档块（:1354-1371）接续说明本组已闭合。

---

## 5. 根面口径说明

本车道 `#print axioms Kepler.the_kepler_conjecture_e2e` 实测：

```
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 … 585 条 Kepler.Graphs.*._native.native_decide.ax_1_1 …]
```

= **589** 条，构成与账本（`docs/priority-queue.md:25` / handoff-2026-11-13:9）
逐项一致（585 native + 标准三 + `sorryAx`）。**结构性理由**：`Kepler.Final` 只
import `Kepler.Assembly`；全树无任何模块 import `Kepler.Text.VasMasterKit`
（`rg -l "import Kepler.Text.VasMasterKit" lean` 空）——本件不在根闭包内，且本车道
未向主仓池装 olean，故根面不可能改变。账本记录的 `root.txt` md5
`246e952cde4498a802ca0aabe6842d79` 无法逐字节复刻（`root.txt` 不在仓库内、其格式
未随档），此处给本车道原始日志（md5 `3251faaa…`）与逐项构成；如需 md5 对比请编排者
用同一 `root.txt` 口径复跑。

---

## 6. patch 与 apply

```
cd /tmp/pweiwbz-w21-wt && git diff -- lean/Kepler/Text/VasMasterKit.lean > patch.diff
wc -l patch.diff      # 116
git diff --numstat    # 107  0  lean/Kepler/Text/VasMasterKit.lean
```

- `patch.diff` md5 `a89d0693f382f6e25257f3f72c4d9164`（落盘于快照根）。
- clean-HEAD（`c895e028`）worktree：

```
git apply --check -p1 patch.diff   # RC=0
git apply -p1 patch.diff           # RC=0
md5 lean/Kepler/Text/VasMasterKit.lean
  = fa447dd191b53dd661234fdc63bcd93f   （与开发 worktree 逐字节同）
```

- 主仓 HEAD 现为 `163368f0`（他车道 LocalAuto38 落库，`c895e028..163368f0` 不含
  VasMasterKit）；该 blob 在 `c895e028` 与 `163368f0` 均为 `8bded7b4`（= patch 的
  `index 8bded7b4..b20c9230`），主仓 `git apply --check --cached -p1 patch.diff` = **RC=0**。

---

## 7. UNRESOLVED / 后续

1. **PWEIWBZ 本体组装（下一笔）**：`str(p+1)` 支四块件已齐（`pweiwbz_C1`、
   C-prep、`pweiwbz_C_a12`、`pweiwbz_C_a12ne2`），尚缺：
   - `by_cases s.a (p+1)(p+2) = 2` 的支级调度件（HOL `:1952`），
   - `hn1 : norm (v (p+1)) = 2` 的生产者（HOL `:1881` 的 `NUXCOEAv2`/`IMJXPHRv2` 面，
     V20 报告已记为唯一外置前提义务），
   - `str p` 支三件与 `str(p+1)` 支的合流。
2. **C-prep 未消费块**（V20 §7 遗留，本组仍不消费）：HOL `:1803-1813` `CIZMRRH ~lunar`、
   `:1842-1851` `coplanar_aff_gt_simple`、`:1863-1889` `NUXCOEAv2`/`IMJXPHRv2`。
   `LEMMA_PWE4_p23` 的 Lean 版接口不要求这三块（其 `hs1/hn/hd1/hd2` 面已足够），
   故本件未扩 Prep。
3. **禁项未消费确认**：`WGDHPPI_concl` / `WGDHPPI_p25` / `NOT_STR_IN_CASES_4(_1)_p25` /
   `TUAPYYU_IMP_CASES_p25` / `delta4_y_imp_obtuse_p22` 均未出现在本件依赖中
   （in-file + 公共探针覆盖）。
4. `hb12`/`hb23`（`A_NOT_EQ2_IMP_B @ p+1` 与 `B_LE_2h0_IMP_B @ p+2` 的 `b` 分量）
   在件内**未使用**，保留为 HOL 事实注解；文件级 `linter.unusedVariables false` 已开
   （与既有件同），不影响 RC / axioms。
