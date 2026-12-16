# DELIVERY — localconcl-wiring-w1（orphan-scout 量尺榜 S1：GO）

日期：2026-11-03 ｜ 车道：`localconcl-wiring-w1` ｜ 主仓 tracked 零改动（草稿 `/tmp/localconcl-wiring-w1/`，kit 入本目录）

## 0. 摘要（给编排者）

- **接线 47 根**（LocalConcl 全部 68 条未接线 discharged 根中、**带真实 twin 体**的全部；余 21 条是 `sorry` 桩 HOLD，见 §5）：以一个**聚合 discharged capstone** `Kepler.Text.localconcl_wire_capstone_w1`（47 出口的显式合取 + conjunct 1 = 既有 p16 switch 原陈述）+ **Assembly textCapstone 消费点一行 rewire**（`GATE_MODE=REWIRE`，`RW_DONOR=localconcl_wire_capstone_w1`）接入 e2e 根路径。**top3 全吃下**：GSXRFWM(522) / JKQEWGV2(462) / JKQEWGV3(384)。
- **预估（精确实测，非外推）**：**K_REACH 2,078,646 → 2,079,672（+1,026，union distinct）**；**K_SORRIED 112 → 135（+23 新直源）**。K_AXIOM 624 不动（全部 48 个出口/装配的公理面只有 `[propext, (sorryAx), Classical.choice, Quot.sound]`，无任何 Kepler 新公理名进面，§6）。
- **预期落空的好消息**：量尺的 GO-with-risk 条目「JKQEWGV2/3 走 p23 master 会拉 sorried 债进锥」**已过时**——基线 D oleans 上 `JKQEWGV1/2/3_discharged` 出口公理面 **sorry-free**（`probe_axioms.out`），其 1,308 节点子树新增直源为 **0**。+23 全部来自中长尾（VPWSHTO 2、PQCSXWG2 1、…，逐根列 §4）。
- **净效果口径**：scout 的 S1「≤1,214」上界是 130 根（含 PackingConcl 60 根 + 2 capstone）的 union；本波只做 LocalConcl 侧，实测 union = **1,026**；量尺上界的余量 = LocalConcl 21 根 HOLD 桩（自身节点合计 ~35，逐根增量之和）+ PackingConcl 侧 60 根与 2 capstone（~153），均不属本波（§5）。
- 自验全绿：LocalConcl 草稿整文件 standalone RC=0/0 error；`#print axioms localconcl_wire_capstone_w1` = `[propext, sorryAx, choice, Quot.sound]`（47 出口中 23 根带 sorryAx 的并，**如实列示 §4**）；`git apply --check` PASS；REWIRE 手核 elaboration PASS（`rewiresim.out`）。

## 1. 口径与环境

- HEAD = `5f6088de`（b0 对表基线 D @ed6b5a1e 附近），工作树仅 orphan-scout 三件套（`docs/scouts/orphan-scout.md`、`lean/scripts/orphan_histogram.lean`、`lean/scripts/shadow_map.lean`，均为已入库 A 态），无其它改动。
- olean 口径 = 共享 .lake（基线 D 态）：探针实测 `CONE_K_REACH 2,078,646 / CONE_K_SORRIED 112`，与 b0 对表基线 D **逐位一致** → 本波全部读数与地图基线 D 同构。
- 根集合口径（`lean/scripts/orphan_histogram.lean` 头注）：e2e 1 + PackingConcl `*_discharged` + LocalConcl `*_discharged` + 章 capstone 2；WIRE = 不在 e2e 锥内的根 r 的 |closure(r) − C_e2e|。
- e2e 根 = `Kepler.Assembly.the_kepler_conjecture_from_interfaces`（`e2e_reach_map.lean` defaultRoot）。

## 2. 勘边（先侦察后动手）

1. **Assembly 现在从 LocalConcl 消费什么**：`import Kepler.Text.LocalConcl`（Assembly.lean:41，la1concl-reroute-w1 移入）。消费点恰两处、同一出口：`linearProgrammingResults`（:6976）与 `textCapstone`（:6985）都经 `nonlinear_imp_lp_main_estimate_p16_discharged`。`PACKING_CHAPTER_MAIN_CONCLUSION_discharged`（:6989）是 PackingConcl 侧，不属本波。**LocalConcl 其余 91 个 `*_discharged` 出口零 e2e 消费**。
2. **LocalConcl 的聚合出口形状**：`JEJTVGB_p16_discharged`（:3199）是 la1concl-reroute 留下的先例聚合——显式装配 21 个注册表槽位（OTMTOTJ1-4、HIJQAHA、CNICGSF1-5、FYSSVEV、ARDBZYE、AUEAHEH、VQFYMZY、BNAWVNH、RAWZDIB、MFKLVDK、RYPDIXT、NWDGKXH、YOBIMPP、MIQMCSN），其上再包 `nonlinear_imp_lp_main_estimate_p16_discharged`（:3214）供 Assembly 消费。**这正是本波的模板**：新聚合 capstone + Assembly 消费点 re-point。
3. **68 vs 92**：92 个出口中 24 个已在锥内（21 经 JEJTVGB_p16_discharged + 少数经其它锥内路径），68 个真没消费（orphan_hist_full.out WIRE 段逐根列名，与 `localconcl-wiring` 口径漂移 = 0，本次逐根复核 fresh 与 WIRE 增量**全等**，§4）。
4. **68 根二分**（机械分拣，`logs/hold_sorted.txt`）：**47 根 twin-body**（WIRE/经典 discharge/SF-重基，体 = twin 应用，`#print axioms` 实测 23 带 sorryAx / 24 sorry-free）+ **21 根 HOLD 桩**（体 = 裸 `sorry`：LEDGER (a) 无孪生 5、(b) 循环再导出 11、(c) 形状受阻 5）。桩只增自身 1 节点 + 1 个纯 sorried 直源，且 LEDGER 明文裁决「wiring them would channel the registry sorry through a no-op twin」——**本波不接**（§5 分波建议）。
5. **与影子表对表（membership 实测，logs/probe_reach2.out CHECK 段）**：`mnt11_anchor` 本已**在锥内**（ARDBZYE/FYSSVEV/HIJQAHA 等 anchor 注入出口经 JEJTVGB 进锥；量尺的 1,080 影子是「若真证终端银行」的 unlock ceiling 口径，非锥外材料）；`LFLACKU_p23` 同样已锥内。真正被本波物化的孪生子树：**`JKQEWGV1/2/3_p23`（锥外 → 接线 union TRUE）与 `GSXRFWM_p33`（锥外 → TRUE）**，加上 `p21_anchor`（锥外 → TRUE，经 CUXVZOZ/CJBDXXN）。即：top3 的 1,308 节点大头 = LA23/LA33 孪生链的锥外部分——量尺「接线与影子是同一批子树两面」判断的实测确认（shadow 数值本身是 ceiling 口径，本波不动它，w2 重测）。

## 3. 设计与实现（沿 c1/laireroute 先例；每条边附锚）

### 3.1 新聚合 capstone（`lean/Kepler/Text/LocalConcl.lean`，纯增量，零改动既有行）

文件尾（`end Kepler.Text` 前）新增 309 行：段注 + docstring + `localconcl_wire_capstone_w1` + `#print axioms`（全文 `logs/capstone_block.lean`）。

- **陈述** = `(main_nonlinear_terminal_v11 → lp_main_estimate) ∧`（= 既有 p16 switch 出口的原陈述）`∧` **47 个出口陈述的逐字合取**（陈述文本机械抽取自本文件 `stmts.tsv`，非手抄；conjunct 次序 = WIRE 增量降序）。合取的数学含义 = 「S1 波全部注册表合同同时成立」。
- **证明体** = 匿名构造子 `⟨nonlinear_imp_lp_main_estimate_p16_discharged, GSXRFWM_discharged, …, ZNLLLDL_discharged⟩`——48 个分项全是**既有出口常量**，零新证明义务、零新 import、零 sorry/admit/native_decide/新 open。
- **锚**（禁造边纪律）：每条 capstone→出口边的依据 = 该出口自己的 docstring（`WIRE LocalAuto1.X_concl <- Y_pNN (shims…)` / `discharged by the proved twin`）+ LEDGER (c)/(d) 条目 + SF-64/65/66/87 重基注记；逐根表见 §4，全锚文本 `logs/anchors.tsv`。HOL 对应：每出口的 `LocalAuto1.X_concl` 注册表正本（transitives.sh 桥，LocalConcl 文件头）。
- capstone→e2e 边 = §3.2 的 rewire；其数学依据 = conjunct 1 与被删行**同一出口常量、同一命题**（定义相等投影），故 rewire 前后 `textCapstone` 证明语义不变。

### 3.2 Assembly 消费点 rewire（`lean/Kepler/Assembly.lean`，`textCapstone` 体内 1 行 → 5 行）

```diff
@@ -6985 +6985,6 @@
-  have hmain : lp_main_estimate := nonlinear_imp_lp_main_estimate_p16_discharged hmnt
+  -- S1 接线波（lane localconcl-wiring-w1，2026-11-03）：LocalConcl 47 条 twin-body
+  -- `*_discharged` 注册表出口经聚合 capstone 在锥内消费（conjunct 次序 = orphan-scout
+  -- WIRE 增量降序；每条边的锚 = 各出口 docstring + LocalConcl LEDGER (c)/(d)）。
+  -- conjunct 1 就是下面 p16 switch 的原陈述，re-point 语义不变（定义相等投影）。
+  have hcap := localconcl_wire_capstone_w1
+  have hmain : lp_main_estimate := hcap.1 hmnt
```

- **等价手核**（`logs/rewiresim.out`，RC=0）：`hcap.1 h` 与 `nonlinear_imp_lp_main_estimate_p16_discharged h` 在 `(main_nonlinear_terminal_v11 → lp_main_estimate) ∧ _` 上 elaboration/type 全同（`And.left ⟨a,_⟩ ≡ a` iota 投影）。`textCapstone` 陈述冻结；`hmain` 命名、类型、后文用法逐字不动。`linearProgrammingResults`（:6976）**不动**——textCapstone 是锥内更深的根，单点消费即可把全 capstone 子树拉进 K_REACH。
- **REWIRE 闸命令**（编排者落库时执行；工作树含 kit 后）：
  ```
  GATE_MODE=REWIRE LANE_FILES=Kepler/Text/LocalConcl.lean,Kepler/Assembly.lean \
    RW_ALLOW=<本目录>/allow-rewire-assembly.txt \
    RW_DONOR=localconcl_wire_capstone_w1 \
    bash lean/scripts/auto_gate.sh Kepler/Assembly.lean textCapstone
  ```
  `allow-rewire-assembly.txt` = 被删行逐字一行（随 kit 交付）。LocalConcl 侧 diff 为纯增量（零删除、零改动行），按 c1 PackingConcl「新声明 additions-only PASS」先例走默认模式。

## 4. 逐根接线表（47 根；锚 + 实测）

（见下表；`WIRE inc` = orphan_hist_full.out 量尺读数，`fresh 实测` = 本车道探针 |closure−C_e2e|，两者逐根全等；`新直 sorried` = 该根子树新进锥的直接 sorryAx 声明数。）

| # | root (all `Kepler.Text.<name>_discharged`) | WIRE inc (11-03 量尺) | fresh 实测 (本车道) | 其中新直 sorried | 出口公理面 | 接线锚（出口 docstring 摘要，全表见 anchors.tsv） |
|--:|---|---:|---:|---:|---|---|
| 1 | `GSXRFWM_discharged` | 522 | 522 | 0 | sorry-free | `LocalAuto1.GSXRFWM_concl` discharged by the proved LocalAuto33 twin (verbatim twin; modulo the wave's own sorried `GSXRFWM1_p33` input). -/ |
| 2 | `JKQEWGV2_discharged` | 462 | 462 | 0 | sorry-free | WIRE `LocalAuto1.JKQEWGV2_concl` <- `JKQEWGV2_p23` (same two shims). -/ |
| 3 | `JKQEWGV3_discharged` | 384 | 384 | 0 | sorry-free | WIRE `LocalAuto1.JKQEWGV3_concl` <- `JKQEWGV3_p23` (shims: hypothesis reorder `hs hBB hta hl hk` -> `hs hBB hk hta hl`; `f '' univ` -> `Set.range f`). |
| 4 | `AQICLXA_discharged` | 45 | 45 | 0 | sorry-free | WIRE (real proof, la20-engine-sink-w1) `LocalAuto1.AQICLXA_concl` <- the `LKGRQUI_p27` instance `l20es_SLICE_6I1_02` (LA27 engine over `scs6I1 0 2`; ` |
| 5 | `EYYPQDW_discharged` | 43 | 43 | 0 | sorry-free | `LocalAuto1.EYYPQDW_concl` discharged by the LocalAuto17 master `EYYPQDW_p17` (fill wave 2026-09-19, via the proved Cayley-norm identities); verbatim  |
| 6 | `FUNOUYH_discharged` | 35 | 35 | 0 | sorry-free | WIRE (real proof, la20-engine-sink-w1) `LocalAuto1.FUNOUYH_concl` <- the `LKGRQUI_p27` instance `l20es_SLICE_6I1_03` (LA27 engine over `scs6I1 0 3`, ` |
| 7 | `JKQEWGV1_discharged` | 35 | 35 | 0 | sorry-free | WIRE `LocalAuto1.JKQEWGV1_concl` <- `JKQEWGV1_p23` (shims: hypothesis reorder `hs hBB hta hk` -> `hs hk hBB hta`; `(f '' univ)` -> `Set.range f`). Twi |
| 8 | `VPWSHTO_discharged` | 28 | 28 | 2 | 带 sorryAx | WIRE `LocalAuto1.VPWSHTO_concl` <- `VPWSHTO_PRIME_p15` (verbatim twin; SF-63 rebased this exit onto the corpus original `VPWSHTO_PRIME` form). Debt-co |
| 9 | `EYYPQDW3_discharged` | 14 | 14 | 0 | sorry-free | `LocalAuto1.EYYPQDW3_concl` discharged through the LocalAuto17 kit. `EYYPQDW3_p17` would need an extra `s = 1 ∨ s = -1` antecedent (which its own cont |
| 10 | `PQCSXWG2_discharged` | 12 | 12 | 1 | 带 sorryAx | `LocalAuto1.PQCSXWG2_concl` discharged by the proved LocalAuto11 twin `PQCSXWG2_p11` (the registry's former (d)-blocker is gone: post the 2026-09-17 ` |
| 11 | `EYYPQDW2_discharged` | 11 | 11 | 0 | sorry-free | `LocalAuto1.EYYPQDW2_concl` discharged through the LocalAuto17 kit with a sign-elimination shim. `EYYPQDW2_p17` needs an extra `s = 1 ∨ s = -1` antece |
| 12 | `YXIONXL1_discharged` | 11 | 11 | 1 | 带 sorryAx | `LocalAuto1.YXIONXL1_concl` discharged by the proved LocalAuto12 twin (verbatim twin). -/ |
| 13 | `CJBDXXN_discharged` | 10 | 10 | 2 | 带 sorryAx | WIRE `LocalAuto1.CJBDXXN_concl` <- PROVED `CJBDXXN_p21` (mirror of CUXVZOZ, same `p21_anchor` injection). -/ |
| 14 | `CUXVZOZ_discharged` | 10 | 10 | 2 | 带 sorryAx | WIRE `LocalAuto1.CUXVZOZ_concl` <- PROVED `CUXVZOZ_p21` (hypotheses verbatim; the twin's `mainNonlinearTerminalV11_p21` anchor is injected as `p21_anc |
| 15 | `PQCSXWG1_discharged` | 10 | 10 | 1 | 带 sorryAx | WIRE `LocalAuto1.PQCSXWG1_concl` <- `PQCSXWG1_p11` (shim: the p11 statement is a `PQCSXWG1_concl_p11` Prop-def with the antecedent packed as one conju |
| 16 | `TBRMXRZ1_discharged` | 7 | 7 | 0 | sorry-free | WIRE `LocalAuto1.TBRMXRZ1_concl` <- `TBRMXRZ1_p22` (verbatim twin; SF-69: registry re-based onto the corpus original form — `(g ∘ f)` order, inner-slo |
| 17 | `UAGHHBM_discharged` | 6 | 6 | 1 | 带 sorryAx | WIRE `LocalAuto1.UAGHHBM_concl` <- `UAGHHBM_p30` (shim: hypothesis reorder `hs h1 h2 hk hij hJ hne hedge` -> `hs hij hJ h1 h2 hedge hk hne`; `i % s.k  |
| 18 | `AURSIPD_discharged` | 5 | 5 | 1 | 带 sorryAx | WIRE `LocalAuto1.AURSIPD_concl` <- `AURSIPD_p18` (verbatim twin). -/ |
| 19 | `DRNDRDV_discharged` | 5 | 5 | 0 | sorry-free | WIRE `LocalAuto1.DRNDRDV_concl` <- PROVED `LocalAuto22.derived_form_xrr_p22` (LA22:260).  The faithful twin was ALREADY in place: it is the verbatim L |
| 20 | `JCYFMRP_discharged` | 5 | 5 | 1 | 带 sorryAx | WIRE `LocalAuto1.JCYFMRP_concl` <- `JCYFMRP_p27` (shims: injected `mnt11_anchor`; reorder moving `3 < s.k` forward).  Twin still sorried — debt flows. |
| 21 | `MHAEYJN_discharged` | 4 | 4 | 1 | 带 sorryAx | WIRE `LocalAuto1.MHAEYJN_concl` <- `MHAEYJN_p37` (the twin is typed by the LA37 Prop-def `MHAEYJN_prop_p37`, whose body is the verbatim registry state |
| 22 | `RRCWNSJ_discharged` | 4 | 4 | 1 | 带 sorryAx | WIRE `LocalAuto1.RRCWNSJ_concl` <- `RRCWNSJ_p26` (shims: injected `mnt11_anchor` — the twin's interface consumes the terminal bank; hypothesis reorder |
| 23 | `TFITSKC_discharged` | 4 | 4 | 1 | 带 sorryAx | WIRE `LocalAuto1.TFITSKC_concl` <- `TFITSKC_p27` (shims: injected `mnt11_anchor`; hypothesis reorder; `le_of_eq` turns the registry's `b (i+1) (i+2) = |
| 24 | `ZLZTHIC_discharged` | 4 | 4 | 1 | 带 sorryAx | WIRE `LocalAuto1.ZLZTHIC_concl` <- `ZLZTHIC_p14` (verbatim twin, named hypotheses). -/ |
| 25 | `ASSWPOW_discharged` | 3 | 3 | 1 | 带 sorryAx | WIRE `LocalAuto1.ASSWPOW_concl` <- `LocalAuto25.ASSWPOW_p25` (faithful twin of the PROVED HOL original VASYYAU.hl:154, statement verbatim; added 2026- |
| 26 | `MXQTIED_discharged` | 3 | 3 | 1 | 带 sorryAx | WIRE `LocalAuto1.MXQTIED_concl` <- `MXQTIED_p26` (shim: the twin states `s'.d = s.d` where the registry carries `s.d = s'.d`).  Twin still sorried — d |
| 27 | `AXJRPNC_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.AXJRPNC_concl` <- `AXJRPNC_p26` (shim: hypothesis swap `hs hbasic hv hb hlunar` -> `hs hbasic hb hv hlunar`).  Twin still sorried — d |
| 28 | `FEKTYIY_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.FEKTYIY_concl` <- `FEKTYIY_p27` (verbatim twin). -/ |
| 29 | `HXHYTIJ_discharged` | 2 | 2 | 0 | sorry-free | `LocalAuto1.HXHYTIJ_concl` discharged by the proved LocalAuto27 twin `HXHYTIJ_p27` (verbatim twin). -/ |
| 30 | `IMJXPHRv2_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.IMJXPHRv2_concl` <- `IMJXPHRv2_p28` (shim: reorder `hs hmw haz hk` -> `hk hs hmw haz`).  Twin still sorried — debt flows. -/ |
| 31 | `NUXCOEAv2_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.NUXCOEAv2_concl` <- `NUXCOEAv2_p28` (shims: reorder `hs hmw haz hnc haff hk hk3` -> `hk hk3 hs hmw haz hnc haff`; the twin's `dist (w |
| 32 | `ODXLSTCv2_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.ODXLSTCv2_concl` <- `ODXLSTCv2_p28` (shim: the twin states `s.k = k` where the registry carries `k = s.k`).  Twin still sorried — deb |
| 33 | `PPBTYDQ_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.PPBTYDQ_concl` <- `PPBTYDQ_p26` (verbatim twin). -/ |
| 34 | `XWITCCN2_discharged` | 2 | 2 | 0 | sorry-free | WIRE `LocalAuto1.XWITCCN2_concl` <- `XWITCCN2_p27` (verbatim twin). -/ |
| 35 | `XWITCCN_discharged` | 2 | 2 | 1 | 带 sorryAx | WIRE `LocalAuto1.XWITCCN_concl` <- LA36 master `XWITCCN` (verbatim twin; still sorried — debt flows). -/ |
| 36 | `XWNHLMD_discharged` | 2 | 2 | 0 | sorry-free | WIRE `LocalAuto1.XWNHLMD_concl` <- `XWNHLMD_p26` (verbatim twin; SF-71 added the corpus `s.d ≤ s'.d` antecedent).  Debt-consolidating wiring, sorryAx  |
| 37 | `unadorned_MMs_discharged` | 2 | 2 | 0 | sorry-free | `LocalAuto1.unadorned_MMs_concl` discharged by the proved LocalAuto27 twin `unadorned_MMs_p27` (definitional: for an unadorned system the str/lo/hi gu |
| 38 | `AYQJTMD_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.AYQJTMD_concl` <- `AYQJTMD_p27` (verbatim twin). -/ |
| 39 | `BKOSSGE_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.BKOSSGE_concl` <- `BKOSSGE_p16` (verbatim twin). -/ |
| 40 | `EAPGLE_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.EAPGLE_concl` <- `EAPGLE_p27` (verbatim twin). -/ |
| 41 | `LKGRQUI_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.LKGRQUI_concl` <- `LKGRQUI_p27` (verbatim twin). -/ |
| 42 | `OEHDBEN_discharged` | 1 | 1 | 0 | 带 sorryAx | WIRE `LocalAuto1.OEHDBEN_concl` <- `OEHDBEN` (verbatim twin; SF-73 rebased this exit onto the corpus original form -- mnt11 antecedent, tail slot `scs |
| 43 | `QKNVMLB1_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.QKNVMLB1_concl` <- `QKNVMLB1_p35` (verbatim twin, LA35:31426).  SF-87 re-based this exit onto the corpus original form: the registry  |
| 44 | `QKNVMLB2_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.QKNVMLB2_concl` <- `QKNVMLB2_p35` (verbatim twin, LA35:31654).  SF-87 re-based this exit onto the corpus original form: the half-slic |
| 45 | `QKNVMLB3_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.QKNVMLB3_concl` <- `QKNVMLB3_p35` (verbatim twin, LA35:33360).  SF-87 re-based this exit onto the corpus original form: the half-slic |
| 46 | `YRTAFYH_discharged` | 1 | 1 | 0 | sorry-free | WIRE `LocalAuto1.YRTAFYH_concl` <- `YRTAFYH_p17` (verbatim twin; the giant case tree). -/ |
| 47 | `ZNLLLDL_discharged` | 1 | 1 | 0 | sorry-free | `LocalAuto1.ZNLLLDL_concl` discharged by the proved LocalAuto33 twin (verbatim; modulo the wave's sorried `BB_4I3_IMP_4T4_p33` input). -/ |
| | **合计（distinct，实测）** | 单根和 1714（重叠前） | **union 1,026** | **23** | 23/47 带 sorryAx、24/47 sorry-free | |

**SORRIED 对照（K_SORRIED 口径 = 锥内值里直接含 sorryAx 的可达声明）**：
接线前 **112**（基线 D 实测）→ 接线后预估 **135（+23，union distinct；逐根和 25，跨根重叠 −2）**。23 个新直源全名单（= 中长尾孪生本体 + p21 skeleton 锚；**top3 族贡献 0**）：

- `Kepler.Text.ASSWPOW_p25`
- `Kepler.Text.AURSIPD_p18`
- `Kepler.Text.AXJRPNC_p26`
- `Kepler.Text.FEKTYIY_p27`
- `Kepler.Text.IMJXPHRv2_p28`
- `Kepler.Text.JCYFMRP_p27`
- `Kepler.Text.MHAEYJN_p37`
- `Kepler.Text.MXQTIED_p26`
- `Kepler.Text.NUXCOEAv2_p28`
- `Kepler.Text.ODXLSTCv2_p28`
- `Kepler.Text.POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15`
- `Kepler.Text.PPBTYDQ_p26`
- `Kepler.Text.PQCSXWG1_p11`
- `Kepler.Text.PQCSXWG2_WITHINREAL_p11`
- `Kepler.Text.RRCWNSJ_p26`
- `Kepler.Text.TFITSKC_p27`
- `Kepler.Text.UAGHHBM_p30`
- `Kepler.Text.VPWSHTO_p15`
- `Kepler.Text.XWITCCN`
- `Kepler.Text.ZLZTHIC_p14`
- `Kepler.Text.general_482_deformation_p21`
- `Kepler.Text.sgtrnaf_p12`
- `_private.Kepler.Text.LocalConcl.0.Kepler.Text.p21_anchor`

（来源 `logs/probe_reach2.out` UNION_SOR_ITEM 段。）**注意这些不是新债**：LEDGER 债务早已在案（assembly wave 的「债随证明项流动」合同），本波只是让它们在 e2e 直源图里显形——scout S1 预期「SORRIED 上升 = 可视化代价」的落实，且远小于量尺 GO-with-risk 的悲观档（JKQEWGV 族实测 0）。

## 5. 未接线余量与分波建议

- **本波留下**：LocalConcl 21 根 HOLD 桩（体 = 裸 sorry，自身增量 ~35 节点，名单 `logs/hold_sorted.txt`：(a) HFNXPZA/EQTTNZI1/EQTTNZI2/EFLYGAU/BJTDWPS；(b) ZITHLQN/WGDHPPI/TUAPYYU/YEBWNG/WKZZEEH/PWEIWBZ/VASYYAU/WKEIDFT/PEDSLGV1/PEDSLGV2/OIQKKEP；(c) YXIONXL2/SYNQIWN/CQAOQLR/JLXFDMJ/LFLACKU）。**w2 建议**：与编排者裁决挂钩——(c)5 里 YXIONXL2/SYNQIWN/CQAOQLR/JLXFDMJ 有真实孪生但形状受阻（LEDGER 详注），值得专门 fill/bridge 车道；(b)11 接了也只是把注册表 sorry 显形（纯桩），除非地图口径想让它们入直源图，否则不建议接；(a)5 无孪生，属 SF/fill 长债。
- **PackingConcl 侧 60 根 + 2 capstone**（量尺 1,214 − 本波 1,026 − HOLD ~35 ≈ **153 节点**，最大件 XNHPWAB3_concl 24 / URRPHBZ3 14）：非本车道文件，建议独立小波（同 capstone 模板可整体复制）。
- **LA33 三源**（SCS_4I2/MM_4I2/SCS_4I1 影子各 241）：GSXRFWM_discharged 本波已把 `GSXRFWM_p33` 族拉进锥（CHECK 段实测），量尺「排 S1 落地后重测再定」成立——w2 前先重跑 shadow_map。

## 6. 自验记录（standalone，LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)，共享 .lake 只读）

| 检查 | 命令/工件 | 结果 |
|---|---|---|
| LocalConcl 草稿整文件 | `lean Work.lean`（3,531 行） | **RC=0，0 error**；23 条 `declaration uses sorry` 警告 = 既有 HOLD 桩 21 + 锚 2（本波零新增 sorry）；其余为既有 lint 噪声 |
| capstone 公理面 | `#print axioms localconcl_wire_capstone_w1`（Work.lean:3528） | `[propext, sorryAx, choice, Quot.sound]`——sorryAx 为 47 出口中 23 根的并（如实列示，不藏） |
| 逐根出口公理面 | `lean probe_axioms.lean` | 23/47 带 sorryAx、24/47 sorry-free；**无任何 Kepler 原生公理名出现** → K_AXIOM 624 护栏不动的直接证据 |
| 47 根 union 量测 | `lean probe_reach.lean`（logs/probe_reach2.out 终版 RC=0） | CONE 2,078,646/112（= 基线 D 逐位）；UNION_FRESH **1,026**；UNION_SORRIED_NEW **23**；投影 K_REACH **2,079,672** / K_SORRIED **135** |
| kit 可应用性 | `git apply --check kit.diff` @5f6088de 工作树 | **PASS**（两文件、+323/−1） |
| REWIRE 等价手核 | `lean rewiresim.lean`（用现行 p16 出口模拟投影模式） | RC=0；`hcap.1 h` 与被删行表达式 elaboration 全同；公理面 `[propext, Classical.choice, Quot.sound]` |
| 硬约束 | 逐条核对 | 主仓 tracked 零改动 ✓；未用 lake ✓；未跑农场/G4 ✓；未碰 PackingAuto16/2 ✓；共享 .lake 只读 + 编译错峰（并行车道读数间隙起跑）✓；零新 import ✓；既有行零改动（LocalConcl）✓ |

**闸的编排者注意事项**：交付时刻共享工作树带有并行车道改动（`M lean/Kepler/Text/PackingAuto16.lean`（pa16）、`?? docs/lane-archives/pa2-grutoti1-concl/`（pa2））——与本 kit 两文件零交集，`git apply --check` 在该树上复测 PASS；落库按编排者常规逐车道 gate 即可。
**闸的编排者注意事项**：本车道未在主仓执行 auto_gate（工作树须保持零改动）；kit 落库后按 §3.2 命令跑 REWIRE（闸会对 diff 做机械校验，被删行恰在 allowlist）。闸跑完后记得按续 253 教训重建被改文件 olean。

## 7. 预算

工具调用 ~40/120；历时 ~75 分钟（勘边侦察 ~10、机械生成/编译 ~12、量测探针 ~10（含 3 轮探针脚本自 debug）、kit/文档 ~8）。全部编译单进程 `nice -n 19`、后台串行、与并行车道读数错峰；共享 .lake 全程只读（CAPSTONE_IN_ENV false 为证）。
