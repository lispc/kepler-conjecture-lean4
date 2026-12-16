# DELIVERY.md — lane `wkeidft-w3` — LA1 `WKEIDFT_concl` (LocalAuto1:2286)

Outcome: **SF case, stopped per lane rule ②** ("若发现陈述漂移，立即停步报告
——那是 SF 案不是移植案"). The frozen statement is FALSE; no kit, no closure.
The sorry at LA1:2296 must stay until re-registration.

## ① 闭合度（子件 × 终件）

- 终件 `WKEIDFT_concl` (LA1:2286, M0 在册直源行, direct-source-triage.tsv:136):
  **0 — 不可闭**. 冻结陈述 = `appendix.hl:1368` 摘要形（逐字核实），较 corpus
  正本 `WKEIDFT.hl:793` 丢了 `scs_diag k p q /\ scs_diag k p' q' /\
  3 < k /\ b i i = b1` 四组前提；丢前提后陈述为假（见 ②）。
- 子件（WKEIDFT_A/B/EQU/V2 链）: **未动**. 前提变化：这些子件在 LA24
  Section A 已按 corpus 逐字（带 guard）入册待填；在「终件假、需 SF 重新
  定册」的前提下，本车道继续闭子件会押错接口——留待 SF 裁定后由下一车道
  按同一分解组装（LA1 无 import cycle 地自建 `_p1` helper，见 PLAN.md
  sizing ≈600-800 行）。
- 其余 LA1 前置块（RRCWNSJ/JCYFMRP/TFITSKC/CQAOQLR/JLXFDMJ, :2215-2284）
  零改动 ✓。

## ② `#print axioms` 实测

- `#print axioms SFProbeWKEIDFT.counterexample` →
  `[propext, Classical.choice, Quot.sound]`（标准三，实测；0 sorry）。
  即：**冻结陈述 → False** 是标准三证据链，不是 artifact。
- LA1 `WKEIDFT_concl` 保持原 sorry，未被触碰；无新 sorryAx 引入。

反例要点（全文见 `probes/sf_probe_wkeidft.lean`，141 行）：
`k=3, d=0.5, a` 行常 `3.5, b` 行常 `3.6, b` 对角 `5, (p,q,p',q')=(0,1,1,2)`。
`k=3` 时 `scsDiag 3` 恒假 ⇒ 三条 diag 前提全真空；witness 满足全部 21 条
`isScsV39` 合取（card `3+3=6≤6` 走 `a=3.5>2` 支）与 `scsBasicV39`。
arrow 第一合取强制 `isScsV39 (scsStabDiagV39 s 1 2)`，其相邻类上
`bm = cstab = 3.01 < am = s.a = 3.5`，链 `am ≤ bm` 爆炸（`cstab := 3.01`,
LA1:195）。

## ③ 剩余与下一车道输入

- **SF-85（建议立案）**: LA1:2286 冻结槽改采 corpus 正本 `WKEIDFT.hl:793`
  真化形——与 SF-67 (YXIONXL2)/SF-68 (LKGRQUI)/SF-71 (XWNHLMD)/SF-72
  (CQAOQLR) 同型先例。建议槽体（陈述部分，前提按 :793 全量）：
  ```lean
  theorem WKEIDFT_concl : ∀ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ),
      isScsV39 s → scsBasicV39 s → scsDiag s.k p q → scsDiag s.k p' q' →
      3 < s.k →
      (∀ i, s.a i (i + 1) = a) → (∀ i, s.b i (i + 1) = b) →
      p' + q = p + q' → (∀ i, s.b i i = b1) →
      (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab) →
      (∀ i j, scsDiag s.k i j → s.a i j = a') →
      (∀ i j, scsDiag s.k i j → s.b i j = b') →
      scsArrowV39 {scsStabDiagV39 s p q} {scsStabDiagV39 s p' q'} := by
    sorry
  ```
  （HOL :793 原文前提序：`is_scs /\ basic /\ a-行 /\ b-行 /\
  p'+q=p+q' /\ diag p q /\ diag p' q' /\ 3<k /\ diag≤cstab /\ diag a=a' /\
  diag b=b' /\ b ii=b1`；真化时应逐字对齐该序，上面仅示意内容。）
- **LA24 联动**: `WKEIDFT_concl_p24` (LocalAuto24:146) 是 `:= WKEIDFT_concl`
  的纯委托 re-export——LA1 槽真化后 LA24 侧自动修复，无需另改。LA24
  Section A 七件（`WKEIDFT_A` :158 / `WKEIDFT_B` :182 / `WKEIDFT_EQU` /
  `WKEIDFT_A_V2` / `WKEIDFT_B_V2` / `WKEIDFT_EQU_V2` / arrow `WKEIDFT` :279）
  本来就是 corpus 逐字 guard 形，全部保真可填。
- **5M1 (0,1) 类接口**（LA24 :2519-2568 的 `SET_STAB_5I1/5I2/5I3/5M1` 系）:
  这些 arrow 结论消费 `scsStabDiagV39 scs5I1 0 2` 等具体系统稳定化，均带
  具体 diag 数据，不依赖 LA1:2286 摘要槽；不受本案影响。
- **下一车道路线**（corpus 形真证，PLAN.md sizing ≈600-800 行）:
  `scsDiag` 平移不变 → a/b 行常平移引理 → YRTAFYH 事实
  （`isScsV39 (scsStabDiagV39 s p q)`，用 la1csAdj_diag6 的类分析套路）→
  BBs/taustar/BBindex 在 `v ↦ v ∘ (+i)` 下的搬运（复用 LA1:1391-1683
  `la1shift_*` 工具箱 + `la1range_shift` + `la1tau3_cyc`）→ `BBindexMin`
  达成论证（照 `EQTTNZI2_concl` :1264-1367 模板）→ `WKEIDFT_EQU_V2`
  （SUR_MOD_FUN_p1 + scs_inj_p1）→ arrow 收尾。helper 全 private `_p1`。

## ④ kit / apply-check / 闸命令 / commit 草案

- **无 kit**（SF 停步：冻结陈述为假，无可 apply 之物；LA1 工作树零改动）。
- 若编排者采纳 SF-85 真化，新 lane 的 kit 应只改 LA1:2285-2296 槽块
  （docstring 注明 corpus :793 形 + SF-85），对 HEAD `git apply --check` +
  roundtrip `cmp` 照常。
- 闸命令（重注册后）: `cd lean && bash scripts/auto_gate.sh
  Kepler/Text/LocalAuto1.lean WKEIDFT_concl`
- commit 草案标题（供编排者措辞参考）:
  `SF-85 立案 + wkeidft-w3 入档 (queue 续60): LA1 WKEIDFT_concl 冻结槽证伪
  (appendix.hl:1368 摘要形丢 corpus WKEIDFT.hl:793 四组 guard; k=3 反例
  am=cstab 链爆炸, 标准三反证探针 0-sorry 入 probes); 无 kit, LA1 sorry
  保留, LA24 WKEIDFT_concl_p24 委托件随 LA1 真化自动修复.`

## ⑤ 纪律

- 主仓 `git status --porcelain` 全程仅一行：
  `?? lean/Kepler/A2QITNPEAGlue.lean`（untracked 唯一允许件，未动未删；
  tracked 零改动）。drafts 副本与 HEAD LA1 `cmp` 一致。
- 无任何 `lake` 子命令；未触 `lean/.lake/`（探针只经 `LEAN_PATH` 读
  olean）；未杀/未碰 pid 85775/85789/85776；A2 锁 `/tmp/kepler_build_lock.dir`
  原样。探针命令：
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19
  ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>`，串行。
- 陈述冻结：LA1 未被写入；`open Classical` 未使用（case split 走
  `by_cases`）；探针/草案零 sorry 零 admit 零 native_decide。
- 基线勘误：编排者给 HEAD `d2ee3c4f`，实测工作树在 `c392dd8b`
  （fanbase-f1 入档）；`d2ee3c4f` 为其直系祖先且 LA1 两 commit 间逐字节
  相同（`git show d2ee3c4f:... | cmp` PASS），对本案（零 diff）无影响。
- 车道不跑闸 ✓（仅 `#print axioms` 探针）。
- 计量：工具调用 ≈30 / 上限 130；墙钟 ≈28 min / 上限 2.5h；token 由
  编排者计量。停步非 50-call 规则触发，而是规则 ②（陈述漂移→SF）。
