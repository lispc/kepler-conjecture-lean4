# DELIVERY — fanbase-s2-w1（S 链波二：TAUSTAR_EQ_SYM_0_fb + BBPRIME_EQ_OPP_SYM_0_fb 全闭，HOL 逐字形状）

基线 = /tmp/FanBaseKit_s1.lean（3,763 行 0 sorry）；草案终态 = /tmp/s2w1/FanBaseKit.lean
**4,419 行（纯新增 +656 / 内容删除 0）**；全文件直译 **exit 0 / 0 错误**
（probe9.log）。import 面不变 = {LocalAuto1, LocalAuto3, Geom.AzimLemmas, Mathlib}；
无 open Classical（节内 `attribute [local instance] Classical.propDecidable`
延续 s1 的局部作用域先例）；新代码区零 sorry/admit/native_decide（grep 实测，
唯三 "sorry" 命中均为 f0a/f3b 头注的既有描述文字）。

## ① 两件状态表（新件 `_fb`，ScsV39 世界 + LA1 canonical def）

| 件名 | HOL 锚（YXIONXL2.hl） | 状态 | 形状 | 路线 |
|---|---|---|---|---|
| `TAUSTAR_EQ_SYM_0_fb` | :2374 | **CLOSED** | HOL 逐字：`s.k = k → isScsV39 s → ¬(k ≤ 3) → BBsV39 s vv → taustarV39 (scsOppV39 s) (fun i => -(peropp vv k i)) = taustarV39 s vv` | tauFun 槽：`simp only [taustarV39, ← Set.image_univ, peropp]` 后 `oppImageV/E/FEq2NegFb` 归一为平取负像形，新件 `tauFunNegImageFb` 收口——ncard 槽经 Iio-像 + `Finset.card_image_of_injOn`，setSum 槽经 `setSumCoeFb`/`setSumImageIioFb`/`sumSuccModFb` 重指标，逐项 = azimInFan 展开 + `sigmaFanTwoFb`（负族二元邻域闭式）+ `AZIM_NEG_fb`（取负+末二换位）+ `hper i`；dsv 槽 = 首波 `DSV_EQ_SYM_0_fb` 直用 |
| `BBPRIME_EQ_OPP_SYM_0_fb` | :3154 | **CLOSED** | HOL 逐字：`s.k = k → isScsV39 s → ¬(k ≤ 3) → BBprimeV39 s vv → BBprimeV39 (scsOppV39 s) (fun i => -(peropp vv k i))` | BBs 槽 = 首波 `PEROPP_IN_BB_SYM_0_fb` 直用；taustar<0 槽与 min 槽 = 本波 TAUSTAR_EQ_SYM_0_fb（在 s 与 scsOppV39 s 两处使用）+ 首波 SCS_OPP_REFL_fb + 新件 `isScsOppFb`（HOL OPP_IS_SCS :2536，21 槽逐槽：peropp_periodic ×4、peropp2PeriodicFb ×5、对称/链/diag/J 槽 defeq 传输、hb3/hbc 经 `oppEdgeAdjFb`+`flipAdjFb` 边端传输、J 邻接经 `key` 模算术、第 21 槽经 `oppEdgeAtFb'`/`oppEdgeAtFb` σ 重指标 + `Set.ncard_image_iff`） |

新支撑层（全 private `…Fb` 新名，grep 无撞名）：
- tauFun 负像不变量 `tauFunNegImageFb`（k>3 taustar 槽的几何核心）+ 和机器
  `setSumCoeFb`/`setSumImageIioFb`/`imageUnivEqIioFb`/`sumSuccModFb`/`succModInjFb`；
- scsOpp 记录件 `isScsOppFb`（OPP_IS_SCS）与耳对称 `isEarOppIffFb`（isEar
  (scsOppV39 t) ↔ isEar t，经 `dsvKeyFb` + `oppEdgeAtFb`/`oppEdgeAtFb'`/
  `oppEdgeAdjFb`/`flipAdjFb`/`flipDsvFb` σ 重指标传输——全 k 形，含 k=3 耳
  符号对应，供后续 k≤3 车道复用）+ 全 k dsv 对称 `dsvOppEqAllFb`
  （DSV_EQ_SYM_0 的去 ¬(k≤3) 形，耳符号以 IFF 假设显式给出）；
- 全 k 形 `peroppInBbAllFb`（k≤3 时 BBsV39 第 4 槽走左支，纯算术三槽）。

**诚实口径：k≤3 分支（tau3 槽）未闭合**——需 tau3 对全变元取负的不变性
（dihV/arcV 的 WithLp.ofLp 强转三形 + whnf 心跳超时，见 PLAN 踩坑记），
按硬预算纪律交付 HOL 逐字形状（HOL :2374/:3154 本身即带 `¬(k≤3)`）。
已证未挂网的储备件：`isEarOppIffFb`、`dsvOppEqAllFb`、`peroppInBbAllFb`
（三者编译通过、axioms 标准三，为 k≤3 分支与 BBPRIME2_SYM_0/MM_SCS_OPP
车道预留接口）。

## ② `#print axioms` 实测（axprobe.lean，全名、namespace 外、终态草案）

- `Kepler.Text.TAUSTAR_EQ_SYM_0_fb` = **[propext, Classical.choice, Quot.sound]**（标准三）
- `Kepler.Text.BBPRIME_EQ_OPP_SYM_0_fb` = **[propext, Classical.choice, Quot.sound]**（标准三）
- 储备件 `isScsOppFb` / `isEarOppIffFb` = **[propext, Classical.choice, Quot.sound]**（标准三）

全文件直译（probe9）：exit 0、0 错误。

## ③ S 链余件接口建议

1. `BBPRIME2_SYM_0`（:3355）：BBprime2 = BBprime ∩ picky——picky 逐 i 展开
   与 PEROPP_IN_BB 同型 + distNegNegFb，建议与 MM_SCS_OPP 合并车道。
2. `MM_SCS_OPP`（:3370）：convexity 槽 = `PEROPP_IN_BB_SYM_0_fb` 的 fan 槽直用。
3. `IMAGE_BBINDEX_SYM_0`（:3316）/`BBINDEX_MIN_SYM_0`（:3343）：BBindex 的
   i-part 计数在 peropp 对合下不动（mod-k 计数，纯算术；K_SCS_OPP = rfl 已在 LA1）。
4. `YXIONXL2_p33`（LA33:119）：需 MM_SCS_OPP_p33 + OPP_IS_SCS_p33（la33 kit
   已闭）+ 本波 SCS_OPP_REFL_fb（首波已交）。
5. k≤3 分支（TAUSTAR/BBPRIME 的去 ¬(k≤3) 形）：储备件已就绪——补
   `tau3NegFb`（dihV 取负不变，见 PLAN 的 ofLp 三形踩坑记）后按
   dsvOppEqAllFb + isEarOppIffFb + peroppInBbAllFb 收口。
6. 复用提示：`oppEdgeAtFb'`/`oppEdgeAtFb`（边端 σ 重指标，peropp2 a k i (i+1)
   = a (σ i) (σ i + 1) 及 σ 形）对任意 peropp2 槽传输直接可用；
   `tauFunNegImageFb` 对一切「负像三件套上 tauFun」的场景直接可用。

## ④ kit + apply-check + 闸命令 + commit 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-s2-w1/kit-s2-fanbase.diff`
  （规范化 `--- a/lean/Kepler/Text/FanBaseKit.lean` / `+++ b/…`，纯新增 +656 行 /
  内容删除 0；对基线 FanBaseKit_s1 `git apply --check` **PASS**；`git apply` 后
  `cmp` 与草案 **IDENTICAL**（roundtrip 实测；刮擦目录 /tmp/s2w1/applycheck））。
- 闸命令（编排者入仓后）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean TAUSTAR_EQ_SYM_0_fb
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean BBPRIME_EQ_OPP_SYM_0_fb
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean isScsOppFb
  ```
- commit 草案：
  ```
  Kepler.Text.FanBaseKit: S2 TAUSTAR_EQ_SYM_0_fb + BBPRIME_EQ_OPP_SYM_0_fb closed (ScsV39 world, HOL shapes)

  Lane fanbase-s2-w1, stacked on F0-a + F1 + F2 + F3 + F3b + S1. Closes the S-chain
  taustar/BBprime symmetry pair (YXIONXL2.hl:2374 / :3154, verbatim ¬(k≤3) shapes).
  TAUSTAR_EQ_SYM_0_fb: tauFun slot via new tauFunNegImageFb (negated V/E/FF triple;
  ncard via Iio-images + Finset.card_image_of_injOn; sum via setSumCoeFb/setSumImageIioFb/
  sumSuccModFb reindexing; per-dart azimInFan via sigmaFanTwoFb + AZIM_NEG_fb + one
  (i+1)-shift), dsv slot via S1 DSV_EQ_SYM_0_fb. BBPRIME_EQ_OPP_SYM_0_fb: BBs slot via
  S1 PEROPP_IN_BB_SYM_0_fb, min/tustar slots via TAUSTAR_EQ_SYM_0_fb at both s and
  scsOppV39 s + SCS_OPP_REFL_fb + new isScsOppFb (HOL OPP_IS_SCS, all 21 slots, incl.
  edge-transport oppEdgeAtFb/oppEdgeAtFb'/oppEdgeAdjFb/flipAdjFb and the ncard slot via
  dsvReidxFb reindexing). Reserve (compiled, standard-three axioms): isEarOppIffFb,
  dsvOppEqAllFb (k≤3-ready), peroppInBbAllFb. Local instance Classical.propDecidable
  only. Both targets print axioms [propext, Classical.choice, Quot.sound]; full-file
  compile exit 0; pure-addition diff (+656 lines, 4419 total, 0 sorry).
  ```

## ⑤ 纪律

- 主仓 `git status --porcelain`（收工实测）= 唯一 untracked
  `?? lean/Kepler/A2QITNPEAGlue.lean`（未删未动）；tracked 文件零改动；
  无 worktree/symlink；零 `lake` 子命令；A2 构建锁 /tmp/kepler_build_lock.dir
  未触碰；探针一律 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19
  ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>` 单进程串行
  （probe1→probe9 + axprobe，全部全文件直译）。
- 草案/探针全在 /tmp/s2w1/（FanBaseKit.lean、insert.lean、micro1-5.lean、
  probe1-9.log、axprobe.lean、axprobe.log、applycheck/）；
  $S/fanbase-s2-w1/ 仅 kit + 本两文档。
- 调用/墙钟：车道侧自计 probe 轮 10 轮全文件直译；编排者计量为准。
- 诚实口径：两件均标准三实测；「已证」≠ 口头——`#print axioms` 见 ②；
  本车道新增代码 sorryAx = 0（grep 实测）；k≤3 分支与 dihV 取负件
  （whnf 心跳超时）如实记入 PLAN 踩坑记，未虚报。
