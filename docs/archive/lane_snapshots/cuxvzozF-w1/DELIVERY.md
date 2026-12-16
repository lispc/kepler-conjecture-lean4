# DELIVERY — 车道 `cuxvzozF-w1`（LA21 Section F 四件）

- 主仓 `~/repos/kepler-conjecture-lean4`。
- **开工 HEAD `cb3a7e23996ac0ce4f83fa6c17b2cc40f23ab56b`**；**收工 HEAD `4673518afa9a004f5b0279b1e56092a5a248b9a6`**
  （编排者在车道在飞期间落了 `a908b449` / `3429af94` 两笔；`3429af94` 改了
  `lean/Kepler/Text/LocalAuto21.lean` 的 `deform_simplex_684_pent_p21` 体，LA21 sorry 14→13）。
  本车道的 `patch.diff` 已**重基到收工 HEAD `4673518a`**（"base" = `git show HEAD:lean/Kepler/Text/LocalAuto21.lean`，
  md5 `fae264eb31375cca5cf8a47dd29fbf23`）。
- 工作副本 `/tmp/cuxvzozF-w1/`；交付 `~/c17_backup/lane_snapshots/cuxvzozF-w1/`。
- **判词：4/4 PROVED（全闭，标准三，零新增公理/零 sorry）。**

## 0. 一段话结论（机器证据）

四件的 Lean body 全部真证替换（**陈述/签名/docstring 逐字节未动**，脚本比对 IDENTICAL）。
整文件岛编（当前 HEAD 基线）：`RC=0 / 0 error / 13 warning，全部是 declaration uses `sorry``；
合并后岛编：`RC=0 / 0 error / 9 warning，全部是 declaration uses `sorry``（恰 −4，无新增其它警告类型）。
对**新编 olean**（`297f8311dc134943af2738a05ab4ef11`，装进 hardlink 全量 shadow 后探针）：
四件 `#print axioms` 均 = `[propext, Classical.choice, Quot.sound]`；已绿 kit（`deformation_BBs_ALT_p21` /
`tau3_azim_p21` / `BBs_inj_p21` / `vv_split_azim_alt_p21` / `azim_dominated_split_p21`）不回归；
下游仍 sorried 的 `general_482_deformation_p21` / `MMs_minimize_tau_fun_p21` 仍 `sorryAx`（未动）。
负对照：同一探针文件对**仓库 HEAD olean**（`006e7bb9…`）跑，四件全 `sorryAx` —— 证明探针确实对准新 olean，非假绿。
`patch.diff`：5 hunk / `-` 面 19 行 = 4 条 `sorry` + 15 行 DISCHARGES 注释，**零声明删除**；
`git apply --check` 于 HEAD `4673518a` **PASS**；主仓 tracked 零改动。

## 1. 四件的 HOL → Lean → 证明路线

| 件 | HOL 声明行 | HOL 调用行 | Lean 行（合并后） | 证明路线（Lean） |
|---|---|---|---|---|
| `a_assumption_reduction_p21` | 2417 | 4032 | 2560 | `periodic2_mod_reduce` 归约到 `i,j<k`；`hclaim`（p1 锚定，j<k）分 `scsDiag` 真/假：真用 `hdiag`+`psort_inj_p21` 造矛盾，假的三支 = 冻结（`dist_self`）/ `ha1` / `ha2`（`MOD_SHIFT_p21` 把 `j` 移到 `p1+k-1` 类）；`i≡p1`、`j≡p1` 与双冻结三支收口 |
| `b_assumption_reduction_p21` | 2541 | 4063 | 2712 | 同上换 `s.b` 槽；对角支用 `dist_triangle` + `BBsV39` 的 `ballAnnulus`（`‖v i‖ ≤ 2*h0`）得 `dist ≤ 4*h0 < s.b` |
| `azim_assumption_reduction_p21` | 2727 | 3910 | 2868 | 9 合取逐条：A1/A2 = `vv_split_azim_alt_p21` 实例（`simpa` 走 `hperv`）；A3–A6 = 冻结/模类重写（`hfr` + `MOD_SHIFT_p21` + `periodic_mod`）；A9 = 四个邻点被冻结；A8 = `hPclaim`/`hQclaim`（WNWSHJT 支 + `sum3_azim_fan`，或 `azim_dominated_split_p21` 支），`epsilon_pair_p21` 合并；A7 = 平角 skolem 链（三分支：模类全异 → A3 恒等；`i≡p1` → 基角 `< π` 反证；另两支 → A5/A6 + A8 的 `≤ π` 半） |
| `WNWSHJT_ALT_p21` | 2682 | 3842 | 3293 | `w5cA3_continuousAt_azim`（LA14:2971，真证）+ `continuous_nbd_pos_p21` 两次（正性 / 上界）+ `min`；HOL 的 `azim_pos_iff_nz` 步被 `azim 0 w1 w2 w0 ≠ 0` 直接喂给连续桥吸收 |

HOL 原文核验：四件的 HOL 证明**均未直接调用** `MMs_minimize_tau_fun` / `LEMMA_4828966562`
（`grep -n` 于 `CUXVZOZ.hl` 区段 2417–3106 内无这两名；`azim_assumption_reduction` 内部只调
`WNWSHJT_ALT` / `sum3_azim_fan` / `azim_dominated_split` / `vv_split_azim_generic` / `MOD_SHIFT` /
`psort_inj` / `AZIM_COND_FOR_COPLANAR` / `PROPERTIES_GENERIC_LOCAL_FAN_ALT`）。

## 2. 新增的两个 private 助手（必要的源序适配）

`WNWSHJT_ALT_p21` 在文件中位于 `azim_assumption_reduction_p21` **之后**（2248 > 2192，原样保留、未搬动），
而 azim 的 A8 需要 WNWSHJT。故在 Section F 开头新增：

1. `private theorem add_mod_ne_p21 (a c k) (0 < c) (c < k) : (a + c) % k ≠ a % k`
   —— a/b/azim 共用的模 k 平移非退化事实（HOL 用 `MOD_EQ_MOD_SHIFT` + `MOD_LT` 现推）。
2. `private theorem w_nwshjt_p21`（陈述与公开件逐字相同）—— WNWSHJT 的私有副本；
   azim 消费它，公开件 `WNWSHJT_ALT_p21` 的 body 为 `exact w_nwshjt_p21 w0 w1 w2 f a b c hd h1 h2 h3 h4`。

两者均无 `sorry`、无新公理；探针标准三。

## 3. ⚠ 陈述弱化事实（给编排者/下游的勘误，未改陈述）

四件的 `∃ e1, 0 < e1 ∧ … = dist … → ∀ t, …` 在 Lean 里因优先级（`∧`:35 > `→`:25）解析为

```
∃ e1, (0 < e1 ∧ 等号前提) → 结论      -- 而不是 HOL 的  ∃e1. 0 < e1 ∧ (等号前提 ==> 结论)
```

即**弱于 HOL 陈述**（HOL 的 `∧` 在 `==>` 之前带显式括号）。本车道遵守"陈述逐字不动"，
**按原样陈述真证**（且用非空洞构造：先证强形式再 `fun hh => hb hh.2`），**没有**用 `e1 = -1` 之类
的空洞见证。但下游 `general_482_deformation_p21` 若需要"取出正的 ε 再用"就取不到 `0 < e1`，
届时须走 **SF 通道**修正括号（`docs/statement-fix-proposals.md`），不是本车道能动的。
azim 的 A7 同型（`∃ e0, (0<e0 ∧ 基角=π) → …`），A8 是强形式（`0<e1 ∧ ∀t, …`，正常）。

## 4. 验收自检（全部机器证据，见 `Evidence.md` 与 `logs/`）

| 项 | 结果 | 证据 |
|---|---|---|
| 岛编（开工 HEAD `cb3a7e23` 原样） | RC=0 / 0 err / **14** sorry-warn / 0 其它 warn；ole an md5 与仓库一致 `94446e5d…` | `logs/baseline_isle.log` |
| 岛编（收工 HEAD `4673518a` 原样） | RC=0 / 0 err / **13** sorry-warn / 0 其它 warn | `logs/base2_isle.log` |
| 岛编（合并后，基于 `4673518a`） | **RC=0 / 0 err / 9 sorry-warn / 0 其它 warn**（13−4=9） | `logs/merged_isle3.log` |
| 四件 `#print axioms`（新 olean `297f8311…`） | 全部 `[propext, Classical.choice, Quot.sound]` | `logs/probe_final21_final.log` |
| 负对照（仓库 HEAD olean `006e7bb9…`） | 四件全 `sorryAx` | `logs/probe_negative_control.log` |
| 已绿 kit 不回归 | `deformation_BBs_ALT_p21`/`tau3_azim_p21`/`BBs_inj_p21`/`vv_split_azim_alt_p21`/`azim_dominated_split_p21` 全标准三 | 同上 |
| 未碰的 sorried 下游 | `general_482_deformation_p21`/`MMs_minimize_tau_fun_p21` 仍 `sorryAx` | 同上 |
| 陈述/签名/docstring | 四件相对 base 逐字节 **IDENTICAL**（脚本比对） | `Evidence.md` §3 |
| 删除面 | 19 行 = 4×`sorry` + 15 行 DISCHARGES 注释；**零声明删除** | `patch.diff` |
| `git apply --check` | **PASS**（HEAD `4673518a`） | 收工实测 |
| patch 可复现 merged | base2 + `patch.diff` 的 md5 = `109ef91b…` = merged 文件（逐字节） | 收工实测 |
| 主仓 tracked 改动 | **0**（`git status --porcelain` 空） | 收工实测 |
| 禁用项 | 未跑 `lake build` / `auto_gate.sh` / 地图仪器；仅独立 `nice -n 19` lean 单文件 + 探针 | 本车道日志 |

## 5. 新 olean 纪律执行细节

`lake env lean` 拒绝仓库外源文件（"must be contained in root directory"），且 `LEAN_PATH` 直传
`lake env lean` 会被 lake 覆盖（假绿）。本车道做法：

1. **岛编**：直接调 toolchain 二进制
   `~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean -o <out>/Kepler/Text/LocalAuto21.olean`
   （cwd = `/tmp/cuxvzozF-w1`，`LEAN_PATH` = `lake env printenv LEAN_PATH` 的原样值）。
2. **探针**：新建 `shadow2/Kepler` = 仓库 `.lake/build/lib/lean/Kepler` 的 **hardlink 全量 shadow**
   （7240 个 olean），把 `shadow2/Kepler/Text/LocalAuto21.olean` **先 `rm` 再 copy** 成新编 olean，
   `LEAN_PATH="shadow2:<原 LEAN_PATH>"`。负对照证明 shadow 优先命中（去掉 shadow 即 sorryAx）。
3. 验收数字：新 olean md5 `297f8311dc134943af2738a05ab4ef11`；仓库 HEAD olean md5 `006e7bb9288abd800c7d6f30ddba9de7`。

## 6. 与工单的偏差 / 需要编排者注意

1. **HEAD 在飞期间移动**（`cb3a7e23` → `4673518a`）。已在收工前把合并重做到 `4673518a` 的 base
   并重跑全部验收；交付 `patch.diff` 相对 `4673518a`。
2. 工单的"基线 14"是开工 HEAD 的数；收工 HEAD 是 **13**（`deform_simplex_684_pent_p21` 已闭）。
   合并后 **9**；两套基线的减法都是恰 −4。
3. 文件头 FILE MAP 仍写 Section F "(sorry giants)"——为保持四件 docstring 逐字不动与最小 diff，
   **未改**；留给编排者一次性刷文档（建议随落库 commit 或在台账记一笔）。
4. 未改 HOL 引用行号：四件的 HOL **声明行**是 2417/2541/2682/2727；工单/台账里的
   4032/4063/3842/3910 是 `general_482_deformation` 内的**调用行**（同一文件，两套号都对）。

## 7. 预算自报

约 **75 次工具调用 / 2 小时 10 分墙钟**（限额 120 / 3h）。单件最大为 azim（新增 ~380 行 body），
未触发"单件 >450 行"或"3 轮结构性卡死"止损。

## 8. 交付物清单

- `patch.diff`（相对 HEAD `4673518a`；`git apply --check` PASS）
- `DELIVERY.md`（本文件）、`Evidence.md`
- `LocalAuto21.lean.base2`（base，md5 `fae264eb…`）、`LocalAuto21.lean.merged`（md5 `109ef91b…`）
- 探针源码：`ProbeA.lean`（a）、`ProbeB.lean`（b）、`ProbeZ2.lean`（WNWSHJT 助手 + azim）、`ProbeFinal21.lean`
- `logs/`：`baseline_isle.log`、`base2_isle.log`、`merged_isle3.log`、`probe_final21_final.log`、
  `probe_negative_control.log`、`probe_baseline.log`、`probe_az*.log`、`probe_wn.log`、`leanpath2.txt`
