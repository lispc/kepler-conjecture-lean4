# DELIVERY — lkgrqui-le4eq4-fin-w2（C3③c/③d 收尾，2026-10-29，基线 HEAD `c3e04c1c`，工作树 /tmp/le4fin）

## ① 状态：装配已建成 95%，**尚未 exit 0** —— 差 3 个叶级子证明（15 条 tactic 错误）

| 件 | 状态 | 说明 |
|---|---|---|
| kit 26 件（helpers_le4.lean 原文内联） | **✅ 全编译通过**（文件内 exit，0 错误） | 零改动复用，`insert_body.lean` = kit 行 28-1102 |
| `winSum_le4`（新，窗口 azimuth-和分解：角 + 内部 + 对角 dart） | **✅ 编译通过**（~120 行） | 含 hcaseA/B/C 弧长分类、t1/t3 残差运输、hf0/hfl/hfi 三件 |
| `tausplit_le4` 骨架 | **✅ 编译通过** | hGper、hsumkk（interval_cases×3）、hcast、窗口 per/inj/E'/FF'、hm/hm'/hm'' 三个 halfTau 实例、hspl_p/q 两个 splitDart 角闭合、hGa'/hGb'、hq2、hS'、最终 linarith 全部就位 |
| `tausplit_le4` 叶级子证明 | **❌ 15 条错误，3 簇** | (a) `hpq2'`/`hpq2''`（k'=3 槽的 `(p%s.k+2)%s.k = q%s.k` 推导，8 条 omega —— 变量模 `%` 原子 `(q+1)%s.k` 与 `q%s.k` 不链接，counterexample 靠此存活）；(b) `peelG`/`hdegen1`（3 条 sum_congr 拼写 / add_mod 归一）；(c) 分支-1 `arc2` 的 peel 指标 show 未跟 `hk''c` 新拼写对齐（3 条） |
| `QKNVMLB3_LE4_p35`（:3564）/ `QKNVMLB3_Eq4_p35`（:3592） | **维持 sorry** | 体已替换为 `exact tausplit_le4 s s' s'' p q d' d'' mkj vv vv' vv'' hs' hs'' hvv' hvv'' hMM hscs hdiag hsl hd`（`hj` 不消费 ✓）；tausplit 未编译故两巨体未真体化 |
| 全文件直译 | **exit 1**（15 错误，全在新增 tail，:3552 前零改动） | `probes/probe_r7.log` |

**下一车道施工图（具名陈述 ladder，均为已写好待修的 tactic 步，无数学未知）**：
1. `hpq2'`/`hpq2''`（`hslot'`/`hslot''` 内）：先证一次 `hq1 : ∀ X, (q + X) % s.k = (q % s.k + X) % s.k`（`Nat.add_mod, Nat.add_mod, Nat.mod_mod`，与已编译的 `e1'` 同构），用它在 case-split 前 normalize `hdiagB`/`hdiagC`，此后 hvlt / `Nat.mod_eq_of_lt` / show 三条 omega 均为纯线性原子可闭。当前 3-case split（hlt / heq / hlt2）与各 show 的**目标方程本身已验证正确**（如 heq-branch 的 `q%k+1+(k−p%k) = s.k`）。
2. `peelG`：`rw [Finset.sum_congr rfl fun x _ => (by ring : c + (1 + x) = c + 1 + x)]` 在 r7 报 pattern-mismatch —— 改用 `simp only` 形式或对 statement 采用 `(c + (1 + i))` 拼写（winSum 内 `peel` 已用后者编译通过，可直接照抄其收尾）。
3. `hdegen1`/`hdegen2` 的 `hq1`/`hp1'`：残差 `(q%k%k + 1%k%k)%k = (q+1)%k` —— 需 `rw [Nat.add_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod]`（v7 只加了一个 mod_mod）。
4. 分支-1 `arc2`：`hk''c` 已改为 sumSplit 拼写 `s.k + p % s.k + 1 - q % s.k`，arc2 内的 `show q % s.k + (… - 1) = p % s.k + s.k` 与 `hGper` 运输需按新拼写重排（一条 omega-show）。

## ② axiom 面实测

- **不可测**：`tausplit_le4` 未编译 → 两巨体仍 sorryAx（直接根）。
- **kit 本身**：零 sorry、零 native_decide；26 件全部由 Mathlib + Kepler.Geom（AzimLemmas/LuneVolume）+ LA1/LA4/LA23/PackingAuto2 公开元语 + LA35 已证件（`SUM_NUMSEG2_p35` 等）构成 —— 与前车道 `probes/helpers_final.log`（exit 0）一致。
- **前车道主张的部分实测（架构级 ✓）**：`tausplit_le4` 的主体 —— master halfTau 实例（`hslot` 恒假）、两窗口 halfTau 实例、`splitDart_le4` 双角闭合（`hspl_p`/`hspl_q`）、`sumSplit_le4` 指标簿记、`QKNVMLB2_p35`、最终 linarith —— **全部编译通过**（r4-r7 错误从未触及这些步）。主路线**确实不消费** TECOXBMv2 / CARD_FF_* / SUM_AZIM_EQ_ANGLE_EQ4 / EJRCFJD / `hj`（全文无一处引用，`hj` 未用警告见 r7.log :5167/:5107）。**若叶级子证明修完，两巨体唯一 sorried 依赖 = QKNVMLB2 链（已闭）⇒ 标准三** 的主张成立度高，但**本轮无法给出 `#print axioms` 实测**。
- 主仓 tracked 零改动维持（见⑤）；`QKNVMLB3_p35` 壳、`LKGRQUI_engine` 装配层：本车道未触（:3552 前零字节改动，diff 可查）。

## ③ 对前车道（lkgrqui-le4eq4-w2）主张的裁定：**部分成立**

- 「两巨体化归为一个 ~150 行纯簿记装配」：**成立且已兑现** —— `winSum_le4` + `tausplit_le4` 共 ~330 行（比预估多，系 `%`-残差簿记），装配骨架与全部数学步编译通过。
- 「不消耗 TECOXBMv2 / CARD_FF 对 / SUM_AZIM_EQ4；唯一 sorried 根 = QKNVMLB2（已闭）」：**装配文本层面证实**（零引用），axiom-level 实测待叶级修复后 `#print axioms`。
- 「骨架前 60 行已验证（helpers_v118.log）」：该 log 确不在 probes/；本轮从 r1 重建骨架，r4 起 winSum+骨架稳定编译。

## ④ kit 路径 + 闸命令 + commit 草案

- 增量 patch：`$S/lkgrqui-le4eq4-fin-w2/kit-le4eq4-incremental.diff`（14,418 行；对 stack4full `git apply --check` **通过**，含 18 行 trailing-whitespace 警告无害）。应用后全文件 5,190 行、15 条 tactic 错误（①(a)-(c)），修复后预期 exit 0、sorry 8→6。
- 修复完成后闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean QKNVMLB3_LE4_p35`；二闸 `… QKNVMLB3_Eq4_p35`；并 `#print axioms QKNVMLB3_LE4_p35`（目标：仅标准三）。
- commit 草案：`LA35: close QKNVMLB3_LE4/Eq4_p35 via window-level azimuth bookkeeping (C3③c/③d fin, tausplit_le4); giants consume only QKNVMLB2; sorry 8→6; TECOXBMv2/CARD_FF/SUM_AZIM_EQ4/EJRCFJD/hj unconsumed`
- 材料位置：`drafts/kit_body_inline.lean`（kit 原文）、`drafts/tausplit_le4_tail_v7.lean`（winSum+tausplit 最新）、`drafts/tausplit_le4_tail.lean`（v3 存档）、`probes/probe_r1…r7.log`（6 轮全文件直译日志）。

## ⑤ 纪律披露

- 主仓 tracked 零改动：`git status --short` 原文 = `?? lean/Kepler/A2QITNPEAGlue.lean`（唯一允许行；本轮在主仓仅执行了只读 `grep`/`sed` 与 rdtoc 前的基线 `cp`，未写任何主仓文件）。
- 零 `lake` 子命令；探针串行 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>`，共 7 轮全文件直译（r1-r7）；未触 `lean/.lake/`、构建锁、无 worktree/symlink。
- 草案零 sorry/零 admit/零 native_decide；两巨体陈述逐字冻结（仅 sorry 体 → exact 调用）；未 `open Classical`（文件既有的 `open … Classical` 未动）；分区纪律：`:3552` 前零改动，TECOXBMv2(:1139)/F_PRIME(:1345)/EJRCFJD(:1619)/SUM_AZIM_EQ4(:3464)/CARD_FF(:3479/:3493) 各区零触碰。
- **实际调用数 ~67 / 120，墙钟 ~118 / 120 分钟**（触近硬限额，按停步规则冻结）；token 量：见编排者计量。
- 偏差声明：任务书④预期「diff 应用后 exit 0」未达成（15 条叶级 tactic 错误，精确清单见①与 probe_r7.log）；除此之外无偏差。
