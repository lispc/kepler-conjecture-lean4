# SF-85 DELIVERY — sf85-draft-w1（2026-10-29）

立案包：LA1 `WKEIDFT_concl`（HEAD :2286）corpus guard 四组恢复（判 A，陈述为假 → 修后为 corpus `WKEIDFT.hl:793` 形）。详情见 `PROPOSAL-85.md`。

## ① 改动面（三文件，一 patch）

- **LA1**（`lean/Kepler/Text/LocalAuto1.lean` :2285-2297 带内，1 hunk）：`WKEIDFT_concl` 陈述加回四组 guard（`scsDiag s.k p q`、`scsDiag s.k p' q'`、`3 < s.k`、`(∀ i, s.b i i = b1)`）+ 新增 `(b1 : ℝ)` binder（入 ℝ 组，corpus 里 `b1` 为自由变量）；docstring 改为 corpus 出处 + FIDELITY 注；体保持 `sorry`。
- **LA20**（2 hunks）：①纯增三件 guard 供给（`diag6_add2_p20`/`diag6_add3_p20`/`b_diag_6I1_p20`，插在 `EQ_DIAG_STAB_6I1_02` docstring 之前，真证零 sorry）；②两消费体 `EQ_DIAG_STAB_6I1_02`（:1311）/`EQ_DIAG_STAB_6I1_03`（:1326）的 `have h := WKEIDFT_concl …` 行槽延长（`b1 := scs6I1.b 0 0` + 三 guard 实参 + 尾补 b1 假设）。既有行零删除（`have` 行为槽延长；:1304-1308/:1319-1322 两 docstring 未动）。**任务书只点名 02；03 为全树 grep 复核补充发现，不补则 LA20 修后不编译。**
- **LA24**（2 hunks）：`WKEIDFT_concl_p24`（:141-155）陈述同步同形，`:= WKEIDFT_concl` 纯委托保持；:141 docstring 与 :9-13 头注（「light appendix variant / no b1」修后不实）同步改写。
- `sorry` 计数修前后不变：LA1 88 / LA20 11 / LA24 58。主仓 tracked 零改动（本车道全部工件在 `$S/sf85-draft-w1/` 与 /tmp）。

## ② 机检账（原始记录 `/tmp/sf85-w1/checklog.txt`；全部 `LEAN_PATH` + `nice -n 19` 单进程串行，禁 lake、不触 `.lake/`）

| 步 | 文件 | 形式 | 结果 |
|---|---|---|---|
| probe | `probe-guard-supply.lean`（`$S/sf85-draft-w1/`） | 新形 `axiom` 镜像 + LA20 两消费体逐字重放 + 三供给件 | **exit 0** |
| STEP1 | LA1 全文件 + `#check @Kepler.Text.WKEIDFT_concl` | 直译 | **exit 0**（7.7s），打出四 guard + `(∀ i, s.b i i = b1)` 新形 |
| STEP3m | LA20 全文件 + `#check @Kepler.Text.EQ_DIAG_STAB_6I1_02` | 直译（见④技术注） | **exit 0**（17.0s，0 error） |
| STEP4m | LA24 全文件 + `#check @Kepler.Text.WKEIDFT_concl_p24` | 直译（同上） | **exit 0**（260.7s，0 error），打出 `∀ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ), …` |
| sorry | 三文件 `grep -c sorry` | 修前/修后 | 88/11/58 = 88/11/58 |
| apply | scratch 仓 `git apply --check` | HEAD `e77006da` | **PASS** |
| apply | 同上重跑 | HEAD `09c68883`（wkeidft-w3 入档 docs-only 提交，三目标文件两 HEAD 间逐字节相同，`cmp` 实测） | **PASS** |
| apply | 同上，LA24 换 `/tmp/LA24_stack6.lean`（叠加样本） | HEAD + stack6 | **PASS** |

## ③ patch

`$S/sf85-draft-w1/85-wkeidft-guards.patch`（5 hunk，+43/−13；规范化 `diff -u`，头部无时间戳）。落库归档名：`docs/statement-fix-proposals-patches/85-wkeidft-guards.patch`（由编排者复制）。

## ④ 三条 STATEMENT-FIX 闸命令草案（编排者执行；车道不跑闸）

```bash
# 闸 1（LA1 为 $FILE）
GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/85-wkeidft-guards.patch SF_ITEM=85 LANE_FILES=Kepler/Text/LocalAuto20.lean,Kepler/Text/LocalAuto24.lean THM=WKEIDFT_concl lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto1.lean WKEIDFT_concl
# 闸 2（LA20 为 $FILE）
GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/85-wkeidft-guards.patch SF_ITEM=85 LANE_FILES=Kepler/Text/LocalAuto1.lean,Kepler/Text/LocalAuto24.lean THM=EQ_DIAG_STAB_6I1_02 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto20.lean EQ_DIAG_STAB_6I1_02
# 闸 3（LA24 为 $FILE）
GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/85-wkeidft-guards.patch SF_ITEM=85 LANE_FILES=Kepler/Text/LocalAuto1.lean,Kepler/Text/LocalAuto20.lean THM=WKEIDFT_concl_p24 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean WKEIDFT_concl_p24
```

前置与注意：
- **SF_ITEM=85 grep 前置**：闸 2-SF 块要求 `sed -n "/^## 85\./,/^### /p" docs/statement-fix-proposals.md` 含 `(a) HOL`——须先把本提案（含 `(a) HOL 裁决` 节）并入 proposals 正本、patch 落位归档目录，闸才可能过。草案态跑闸必失败（预期 fail "item 85 lacks (a) HOL citation"）。
- 闸须在 patch apply 之后的树上跑（工作 diff ≡ patch 多重集）；三次闸各自以一文件为 `$FILE`、其余两个入 `LANE_FILES`。
- LA20/LA24 的 `#check` 目标名（`EQ_DIAG_STAB_6I1_02`/`WKEIDFT_concl_p24`）是已证/委托件，闸 rule 5 公理面 = 标准三（+`sorryAx` 白名单，:593-604 实装）。
- **跨文件直译技术注**（供复核复跑）：修后 LA20/LA24 的全文件直译需新 LA1 olean，而 Lake 构建不可动。做法：`M=/tmp/sf85-mirror`，`cp -cR <LEAN_PATH 首项>/. M/`（APFS clonefile，COW），其余 LEAN_PATH 各包目录顶层项 symlink 进 `M/`，再以修后 LA1 源 `lean -o M/Kepler/Text/LocalAuto1.olean` 覆盖镜像内该一件，然后 `LEAN_PATH=$M`（**单根**）跑目标文件。前置 override/多根混排不可行——实测任一搜索根含 `Kepler/` 目录即对整个 `Kepler.*` 命名空间权威且不回退（`object file '<root>/Kepler/Geom/Aff.olean' … does not exist`）；拼接单文件亦不可行（传递 import 带回模块版 LA1 ⇒ 全量重名）。两失败形态均在 checklog 有档。

## ⑤ 风险与残余

- LA20 已证体改动由 STATEMENT-FIX 多重集比对兜底（工作 diff 必须与 patch 逐行一致）；两文件判例 SF-78/79。
- LA24 叠加 apply-check 以 stack6 一处为样本（任务书口径：:141-155 区无 kit 触碰，实测天然成立）。
- 机检中间产物在 /tmp（`/tmp/sf85-w1/`、`/tmp/sf85-mirror/`、`/tmp/sf85-apply*/`、`/tmp/LA24_stack6.lean` 为既存他车道件未动）；A2 构建锁/driver/watch 进程零触碰；主仓唯一 untracked 仍为 `lean/Kepler/A2QITNPEAGlue.lean`。
- 诚实口径：LA24 直译耗时 260.7s（四文件 import + XWITCCN 装配带，显著慢于 LA20 的 17s）；三处 `#check` 输出原文均存 checklog。
