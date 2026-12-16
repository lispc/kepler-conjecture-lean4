# DELIVERY — 车道 nli-b-toolchain

2026-10-23。基线 `aff2188a58577ca5c2336a0f8902f9a6a756314b`（BASE_COMMIT.txt）。
工作区 `/tmp/nli-b-toolchain/repo`（主仓零改动；工作区仅新增未跟踪产物 +
emit_rpn.py 2 行修复，见 §4）。

## 结论一览

| 项 | 结论 |
|---|---|
| 工具链复活 | **成功**。clang + Homebrew flint 3.6.0 编译 test_arb（rc=0 OK）与 bb_arb（现役 HEAD 版）；`flint/arb.h` 现代头，无需 shim |
| E2E 全链 | **打通**。TSKAJXY-delta_x4：sound 1 叶证书 → gen-11 发射 → lake build（8664 jobs）→ `#print axioms = [propext, Classical.choice, Quot.sound]` |
| rest 62 RQWUDDU | **BLOCKED（sound 口径不闭合）**。历史「46 叶 rc=0」已证伪：旧证书 0/46 叶通过精确复核 |
| rest 10 QITNPEAv2 | **BLOCKED**。历史「16 叶 rc=0」已证伪（0/16）；var_lt bug 修复后重发 case 重解，4M 仍 19 未闭 |
| 额外产出 | ① spbug2 假命中实证（旧证书系统性不健全）；② emit_rpn var_lt 反向 bug（农场级，7+ case 中招）；③ 两案卡死根因剖析 |

## 1. 工具链复活记录

```sh
clang -O2 pipeline/interval/test_arb.c -o /tmp/nli-b-toolchain/test_arb \
  -I/opt/homebrew/include -L/opt/homebrew/lib -lflint -lmpfr -lgmp -lm
clang -O2 -std=c99 -Wall -Wextra pipeline/interval/bb_arb.c -o /tmp/nli-b-toolchain/bb_arb \
  -I/opt/homebrew/include -L/opt/homebrew/lib -lflint -lmpfr -lgmp -lm
```

test_arb 输出原文（rc=0）：
```
pi  @53bit: 3.1415926535897931160 +/- 2.2204e-16
sqrt2@53bit: 1.4142135623730949234 +/- 2.2204e-16
OK: arb ball arithmetic verified at 53-bit precision
```

bb_arb 无参空跑：usage 正常（exit 3）。仅 2 条 clang 对 GCC `#pragma
-Wstringop-*` 的未知告警组提示（无害）。**bb_arb.c 用现代 `<flint/arb.h>`，
无需 shim**。

## 2. 两案复解记录（sound 路径，现役 HEAD 版求解器）

RQWUDDU（case `out/cases/RQWUDDU.json`，7 vars，main=dihY−19/25 + 2 eta disj）：

| 配置 | 预算 | 结果 |
|---|---|---|
| bare（默认 prec 64 阶梯→256） | 64k | rc=2，11 未闭 |
| `--tm` | 64k | rc=2，11 未闭（guard跨0 全灭→31,054 invalid） |
| `--ite-hull2` | 64k | rc=2，11 未闭 |
| `--ite-hull2 --tm-div2` | 64k | rc=2，11 未闭（div2 saved 93%） |
| `--ite-hull2 --tm-div2` | 4M | rc=2，**15 未闭**（TM closed 714,424） |
| bare prec=256 / 512 | 200k | rc=2，15 未闭 |
| bare（nli2 车道独立试） | 20M | rc=2，17 未闭 |
| 本车道 bare 复跑 | 20M | rc=2，**15 未闭**（`solve_RQWUDDU_20M.log`） |

QITNPEAv2（7 vars，7 路析取，main/disj2 含 atn2/sqrt/abs 巢）：

| 配置 | 预算 | 结果 |
|---|---|---|
| `--ite-hull2 --tm-div2`（在库 10-16 bug 版 case） | 4M | rc=2，19 未闭 |
| 同上（**var_lt 修复版 regen case**） | 4M | rc=2，19 未闭（var_lt 支大幅省 TM：att 36k vs 132k） |
| plain（nli2，bug 版） | 4M | rc=2，19 未闭 |
| 修复版 plain | 20M | 见 §6 回填 |

卡死根因（精确有理复核，`solve_RQWUDDU_p512.log` 15 未闭叶逐个验）：残叶全在
**主目标曲面与 disj 曲面的切界层**（盒深仅 1–3 层，disj 精确区间真跨 0——
不是 Arb 紧度、不是精度阶梯，是 7 维双曲面边界胞的组合爆炸）。此类案需数学
预处理（prep 剖分 / 单调性论证——HOL doc 本身注明 "We may use monotonicity
so that rad2 is exactly 2"）而非纯二分。

## 3. 历史证书证伪（spbug2 假命中，本车道核心确证）

- 9-08 批次 v2 的 rc=0 记录（`bbarb_results2.txt:136/142`：16 叶/46 叶）由
  **旧版 bb_arb.c** 产生。取 3bc84f03 时点源码重编（同 FLINT 3.6.0）：
  RQWUDDU 0.7s rc=0 恰好 46 叶 91 节点复现 ⇒ 差异在源码层，非 FLINT 版本。
- 根因：2026-09-20 W6 修复的「spbug2 栈污染伪影」（diff 见快照 `oldnew.diff`）。
  旧代码 disj 判据读 `stk[0]`，而主 prog ite STRADDLE 早退时 sp>0、disj 结果
  落 `stk[sp]`，`stk[0]` 残留主 prog 中间栈顶（本案恒为 2/π 球 > 0）⇒
  **任意盒假命中 disj**。
- 精确有理区间复核（Fraction + 整数开方，快照 `RQWUDDU_historic.cert.json`/
  `QITNPEAv2_historic.cert.json`）：
  - RQWUDDU 历史证书 46 叶全 hit=disj:0/1：**0/46 通过**；
  - QITNPEAv2 历史证书 16 叶全 hit=disj:0：**0/16 通过**。
- 推论：① 这两张历史证书**从来不能通过 Lean 内核 decide 复验**（发射器逐叶
  重放命中支），「证书丢失」反而是幸事；② **所有 2026-09-20 前旧二进制产的
  带析取证书都要按不可信处理**（nli2 重做 rest 1 6096597438b 与此互证）；
  ③ nli2 的「stale-record 雷区」注记成立且根因更深一层。

## 4. emit_rpn.py var_lt 反向 bug（农场级新雷区）

- `orient_cmp("<",a,b)` 返回 `sub(b,a)`（main 路径语义正确）；var_lt 提取
  `"<"` 分支 append `(expr[1],expr[2])=(b,a)`，与 `">"` 分支（append
  `(expr[2],expr[1)`，正确）相反 ⇒ `<` 方向裸变量析取项被**反向编码**。
- 实证：bank/HOL `y2<y3 ∨ y2<y5 ∨ y2<y6` ↔ 在库 case `[[3,2],[5,2],[6,2]]`
  （=y3<y2/y5<y2/y6<y2）；2 行修复后重发 `[[2,3],[2,5],[2,6]]`，其余
  **逐字节相同**（prog/box/disj progs 全同）⇒ 定位唯一、修复无副作用。
- 后果：① bug 版证书的 var_lt 支与 bank 语义相反，**粘合在 var_lt 支断裂**
  （叶证 y3<y2 推不出 bank 的 y2<y3）；② y2<y3 区域内部永远无法经 var_lt
  闭合（解析了 QITNPEAv2 的 19 叶卡死的相当部分）。
- 在库中招 case（带 var_lt 全列）：`QITNPEAv2_4003532128`、`TSKAJXY-IYOUOBF
  sym`、`TSKAJXY-RIBCYXU sym`、`TSKAJXY-WKGUESB sym`、`1611600345x`、
  `2608321088x`、`5691615370`、`8673686234`——凡 bank 有 `<` 向裸变量析取项者
  需重发 case + 重解。
- 修复补丁：快照 `varlt-fix/emit_rpn_varlt_fix.patch`（工作区已修，主仓未动；
  建议单独落库并全量重发 var_lt case）。

## 5. E2E 探路验证（两案无证书，用 1 叶案打通）

`TSKAJXY-delta_x4`（纯多项式）：HEAD 版 bb_arb 裸区间 rc=0 **1 叶**
（exact 复核 main ∈ [58.90, 66.57] > 0）→ `emit_lean.py`（gen-11 默认
`decide + kernel`）单模块 `CTSKAJXYDeltax4.lean` → `lake build`（锁内，
8664 jobs，27s）→ 探针原文：

```
info: Kepler/Interval/Cases/CTSKAJXYDeltax4.lean:43:0: 'Kepler.Interval.Cases.CTSKAJXYDeltax4_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8664 jobs).
```

标准三，零 sorryAx。**农场四段全链在本机可用。**

## 6. 20M 收尾数据

- RQWUDDU bare 20M：**rc=2，15 未闭**（与本机 4M hull2+div2 的 15 一致、与
  nli2 plain 20M 的 17 同量级——残叶平台期，切界层结论坐落）。
- QITNPEAv2（修复版）bare 20M：跑 ~35 min CPU 未完被环境终止（该案 24,692 ops
  逐节点求值代价高），无结果记录；4M 口径（hull2+div2 两版 case 均 19 未闭）
  足以定 BLOCKED。日志 `solve_QITNPEAv2_fixvarlt_20M.log`（空，缓冲未刷）。

## 7. 对 nli 农场 17 条重发射 + 18 条硬解的可复用性

- **编译配方直接复用**（§1 两条 clang 命令，Homebrew flint 3.6.0 单库）；
  G4 的 `pipeline/tools` 用户态三件套不再必需。
- **纯多项式/无 disj 案**（TSKAJXY 系、19xxx 系 prep 案等）：全链现成，
  即到即解即发射。
- **带 atan/sqrt/ite/disj 的案**：走 rest 1 N2 先例（hybrid case + CertGD/
  BBTreeGD），本车道 APPLY-DRAFT 已给两案的分支对齐表与桥引理清单。
- **必做前置**：① 旧证书全部按 §3 处理（9-20 前的一律重验/重解）；
  ② var_lt bug 按落库修复 + 重发（§4 清单）；③ 切界型硬案（本两案、
  MKFKQWU、BIXPCGW 族）纯二分无望，需 prep 剖分或单调性私件通道。

## 8. 阻塞点

1. 两案闭合需要数学预处理通道（prep 剖分 / 单调性），超出本车道「复活+重解」
   边界——建议发 prep 车道（`cases_prep` 管线现成）或单调性私件车道。
2. emit_rpn var_lt 修复需单独落库决策（补丁已备）；落库前所有 `<` var 析取
   case 的重发射都应暂缓。
3. （无阻塞本车道交付的其它事项；lake 锁一次未排队，锁协议正常。）

## 交付物清单（本目录）

- `PROGRESS.md`、`BASE_COMMIT.txt`、本文件、`APPLY-DRAFT.md`
- 工具链复活：本文 §1（快照 `solve_RQWUDDU_old.log` 等运行记录在 e2e_probe/）
- 两案 sound 复解日志：`e2e_probe/solve_*_4M.log`、`solve_RQWUDDU_p{256,512}.log`
- 历史证书 + 证伪证据：`RQWUDDU_historic.cert.json`、`QITNPEAv2_historic.cert.json`
- E2E 探针：`e2e_probe/`（模块源、cert、构建+探针输出原文）
- var_lt bug：`varlt-fix/`（修复 patch、重发 case、对照 diff）
- spbug2 证据：`oldnew.diff`（旧→新 bb_arb.c 完整 diff）、`solve_RQWUDDU_old.log`
  （旧版 46 叶复现）
- `APPLY.md`：**不适用**（两案无证书可落库；唯一绿件 CTSKAJXYDeltax4 是探路
  私件，建议不落库，留作工具链自检样例）。若后续两案闭合，按 APPLY-DRAFT §5
  执行。
