# DELIVERY — nli-triage-w1（2026-11-15，HEAD `320e4cbf`）

## 0. 一句话

54+1 债全部对账完毕（61/59/60/55/54 口径逐条闭合）；**闭环 1 条真债**
（`nliPackIneqDefA`，纯接线，零新增公理，`#print axioms` = 标准三，锥内 sorry 54→53）；
产出完整战役图 + 陈述审计（**0 条假陈述**，3 条锥外影子债被定量钉死）+ 3 个 pick 与 5 个
「看似便宜、实测筛掉」的否定结论。

## 1. 交付物清单（全部在 `~/c17_backup/lane_snapshots/nli-triage-w1/`）

| 文件 | 内容 |
|---|---|
| `NLI_MAP.md` | 54+1 逐条战役图：声明/行号/bank/HOL 行/盒形/析取支/已有资产/min rad2/主支余量/路线/下一步；§0 61→54 对账 |
| `AUDIT.md` | A-0 空盒、A-1 VACUOUS 定量、A-2 rad2 路线否定、A-3 SUSPECT（getter 覆盖）、A-4 SUSPECT（m 槽符号）、A-5..A-7 SAFE、A-8 汇总 |
| `PICKS.md` | PICK-1（已闭环）/ PICK-2（下一个 MATH）/ PICK-3（SUSPECT 清零）+ X-1..X-5 筛掉理由（含数值） |
| `Evidence.md` | 本单全部机器证据（命令 + 原样输出） |
| `STATUS.md` | 相进度与耗时 |
| `patch.diff` | `lean/Kepler/Assembly.lean` +14/−2（1 import + 1 body + 记账注释），md5 `059731d3a2eadfca59c56914ce390457` |
| `b/` | 基线快照：`Assembly.lean.320e4cbf`、`hf-proof-map.md`、`e2e-reachability-map.tsv`、`priority-queue.md` |
| `logs/` | 探针 3 个 `.lean` + 3 个 `.log`、数值评测器 10 个 `.py` + 输出（`boxcheck.txt`、`listoverlap.txt`、`probe2.log`） |
| `probe/` | 工作区探针副本（同 `logs/`） |

## 2. 闭环件：`nliPackIneqDefA`（锥内 sorry 54 → 53）

**债点**：`lean/Kepler/Assembly.lean:1968`（patch 后 `:1969`）
`theorem nliPackIneqDefA : PackIneqDefA := sorry`

**展开链**：`PackIneqDefA`（`Assembly:310`）`= Kepler.Text.packIneqDefAP22`（`PackingAuto22:406`）
`= UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank`。

**三个合取项的组件全部在库真证**：

| 合取项 | 组件（= 它的两个/一个合取） | 出处 |
|---|---|---|
| `UKBRPFE_bank` | `bank_6096597438b` ∧ `bank_6096597438a` | `Assembly.nliRest6096597438b`(:1150) / `nliRest6096597438a`(:1218)，手写 `sin/cos 0.797` + `two_atan` 桥 |
| `WAZLDCD_bank` | 单条 | `Kepler.Text.packIneqAWAZLDCD`（`PackingAuto22PackIneqA:190`）← `Interval.Cases.C8055810915`（85 叶 bb_arb 证书） |
| `BIEFJHU_bank` | `bank_1965189142a` ∧ `bank_1965189142x34` | `Assembly.nliRest1965189142a`(:1236 = `packIneqABIEFJHUa` ← `C1965189142aHull` 184 叶 TM/hull) / `nliRest1965189142x34`(:1244) |

**改法（陈述逐字未动）**：
```lean
theorem nliPackIneqDefA : PackIneqDefA :=
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Text.packIneqAWAZLDCD,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩
```
+ `import Kepler.Text.PackingAuto22PackIneqA`（必需：负探针 `ProbeNoImport.lean` 实测
`Unknown identifier Kepler.Text.packIneqAWAZLDCD`）。

**验证**（不重编 Assembly，只加载 olean）：
```
$ nice -n 19 lake env lean probe/ProbePackIneqDefA.lean        → RC=0（零 error/warning）
$ nice -n 19 lake env lean probe/ProbePackIneqDefA_ax.lean     → RC=0
  probe_nliPackIneqDefA / nliRest6096597438b / nliRest6096597438a /
  packIneqAWAZLDCD / nliRest1965189142a / nliRest1965189142x34
  ⇒ 全部 [propext, Classical.choice, Quot.sound]
$ git apply --check patch.diff（主仓）                          → OK
```

## 3. 编排者闸（请按 §4 岛协议与单 lean 纪律执行）

1. `cd lean && git apply ~/c17_backup/lane_snapshots/nli-triage-w1/patch.diff`
2. **Assembly 不能裸 `lake build`**（AGENTS §4）。按岛协议：
   `lean -o /tmp/nli-gate/Kepler/Assembly.olean lean/Kepler/Assembly.lean`（单进程、`nice -n 19`、
   起前 `pgrep -x lean | wc -l` = 0、`vm_stat` free ≥ 200k pages 软提醒、跑前后过 `orch_guard.sh`），
   然后探针 `import Kepler.Assembly` + `#print axioms Kepler.Assembly.nliPackIneqDefA`
   （**编排者亲跑，不许转述本车道输出**）。
3. 根面重算：`#print axioms Kepler.the_kepler_conjecture_e2e` 应从「585 + 标准三 + sorryAx」
   变为**少一条 sorryAx 来源**（预期 54 条 nli 变 53；`sorryAx` 的面不会消失，但债表少一件）。
4. 若闸 PASS：`git commit` 一笔（message 写清：Assembly.lean +14/−2，`nliPackIneqDefA` 接线，
   三来源 commit 关系），并按 §5 对表 `docs/priority-queue.md` §1/§8。

**风险登记（务必先看）**：
- patch 含 **1 行 import**。若闸口径只收「零 import / 纯 body diff」，本件判 `NEEDS-IMPORT`
  （见 PICKS.md PICK-1 末段）；没有这条 import 就覆盖不了 `WAZLDCD_bank`。
- 探针等价性：探针在 `namespace Kepler.Assembly` 下、`open Kepler.Text`、用 Assembly olean 的
  `nliRest*` 常量装配，与 patch 后的真实上下文**逐字相同**（唯一差别是探针没有把 import 加进
  Assembly 自己的头）。理论上仍有极小的「新增 import 引起名字冲突」风险；
  实测 `PackingAuto22PackIneqA` 的辅助名全部 `pka` 前缀、且 Assembly 已 import 其兄弟模块
  `PackingAuto22PackIneqBiefjhu`（经 `PackIneqBiefjhuClose`），冲突概率极低。

## 4. 路线分布（54 条，逐条单标签；详表见 NLI_MAP §7）

| 路线 | 条数 | 明细 |
|---|---|---|
| `WIRE` | **1** | `nliPackIneqDefA`（**本单已闭环**） |
| `MATH` | **5** | `nliCell3QZECFICwt0corner`、`nliCell3QZECFICwt0sqrt8`、`nliTskIYOUOBFsharpv2`、`nliRestRQWUDDU`、`nliRestQITNPEA4003532128a` |
| `MATH-FARM` | **13** | `FHBVYXZa`、`FHBVYXZv2a`、`QITNPEA5400790175a` + `ZTGIJCF4` **10 条** |
| `FARM-CERT` | **1** | `nliTskXLLIPLS`（6,512 叶，已过 5,012，差 ~1,500） |
| `FARM` | **34** | cell3 3（`wt0`/`wt1`/`wt2A`）+ tsk 3（`IYOUOBFsym`/`RIBCYXUsym`/`WKGUESBsym`）+ IneqDef 4（`Ox3q1h`/`MainNonlinearTerminalV11`/`LpIneqs`/`KcblrqcIneqDef`）+ rest 24（详 NLI_MAP §7） |
| `LP` | **1** | hLP（43,078 叶；本单不触碰） |
| 合计 | **54** | ✓ |

**但「便宜」只剩 PICK-2 一条**：5 条 `MATH` 里 4 条经本单数值筛查被降级
（`h2d` sharp corner、`RQWUDDU` 双支贴边余量 4.7e−3、`wt0sqrt8`/`wt0corner` 需数百行单调拼接），
详见 PICKS.md X-1/X-2/X-4。

## 5. 审计发现（详 AUDIT.md）

1. **0 条假陈述 / 0 条空盒**（15 个代表盒逐槽核 + 54 条析取支逐条核）。**没有 ht4nn 式陷阱。**
2. **3 条锥外影子债（VACUOUS）**：`nliOx3q1hIds`(230/230)、`nliPackIneqDefAIds`(5/5)、
   `nliMainNonlinearTerminalV11Ids`(**100/109**)——落 `lpIneqProp` 的 `certLookupDomain → True` 支。
   **必须从「nli 接线主波」的工单里剔除**，否则整波会假绿。
   `nliLpIneqsIds`(127/127) 与 `nliKcblrqcIneqDefIds`(28/28) 是**真债**（走 LP 真表），别一起除名。
3. **SUSPECT-1**：`main_nonlinear_terminal_v11` 的 `get_main_nonlinear` 有 `| _ => True` 回落，
   109 条清单 vs 108 显式分支——需一次对表（30 min 级，PICK-3）。
4. **SUSPECT-2**：`ZTGIJCF4` 模板的 `m` 槽乘子 `betaBumpLb = -0.005`（负），16 实例中只有
   `(0,1,0,0)`（**锥内** `nliRestZTGIJCF4_0_1_0_0`）m=1；HOL `:450-452` 的变更史点名该实例上
   `beta_bump_lb` 形态「false」并换成 `beta_bump_force_y`。**数值实测该陈述仍为真**
   （扣 0.005 后主支余量 min **+0.0274**）⇒ 不 BLOCKED，但比 HOL 后续版本严格强 0.005，
   建议走 SF 通道记档（**证书必须按 Lean 现状发射**，不能借用按 `force_y` 发射的 HOL 证书）。
5. **rad2 便宜路线已用尽**（A-2）：39 条 rest 债里带 rad2 析取支的全部失效
   （min rad2 1.674–1.944 < 2；带 `<2` 支的 max 2.463–2.783 > 2）。只有已证的 6 个 ZTGIJCF4
   实例满足 ≥ 2 —— 且正因已证而不在锥内。

## 6. 给编排者的建议（按性价比排序）

1. **立刻落 `nliPackIneqDefA`**（本 patch）。收益确定、风险只在 1 行 import。
2. **立刻做 PICK-3**（`main_nonlinear_terminal_v11` 的 109 条清单 vs getter 对表）：30 分钟，
   把一条 SUSPECT 变 SAFE 或抓出一处假绿。
3. **修正「nli 28+127 接线主波」的工单口径**：剔除 3 条影子 `*Ids`，避免整波假绿；
   `nliLpIneqsIds`/`nliKcblrqcIneqDefIds` 与 `nliLpIneqs` 是**同一批 127 条**，不要重复计数。
4. **排 PICK-2**（`nliRestQITNPEA4003532128a`，纯代数 3 变量；骨架与数值余量已给）。
   若它成功，说明「rest 组里纯代数的那几条」有戏；否则 rest 组一律按 FARM 排产。
5. **不要再试** `RQWUDDU`（dih 支极端贴边，余量 0.0047）、`IYOUOBFsharpv2` 的 `h2d`
   （sharp corner + 2 维非单调）、`GTGIJCF4` 的 rad2 支（已用尽）、
   `GCKBQEA` 常数加大（真 min 0.60642，0.606 的证明是紧的）。
6. `nliTskXLLIPLS` 差 1,500 叶：若 `tmparams-w1` 的外部复刻直产能把单叶成本降到 26 s 量级，
   它可能重新变成 `SMALL-CERT`（1,500 × 26 s ≈ 11 CPU·h），值得与 `tmparams-w1` 联动评估。

## 7. UNRESOLVED（明确未做，不编）

1. **`main_nonlinear_terminal_v11` 的清单/分支覆盖性**未逐字符串对表（只数了 108 vs 109）——PICK-3。
2. **`nliKcblrqcIneqDef`（硬形态）**的 4 个合取只做了定性阅读（第 3 合取「6 个 r>0 node-type 数值矛盾」
   看起来可 `norm_num` 化），**未定量**（需要 `cdTetatPairs`/`bTame`/`tauVEF_p2` 的具体常数）。
3. **`ox3q1hP25` 的 230 条**只做了结构核对（230 = 46×5，字面已 DEF-FIX 真化），**未逐条对 HOL**。
4. **`nliLpIneqs` 的 127 条**中，在库证书与 table 条目的**逐 id 对应**未做（`hf-proof-map` 提到
   `3253650737`/`2570626711p200`/`549*`/`3397113841` 试点，但未核 count）。
5. **ZTGIJCF4 主支余量**是 5⁶ 网格抽样（非证明）；`0_0_0_0` 的 +0.001654 只能当**量级**用。
6. 未做 `Assembly` 直编验证（按纪律与 §4 禁令）；patch 的正确性只到「探针等价 + `git apply --check`」，
   **最终由编排者闸定**。

## 8. 纪律自查

- 未 `commit` / 未 `push`（主仓 `git status` 除既有 `docs/priority-queue.md` 外零改动；
  `git apply --check` 只做了检查）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器 / root 探针。
- 5 次 `lake env lean` 单文件起编，每次前 `pgrep -x lean` = 0，全部 `nice -n 19`，无并发。
- 新增 `axiom`/`admit`/`native_decide`/`sorry` = **0**；陈述改动 = **0**；def 改动 = **0**。
