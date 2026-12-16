# DELIVERY — sweep-c20-32-29（车道 C：LA20/29/32 七件真根归因 + 缺口定尺）

- 基线：HEAD d8cfb17e；主仓 tracked **零改动**（收车时主仓 HEAD 已被发车提交推进到
  2a1ecb53，该提交即本车道发车记账；已核 `git diff --stat d8cfb17e..HEAD` 对
  LocalAuto1/20/29/32 四文件**零差异**，归因读数在新 HEAD 下依然成立）；
  scratch /tmp/sweepc/（自建，探针 7+1 件）。
- 日期：2026-10-28。约束遵守：无 lake 子命令、未触 lean/.lake/、未写
  /tmp/lfainteg 等 5 个禁写路径；Lean 探针单进程串行 + nice -n 19 + script pty 日志。

## 预算实账

- 工具调用：41 次（限 110）。墙钟 ~55 min（限 2h）。未触发 55 次中途简报线。
- Lean 进程：7 次归因探针（各 ~3.5 s，串行）+ 0 次闭合编译（无闭合体）。

## 交付清单（本目录）

| 文件 | 内容 |
|------|------|
| WORKORDER.md | 七件归因总表（祖先集 × 叶子判定 × 账面对照） |
| Evidence.md | 探针日志摘录、逐件闭链/缺口处方（file:line）、EV32 复核、GATE_ROOTS |
| att_1..7.lean, out_att_1..7.txt, log_att_1.txt | 探针脚本与原始输出（可复跑证据） |
| kit-la20.diff / kit-la32.diff / kit-la29.diff | **不交付**（见下） |

## 诚实边界（先说结论）

**今夜 0/7 闭合，7/7 归因完成。** 七件全部核实为新显形真根：
SORRIED 祖先集 = {自身}（两件干净叶）或 {自身, main_nonlinear_terminal_v11}（五件），
AXIOMS 全 0。任务书预期"叶子件可直接闭"在 LA20/29/32 的实际位次下不成立，
证据如下（详 Evidence.md §3–§7）：

1. **账面结构**：三模块在 e2e 账（SORRIED 135）中只有这 7 行；文件内其余 ~70 条
   sorry 全是锥外死代码。任何"用同文件 sorry 件拼装"的闭合都会把死行拉进账
   （净 +1…+4），与减债目标相反，一律拒绝。
2. **两件干净叶（AQICLXA/FZIOTEF）卡在引擎位次**：其真实化必须走 `LKGRQUI_p27`
   （LA27）→ `UXCKFPE2_p27` → `UXCKFPE_p24`（LA24 attainment，case bank）引擎链，
   而 LA24 import LA20 ⇒ LA20 无法上溯 import（成环）；`MMsV39` 成员定义内含
   taustar/BBindex 双最小 attainment，LA20 以下无孪生。就地闭合结构性不可行，
   须"引擎下沉波"（把 attainment+切片引擎迁到 LA20 之下，LA20 加 import），
   与任务书"陈述冻结/最小改动"框架冲突，留作后续车道处方（Evidence.md §3）。
3. **五件 v11 污件**：闭链输入全部是死 sorry（LA20 `SCS_6I1_IMP_SCS_6T1` →
   mnt11 三 concl RRCWNSJ/JCYFMRP/JLXFDMJ 仍 sorry【MXQTIED_concl 已证，
   LA20:1175 的 NEEDS 注在该项上过时，已修正记录】；LA32 三件的 section 引擎网
   ~46 条；LA29 `HIJ_STEP_1_p29` 的 dist(v0,v1) 三分裂）。**NEEDS 终局 case bank
   —— 如实记缺口**，与 LA33 ARDBZYE/FYSSVEV 的保留理由同款。

## 缺口定尺（后续车道接单口径）

| 类 | 件 | 阻塞根 | 落地波 | 落账净效 |
|----|----|--------|--------|----------|
| A | AQICLXA, FZIOTEF（+死载体 AQICLXA_SLICE/FUNOUYH_SLICE） | LKGRQUI/UXCKFPE 引擎位次（LA24→LA20 环） | 引擎下沉波：迁 attainment+切片引擎至 LA20 之下；4 个 LKGRQUI 实例 + 4 个 half-fold 恒等式（3×3/5×5/4×4 扫，la33slice 文体；d'=0.103/0.616/0.3789，dTame 6≤0.719，bm=cstab） | **−2** |
| B | SCS_6I1_BERAK_BY_CSTAB | mnt11：RRCWNSJ/JCYFMRP/JLXFDMJ 三 concl（LA1:2234/2242/2281） | mnt11 车道闭三 concl 后，LA20 三连按 la24-BERAK 文体 | **−3**（含两死行 discharge） |
| C | MIQMCSN/NWDGKXH/YOBIMPP_p32 | LA32 §4–§8 引擎网（~46 死 sorry）+ v11 内容 + MMS_IMP_BBS/BB_VV_FUN_EQ 基件 | 各 section 引擎逐台落地后顶端 FTRANS 汇装 | 每件 −1（渐次） |
| C | HIJQAHA_p29 | HIJ_STEP_1_p29 三分裂 + 5M3 stab 箭头四件 | 同上（LA29 侧） | −1 |

## GATE_ROOTS 建议

- 七件维持 gate roots；建议将 **`Kepler.Text.LocalConcl`** 纳入闸观察面
  （唯一同时消费 LA29+LA32 的模块，经 LA16 间接消费 LA20，且承载五个
  `*_discharged` 假设位消费者）。
- LA20 直接 importer：LA16/LA24/LA29/LA32/LA33/LocalConcl —— 任何 A 类引擎下沉波
  触 LA20 头部 import 时，闸应对上述六文件整文件重编译。
- 终闸 `Kepler.Assembly` 不变（TOTAL_REACHABLE_KEPLER_DECLS 2,075,566、
  SORRIED 135、AXIOMS 624 口径）。

## 落库清单

- 入 $S/sweep-c20-32-29/：WORKORDER.md、Evidence.md、DELIVERY.md、探针 15 文件。
- 不入主仓：零 patch。无 kit diff（无实际闭合，按"按实际闭合产出"执行）。
- 可复跑：`cd /tmp/sweepc && LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 lean att_<n>.lean`（探针脚本与 $S 存档逐字一致）。
