# DELIVERY — la20-engine-sink-w1（LA20 两真叶引擎下沉 · registry 层真证体落地）

- 基线：HEAD 478cac50；主仓 tracked **零改动**；scratch /tmp/l20es/（自建）。
- 日期：2026-10-28。约束遵守：无 lake 子命令、未触 lean/.lake/（符号链接农场只读引用
  其 olean）、未写 /tmp/lfainteg 等 5 个禁写路径；Lean 探针单进程串行 + nice -n 19 +
  script pty 日志。

## 结论先行

**A 类两叶（AQICLXA/FZIOTEF）在本车道达成「registry 层可闭」：同陈述真证体在
LocalConcl 落地（引擎下沉 W-D 同款），两根终位 wire 改接完成，换根探针实证两叶从
wire 债务祖先集出列、锥内出口根前后逐行相同（锥内零扰动）。账面净 −0**——
−2 的最后一段（OEHDBEN a01 槽改接）被 B 类 stab 二分（`SCS_6I1_BERAK_BY_CSTAB`
= mnt11 三 concl）锁死，非本车道可解；账面 −2 待「mnt11 三 concl 闭合（B 类波）+
本 kit」接力达成（B 类波落地时 OEHDBEN 链在 LA20 内重建后，两行随 LA20 侧闭合出账，
本 kit 零改动兼容）。

## 预算实账

- 工具调用：41 次（限 100）。墙钟 ~70 min（限 2h）。未触发 50 次中途简报线（41 < 50）。
- Lean 进程：编译 2 次（整文件 standalone ×1 + AFTER olean ×1，各 ~2 min）+ 公理面
  探针 2 + 换根探针 3+2（前两次 AFTER 因农场不全 RC=1 重跑）+ BEFORE 3，全部串行。

## 交付清单（本目录）

| 文件 | 内容 |
|---|---|
| WORKORDER.md | 依赖勘察 + 消费者普查 + (a)/(b) 落点裁决 + 施工内容 |
| Evidence.md | 普查实录、引擎公理面探针、EV32、BEFORE/AFTER 换根探针、可复跑 |
| kit-la20enginesink-w1.diff | 单文件 LocalConcl.lean；444 插入 + 9 删除；头形 `a/lean/…` `b/lean/…` 自检过 |
| insert_block.lean | 插入块原文（= diff 新增段，便于复核） |
| out_compile1.txt / log_compile1.txt | EV32 整文件编译 RC=0 原始输出 + pty |
| out_pbefore_1..3.txt / out_pafter_1..3.txt | 换根探针原始输出（BEFORE/AFTER） |
| log_pbefore_1.txt / log_pafter_1.txt | 探针 pty 日志样本 |
| ax_probe.lean / out_ax2.txt / out_ax3.txt | 引擎公理面探针与输出 |
| before_1..3.lean | 换根探针脚本（可复跑） |
| out_olean.txt | AFTER olean 构建 RC=0 |

## 诚实边界

1. **账面 −0，不是 −2。** 两行 `AQICLXA`/`FZIOTEF` 仍经 `OEHDBEN`（LA20:1514）在账；
   改接点被位次锁（LA24 import LA20 成环）+ 内容锁（stab 二分 = B 类）双重挡死，
   本轮探针实证锥内 25 行集合前后逐行相同。任何声称本轮 −2 的记账都是错的。
2. **两 wire 公理面仍含 sorryAx**（[propext, sorryAx, choice, Quot.sound]）——但流向
   已从「LA20 叶 sorry 本体」改道「引擎自有根」：`LKGRQUI_p27` 链的残余 legs =
   `XWITCCN_CASE_*_IS_SCS_p24`（LA24 attainment case bank）+ `bodyClosed_p23`/
   `continuousOn_tauFun_p23` + `pmPlaneCrowding_p35`，全部为 tsv 既有行
   （103/105/107/139）。与 W-D 车道 CNICGSF 供给契约逐字同形；LA24 case bank /
   LA23 / LA35 相应车道清账后两 wire 自动翻净。
3. **integration oleans 滞后观察（如实记录，不影响交付）**：asm_check 口径下
   `QKNVMLB1_p35`/`SGTRNAF_p27` 报含 sorryAx，但两源文件体现为实文体且
   dd2440a5..HEAD 零提交（Evidence §2）。建议 orch 下闸前重建 asm_check；
   重建后本 kit 的读数只会更净。
4. **LA20 侧两片 sorry 本体未动**（陈述冻结；它们仍是死行载体 `AQICLXA_SLICE`/
   `FUNOUYH_SLICE` 的消费者）。(b) 引擎下沉提案（迁 ~120 行至 LA20 之下）仅记录于
   WORKORDER §3，不施工。

## GATE_ROOTS 建议

- 七件 gate roots 维持不变；`Kepler.Assembly` 终闸口径不变（本轮账面 135 不动）。
- 本 kit 触 `LocalConcl` ⇒ 闸面 = `LocalConcl` 整文件 + `Kepler.Assembly`；
  两 wire `AQICLXA_discharged`/`FUNOUYH_discharged` 建议纳入闸观察面（#print axioms
  口径，翻净条件 = LA24 case bank + LA23 两根 + LA35 pm 出列）。
- A 类后续接力口径：mnt11 三 concl（RRCWNSJ/JCYFMRP/JLXFDMJ，LA1:2234/2242/2281）
  闭合（B 类）→ OEHDBEN 链 LA20 内重建 → `AQICLXA`/`FZIOTEF` 随 sweep-c §3 处方
  出账（届时本 kit 的 `l20es_*` 即为重建体的直接引用层）。

## 落库清单

- 入 $S/la20-engine-sink-w1/：上表 18 文件。
- 入主仓：kit-la20enginesink-w1.diff 单 patch（apply 于 HEAD 478cac50，
  仅 lean/Kepler/Text/LocalConcl.lean）；无其他改动。
- 可复跑：见 Evidence §5（命令逐字）。
