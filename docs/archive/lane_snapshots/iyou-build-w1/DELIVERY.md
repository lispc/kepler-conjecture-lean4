# DELIVERY — iyou-build-w1（部分交付；2026-11-20）

> **部分交付**（编排者 11:2x 批准的口径）：**K_SORRIED −0**——`nliTskIYOUOBFsharpv2`
> 仍 sorry（L23 家族数据无效，见 §6；接线 hunk 摘出留档第二笔）。
> **根面 589 不变**。本笔 = 34 个**kernel 验证过**的新模块纯新增 patch
> （vs HEAD `a821550c`，dry-run 干净）+ IysClose 修复 + 完整 forensics。
> 全部口径：本件各表 + Evidence.md（RC/error/axioms 逐件）。

## 0. 接手与对账（07:26–07:34，磁盘 mtime 唯一事实源）

- 工单称前任已死；机器证据相反：前任会话 dd8f7225 于 07:14–07:28 复活活跃
  （07:26:28 发 Bash、07:28:28 写 post_regen.sh），昨夜「11 小时无更新」实为
  其发射器 76231 卡死（11h11m / 100% CPU / 3.5 GB RSS / 零产出）。我 07:31
  报告双活冲突并冻结；编排者 07:33 裁决净接管（76231 编排者亲杀）。
- 67 个未跟踪 Iys 源 vs 主池 18 olen 三栏（07:26 实测）：新鲜 16 / mtime
  过时 2（内容与前任快照逐字节同 ⇒ 同内容重写）/ 未编 49；仓内 67 源与
  前任 staging 逐字节一致（编排者入册：一致性核验结论好）。

## 1. 前任工具收编与块缓冲教训（编排者 07:44 批复要求原文入册）

- 收编五件（先全文读后用）：emit_family.py（07:14 版）/ emit_modules.py /
  post_regen.sh / wave5.sh / verify_l23_emission.py。
- **块缓冲教训**：emit_family.py 重定向 stdout 到文件时块缓冲 ⇒ 起跑行留在
  缓冲区 ⇒ **「日志增长」不能作健康判据，0 字节日志对健康长跑是常态**。
  编排者原判据（08:15 无日志增长即杀）因此作废，改 RSS 轨迹判据。次生教训：
  **心跳必须挂墙钟而非 eval 计数**（100-eval 心跳在「卡在循环前根检查」时
  永不打印——本人踩中，v3 墙钟心跳一秒现形）。

## 2. 内核波（wave_a / wave_a2 全 PASS；logs/wave_a2_status.txt 逐件）

| 组 | 模块 | 结果 |
|---|---|---|
| 根重编 | IysBase / IysClose（修复后） | PASS；IysClose 六 identity 全标准三（08:15:59 fresh olen） |
| D 树 | IysD1Tree..IysD6Tree | PASS 各 ~5 s，`iysD*_pos` 标准三 |
| L1 | IysL1LeavesN00–05 + IysL1Tree | PASS ~5 min/叶，check 公理 [propext, Quot.sound] |
| 池缺口 | Gamma4EnvAtoms/Env/EnvNum/Mono0 | PASS（恢复链排位数小时轮不到，直编补池零冲突） |
| 解析半场 | Text/IyouSharpV2 | **首次编译即 PASS**（10 s），`bank_TSKAJXYIYOUOBFsharpv2_of_slots` 标准三 |

## 3. IysClose 六 identity 修复（本波真正的新工作，编排者验收口径全符）

- 症状：合并 simp 链 6× unsolved goals；探针定界：15:42 旧 olen 六条全
  标准三 ⇒ 数学/路线对，配方错；残差 census（双侧原子集相同、零裸 if/
  零 h0）⇒ **纯算术重排**。
- 修法（探针先证后落）：两段式（落地 tsk_eval 形状）+ **ring_nf** 收尾。
  **仅改证明，陈述零动**；Mathlib import 为该文件与已落地 TskXLLIPLS 系的
  既有约定。
- 考古注记：15:40/15:42 olen 早于 15:58 源批量重写 16 分钟，其编译输入为
  不可复现中间态，如实入档。

## 4. 交付物清单

| 件 | 路径 | 说明 |
|---|---|---|
| 主 patch | `patch.diff` | **34 个 kernel 验证新件**纯新增（vs HEAD a821550c，`patch -p1 --dry-run` 干净） |
| 留档 patch | `patch_assembly_iyou_v2.diff` | Assembly 接线（+1 import + sorry→bank_..._full + 文档），**第二笔用** |
| 留档源 | 本快照未含 L23/Slots 文件，它们仍在主仓 untracked | 34 个 N 模块 + IysL23Tree + IysSlots 留在磁盘与编排者闸视野外，等正确数据 |
| 证据 | `Evidence.md` + `logs/` | 波逐件 + forensics 全链 |
| 工具 | `/tmp/iyou-build-w1/`（复制留存脚本）| prune/仪表化/探针全套（供翻案） |

**交付边界（为何 L23/Slots 不在 patch 里）**：N00 的 64MB 栈测试（编排者
亲测）kernel **判 8/12 叶为假**——20:15 版 L23 叶数据含 kernel 假证书
（55-triple 类）；IysL23Tree 引用它们、IysSlots 又依赖 L23Tree ⇒ 三类整组
排除。34 件清单见 `logs/gen_patch.log`。

## 5. 编排者闸探针清单（部分交付口径；亲跑 #print axioms）

```
import Kepler.Text.IyouSharpV2
#print axioms Kepler.Text.bank_TSKAJXYIYOUOBFsharpv2_of_slots
  预期 [propext, Classical.choice, Quot.sound]
import Kepler.Interval.Cases.IysClose
#print axioms Kepler.Interval.Cases.iys_eval_D1   （..D6 同）
  预期 [propext, Classical.choice, Quot.sound]
-- 树代表（D1 与 L1）：
import Kepler.Interval.Cases.IysD1Tree
#print axioms Kepler.Interval.Cases.iysD1_pos
import Kepler.Interval.Cases.IysL1Tree
#print axioms Kepler.Interval.Cases.iysL1_pos
  预期均 [propext, Classical.choice, Quot.sound]
```

## 6. L23 家族完整 forensics 与 BLOCKED 判定

1. **栈问题已解但暴露真病**：64MB ulimit（编排者侧，1,097 s / 78.7 GB 峰）
   零栈爆 ⇒ kernel 跑到深处判 **8/12 叶假**（N00 的 745..855 八连）——
   20:15 版 L23 叶数据无效（旧发射器产物；前任多次想重写未竟的正是这批）。
2. **replica 自洽 ≠ kernel 语义一致**：pilot 实测 replica 对 20:15 json
   逐位复现（lb=4.72347e-5 / ntr=55 / **salv=0**）——坏 params 不是
   salvage 谎报，是**宽盒 regime 下 replica 与 kernel 的语义暗区**（43 类
   kernel 真、55 类 kernel 假）。
3. **cap-47 修版发射器结构性死**：TWOP 填充根上求值器子检全失败
   （root lb=None）→ 全域均匀失败扫掠 → **TWOP 填充维成无限分裂汇**
   （真维耗尽后永对 2⁻⁴⁰ 宽填充维对半；旧 TWO 零宽维走 STUCK 免疫）。
   墙钟心跳实测 68k evals / 0 叶 / 堆 34k 单调爆。36051（119 min / RSS
   1.42 GB / 零 json）与 82229 同死因，均已取证杀（轨迹在档）。
4. **局部重分路线（新探索）**：肥盒（>47 条目，172/403）逐个局部重分；
   pilot 一分为二即入真类（lb 4.7e-5→0.033、ntr 55→43）；
   **但 census 实测存在不可收敛的病态子域**：fat#5 深挖到 depth 70+，
   failing 盒 ntr 直方图 55 占绝对主（783×55 vs 深 70 处 8×49+10×52 的
   边际带），树结构指数爆（单肥盒 800+ splits 未收敛）。全 172 肥叶
   census 进行中（20/172 时点：**15 收敛 / 5 卡死，卡死率 ~25%**，
   `logs/stuck_census.log/json` 持续更新）。
5. **≤51 门实验判读（供编排者终裁）**：非干净「钉死 55」也非「48–54」——
   55 核在一切深度占主，49/52 边际带只在指数爆的深处出现；≤51 门救不了
   收敛（55 核继续挖）。**建议跳过 1000 s kernel 测试，按你预批的 BLOCKED
   分支走**；campaign 卡按实况改写、接线 hunk 长期留档、波资产保留待
   翻案（replica 修好或新谓词出现时）。

## 7. 新雷区（PR-52 候选，编排者指示独立成节）

**「replica 逐位复现 ≠ kernel 语义一致」**：本波实证——复刻器对自家历史
json 逐位复现（lb/ntr/salv 全同），但其输出参数在宽盒 regime 被 kernel
判假。教训：**验波必须含 kernel-真类抽样**（挑代表性叶实际 `decide
+kernel` 编译），replica 自洽不是免检理由；「对落库先例 bit-exact 校准」
只在已验证 regime 内有效，外推到新 regime（更宽盒/更深证书）必需
kernel 抽检。连带次生雷区：**心跳/进度仪表必须挂墙钟**（eval 计数心跳在
卡死场景永不触发，制造假死表象——本波 82229 被误判「无进展」实为根检查
内卡）。

## 8. 口径

- 本笔 K_SORRIED −0（sorry 槽留给第二笔）；**根面 589 不变**；
- 第二笔（若正确 L23 数据出现）：L23 终版模块 + IysSlots + Assembly 接线
  （`patch_assembly_iyou_v2.diff` 现成）⇒ K_SORRIED 50→49；
- 数字实测锚：`logs/`（wave_a2_status / IysClose_retry / N00_stackprobe /
  emit_l23_instr_v3 / fat5_enum / stuck_census）。
