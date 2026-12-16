# DELIVERY — window-dryrun-w1（2026-10-29 晨）

任务：在 /tmp 源码副本按编译窗实际顺序叠加全部待落 patch/kit，提前抓跨 kit
apply 冲突与 elaboration 断裂。基线 HEAD `27c5d86d`（任务锁定；干跑中途主仓前进至
`fc8621de`，未重放，见 FINDINGS F5）。只读主仓 + /tmp，零 lake、零锁触碰、零
`lean/.lake` 写入（shadow 树全部 symlink 只读指向 + 沙箱内 `-o` 重烤）。

## ① 叠加统计

- **28 个件位**，按窗序 S2-L0 → S2-C1/C2 → S4 → S5 → S6-kit2 → §0b SF-83 →
  §1 LA35 七件 → S7 四方（81a-82 → LA23 装配 → LA24 装配）→ S8 → S9 → S10 →
  §2 C4 → §3 la33-ab → §3b slices×4 → §3c LA17 → 附 docstring。
- **git-apply 形 17 件：16 PLAIN（pristine 为主）+ 1 CONFLICT**（kit-la18-slices
  hunk1 × S2-L0，见 F1；hunk2 plain、imports 手动落位）。CP 1（poolc md5 复核）。
  TEXT/装配 10（L0、C1、C2、kit2、LA23 prime+kit2 装配、LA24 probe 装配等，
  其中 3 件经即席修正后 PLAIN）。
- 未模拟：S1（任务指定）、S3 m1asm、w1asm kit1/3/4、S11 tamespine、S12 lp、
  farm、P2 全部条件件（理由逐条见 DRYRUN-LOG）。
- import 边：新增 11 条、删除 0、**0 环**（CYCLE-CHECK.md）。

## ② 编译统计

- **直译 11/11 全部 exit 0，0 error**：LA36/LA23/LA24/LA35/LA27/LA33/LA29/LA18/
  LA32/LA17/FanBaseKit（new-file）。最长 LA24 279s（与 A2/otmtotj 车道并发）。
- 关键复验：**LA23 四方终态首证 exit 0**；**LA24 = CASE 装配 + SF-80 同文件
  exit 0**；**LA35 八件栈 sorry 警告 = 7，与 runbook stack7 口径吻合**；
  LA18 = L0 16 换名 + 417 行 slice 体 + 手动 imports 全过。
- 三轮队列的方法论修正（cwd/root 敏感、symlink 级联、悬空片段）记 FINDINGS F4。

## ③ 阻断清单

| 级 | 事项 | 最小修复 | 归属 |
|---|---|---|---|
| **阻断（apply）** | F1：kit-la18-slices hunk1 在 S2-L0 后必败（import 上下文，无 fuzz） | 对 post-L0 文件重生成 hunk1（两行差）；或 kit 提前到 L0 之前落 | slice-wiring-w1 / cwplan-v2（改序） |
| 需处理（文本链） | F2a：prime 头注「s_init (proved)」失实（体仍 sorry）；F2b：kit2「L17-135 逐字」会插悬空声明（剪至 w1kit_entry8 止）；F2c：S7.2 步3 V_E_FF 填体无落位文本（在 probe3/prime diff） | 三条注记级修订 | casebank-close-w1 / w1asm-w2 / cwplan-v2 |
| 仅偏移 | F3：L0 16≠10、C2 4≠2 计数；LA35 grep-sorry 口径 | 文档改数 | cwplan-v2 |

**无任何 elaboration 断裂**——全部断点在 apply 文本层，且均已给出分钟级修复。

## ④ 对 MASTER-PLAN v2 / runbook 的顺序修改建议

1. **§3b kit-la18-slices 必须依赖「post-L0 重生成」或改序至 S2-L0 前**（F1）——
   runbook §3b 补前置注记。
2. **S7.2 执行单补 V_E_FF 填体来源**（probe3_veff4_fill.lean 或 prime diff），
   现「体 = ins_p0 + ins_isscs」不含它（F2c）。
3. **w1asm kit2 注记**：插入文本剪至 `w1kit_entry8` 止（F2b）。
4. **S2 执行单计数更新**：L0 = 16 处换名（10 调用 + 6 注记）、C2 = 5 处（2 代码
   + 3 注释）；C1 草案为自含探针文件，落位需拆 import/namespace 包裹（F2a/F3）。
5. **LA35 栈窗内追加第 9 件**：le4eq4-fin2（fc8621de 已入档，自验对 stack7 PASS、
   SF-83 先打 8 层零冲突）；其余窗序（S1→…→S7 铁序、§0b→§1→§2→§3→§3b→§3c）
   经干跑全链条验证**无需变更**。
6. **干跑方法论雷区**（F4：-o cwd 敏感、shadow 树级联假错、自含头拆包裹、
   commit 非空断言）建议收进 runbook 备注，供后续干跑/窗内执行复用。

## ⑤ 纪律

- **主仓 git status --short 原文**（收工实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  仅此一行；tracked 零改动、零删除（Glue 文件原样未动）。
- 调用 ≈ 33 / 100；墙钟 ≈ 50 min / 2h；token 见编排者计量。
- 零 lake 子命令、零锁触碰（A2 pid 85775/85789/85776 与 `/tmp/kepler_build_lock.dir`
  全程未动，实测锁仍在）；`open Classical` 未使用；沙箱 /tmp/wdry 保留备查
  （git 序 30 commits + compile 日志 + shadow 树）。
- 交付物：本文件 + DRYRUN-LOG.md + COMPILE-RESULTS.md + CYCLE-CHECK.md +
  FINDINGS.md（均在 `$S/window-dryrun-w1/`）。
