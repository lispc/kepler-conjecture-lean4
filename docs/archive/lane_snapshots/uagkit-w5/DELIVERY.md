# DELIVERY — uagkit-w5（第四次修理：外科手术式 23-error 修复）

- 车道：uagkit-w5（前三轮 w1/w2/w3 均会话中断；w2 实际已完成修复并产出终版
  patch，w3 零产出）
- 工单：K14 = LA30 的 2 条 inline `is_scs_v39` restriction 事实
  （`isScs_restrictionCs1V39_p30` / `isScs_restrictionCs2V39_p30`）真证落地
- 基线：HEAD `d7a07a11` 的 `lean/Kepler/Text/LocalAuto30.lean`（与现 HEAD
  `4fdb2481` 的该文件逐字节一致，已 `git diff d7a07a11 4fdb2481 -- <file>` 核实为空）
- 产物：`patch.diff`（终版，+375/−7，与 w2 权威版逐字节相同；本车道重生成
  校验内容一致，仅 index 行哈希缩写宽度不同）

## 核心结论：23 个错误在本工件中已全部修毕，w5 零编辑

**`~/c17_backup/gate_uag3.log` 的 23 个 error 是陈旧日志**——它对应 w1 初版
patch（`uagkit-w2/patch.w1-initial.diff`）的编译现场，而非本车道所持权威
`patch.diff`（w2 终版）。证据链：

1. 错误现场与终版文件逐行对不上：如 gate `:1351` 的 `(hch x y).right.right`
   在终版 1354 行已写作 `.2.2`（雷区 6 同类）；`:1334` 等 16 处 unknown `hs`
   在终版对应行（+3/+6 偏移，恰等于 w2 插入的 2 条 3 行
   `have hs : isScsV39 s := ⟨…⟩`）全部有定义。
2. 行号偏移自洽：cs1 区偏移 +3（1301–1303 插入）、cs2 区偏移 +6（1437–1439
   再插入）、`:1221` 偏移 0（插入点之前）——与 w2 DELIVERY 的 C 类修复完全吻合。
3. **w5 实测编译终版 patch：RC=0，`grep -c error` = 0**，仅剩
   `UAGHHBM_p30`（1578 行，本体 NEEDS 注记已更新、声明仍 sorry）的
   `warning: declaration uses sorry`。
4. 编译管线可信度用故意错探针验证（尾插 `theorem bogus : (1:ℕ) = 2 := rfl`，
   编译器如实报错）——不是"没跑到"。

因此按新规"若根因需动陈述或路线则跳过记 UNFIXED"——**没有任何 UNFIXED 件**；
也确无错误需要 w5 动手修。w5 的本轮工作 = 核实 + 验收（双主定理探针）+ 交付留档。

## 23 个 gate 错误的逐错映射（gate 行号 → 终版行号 → w2 修复类别）

| # | gate 位置 | 错误 | 终版位置 | 修复类别（w2 DELIVERY） |
|---|---|---|---|---|
| 1 | 1221:33 | rw 方向反（找 `psort k (x,y)` 模式） | 1221 | F：`rw [← psort_symm_p30 k x y]` |
| 2 | 1317:24 | rw 双写 `if_pos hlt, if_pos hlt` 无模式 | 1320 | A：减为单次 |
| 3 | 1321:24 | 同上（neg 支） | 1324 | A：减为单次 |
| 4 | 1334:53 | unknown `hs` | 1337 | C：obtain 后重组 `have hs`（1301–1303） |
| 5 | 1351:16 | 非法投影 `.right.right` | 1354 | E：`(hch x y).2.2.1` → `.2.2` |
| 6 | 1359:53 | unknown `hs` | 1362 | C |
| 7 | 1362:16 | 非法投影 `.right.right` | 1365 | E |
| 8 | 1369:43 | unknown `hs` | 1372 | C |
| 9 | 1379:43 | unknown `hs` | 1382 | C |
| 10 | 1386:30 | unknown `hs` | 1389 | C |
| 11 | 1405:68 | unknown `hs` | 1408 | C |
| 12 | 1450:22 | rw 双写（cs2 pos） | 1456 | A |
| 13 | 1454:22 | rw 双写（cs2 neg） | 1460 | A |
| 14 | 1473:43 | unknown `hs` | 1479 | C（cs2 的 have 在 1437–1439，偏移 +6） |
| 15 | 1494:43 | unknown `hs` | 1500 | C |
| 16 | 1498:54 | unknown `hs` | 1504 | C |
| 17 | 1500:44 | unknown `hs` | 1506 | C |
| 18 | 1522:38 | unknown `hs` | 1528 | C |
| 19 | 1528:30 | unknown `hs` | 1534 | C |
| 20 | 1548:48 | unknown `hs` | 1554 | C |
| 21 | 1548:26 | unsolved goals（#20 连带） | 1554 | C |
| 22 | 1549:48 | unknown `hs` | 1555 | C |
| 23 | 1549:26 | unsolved goals（#22 连带） | 1555 | C |

## 本车道（w5）实际执行的动作

1. 复制 w2 权威 `patch.diff` → 本快照；`git apply -p4`（git apply 先剥 `a/`
   一层，故 `-p4` 而非任务描述隐含的 `-p3`）于 `/tmp/uagkit-w5/LocalAuto30.lean`
   （d7a07a11 基线），即刻备份快照 `b/`。
2. 修编译脚本绕 lake root 检查：`lake env lean <绝对路径>` 拒绝仓外文件
   （"must be contained in root directory"），改用
   `LEAN_PATH="$(lake env printenv LEAN_PATH)"` + 直编 `lean -R <root>`。
3. 编译实测 → RC=0 / 0 error；故意错探针证管线可信。
4. 双主定理探针（同模块拼接法，私有件需同模块访问）：
   - `isScs_restrictionCs1V39_p30` axioms = **[propext, Classical.choice, Quot.sound]**
   - `isScs_restrictionCs2V39_p30` axioms = **[propext, Classical.choice, Quot.sound]**
   - `UAGHHBM_p30` axioms = [propext, sorryAx, Classical.choice, Quot.sound]（预期内，
     本体 NEEDS 未解冻，陈述一字未改）
   - olean 装 `.lake` 探针先于上述跑过一版：成功 import 新 olean（解析到
     `UAGHHBM_p30`），证 olean 可装载；因目标件是 `private`，跨模块
     `#print axioms` 需用同模块拼接探针（w2 probe2.log 同款手法）。
5. `.lake` olean 已还原且**逐字节等于原基线**（`cmp` 通过）；`git status` 主仓
   tracked 零改动。

## UNFIXED

无。
