# DELIVERY — `ztg-joint6-prep-w1`

日期 2026-11-28。工作区 `/tmp/ztg-joint6-prep-w1/`。
快照 `~/c17_backup/lane_snapshots/ztg-joint6-prep-w1/`。
基线主仓 HEAD **`b9cee5e4`**（`git status --porcelain` = 0 行）。
**零 Lean 编译、零 lake build、零重型计算、主仓 tracked 零改动、未 commit/push、未改 docs。**

## 0. 判词

**`ztg-joint6-trio-w2` = CONDITIONAL GO。**
清单已完整（基债 16 行义务 + 2 搬运 + 3 表角色 + 176↔36 映射 + 卡六维），
无重复建设，数学路线无阻挡；但**依赖不齐**：
已落的 trio 原子表是 **176** 条 rep 括号（3/12 个 `solY` 位置），
36 角证书需要的正确枚举是 **199**（12/12），缺 **23** 个 orbit，
导致 **0/36 角**能组出值证书；且 36 角模块从未编译过（RC=1 / errors=101 ×38 次，
现躺在 `lean/legacy/`），失败类在两个世代里已重复 **3 轮**。

⇒ 先做 1 条**零 Lean** 动作（P2：发射器 3/3 slot 覆盖）＋ 1 条里程碑（P1：落地 199 代），
再开 Lean 车道。详见 `PREP.md` §6。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `PREP.md` | 主交付：基债缺件清单（16 行）/ 6+2 切片名单 / 两次搬运 / K-P-HM 去重 / 176↔36 映射 / 卡六维 / GO 判词 / Lean task list |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 逐条结论 ↔ 命令 ↔ 输出 |
| `logs/01-decl-inventory.txt` | 17 个相关模块的 thm/def/axioms 计数（HEAD 实测） |
| `logs/02-atom-diff.txt` | landed 176 vs 199 代的 tuple 差集（23 NEW / 0 DROP，含编号冲突名单） |
| `logs/03-corner-atom-demand.txt` | 36 角原子需求复算（442 原子 / 199 orbit；三种剪枝变体；3-perm → 176 精确命中）+ 36 角 CI 全表 |
| `logs/04-source-anchors.txt` | 全部 file:line 锚（债声明、7 片、96 角三锚、Kit 接口、legacy Corners 结构、失败形态原文） |
| `logs/05-commands.txt` | 本轮全部命令原文 |

## 2. 关键结论（摘要，逐条带出处见 PREP.md / Evidence.md）

1. **基债 `1_0_0_0` 义务 = 16 行**：**5 已落**（A1–A4 表地面层 + B1 债级对称）
   + **2 部分**（B2 原子 176/199、B3 因子 130/168）
   + **9 缺**（B4 36 角值 / B5 329 原子转移 / B6 144 项式括号 / C1 w=2 二阶闭式 /
   C2 6 片 f'' / C3 2 片 mono / D1 bank 组装 / D2 搬运实例 / D3 Assembly）。
2. **"7 片 f''" 是姊妹债 `0_0_0_0` 的数，不是 trio 的**。trio = **6 片 f'' + 2 片 mono = 8**，
   因为 trio 的 y3 跨 `lmfun` 折点 2.52（[2hminus,√8]）必须两片，而 y2/y4 走 mono-up。
   证据：`legacy/.../ZTGJoint0000FinalWIP.lean:12-30` 恰 7 条、全部 `Ioo 2 (2*hminus)`
   （除 y1 两片）；`ZTGJoint0000Bank.lean:48` 的 `h0l/h0r/h1..h5` 同 7 条。
3. **w=2 缩放是独立义务**：在树 `ztgDMainSecond_yi` 是 w=1；trio `ztgW 1 0 0 0 = 2`
   ⇒ `main'' = (volY2 − vol4f2)/2 − b5·dihY2`，不能拿 0000 的 f'' 顶替（`γ4''<0` 时更难）。
4. **两次搬运 0 数学缺件**：18 条对称/搬运引理全落库审计；缺的只有 `hbase`（= 基债）
   + 2 行桥 + Assembly 2 行。单独闭它们而不闭基债 = 0 减债。
5. **K/P/HM 不是重复物化**：是同一张 96 角表的三个不相交首槽切片
   （y1 = 2hm / 2.52 / 2hp，各 31 角 + 对角补件 3 = 96）；K∩P 的 53 条因子体只 3 条相同，
   HM 只有 17 条因子 ⇒ 各自独立必要。对 trio **都不能直接复用**（陈述硬编码
   `ztgMain 0 0 0 0`，w=1），可复用的是生成器 + Bank 组装模板 + 6 条 `of_nonpos` 桥。
6. **176 ↔ 36 勘误（E5）**：
   - 176 = dihY **原子括号** rep 数（不是"角点定理"）。0 条角点定理已落。
   - 176 代只枚举 **3 个** `solY` 位置（196 原子 / 176 orbit，本轮精确复现）；
     正确是 **12 个**（4 个 `solY` × 3，`PackingAuto20.lean:110-111`）⇒ 442 原子 / 199 orbit。
   - 差集恰 **23 NEW / 0 DROP**，且**编号平移**（t45..t57、t138..t153 同名不同 tuple）
     ⇒ 不能增量补 23，必须整代替换。
7. **§7.3 卡**：D3 机制层口径**已记录**（用户 2026-11-28；`priority-queue.md:205`，
   commit `b9cee5e4`）。仍缺 3 处：D1（7→8 / 49 条 + glue 口径）、D2（真下界 UNRESOLVED）、
   **D4 估低 10–100×**（同族实测 `CornersK.olean = 200,599,808 B`、
   `CornersP.olean = 212,283,816 B`，卡内估 1–20 MB）。D5 可由 EST 升级一半为实测
   （trio 原子层 5 模块 ~0.26 h，0.013× HOL）。

## 3. 建议给编排者的三条即时动作

| 序 | 动作 | 类型 |
|---|---|---|
| P1 | 落地 199 原子代（6 模块整代替换，源在 `ztg-joint6-trio-w1/` 快照，已 RC=0 + 199/199 标准三） | 里程碑（Lean 编译过闸） |
| P2 | 换 per-term 证明策略重发 `ZTGTrioCorners`（根因 `UNRESOLVED`，已定位到「per-term `linarith` 原子配对」一类）：候选 `rw [eqA,eqB,eqC]` 直链 + `linarith [tA.1,tB.1,tC.1]`；`check_cover.py` 多重集自检保持 144/144；`PYTHONHASHSEED=0` 一次产全模块 | **零 Lean**，最高性价比 |
| P3 | 卡回填 D1/D2/D4（§5.2） | 文档 |

## 4. 诚实账 / 边界

- 所有结论均可用 `logs/` 里的命令复算；数值型结论（36 值互不相同、切片 f'' 余量）
  **均标注 `[sampled]` 且不作 Lean 证据**。
- 未判"路线 NO-GO"：`ztgcTrio_s*` 的 101 errors 是发射器工程问题，按
  `AGENTS.md` §7.2 只记工程暂停，不外推数学。
- 未重算 36 角的 γ4/dihY 数值（属重型数值侦察，本车道不做）；引用 scout /
  trio-w1 的既有 `[sampled]` 并标出处。
- 未触碰 certtm / 585 信任基座 / Mono* / D 证书层 / 农场解冻 / 用户保留项。
- 主仓 tracked 零改动（`git status --porcelain` 为空；运行前后各查一次）。
