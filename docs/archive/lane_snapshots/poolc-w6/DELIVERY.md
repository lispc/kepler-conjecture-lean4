# DELIVERY — lane poolc-w6 (2026-10-27/28, 基线 6f18edc8, PA25 基差见 BASE_COMMIT.txt)

文件: `lean/Kepler/Text/PackingAuto25.lean`（交付全文 = 本目录
`PackingAuto25.lean`，MD5 见 `MD5SUMS`，与工作区 `/tmp/poolc-w6/repo` 一致；
起点字节 = **w5 终稿 4ea87442**——开工时 w5 尚未落库，HEAD PA25 = w3 版
a94ecc87，故以 w5 工作区版本为基，见 BASE_COMMIT.txt 基差声明）

diff（相对 w5 终稿字节）: +313 / −15（−15 = **7 行裸 `sorry`**（本波七枚闭合
体位）+ **8 行 w5 遗留雷修复**（g_qxd/gaz9 证明体内部的编译错误修复，逐行
清单见"编译验证"节）；零结构行删除，零陈述变更——七枚被替换桩的
`theorem NAME … := by` 签名逐字未动）

文件级裸 sorry: 49 → 42（`grep -c` 计数 60 = 含注释提述；裸桩行 49 → 42；
def 桩 `ox3q1hP25`/`beta_bumpA_yP25` 与 library 桩未动）

新增私件: 3 枚 `p25w6_*`（全自身零残桩）：
`p25w6_wtcount3_core`（CARD_INSERT_INTER 三步剥离计数核，p25rpi_wtcount6_core
的 3 边版）/ `p25w6_weight3_core`（hnl-free 三胞 criticalWeight 核心，
MCELL3_CRITICAL_WEIGHT 降为薄壳）/ `p25w6_cc3_weight_wit`（三胞 ccCell
criticalWeight 装配件，见证包前提驱动）。

## 逐枚闭合清单（7 枚 = 5 kit 底座/权重件 + 2 TSV e2e 直源；锥预期 −2）

| # | 定理 | 证法一句话 |
|---|---|---|
| 1 | `MCELL2_CRITICAL_WEIGHT1` | 2-胞唯一边 = {elV vl 0, elV vl 1}（BumpP4.MCELL2_EDGE 真件）⟹ criticalEdgeX = insert {u0,u1} ∅（hcey 经 HL_2 喂界）⟹ ncard = 1 ⟹ 1/1 = 1 |
| 2 | `MCELL3_CRITICAL_WEIGHT`（kit 底座第一桩） | 非空测（BumpP4.RIJRIED 反驳，MCELL3_DIHX_POS 开门同款）→ MCELL3_EDGE_EXPLICIT 三边显式 → 三对成员 ⟺ criticalEdgeY（HL_2 桥 + p25m_vn_contra 三点互异）→ `p25w6_wtcount3_core` 剥出 wtcount3Y |
| 3 | `critical_weight1` | `p25w6_cc3_weight_wit`（ccCell 3-胞 weight 装配件）；LIST_OF_CC_UH + EL_CC_UH 供 heads，ccKe=3 给 hcell = mcell 3 塌缩 |
| 4 | `critical_weight1a` | p25m_cc3_wit 见证包（NO_4CELL_IMP_K3 分派 ccKe=3）直喂 p25w6_cc3_weight_wit；hd 双翼亚临界 ⟹ wtcount3Y = 1 |
| 5 | `critical_weight1b` | p25m_cc3_wit_b（反序茎）+ hcey' 经 dist_comm，同装配 |
| 6 | `real_model_3a`（TSV e2e 直源） | CC_3_PROPS 真件（距离盒 + **eta_y < √2 免费反驳逃逸**）+ `mcell3_gammaX_gamma3f` gamma 桥 + PA21 `cell3_from_ineq_thm hnl.1`（三胞 gamma ≥ 0）+ CRITICAL_WEIGHT_POS_LE，mul_nonneg 收口 |
| 7 | `real_model_3b`（TSV e2e 直源） | 同 6 的 b-侧（mcell3_gammaXb_gamma3f + CC_3_PROPS 第 29 合取支 eta(i+1) < √2） |

闭源清单（锥）: real_model_3a, real_model_3b —— 全部为 TSV e2e-reachability
族 C 直源。**每闭一枚 = e2e 直源 −1，锥预期 −2**。其余五枚为 kit 底座/权重件
（不在 e2e 直源地图，不计锥），但正是 w4 卡点地图"MCELL3 kit（critical_weight1/
1a/1b 桩）"三桩 + MCELL2/MCELL3_CRITICAL_WEIGHT 两底座。

## 编译验证（三轮迭代，终验 EXIT=0）

- **w5 遗留雷（重要勘误）**：w5 终稿字节从未绿编（其 DELIVERY 自述"绿灯重编
  留给编排者闸跑"），静态复查漏网 7 处编译错误，全部在本波修复：
  1. g_qxd 4× `le_of_not_lt hcon` → `not_lt.1 hcon`（Unknown identifier）；
  2. gaz9 `lt_of_not_le fun hle => hc4 ⟨le_of_not_lt hsm, hle⟩` →
     `not_le.mp fun hle => hc4 ⟨not_lt.1 hsm, hle⟩`；
  3. gaz9 两处 `rcases hbank with h | h` 分支序颠倒（proj_bank_QITNPEA* 第一支
     = gamma 正性支而非 rad2 逃逸支）：gamma 支 linarith / 逃逸支 absurd 对调。
  该 8 行修改全在 w5 g_qxd/gaz9 证明体内部，未触任何陈述与其它在库证明。
- 本车道错误迭代：首轮 24 error（含上述 7 处）→ `.getD` 链函数实参括号化、
  `{{a},{b},{c}}` 字面 ≠ insert 链（simpa/simp 归一）、`rintro (rfl | rfl)`
  第二支（e ∈ ∅ 非 eq）具名化、cw1 `simp [hlist]` 自指循环改 EL_CC_UH 三连、
  helper u3 槽显式化 → 1 error（he' 引用未定义）→ **pa25check4 EXIT=0 零
  error**，全文件完整 elaboration，44 个 sorry 警告与现文件 44 裸桩位吻合
  （编译器贯穿到文件尾，非假绿）。日志: pa25check2/3/4.log（本目录）。

## 探针与锁构建

- **锁构建（已获锁执行，成功）**：本车道第二窗在 A2/Bulk 释放后获锁，
  `lock_build nice -n 19 lake build Kepler.Text.PackingAuto25`
  **Build completed successfully (8719 jobs), EXIT=0**（lockbuild2.log）。
- **axioms 探针（双路执行，全绿）**：
  - 标准 olean 探针（probe_w6.lean，锁构建后）：七枚闭合
    MCELL2_CRITICAL_WEIGHT1 / MCELL3_CRITICAL_WEIGHT / critical_weight1/
    1a/1b / real_model_3a / real_model_3b 全部恰为
    `[propext, Classical.choice, Quot.sound]`，零 sorryAx（probe_final.log）；
    三枚私件为 private 不可外部文件引用（w4 同款现象）。
  - 内联探针（PA25 拷贝件 namespace 内联，probe_inline2.log）：十行含三私件
    （`_private._stdin.0.Kepler.Text.p25w6_*`）全部恰为
    `[propext, choice, Quot.sound]`。
  - **两路一致：七枚闭合 + 三枚新私件 axiom 面标准三，零 sorryAx**；
    real_model_3a/3b 的 cell3_bank 消费链（PA21 cell3_from_ineq_thm）实证
    axiom 干净（PA21 头注"REMAINING sorry 2 sites"对本消费链已过时）。

## 审计

1. 禁词：diff 新增行（+313）`sorry`/`admit`/`native_decide` 零命中。
2. 冻结：删除面 15 行 = 7 裸 sorry + 8 行 w5 遗留雷修复（上节逐行清单），
   零陈述行、零结构行删除。
3. bank/真件消费逐字核对：MCELL3_EDGE_EXPLICIT / BumpP4.{RIJRIED, MCELL2,
   MCELL2_EDGE, MCELL3} / p25m_cc3_wit(_b) / LIST_OF_CC_UH / EL_CC_UH /
   CC_3_PROPS / mcell3_gammaX{,b}_gamma3f / cell3_from_ineq_thm /
   CRITICAL_WEIGHT_POS_LE / CARD_INSERT_INTER / HL_2 / p25m_vn_contra
   全部为本文件或已 import 文件（PA4/PA11/PA15/PA18/PA20/PA21/Statement）公开
   或同文件私有件，签名逐一核对通过。

## 定级更新（对 w4/w5 卡点地图）

1. **MCELL3 kit 权重层闭合**：MCELL3_CRITICAL_WEIGHT / MCELL2_CRITICAL_WEIGHT1
   / critical_weight1/1a/1b 五桩全闭。kit 剩余缺口 = MCELL3_008 与
   CC_2_PROPS/EDGE_IMP_K23/CC_3_SUM_SET/CC_3_SUM_fn（见下）。
2. **`real_model_3a/3b` 闭合（w4 定级"kit 闸"提前兑现）**：w4 卡点
   "3-胞 gamma·W ≥ 0 需 cell3_bank 消费路径"——本波实证 cell3_bank 消费路径
   （cell3_from_ineq_thm）已在库且可经 hnl.1 直供，eta 逃逸由 mcell3 分支条件
   （CC_3_PROPS 已包）反驳，无需 MCELL3_DOMAIN 深件。
3. **`MCELL3_008` 卡点重述**：装配面已通（BumpP4.MCELL_BUMP_0 给 3-胞
   betaBumpV1 = 0、dihX/gammaX 桥在库、criticalWeight 核在库），余下缺口 =
   QZECFIC 系 bank 的 yOfX 桥（yOfX(gamma3fXDivSqrtdelta …) ↔ gamma3f 恒等式
   未在库）+ wtcount3Y = 3 支与双翼超临界支的 bank 盒覆盖缺口
   （QZECFICwt2A 仅覆盖 y6 亚临界）。bank 级缺口，下波侦察 or 新 bank。
4. **`real_model_quqy/quqy_sym`**：仍卡 gg_mcell 分解（GG_MCELL_GENERAL 桩）
   + gamma4fgcy_POS 桩；3a/3b 闭合解除其一前提债，定级维持"中"。
5. **`real_model_cell23/cell23_008/GAMMAX_008a/b`**：卡 0.008·dihX ≤ gamma·W
   数值链（QZECFIC 直接消费 + yOfX 桥），同 MCELL3_008 缺口；w4 定级维持。
6. **`real_model_txq/tew/pema/pemb/gr/gamma10/gamma11`**：卡 GG_MCELL_GENERAL
   （语句级链，w5 已立 SF 候选勿重复立项）与 MCELL3_008，维持 w4 定级。
7. **`CC_3_SUM_SET/CC_3_SUM_fn/EDGE_IMP_K23/CC_2_PROPS`**：kit 结构件维持
   桩面；EDGE_IMP_K23 可侦察 NO_4CELL_IMP_K3 的对偶拆分（本波未触）。

## SF 提案

无（零陈述变更；w5 已立 beta_bumpA_yP25 / beta_bumpA_y_sym23 两候选不重复）。

## 雷区与仪器（本波新增实录）

1. **lake-manifest.json 不入 git**：git clone 后首跑 lake 会"删包重克隆
   mathlib"（w4 雷区 5 的真因）。处置 = APFS 重拷前波工作区
   `.lake/packages/mathlib` + 拷其 lake-manifest.json（与暖 .lake 配套）。
2. **`.getD` 链作函数实参必须括号化**：`dist x.getD 0 0 y.getD 1 0` 左结合
   解析为 ((dist x.getD) 0) 0 …，报"Function expected"；全部写
   `dist (x.getD 0 0) (y.getD 1 0)`。
3. **`{{a},{b},{c}}` 字面 ≠ insert a (insert b (insert c ∅))**（可证 ≠，rw 后
   exact 报 Type mismatch）：跨形匹配用 `simpa using h`/`simp` 归一。
4. **`rintro (rfl | rfl)` 第二支陷阱**：`e ∈ insert a ∅` 的第二支 `e ∈ ∅`
   不是 eq，rfl 模式报"invalid equality proof"；需具名 + absurd。
5. **simp [h] 自指循环**：h : A = [A.getD 0 0, …]（RHS 含 A）时 simp [h] 嵌套
   失败；heads 改走 EL_CC_UH（barV 谱系）三连。
6. **hnl 铁律**：`pack_nonlinear_non_ox3q1h` 是未证 bank 合取（cell3_bank ∧
   tsk_bank ∧ grk_bank ∧ rest），凡无 hnl 前提的桩不能消费带 hnl 的在库件
   ——需抽 hnl-free 核心（本波 p25w6_weight3_core 即此设计）。
7. **继承前波字节 ≠ 已验证**：w5 终稿从未绿编（7 处编译错误），接手波必须
   首轮全文件编译先把基线打绿，再谈新增。
8. **内存 <50% 全程未达标（16–37%）**：`lake env lean` 单文件检查按 w4 先例
   在持锁期间 nice -n 19 执行（不产 olean、不动 .lake/build）；`lake build`
   严格走锁排队。

## import 申报

无新增 import（七枚闭合消费的全部真件在本文件或既有 import 闭包
PA2/PA4/PA11/PA15/PA18/PA20/PA21/Statement 内）。

## 交付清单（本目录）

- `PackingAuto25.lean`（终稿，MD5 见 MD5SUMS）
- `DELIVERY.md`（本文）
- `APPLY.md`（闸命令 + 探针用法）
- `probe_w6.lean` / `probe_final.log`（标准 olean 探针 + 七枚全绿实录）
- `MD5SUMS` / `BASE_COMMIT.txt` / `PROGRESS.md` / `TASK.md`
- `probe_inline2.log`（内联探针实录：十行全标准三，零 sorryAx）
- `pa25check2/3/4.log`（三轮编译日志；pa25check4 = 终验 EXIT=0）
- `lockbuild.log / lockbuild2.log`（锁构建排队实录）
