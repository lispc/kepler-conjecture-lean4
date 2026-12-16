# DELIVERY — la1reroute-w1（2026-10-28）

车道：la1reroute-w1（(c1) 上移装配点施工图：LocalConcl `_discharged` 装配层进
e2e 锥，LA1 注册表 22 件 B-装配清零通道）。基线主仓 `725699f4`。
主仓 tracked 零改动；零构建；探针 4 枚全 /tmp + LEAN_PATH 直调 lean。

## 交付物

| 文件 | 内容 |
|---|---|
| `REROUTE-PLAN.md` | import 图/无环双证（全树零 importer + 91/1429 模块闭包计算）、`JEJTVGB_p16_discharged` 逐位设计表、切换点 S1-S4（文件：行）、账目演变 151→157（新行 27 全名单 + 兑现序）、闸与提交切分 C1-C4、冲突面、(c2) 对比、phase-2 设计 |
| `drafts/JEJTVGB_p16_discharged.lean` | phase-1 正本草案（陈述逐字 + 21 实参映射 + 3 行包装；探针同文） |
| `drafts/OEHDBEN_stack_discharged.lean` | phase-2 草案（6 新链件 + 既有 `OEHDBEN_discharged`:1489 体改写 + a01 槽换装；完整可编译文本在 probe 4） |
| `probes/probe1_jejtvgb_p16_discharged.log` | `#print axioms` 双新定理 = [propext, sorryAx, Classical.choice, Quot.sound]，exit 0 |
| `probes/la1reroute_probe2.lean` + `probe2_subcone_reachmap.out` | 子锥精算（e2e_reach_map 遍历规则同构，根=新定理）：970 可达、SORRIED 43 行全名单（16 共用 + 27 新进锥） |
| `probes/probe3_eqdiag03_discharged.log` | `EQ_DIAG_STAB_6I1_03_discharged` 形状验证（WKEIDFT 支可行性），exit 0 |
| `probes/la1reroute_probe4.lean` + `probe4_oehdben_stack_v2.log` | phase-2 整栈 7 件 elaborate 通过，exit 0 |
| `PROGRESS.md` | 过程记档 |

## 一行结论

(c1) 施工图齐备且全栈探针验证：LocalConcl +2 定理（21 个 `_discharged` 出口
直接作 `JEJTVGB_case_breakdown_p16` 实参，桥零重建，probe 1 exit 0）→
Assembly 加唯一新边 `import Kepler.Text.LocalConcl`（无环双证）+ :6338/:6347
换名 → e2e 锥当日 **151→157（净 +6，中间态上浮，27 新行名单在案）**，
21 件 LA1 本体出锥；此后 LA18×5(+1)/LA24×4/LA29/LA32×3/LA33×11/LA17/anchor
按既有排队面每闭一根 −1，理想上限 130（= 今日 −21）。WKEIDFT 第 22 件需
phase-2 栈上移（probe 4 已验）+ LA24 v2 链落地方有兑现通道。推荐 (c1) 优于
(c2)（桥零重建 vs LA16 重造）；闸切分 C1(LocalConcl)→C2(Assembly+重扫) 可随
任一编译窗落，与 m1asm B 批同文件串行、与 A2 的 Assembly 编辑编译窗互斥。

## 关键新事实（对既有账面的修正）

1. **上浮数字修正**：sf78draft 估「净 +2~+4 行」；子锥精算实为 **净 +6**
   （漏计 OPP_IS_SCS_p33、XWNHLMD_MM_p33、YXIONXL2_p33、YRTAFYH_p17 四个
   中间链行）。请按 +6 立账。
2. **YXIONXL3_concl 新行附带即期杠杆**：其净出口 `YXIONXL3_discharged :=
   @YXIONXL3` 已在且 CLEAN，CNICGSF 族经 LA18 的 `YXIONXL3_concl` 输入进锥
   ——LA18 侧 5 处改引即可再 −1（波 1 面，不在本车道）。
3. **LocalConcl:1489 已有 `OEHDBEN_discharged := OEHDBEN`**（OEHDBEN_concl 的
   90 表 WIRE）——phase-2 不必新建该名，就地改写其体即可把 WKEIDFT 支的
   消费点上移。
4. **WKEIDFT 消费点结论**：`EQ_DIAG_STAB_6I1_03_discharged` 形状可行
   （probe 3）但今日 axiom 净 0（HOLD↔HOLD 对换）；净 −1 兑现前置 =
   phase-2 栈上移 + LA24 v2 链真证，二者缺一不可。

## 纪律披露

未运行任何 lake 子命令；未建 worktree / symlink `.lake`；未触碰 `lean/.lake`、
A2 锁与文件（工作树仅既有 `?? lean/Kepler/A2QITNPEAGlue.lean` 在飞件，本车道
未增删）；`#print axioms` 置 namespace 外、探针未 `open Classical`；
账目 157 为静态子锥精算（与 e2e_reach_map.lean 遍历规则逐行同构），非重跑
全图——精确数字以 C2 落库后 `lake env lean scripts/e2e_reach_map.lean` 重扫
为凭（验收断言已写入 REROUTE-PLAN §4 C2 行）。
