# DELIVERY — casebank-close-w1（SF-C3 §82 + TAUSTAR 三桥 + CASE_4/5/6 落体 kit）

- 状态：**完工**（/tmp 验证全绿；主仓 tracked 零改动；零 lake 调用）
- 基线：主仓 `884074a4`；输入快照：la23prereq-w1 / la24casebank-w1 / sfc1c2draft-w1
- 交付核：LA24 CASE_4/5/6 三件从「装配体验净」推进到「**闸即可落**」——
  ① SF-C3（§82）def 保真修复立案级草案 + 两形态规范化 patch（均
  apply --check PASS）；② 81a+§82 修后形下 TAUSTAR 三桥**填体完成**（通用
  d 部分恒等式 ~120 行 + 通用核，probe A 三实例 axiom 面全标准三）；③
  CASE_4/5/6 落体 kit 三份六段（修后形装配体端到端验净：LA24' 全文件编
  译过 + axiom 面实测 = 标准三 + 仅传递 sorryAx）；④ 落库序列 + M0 账 +
  LA23 多方避让图（CLOSE-PLAN §4-6）。

## 交付物索引

| 文件 | 内容 |
|---|---|
| `PROPOSAL-C3.md` | §82 全文草案（三元对账 / 机检 / 消费面普查 / 两 patch / 风险 / 状态） |
| `patches/82-stablesy-d-fidelity.patch` | §82 分案形（+31/−14，仅 LA23；81a 落库后用；沙箱 81a 态 apply --check PASS） |
| `patches/81a+82-combined.patch` | 并案形（+137/−138，LA23+LA36 = 81a 原版 + d 槽折入；仓根 apply --check PASS）；**两形互斥** |
| `CLOSE-PLAN.md` | 三桥/三 CASE 状态 + 端到端 axiom 账 + 落库序列 + M0 账 + 冲突面/避让 |
| `kits/CASE4-kit.md` `CASE5-kit.md` `CASE6-kit.md` | 三案落体 kit（diff / 闸命令 / commit 草案 / 探针原文 / 影响账 / 冲突面） |
| `drafts/` | 探针原文 + 输出全档 + LA23'/LA24' 落位文本（ins_*.lean）+ 生成器 |
| `PROGRESS.md` | 车道时间线 |

## 核心判词

1. **§82 判定**：def 移植失真（d 槽），A′·分级 B；修后形下桥可证性实
   证完成（非仅「估 100 行」）：d 恒等式 = d 槽 rfl（FIDELITY-FIX）+ ear
   双负（k>3 两侧符号同 −1）+ J1_SY↔dsv 边和恒等式（witness 双射 j ↦
   j=0?k:j，环回二象性；J 对称合取消 pair 翻转，isScs 邻接合取不需要）。
2. **TAUSTAR 三桥**：81a+§82 修后形填体 = 通用核一次成形 + 三桥各 3 行；
   /tmp overlay 端到端验净。
3. **CASE_4/5/6**：装配体换真引（HDPLYGY port general-m + 五前置件 + 修
   后桥），LA24 +import LA36（acyclic）；axiom 面 = 标准三 + 仅传递
   sorryAx（源 = HDPLYGY-kit 两 NEEDS 件，巨人根 LA11:1489 / LA9:568-660
   / LA18:236 在册另工单）——**直源出列（M0 −3 口径），传递 taint 不计
   直源**（e2e-reachability-map.md 方法段口径，PA3 9→0 vs 锥 −1 的更正
   先例同源）。
4. **序列**：SF-81 → §82 → la23prereq 步 1-4 → 三桥 → CASE_4/5/6；LA23
   四方（81a/§82/la23prereq/本车道）hunk 两两不相交但基线递进，禁并行闸。

## 诚实红线记录

- 三案 axiom 面仍含传递 sorryAx（经两 NEEDS 件），如实挂注于 kit 第 ⑤ 段
  与 CLOSE-PLAN §3.3；「闭合但 taint 来自巨人」与「直源 −3」两个口径分
  开记账，未混用（e2e 方法段口径引用在案）。
- 巨人以显式假设/独立 NEEDS 件进装配体，零硬凑；孤立扇因子闭性形状存疑
  未立案（续守 la23prereq §8）。
- 零 admit/native_decide；全部探针 `#print axioms` 置 namespace 外。
- 本窗零落库（诚实账 M0 兑现 = 0；预期账在 CLOSE-PLAN §5）。
