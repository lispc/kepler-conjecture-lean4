# DEF-FIX 章程 · NLI6 证书表示层（tag-7 literal hand-off / 无除法一元数据 / balanced terminal）

立案：2026-11-30。用户明批「被这个表示层 DEF-FIX 卡住：要么批这个 DEF-FIX（改变 6D 证书对象）：批」。
触发：`6d-segmented-fold-w1`——Step 4 的墙表征被修正（**fold 本身默认限额全 decide**，
`p7_fold_take` take 240 全 true；墙 = **jet 数据 force**，预算 ≈60 mul 链积 / ≈11 sum 加法）；
分段 fold 已把 95-mul 乘积链与 literal/link 关到默认限额（`ChainCheck264` 40.07 s/9.41 GB），
但 `dSqrt`/`dInv`/线性求和 `dAdd` link **逐 op** 超预算（`qi_inv` 除法与 `dVB` force 本身
在预算边缘），更细分段无解。

## 1. 对象与变更

- 对象：**NLI6 证书表示**（`Nli6d/Cert6Defs`/`Cert6Leaf`/`evalStep`/`Sem` 数据步）。
  NLI6 资产**未落库**，无 byte-compat 约束；**禁止**改任何已落库声明/定义
  （`checkNLI_sound`、3D `checkNLI2`、wt0/wt1 资产零改动）。
- 三杠杆（按 `6d-segmented-fold-w1` 实测优先）：
  1. **tag-7 literal hand-off**：一元输出（sqrt/inv/trans 的出栈 jet）允许证书携带
     字面量 jet（`dVB`/`dPB`/`dErr` 直接给数），核内只校验其与父节点的关闭等式，不重算；
  2. **无除法一元数据**：inv 节点改为证书携带倒数 jet/区间（核内乘法校验），不调 `qi_inv`；
  3. **balanced terminal**：终端比较树平衡化（仅当 1/2 不够时）。
- 允许新增 tag/字段/格式（NLI6 未落库）；文件路径应在落库前迁到 `Kepler/Text/TaylorSecond/NLI6/`
  （现状 `lean/Nli6d/` 为车道布局）。

## 2. 闸门（按序）

1. 表示变更 + soundness（`checkNLI6_sound` 或 Seg/Chain 等价）**标准三、零 sorryAx**；
2. **决定性**：big264Cert 在**默认限额**（无 `maxRecDepth`/`maxHeartbeats` 提限）下
   **全 decide**（`ChainCheck264` 级或整体更好）；
3. 229 节点 6D 首叶 `checkCell6` 通过 + 成本实测（对比 15.81 s/134 G/8.27 GB）；
4. Audit/成本入账；注明落库前置 = Step-4 `Nli6d/*` 集落地 + 路径迁移。

## 3. 禁止

改 `checkNLI_sound`/3D 证书格式/已落库声明；新增 `axiom`/`sorry`/`admit`/`native_decide`；
`maxRecDepth`/`maxHeartbeats` 提限；`lake build`；主仓 tracked 改动。回滚：表示 patch 独立
commit；闸 2 失败只留诊断，不动 Step-4 集。

## 4. 顺序

Phase 0 精确模型（逐 op 预算表；选杠杆组合）→ Phase 1 表示变更 + soundness →
Phase 2 big264 全 decide → Phase 3 首叶/成本。

## 5. 预期

big264Cert 默认限额全 decide；6D 首叶成本持平或更好；解锁 41 条 6D 债的批量路线
（cheapest-4 等可随后排产）。
