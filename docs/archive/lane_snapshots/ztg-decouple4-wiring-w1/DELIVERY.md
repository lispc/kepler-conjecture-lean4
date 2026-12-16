# DELIVERY — ztg-decouple4-wiring-w1（2026-11-19）

## 判词：BLOCKED（实质差，按工单 stop rule 停手报裁）

- **目标回顾**：工单要求真证 `nliRestZTGIJCF4_0_0_1_1`（Assembly.lean:1795）与
  `nliRestZTGIJCF4_1_1_0_0`（Assembly.lean:1738），宣称「两债内核义务均已落库
  （57eded64），纯接线即可 SORRIED −2」。
- **实际结果：SORRIED −0。两行 sorry 原样未动，主仓 tracked 零改动，无 patch.diff**
  （删除面纪律：未被真证的声明一行不删）。
- 停手依据 = 工单自己的 stop rule：「若有实质差 ⇒ 停下报我」。比对结论：
  **签名比对本身 PASS**（两义务定理与 bank 的盒形义务结论逐字一致，见
  Evidence.md §1），**但消费链在 bank 层断**——已落库的 ztgG 盒义务只是
  **dihY 半边**，而 bank 主支还需要 **γ4 半边**，后者不在树内。纯接线不可达。

## 核心发现（三层）

1. **签名比对 PASS**：`ZTGPruneGlue0011.ztgG_box_0_0_1_1` 与
   `BernsteinRoot1100.ztgG_root_1_1_0_0` 的盒端点/q/变量序/结论形与
   `NliBanksZTGIJCF4Dih` 里 bank 消费的 `ztgG_box5` 形结论**完全一致**
   （0_0_1_1: q=36/25, x2,x3,x4∈[4,3969/625], x5,x6∈[3793/625,8]；
   1_1_0_0: q=64/25, x2∈[4,3969/625], x3,x4∈[3793/625,8], x5,x6∈[4,3969/625]；
   小数/分数两种写法同值：6.0688=3793/625、6.3504=3969/625、
   7.02674064=43917129/6250000）。
2. **消费链断层**：bank = `γ4/w + m·β_lb > a5 + b5·dihY` 主支（rad2 支已在
   `ztg_*_rad2_refuted` 逐条证假，主支不可选）。该主支两半：
   - **dihY 半边**：`ztg_dihY_1_1_0_0 : 1.008 ≤ dihY` / `ztg_dihY_0_0_1_1 :
     0.875 ≤ dihY` **已在树内闭掉**（`decbc61c`，NliBanksZTGIJCF4Dih 自带
     32 角点证书路线）。57eded64 的两条 ztgG 盒义务是**同一盒事实的第二条
     独立内核证明**（Bernstein 路线），对债面**零增量**——dihY 半边不缺件。
   - **γ4 半边**：需 `γ4 ≥ 0.05`（1_1_0_0 盒）/ `γ4 ≥ 0.065`（0_0_1_1 盒）
     （常数出处：Dih 模块四条 ztg_dihY_* docstring「Consumed with γ4 ≥ 0.05
     (trio) / γ4 ≥ 0.065 (0011)」）。γ4 = volY − vol4f 超越（solY/dihY/lmfun），
     **全树检索无任何 ZTG 盒 γ4 下界定理**（Evidence.md §4）。这正是排队项
     「ZTG γ4 解耦 4」（pq §1：「dihY 半边已落；优先消费 A/B 的联合/凹性结果」）。
3. **派发自相矛盾**：joint-6 侦察（`acd53303`，18:03）已明文修正前提——
   「ztgG 多项式只证 dihY 半边、γ4 超越无 Bernstein 叶——『root/剪枝叶 =
   每债主交付』不成立」；本工单（`776d4a98`，18:23）仍按被修正的旧前提
   （「义务已内核成立只差 bank 消费」）派发。fd9c03a4 的「0_0_1_1 距 -1 只差
   bank 接线」同源。

## 机器证据（probe_blocker，RC=0，wall 4.10 s，峰值 RSS 5.6 GB，error 0）

```
'Kepler.Text.ZTGPruneGlue0011.ztgG_box_0_0_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.BernsteinRoot1100.ztgG_root_1_1_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'bank_1_1_0_0_residual_of_dihY_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'bank_0_0_1_1_residual_of_dihY_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 两条已落库义务公理面亲验恰标准三（义务本身是真的）。
- 两债 `ztgW = 3`、`ztgM = 0`（norm_num）⇒ β_lb 退场。
- certified-D margin 全 PASS（norm_num）：
  `a5 + b5·1.008 = 0.011093 < 0.05/3 = 0.016667`（1_1_0_0）；
  `a5 + b5·0.875 = 0.017022 < 0.065/3 = 0.021667`（0_0_1_1）。
- **两条 residual 定理过内核**：hD（dihY 半边，在树 `decbc61c`）+ hG（γ4 半边，
  **缺**）⇒ bank。即每债的**精确剩余缺件被机器钉死为 hG 一条**。
- 环境注记：ZTGDihKit / NliBanksZTGIJCF4Dih 的 olean 当前不在 `lean/.lake`
  （LP 恢复链重建中），故探针以假设形式接入 hD；Dih 闭包按文件级读取核验
  （完整证明 + 尾部 axiom audit NliBanksZTGIJCF4Dih.lean:6048-6051）。

## 顺带勘误与可选资产

- **Bounds 常数过期**：`ztg_1_1_0_0_of_bounds`/`ztg_0_0_1_1_of_bounds`
  （exploratory D=1.1/0.88、G=0.06/0.08）在 certified dihY（1.008/0.875）下
  **不可消费**（1.1 > 1.008、0.88 > 0.875）。探针里的两条 residual 定理即
  certified-D 刷新版消费接口（G=0.05/D=1.008、G=0.065/D=0.875），可直接作为
  未来 γ4 车道（「ZTG γ4 解耦 4」）的验收面。探针文件在快照
  `probe_blocker.lean`，**可选落库件，等批，不入本 patch**（本工单零改动交付）。
- g4feas 侦察（pq 续~1240 段）已为 γ4 半边定标：ZTGIJCF4 四箱 k=2 Taylor
  可行（余量 +0.050292/+0.074140），但 131,072 叶/983 CPU·h，比角点表贵
  2–3 个数量级——与 pq §1 排队注记（「优先消费 A/B 的联合/凹性结果，不重开
  泰勒量产」）一致。

## 交班建议

两债的唯一活路 = 排队项「ZTG γ4 解耦 4」（γ4 ≥ 0.05/0.065 两盒证书）。
本车道已把它的消费接口与 margin 数字钉死；γ4 件落库后，接线才是真·纯消费
（residual 定理 hG 实参 + hD 取 `ztg_dihY_*` + Assembly 两行替换 ⇒ −2）。

## 快照内容

- `probe_blocker.lean` / `probe_blocker.log`（探针与编译日志）
- `DELIVERY.md`（本件）/ `Evidence.md`（签名比对表 + 消费链解剖 + 检索证据）
- 主仓改动：**零**；`git status` 与发车时一致（Iys* untracked 属编排者 LP 恢复链，非本车道）。
