# taum-kit-b-goref-w1 DELIVERY（2026-12-10）

## 判词
- **161 `1611600345x` = LANDED-READY**：`Taum161.StmtBridge.lp161_proved` rc=0，#print axioms = [propext, Classical.choice, Quot.sound]（零 sorryAx）；包含 2,387 F + 190 free 叶、67 shards、Root、Delta/Delta34 多凹性引理、Num1Y5/Y6（20+20 叶）。
- **260 `2608321088x` = LANDED-READY**：`Taum260.StmtBridge.lp260_proved` rc=0，axioms 标准三（零 sorryAx）；3,406 F + 225 free 叶、97 shards、Root、upsX_pos_box_ext、Num1Y4（10 叶）。
- **350 `3508342905` = BLOCKED（方法级终判，证据完备）**：见 ERRATA-3/4/5。本次 patch 排除。
- Nli 接线 2 条：`nliLp_1611600345x` / `nliLp_2608321088x` sorry → 真证（岛池编译验证，结果见 §验证）。

## ERRATA 链
1. **π/4 分裂被 halfatn 取代**：分裂恒等式分支条件（plus: arg>−1 / minus: arg<1）在 PosTree6 叶结论（仅 box mem）下需每叶多项式符号证书；已落库 `AtanHalf.arctan_halfatn` 为无条件恒等式（HEAD，标准三，HOL atn.hl 原生）。仅新增体形式推论 `arctan_halfatn_body`（非 rfl：unfold halfatn; rw [pow_two]）。
2. **叶数偏差**：S0 固定分割直接换 halfatn 失败 390/244 叶（变换后 arg 变宽 → atan 二阶/一阶膨胀 ≈3×：同叶 root e 2.6→8.4、infl 0.12→0.357）⇒ 必须重搜索。实测 161 2,387（非 1,958）、260 3,406（不变）、350 见下。
3. **350 b 常数 ERRATA**：S0 a4_350_search 用 −0.1503，真值 −1.503（LpIneqProps:1302 字节核；search350.py:13 原为 −1503/1000）⇒ S0「350 F 712」无效。
4. **350 y4=3.01 钉死证伪**：num1(a=0.7573, y4) 在 [3.01,3.36] 变号（(2.52,2,2,3.36,2,2) → −1119.4；y4=3.01 +2616.1）⇒ 5D 钉死树（F 2,804 + P 178）前提失效。
5. **350 6D 定价 + 凹性探针（BLOCKED 终判证据）**：无帽 6D 搜索 57,389 cert 叶（F 51,130 / P 6,259，minF 1.415082e-06，minP 6.631956e-04，759 s，4.78× 帽 12,000）；y4 凹性路线探针脏（F''>0 落 F 区 38/76 点、端点性质 5 次违反 worst gap 0.02367）。均入 logs/ 与 out/。

## 验证（岛池）
- 161：Base/Kit/F0..F4/AF0..AF8/Common/Delta/Delta34/Shard00..66/Root/Num1Y5/Num1Y6/StmtBridge 全 rc=0 err=0；关键 axioms 均标准三。
- 260：Base/Kit/F0/AF0/Common/Shard00..96/Root/Num1Y4/StmtBridge 全 rc=0；关键 axioms 标准三。
- 探针：Probe161（Shard00 64 叶）rc=0，shard_pos/shard_covers 标准三；负控 2 条真拒（全箱单叶 boxOkB 假、坏 sqrt 参数 packed K2T 假）+ Delta 负控（40<33.917 false）。
- Nli：岛池 Kepler/Nli/Assembly/Nli 编译（结果见 §验证2）。

## patch
- `/tmp/taum-kit-b-goref-w1/patch.diff`（HEAD 锚 b817982c1），205 新文件 + Nli.lean 1 修改；双侧 a/lean b/lean；`git apply --check` OK；主仓 working tree 零残留。
- olean 清单位于 out/patch_manifest.json；由编排者统一入池。

## 验证2（Nli 接线，岛池）
- `Kepler/Nli/Assembly/Nli.lean`（岛池，wired）rc=0 err=0 wall≈297s RSS 14.8GB。
- `#print axioms Kepler.Assembly.nliLp_1611600345x` = [propext, Classical.choice, Quot.sound]
- `#print axioms Kepler.Assembly.nliLp_2608321088x` = [propext, Classical.choice, Quot.sound]
（零 sorryAx；两条声明均由原 sorry 改为经 `CertifiedIneqHolds`/`lpIneqProp` 表 + `lp161_proved`/`lp260_proved` 真证。）

## patch 终态
- patch.diff 锚 HEAD `01a62de47047a688beeb343f6335db35389f9d13`；205 新文件 + Nli.lean（+11/−3：2 imports + 2 proof bodies）；`git apply --check` OK；Nli hunk 仅含本车道增改（无回滚他车道内容）。
- SHA256(patch.diff) = ccc598d34633964c12c4bbd4277b49869d75e87fb0e36feef7fcc7b1832bf0a6。
- olean 清单 = olean_manifest.txt（206 条：Taum161 94 + Taum260 105 + Nli 1 + 其它；由编排者统一入池）。
