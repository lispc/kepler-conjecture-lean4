# DELIVERY — Lane A2-W2a（2026-10-25）

任务：修复 `Kepler/Interval/CertG.lean` 两枚 TM 教学 demo（:248/:420 `decide` 判
false），解除 nli rest 9（QITNPEA 3725403817）证书构建链阻断。任务书：
`TASK.md`；前置交接：`../a2-rest9-w1/RUNBOOK-G4.md` §0/§1/§3。

## 一、三分类结论：**重烤成功**（选项 A；无卡桥项）

| # | 项 | 结果 |
|---|---|---|
| 1 | 选项 A：两枚 demo TMParams mantissa 重烤 | **成功**。`lake build Kepler.Interval.CertG` 自然 EXIT=0（8665 jobs，4.8s 热编） |
| 2 | 链通验证（第一批真证书分片） | **Base EXIT=0（3.4s）→ Shard1 EXIT=0（1371s）→ Shard2 EXIT=0（691s）**，阻断解除实证 |
| 3 | 兜底（选项 B 删 demo 声明） | **未动用**，8 个声明零删除，陈述冻结达成 |

 axiom 审计（构建日志原样）：两枚 demo 收官件
 `Kepler.Interval.exGTM_end_to_end`（:283）、`Kepler.Interval.exTM1B_end_to_end`
 （:466）`depends on axioms: [propext, Classical.choice, Quot.sound]` —— 标准三，
 无 sorryAx。工作区唯一 tracked 改动 = `Kepler/Interval/CertG.lean`
 （`git status` 干净其余；**本波零 git 写操作**，仅只读 `git show`/`git diff`）。

## 二、根因与重烤方法

**根因**：两枚 demo 的 `TMParams` 写于 TM0 语义（456011b5）；SF-42（3e8cdca6）
把 `TaylorM.sqrt` 的三枚根 mantissa 消费点切换为 `Dyadic.sqrtRel`（固定 2⁻⁸⁰
相对粒度：radicand 按值移 `2¹⁶⁰`，证书 `= [s, s+1]·2^(e/2−80)`）。旧的小 mantissa
（`2`/`16` 等）在新检查下不满足 `s² ≤ d.m·2¹⁶⁰·2^(d.e%2) < (s+1)²` → `sqrtRel`
返回 `none` → `evalTM` 返回 `none` → `checkPosTM = false` → `decide` 判假。
这正是 3e8cdca6 提交信息里"舰队 197 模块/18,477 TM 站点重烤 = 尾波排队"的两枚，
同类修复先例 = 同提交 `C549Mono.lean` +15/−15 纯 mantissa 重烤（本波 diff
+15/−9 与其同构）。

**重烤方法（一句话）**：锁内编译态探针 `rebake_probe.lean`（`lake env lean`，因
`Nat.sqrt` 不内核归约只能编译跑）调用库内 `evalTM` 取 radicand 子模型**实际产出的
dyadic 表示**，再以 CertTM.lean:4160 `sqrtMantissaRel`
（`⌊√(d.m·2¹⁶⁰·2^(d.e%2))⌋`，`sqrtRel` 消费契约的精确逆，文档保证
`sqrtRel d (sqrtMantissaRel d)` 对 `d.m ≥ 0` 恒过检）算出 `slo/shi/sc`，
同探针复核 `checkPosTM = true` 后落行；`o1`/`o2` 照 C549Mono 先例不动
（recip 粒度只影响界宽不影响可靠性，旧值已够）。

重烤依据的子模型实测（探针 `diag` 输出）：

| demo | radicand 子模型 fB | W | c = fB.lo−W | slo=shi | sc |
|---|---|---|---|---|---|
| `exGTMP`（√x−x/4，[1,2]） | 点 `⟨3,−1⟩`（=3/2） | 1/2 | `⟨2,−1⟩`（=1，未归一） | `⌊√(3·2¹⁶¹)⌋ = ⌊√6·2⁸⁰⌋ = 2961251394931780780844082` | `2⁸¹ = 2417851639229258349412352` |
| `exTM1BP`（√(x²+y²+1)−z） | 点 `⟨256,−8⟩`（=1） | 1/32 | `⟨992,−10⟩`（=31/32） | `⌊√(256·2¹⁶⁰)⌋ = 2⁸⁴ = 19342813113834066795298816` | `⌊√(992·2¹⁶⁰)⌋ = 38076365690967089655519065` |

（注意 `c` 的未归一表示 `⟨2,−1⟩`/`⟨992,−10⟩`：dyadic 减/乘不归一，mantissa 恰恰
要对**这个表示**取——这正是必须用库内 `evalTM` 实测而不是手算数值的原因。）

## 三、diff 说明（详见 APPLY.md；`git diff` 形态 +15/−9，3 hunks）

1. **Hunk 1（`exGTMP` def 行 −1/+1 + docstring −4/+5）**：mantissa
   `⟨2,2,2,-3,-2⟩ → ⟨2961251394931780780844082, 2961251394931780780844082,
   2417851639229258349412352, -3, -2⟩`；`o1=-3/o2=-2` 不变。docstring 旧 mantissa
   描述已失真，照 C549Mono 先例改写为 SF-42 重烤注记（center/点封闭/envelope/c
   等不变量照抄，均仍成立）。
2. **Hunk 2（`exTM1BExpr` docstring 末句 −2/+3，纯注释）**：旧句 "`√(248·2⁻⁸)`
   mantissa 15`" 是旧语义（var 子模型 fB 为区间）产物；现行 fB 是中心点，句子纠偏。
3. **Hunk 3（`exTM1BP` def 行与 docstring −2/+3）**：mantissa
   `⟨16,16,31,-4,-12⟩ → ⟨19342813113834066795298816, 19342813113834066795298816,
   38076365690967089655519065, -4, -12⟩`；`o1=-4/o2=-12` 不变。

陈述零改：`exGTM_cert`/`exTM1B_cert` 两行 `theorem … := by decide` 原样；8 个 demo
声明（`exGTM_cert`/`exGTreeTM`/`exGTreeTM_covers`/`exGTM_end_to_end`/
`exTM1B_cert`/`exTM1BTree`/`exTM1BTree_covers`/`exTM1B_end_to_end`）一个未删。
TMParams mantissa 是证明参数数据（RUNBOOK §0/§1 已定性），改它不是改陈述。

## 四、给 W2b（40h 分段构建）的接口注记

1. **前置已满足**：RUNBOOK §3 的前置"§1 CertG 补丁已落地"即本波交付；W2b 无需再
   碰 CertG。分片叶走 `checkPos`/`coversB_sound`/`bb_soundG`（bb_arb 主路径），
   与本次重烤的 `checkPosTM` TM 语义无关——重烤不改变任何分片的构建行为，只解封
   import 链 `ShardK → Base → CertG`。
2. **驱动脚本**：`segbuild.sh`（本目录）= RUNBOOK §3 单条可重复命令
   （`lock_build nice -n 19 lake build Kepler.Interval.Cases.CQITNPEAx3725403817`）
   + 段前后 olean 进计数（0→2776）+ 计数满 2776 且 EXIT=0 时自动跑完工自证探针
   （`#print axioms Kepler.Interval.Cases.CQITNPEAx3725403817_pos`，期望标准三）。
   每段重复 `bash segbuild.sh` 即可；harness 60min 杀后台属预期，重跑无损失。
   `LEAN_ROOT` 默认 `/tmp/a2-rest9w2/repo/lean`（本波链通验证克隆，基线 429cc4cb；
   注意与 W1 交书里的 `/tmp/a2-rest9/repo/lean` 是两个克隆，用本波这个，CertG 补丁
   和已建 olean 都在里面）。
3. **已建缓存可直接续跑**：本克隆现已含 CertG/Base/Shard1/Shard2 olean（计数
   3/2776），分段构建从第 4 枚起跑，不用重来。
4. **雷区照抄**（A1 #389/#399 + SF-42 (e)）：lake 按 Shard 编号降序先建，完成顺序
   不代表缺件，判断完成只看计数；不要同时 `lake build Kepler.Assembly`（内存叠加）；
   主仓回灌 olean 前先核源 md5 一致，回灌后以真实重放为准。
5. **体量预期**（A1 实测外推）：2,775 分片 / 965 MB → 38–45h；全树 olean
   ~15–16 GB，开工前确认磁盘余量。
6. **本波实测单 shard 耗时**：Shard1 1371s、Shard2 691s（12 核、nice 19、锁内）——
   比注意：单 shard 波动大，段末计数比耗时许估更可靠。

## 五、交付物清单（本目录）

| 文件 | 说明 |
|---|---|
| `CertG.lean` | 修补后全文副本（md5 `8576a3fe6c84428b18c59598d7e166a3`，与车道工作区逐字节一致） |
| `APPLY.md` | 落库草案（LANE_FILES/GATE_ROOTS/THM + 全披露 diff + 通道说明：编排者热修） |
| `segbuild.sh` | W2b 分段构建驱动（锁内单条命令 + 进计数 + 完工探针） |
| `rebake_probe.lean` | 重烤探针（`lake env lean` 编译态跑；证据件，可复跑复核 mantissa） |
| `DELIVERY.md` | 本文 |
