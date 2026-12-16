# DELIVERY — `t11-box-memo-w1`（A2：显式 box 共享/记忆化 pilot）

> 车道：`t11-box-memo-w1`（A2，Lean 4.32.2，HEAD `3a2bbc03a`，1 张 T11 代表叶
> `Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0`，149 节点；纯 pilot，不接线）。
> 工作目录 `/tmp/t11-box-memo-w1/`；快照 `~/c17_backup/lane_snapshots/t11-box-memo-w1/`（0 symlink）。
> **主仓 tracked 零改动**；零 `lake build` / `auto_gate.sh` / 地图仪器；零新增
> `axiom`/`sorry`/`admit`/`native_decide`；不改陈述 / FQN / 既有定义；不减 SORRIED；不碰 certtm/`bb_arb`。

---

## §0 判词

**FAIL（限定对象：`T11Pilot/Leaf0`、Lean 4.32.2、当前 `Jet6`/`NLI6` 定义圈、box 求值优化）。**

- **A1 的前提被直接否证**：微基准（E2）显示 kernel 对**相同子项**（含 `let` 绑定值、
  同一 `List` 元素的同一指针）**只求值一次**——1 次 / 2 次 / 6 次同指针出现的
  kernel 时间 = 3.62 / 3.43 / 3.50 ms（`let` 版 3.75 ms）；只有**语法不同**的相等表达式
  才按次数增长（2 个=6.03 ms，6 个=15.3 ms）。⇒ 所谓「`dVB`/`dPB` 每节点实算 ~216 次」
  是**语法引用计数**，不是内核求值次数；landed checker 的 box 推导**没有被重复执行**。
- **两个 sound 的显式 box 记忆化实现都没有 2–4× 收益**（交错 kernel）：
  - 精确 box 字面量表 + 逐节点验证（`checkNLI6M`，soundness 已证）：**3 轮中位 37.7 s vs 26.2 s = 0.70×**（更慢）；
  - 累加器显式共享（`checkNLI6P`，存 `dVB`/`dPB`，无字面量、无验证，soundness 已证）：
    4 次交错 = 28.4/24.8/22.6 vs 同轮 Base 24.7/27.4/26.3 → 逐轮 0.87×/1.10×/1.16×，**≈1.0（噪声）**；
  - 圆整字面量 + 验证（`checkNLI6MR`，**测量用**，widening transport 未证）：ab2 3 轮 23.1 s（1.13×）
    但第 4 轮 26.9 vs 26.3（0.98×）⇒ 不稳定，且不能作为 sound 结果使用。
- **Q1 的 4.1× 上界不可达**：Q1 把 box 换成常量，**同时**把每个 Hessian 入口的 4 个
  `QI.mul` 变成零乘。分解轮实测：常量 box（UNSOUND 底）= **6.33 s**；只把 box 换成
  256-bit 圆整字面量且不验证（UNSOUND 顶）= **21.7 s**。也就是说**真实幅值的 Hessian
  区间乘法本身就 ≈ 16 s（~59%）**；box 推导 + exact-vs-rounded 的份额只有 ~4.6 s（~17%），
  不是 76%。任何 sound 的 box memo 仍须把每个 box 算一次（= 验证），landed 已经只算一次，
  所以 **sound box memo ≥ landed**。
- **不是数学 NO-GO**：只判「当前 checker 表示/当前定义圈内 box memo 无效」；不判 T11 分量表、
  不判 CertKit、不判 `checkNLI6` 语义、不判 DEF-FIX 新 checker。

## §1 基线复现（同机、同叶、同池；以同轮交错为准）

```
# landed 叶冷编
$ cd <repo>/lean && lake env lean --profile -j 1 --threads=1 \
    -o /tmp/t11-box-memo-w1/out/Leaf0_landed.olean \
    Kepler/Text/TaylorSecond/NLI6/T11Pilot/Leaf0.lean
RC=0  type checking 25.4 s  wall 33.48 s  RSS 7.63 GB  olean 1,176,008 B
'…Leaf0.leafCheck' [propext] / '…leafShape' [propext] / '…target_pos' 标准三
```

A/B 基线臂 `Base0`（import Leaf0 + 重跑 `checkNLI6 preC Leaf0.cert`，`decide +kernel`）：
**26.2 / 24.7 / 27.4 s**（3 轮交错，中位 **26.2 s**；wall 中位 32.5 s；RSS 7.57 GB；
olean 6,672 B）。A1 当日中位 19.6 s；本机今天并发车道更多（同轮交错用于所有对比）。

## §2 变体（纯新增模块，零既有定义改动）

| 文件（`/tmp/t11-box-memo-w1/src/`） | 内容 |
|---|---|
| `MDefs.lean` | 精确 box memo 表：`MBox`/`MEntry`/`checkBox`；`*G` 步把 box 作为显式参数（`dMulG`…`dAtanWideG`，`*_eq` 全 `rfl`）；`evalStepM`/`foldM`/`checkNLI6M` |
| `MSound.lean` | **`checkNLI6M_sound`**：`checkNLI6M pre cert memo = true → checkNLI6 pre cert = true`；`[propext, Quot.sound]`，零 sorry |
| `MDefsP.lean` | **累加器显式共享**：`PEntry (X, vb = dVB w X, pb = dPB w X)`；消费者读 `A.vb`/`A.pb`；无字面量、无验证；`checkNLI6P_sound`；`[propext, Quot.sound]` |
| `MDefsR.lean` | 圆整 box memo 变体（`roundQI`；**测量用，transport 未证**） |
| `Diagnostics.lean` | **UNSOUND 测量探针**：无验证（精确/圆整）/ 常量 box |
| `GenMemo(.R).lean` + `GenMain(.R).lean` | 编译器求值生成 memo 表（数据不被信任） |
| `MemoLeaf0(.R).lean` | 生成数据：精确 1,355,717 B / 圆整 110,962 B（55 条 `some`，94 条 `none`） |
| `Base0/ProbeM/ProbeMR/ProbeMNC/ProbeMZero/ProbeP/ProbeSound/NegCtlM.lean` | A/B、上界/底、soundness 端到端、负控 |

## §3 A/B（3 轮交错，kernel = `--profile type checking`；原表 `logs/ab2_summary.txt`）

| 臂 | 说明 | kernel（3 轮） | 中位 | 对基线 | wall | RSS | olean |
|---|---|---:|---:|---:|---:|---:|---:|
| `Base0` | landed checker | 26.2 / 24.7 / 27.4 | **26.2 s** | 1.00× | 32.5 s | 7.57 GB | 6,672 B |
| `ProbeP` | 累加器共享（sound） | — / 28.4 / 24.8 | **26.6 s** | 0.99× | 32.0 s | 7.48 GB | 6,752 B |
| `ProbeM` | 精确 memo + 验证（sound） | 37.7 / 38.5 / 36.2 | **37.7 s** | **0.70×** | 43.6 s | 7.58 GB | 6,944 B |
| `ProbeMR` | 圆整 memo + 验证（测量用） | 23.1 / 23.4 / 19.6 | **23.1 s** | 1.13×* | 29.4 s | 7.50 GB | 7,072 B |
| `ProbeMNC` | 精确 memo、无验证（UNSOUND 顶） | 34.4 / 36.2 / 32.7 | **34.4 s** | 0.76× | 40.3 s | 7.28 GB | 6,808 B |

> `ProbeP` round 1 因缺 `open BoxMemoP` 编译失败（探针文件问题，非 checker）；rounds 2/3 +
> 分解轮的 `ProbeP` 均 rc=0。所有对比用同轮 `Base0`。目标 2–4×：**未达**；两个 sound 变体
> 0.99× / 0.70×。
>
> \* `ProbeMR` 的 1.13× **不稳定**：ab2 三轮内它每轮都比同轮 `Base0` 快，但第 4 轮交错
> （分解轮）`ProbeMR` 26.9 s vs `Base0` 26.3 s = **0.98×**。⇒ 噪声带内，且 widening
> transport 未证，不作为 sound 收益。

## §4 成本分解（1 轮交错，`logs/diag_summary.txt`）

| 臂 | 做什么 | kernel | 说明 |
|---|---|---:|---|
| `ProbeMZero` | 所有 box = `dZeroI`（UNSOUND） | **6.33 s** | Q1 移植底（同时消灭真实乘法） |
| `ProbeMRNC` | 256-bit 圆整字面量、无验证（UNSOUND） | **21.7 s** | 真实幅值 Hessian 乘法 ≈ 基线 |
| `Base0` | landed | **26.3 s** | box 推导已由 kernel 共享、只算一次 |
| `ProbeMR` | 圆整 memo + 验证（测量用） | **26.9 s** | = `ProbeMRNC` + 验证（~5 s）= 0.98× |
| `ProbeMNC` | 精确 6k-bit 字面量、无验证（UNSOUND） | **35.5 s** | 大字面量项比 computed box 更贵 |
| `ProbeM` | 精确 memo + 验证（sound） | **42.2 s** | = `ProbeMNC` + 逐节点验证（~7 s） |
| `ProbeP` | 累加器共享（sound） | **22.6 s** | 1.16×（本轮；ab2 轮为 0.87×/1.10×，噪声） |

⇒ Q1 的 76% 差值 = **真实幅值 Hessian 区间算术**（~13 s）+ box 推导（~5–6 s），
后者已经只算一次。**“消除 216 次重复求值” 这个目标是空的**（本来就不存在）。

## §5 soundness（`#print axioms` 原文见 Evidence E7）

- `checkNLI6M_sound` / `evalStepM_sound`：`[propext, Quot.sound]`（⊂ 标准三，零 sorryAx）。
- `checkNLI6P_sound`：`[propext, Quot.sound]`。
- 叶子探针 `mcheck : checkNLI6M preC Leaf0.cert memo = true`：`[propext]`；
  `pcheck`：`[propext]`；`mcheckR`：`[propext]`。
- **端到端**：`ProbeSound.mtransport : checkNLI6 preC Leaf0.cert = true` 由
  `mcheck` + `checkNLI6M_sound` 得到：`[propext, Quot.sound]`（landing 池 rc=0）。
- **负控**：`memo.set 2 (some ⟨dZeroI, …⟩)` ⇒ `decide` proved false，RC=1，kernel 62.5 ms
  （在节点 2 的 `checkBox` 处失败）——验证不是空转。
- **不声称** `ProbeMR`/`ProbeMNC`/`ProbeMZero`/`ProbeMRNC` 的 soundness（后三者明确 UNSOUND
  测量探针；`ProbeMR` 的 widening transport 未证）。

## §6 预算自报

- island 编译 **~115 次**（`logs/*.err` = 98 + landing 链 17；每次 1 lean、`nice -n 19`、
  `-j 1 --threads=1`、`lake env`）；峰值 RSS **7.61 GB**（landing ProbeM 7.31 GB）；
  pressure 全程 1；0 `lake build`；0 `exec`；**0 symlink**
  （`find /tmp/t11-box-memo-w1 -type l | wc -l` = 0）。
- 并发：本车道任意时刻 ≤1 lean；其它车道 0–2 个。墙钟 ~3 h（含 guard 等待）。

## §7 UNRESOLVED

1. **大字面量项为何更贵**（`ProbeMNC` 34.4 s > `Base0` 26.2 s）：只测到时序；未做 kernel
   级归因（可能与 mpz 字面量的 hash-cons/复制有关）。不影响判词：两个 sound 变体都 ≤1.0×。
2. **`ProbeMR` 的 1.13×**：在 3 轮中方向一致（23.1/23.4/19.6 vs 26.2/24.7/27.4），
   但 widening transport 未证（A1 估计 600–900 行），且 13% 远低于 2×。不构成可用结果。
3. **其它叶/其它 checker**：只测 `Leaf0`；不外推。
4. **soundness 语义端**：`checkNLI6M_sound` 只 transport 到 `checkNLI6`；到 `target_pos`
   的语义栈由既有 `checkNLI6_sound` 续接（本 pilot 未重复）。
5. **A1 勘误**：A1 §8 的「kernel 对 let 不做记忆化」与「216 次/节点」被 E2 否证；
   Q1 的 4.1× 应改述为「常量 box 的上界」，不是「消除重复 box 求值的上界」。
6. **落库路径整链编译**：`git apply --check` PASS；在 APFS clone 池（14 GB CoW、0 symlink）
   里按 landing 模块名编译整链：MDefs/MSound/MDefsP/MDefsR/Diagnostics/GenMemo/GenMemoR/
   MemoLeaf0/MemoLeaf0R **全部 rc=0**；探针 Base0 28.1 s / ProbeM 43.2 s / ProbeMR 23.3 s /
   ProbeMNC 33.9 s / ProbeMZero 5.97 s / ProbeP 26.5 s / ProbeSound rc=0（mtransport
   `[propext, Quot.sound]`）/ NegCtlM rc=1（如期拒绝）。见 `logs/land_compile_summary.txt`。

## §8 交接

1. **不要再做 box memo / 字面量表**：kernel 已共享，字面量项更贵，sound 变体必付一次验证。
2. 要压 kernel 只能**减少每节点的算术量**（Hessian 通道数/乘法数/精度/证书化），属
   DEF-FIX / 新 checker / CertKit 域；A1 §9 的方向仍成立，但理由改成「减少算术」。
3. 可复用：`MDefs`+`MSound`（sound memo 模板）、`MDefsP`+proof（累加器共享模板）、
   `Diagnostics`（上界/底）、`gen/run_ab2.sh`、`gen/run_diag.sh`、`gen/mktable.py`。
