# DELIVERY — `ox-hol-faithful-engine-w1`（HOL 叶层通用引擎 · y4 族 pilot）

> 车道 `ox-hol-faithful-engine-w1`（2026-12-02；Lean 4.32.2，单 lean，异步长任务）。
> 工作目录 `/tmp/ox-hol-faithful-engine-w1/`；快照
> `~/c17_backup/lane_snapshots/ox-hol-faithful-engine-w1/`。
> **主仓 tracked 零改动**；未跑 `lake build` / `auto_gate.sh` / 地图仪器；
> 零新增 `axiom` / `sorry` / `admit` / `native_decide`；不改陈述 / FQN。
> 池：主仓 `.lake/build/lib/lean/Kepler` 的 APFS 克隆（`cp -Rc`，0 symlink），
> `LEAN_PATH` = 克隆 overlay 第一 + 主仓 lake 其余 entry；单文件 `-o` 岛编译。

---

## §0 判词（预注册目标：y4 族叶数 ≥10× 下降且 root 闭）

**A/B 叶数：旧 8,608 → 新 8,608（1.0×，0% 下降）⇒ 闸 FAIL。**

对象口径：pilot 族 = fleet 的 `-f''/S > 0`（box1，B=0.129913），**不是**最终
`hbnd : f'' ≤ K`；从 `-f''/S` 到 `c2_mfuna` 二阶导的解析桥（P3）仍是独立缺口。
按工单「若只降 <2× … 记录通道（均值项 / 误差项 / 分裂）并止损」，本车道止损，
交付 engine + 定量通道证据 + 可达性 oracle；**不判数学 NO-GO，不外推其它族**。

**根因（定量，非猜测）**：HOL 的叶层机制（一阶均值形式 + 精确二阶误差项 +
最宽维二分）**在我方已经就是 fleet 用的那个引擎**——

- `HOL2JetN`（`Sem.lean:79`）= HOL `m_taylor_interval`：centre value `v`、
  **centre** gradient `g`、whole-box Hessian `e`；
- `dInfl`/`dVB`（`Jet6.lean:76-80`）= HOL `eval_m_taylor_error` /
  `eval_m_taylor_bound`（`informal_taylor.hl:123-165`）；
- `dSlackOk`（`Jet6.lean:89`）+ `pos_of_slackN`（`Sem.lean:552`）=
  HOL `check_cell` 的 pass 分支（`informal_search.hl:102-145`，`taylorN_lower`）；
- fleet 搜索（`ox-chainidx2-fleet-w1/scripts/full_search.py:32-33`）用的
  `lb = Jf.v.lo - (sum2q + errq/2)` 与最宽维中点二分（`:49-57`）逐式相同。

所以「缺均值形式 / 缺精确二阶误差 / 缺最宽维二分」这个前提对 y4 族**不成立**。
实测瓶颈是**认证 Hessian 通道 `e` 的区间依赖膨胀**：

| 通道（depth-6 最坏 cell） | 实测 | 真值（80-dps AD） | 膨胀 |
|---|---:|---:|---:|
| 一阶项 `sum2q = Σwᵢ|gᵢ(c)|` | 6.69067e-3 | 6.69067e-3 | **1.00000005×（精确）** |
| Hessian 通道 `max|e|` | 490.96 | 3.462e-2 | **14,181×** |
| 二阶项 `errq/2` | 33.876 | 2.051e-3 | **16,515×** |
| 叶 slack | **−33.85** | — | — |

tightest fleet leaf（depth 13）：`sum2q` 1.00000005×、`max|e|` 2.518 vs 3.310e-2
= **76×**、`errq/2` 2.786e-2 vs 3.848e-4 = **72×**、slack +4.96e-7。
**一阶通道是精确的，二阶通道是唯一瓶颈。**

**可达性 oracle（同分裂规则、同目标、把 `e` 换成精确 Hessian）**：
**72 叶**（depth 5–9，min lb +2.86e-4，143 evals，159 s Python）=
**119.6× 下降**。⇒ 10× 闸在数学/表示上**可达**，缺的是一份**紧的认证 Hessian**，
不是叶公式、不是分裂、不是逐叶速度。

**两条收紧 Hessian 的候选路线都实测失败（本车道止损）**：

1. **三阶 Taylor 模型**（order-3 jet：`v,g,e,t` + `VB/PB/EB` 传播）：
   depth-6 root `max|e₃| = 2.05e41`、`max|t₃| = 2.07e42` —— 正反馈爆炸
   （`t` 经 `EB` 放大 `PB/VB`，再放大 `t`）。真值 `|T|` 只有 0.29–0.58。
2. **符号微分 AST + 复用现有二阶 kit**（6 个梯度 AST，~1,484 节点/个，
   加 sound square 节点绕过 `inv(a²)` 跨零）：root `max|e_grad| =
   1.12–1.58e7`，真值 `|T| = 0.29–0.58` ⇒ **~4×10⁷× 膨胀**。
   区间依赖随微分阶数乘性恶化（Hessian 1.4e4× → 三阶 4e7×）。

**判词限定**：这是「**当前 700 节点有理 AST 表示 / 当前 NLI6 引擎**」的工程结果；
不是数学 NO-GO（60-dps 已证 y4 族严格 f''<0，max −0.33045）；不推广到其它族。
**下一步不是再加一阶/二阶机制，而是改 Hessian 的表示**（Taylor model 的高阶
多项式部分 / affine arithmetic / 逐项解析包络 / interval Newton），引擎接口已留好。

---

## §1 对象与证据链

- 目标族：`c2_mfuna` 的 y4 二阶导，box1：
  `y1∈[4927/2000,63/25]`，`y2..y6∈[2,15397/6250]`；
  fleet 精确有理 AST（736 节点 / Lean 700 DAG，0 sqrt/atn/acs），
  8,608 叶 / depth 12–17 / min lb 4.962e-07（`ox-chainidx2-fleet-w1`）。
- P0 复核（只读）：`ox-s2a-box1-rescan-w1` 的控制签名 **逐叶复现 8,608**
  （盒 / depth / lb 全同），且 B 只改系数时叶表逐叶不变 ⇒ **8,608 对签名不敏感**。
- 旧引擎：`checkNLI6`（`Sound.lean`）+ fleet `full_search.py`；单叶
  269.61–338.92 CPU·s（AccKit 分段 k=88/m=8），未分段 967.10 s。
- 60-dps 真值：max f'' = −0.3304459706748595（角点
  `[2.4635,2.46352,2,2,2.46352,2]`），min Δ = 137.999。
- HOL 锚：`informal_taylor.hl:123-165`（error/bound）、
  `informal_search.hl:102-211`（check_cell / 最宽维二分）、
  `recurse.cc:539-553`（widest-dim midpoint + breakpoint `t`）、
  `recurse.cc:948-1082`（quad 侧，本族不用）。

## §2 Engine（纯新增，标准三）

文件：`lean/Kepler/Text/LeafEngine/{Box,Engine,Toy,PilotLeaf}.lean`。

- `Box.lean`（407 行）：`QBox n`（lo/hi : `Fin n → ℚ`）、`toSet`、`center`、
  `halfWidth`、`halfWidthQR`（`qrOfRat` 精确嵌入 `QR`）、`valid`；
  `mem_center`、`convex_combo`（discharge `hconv`）、`abs_sub_center_le`
  （discharge `hw`）；`splitAt`（任意断点 `t`，HOL breakpoint alignment）、
  `splitAt_cover`、`splitWidest`（最宽轴中点，HOL `recurse.cc:539-553`）、
  `splitWidest_cover`、`coveredBy` 粘合、`SplitTree`（记录叶序列）+
  `cover`/`sound`、`adaptiveSplit`（HOL `construct_certificate0` 驱动）+
  `adaptiveSplit_wellFormed`（root=B）/ `adaptiveSplit_sound`。
- `Engine.lean`（137 行）：`leafCheckWith w X = dSlackOk w X`（HOL
  `eval_m_taylor_bound` 的 slack < 0 判定）、`leafSlackWith`、`leafCheck`、
  `leafCheck_sound` / `leafCheckWith_sound`（数据 → `ℚ` slack > 0）、
  `leafBound_soundWith` / `leafBound_sound`（`HOL2JetN` + `JetEqN` +
  `dSlackOk` ⇒ `∀x∈B, 0 < f x`；`hconv/hw` 由 `QBox` 几何 discharged）、
  `adaptiveLeaf_sound`（叶序列 → root）。
- `Toy.lean`（133 行）：正控 `toyCheck`（`1−x` on `[0,1/2]`）；
  负控 `toyBad`（错值区间被 `decide` 拒绝）；`toyForged`
  （伪造 v=1 的数据检查通过）+ `toyForgedFalse`（结论在 x=1 为假）；
  `toyWrongCenterCheck`（错中心数据仍过检查）+ `toyWrongCenterFalse`
  ⇒ 数据检查本身不是语义证明，`JetEqN/HOL2JetN` 是承重的；
  `toyBound`（端到端条件实例）。
- `PilotLeaf.lean`（73 行，生成数据行长，见 §3.3）：真实 y4 数据的引擎 A/B：
  `pilotCheck` = tightest fleet leaf 的 28 通道数据 **通过**（`[propext]`）；
  `cellCheck` = depth-6 最坏 cell 的数据 **拒绝**（`[propext]`）；
  `pilotBound` 条件语义步（标准三）。

**公理面**（`#print axioms`，本机 2026-12-02 编译原文见 `logs/`）：
`leafCheckWith_sound` / `leafCheck_sound` / `leafBound_soundWith` /
`leafBound_sound` / `adaptiveLeaf_sound` / `pilotBound`
= `[propext, Classical.choice, Quot.sound]`；`pilotCheck` / `cellCheck`
= `[propext]`；`toyCheck` / `toyBad` / `toyForged` = 无公理。
全部零 `sorryAx`（4 个模块 RC=0）。

## §3 A/B

### 3.1 叶数

| 引擎 | 叶数 | 相对旧 | 深度 | 说明 |
|---|---:|---:|---|---|
| 旧 fleet（NLI6 + 700 DAG） | **8,608** | 1.0× | 12–17 | P0 逐叶复现 |
| 新 `LeafEngine`（同一 `dSlackOk` + 最宽维中点） | **8,608** | **1.0×** | 12–17 | 公式/分裂逐式相同；depth 2/4/6 的 4/16/64 个祖先盒实测 0 闭合（scout `whole_box_probe`），故自适应树与 fleet 预切到 depth 6 的树叶表一致 |
| oracle（精确 Hessian，同分裂） | **72** | **119.6×** | 5–9 | 可达性上界，非认证引擎 |

**闸判定：FAIL（<2× 止损线）。**

### 3.2 成本

| 项 | 旧 | 新 engine（数据层） | oracle 投影 |
|---|---:|---:|---:|
| 每叶 Lean kernel | 967.10 s（未分段）/ 274–345 s（分段） | **51.8 ms**（`PilotLeaf` 两个叶检查的 type checking） | UNRESOLVED（数据源成本未定） |
| 每叶 wall / RSS | 967.10 s / 8.78–11.47 GiB | **4.70 s**（import 3.31 s + elaboration 192 ms + kernel 51.8 ms）/ **5.74 GB** | UNRESOLVED |
| 全族 CPU·h | 645–810（分段）/ 2,305（未分段） | 同左（**数据源 = 旧 700-node AD，未变**） | 72 × 新数据源单价；UNRESOLVED |
| olean | 叶 546,144 B（fleet 代表叶） | **PilotLeaf 770,792 B**（含两份 28 通道数据 + 条件定理；Box 836,384 B / Engine 91,024 B / Toy 135,192 B 一次性 kit） | — |
| `_sound` axioms | 标准三 | **标准三**（`leafCheckWith_sound`/`leafCheck_sound`/`leafBound_soundWith`/`leafBound_sound`/`adaptiveLeaf_sound`/`pilotBound`；`pilotCheck`/`cellCheck` 仅 `[propext]`） | — |

关键：engine 的 **data check 便宜**（28 通道），但**数据生产**（700 节点区间 AD）
仍是旧引擎的 967 s/叶；除非 Hessian 表示换掉，总成本不会因 `leafCheck` 变快而下降。

### 3.3 生成数据说明

`PilotLeaf.lean` 的 `pilotJet`/`cellJet` 由 `scripts/emit_pilot.py` 从
`jet6_v2`（与 fleet 同一份检查器镜像）的 root 通道逐字生成：`QR` 字面量，
denominator = 2^256（`d = 2^256-1`），`decide` 只跑 `Int/Nat`。文件 72 行、
单行最长 >10 KB（生成数据，按工单允许超 450 行/注明）。

## §4 通道分解（实测，`logs/channel_table.json`）

| 通道 | depth-6 最坏 cell | tight leaf (depth 13) |
|---|---:|---:|
| `v`（centre value） | 0.03085465307 | 0.03061413149 |
| `sum2q`（一阶） | 6.690672832e-3 | 2.751213822e-3 |
| true `Σwᵢ|gᵢ(c)|` | 6.690672515e-3 | 2.751213698e-3 |
| **一阶比** | **1.00000005×** | **1.00000005×** |
| `max|e_kit|` | 490.96 | 2.518 |
| `max|H_true(c)|` | 3.462e-2 | 3.310e-2 |
| **Hessian 膨胀** | **14,181×** | **76.1×** |
| `errq/2` | 33.876 | 2.786e-2 |
| true `½Σwᵢwⱼ|Hᵢⱼ(c)|` | 2.051e-3 | 3.848e-4 |
| **二阶比** | **16,515×** | **72.4×** |
| slack | −33.85 | +4.962e-7 |

结论：**均值项精确；误差项（Hessian 通道）膨胀 2–4 个数量级；分裂规则不是瓶颈**
（oracle 用同一分裂规则 72 叶）。另：scout 把 `halfq` 读成「2^-256 舍入」不准确 —
2^-256 绝对格点误差 ~1e-73，492 的量级是区间依赖（a−a 丢相关），非舍入。

## §5 失败的收紧路线（定量）

1. **order-3 Taylor model**（`scripts/jet3_kit.py`）：root `max|e₃| = 2.05e41`、
   `max|t₃| = 2.07e42`（真 `|T|` 0.29–0.58）⇒ 爆炸。
2. **符号微分 + 二阶 kit**（`scripts/grad_ast.py`，sound `sq` 节点）：
   6 个梯度 AST（~1,484 节点）root `max|e_grad| = 1.12–1.58e7`，真 `|T|` 0.29–0.58
   ⇒ ~4×10⁷×。区间依赖随阶数乘性恶化。

## §6 扩展点（给下一车道）

- `Box.lean` 的 `splitAt`/`splitAtBreak` 已支持任意断点；6D 之外只需换 `n`。
- `Engine.lean` 的 `leafBound_soundWith` 对 `w`（`Fin n → QR`）显式参数化，
  换 Hessian 数据源（更紧的 `e`）**不需要改叶公式/分裂/覆盖**。
- 真正的下一步：Hessian 表示层（Taylor model 高阶多项式部分 / affine
  arithmetic / 逐项解析包络 / interval Newton），目标是 `max|e|/|H_true|`
  从 76–14,181× 降到 ≤2×；oracle 72 叶是验收锚。
- mono-corner（HOL M13）与 quad（M15/M16）不在本族生产路径上；若下一步做，
  接口在 `SplitTree`/`leafBound_soundWith` 之上。

## §7 UNRESOLVED

- 新 engine 的真实语义 root **未闭合**：缺 P3 解析桥（700 DAG ↔ `c2_mfuna` 二阶导）
  与 `HOL2JetN` 的逐叶实例化；本车道只到「数据检查 + 条件语义步」。
- oracle 72 叶是**精确 Hessian 采样 ×2** 的估计（非认证）；depth-5 盒上
  二阶项 ~4.6e-3、margin ~3e-2，采样误差容限约 6×，所以 72 量级是稳健的；
  认证引擎的叶数可能在 72–860 之间，取决于 Hessian 表示的紧度。
- 每叶新 engine 成本与 olean 待编译回填（编译窗口由编排者 LP landing 占用）。

## §8 合规

- 主仓 tracked 零改动；`patch.diff` 纯新增 4 文件。
- 单 lean、`nice -n 19`、`-o` 岛编译；未跑 `lake build`/`auto_gate.sh`/地图仪器。
- 0 symlink（overlay `find -type l` = 0）。
- 不设超时；无子 agent。
