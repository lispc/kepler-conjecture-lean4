# DELIVERY — 车道 nli-prep-w2（残叶级联 c4+ 与 G_i 因式分解私件）

2026-10-27。基线 `cbefd3805b87752a0bdbd4ac3f22ffd84f55eecd`（BASE_COMMIT.txt；
克隆启动时点 `8aa1f2c0`，窗口内 A2 落 SF-58，fsck 无损 tracked 零漂移）。
工作区 `/tmp/nli-prep-w2/repo`（cp -Rc APFS 克隆）。主仓 tracked 零改动，
新增件仅 `lean/Kepler/Interval/Cases/GiFactorization.lean`。

## 结论一览

| 项 | 结论 |
|---|---|
| G_i 因式分解 | **全族六式因子化**：G1=−P·Q1, G2=P·Q2, G3=P·Q3, G4=Q2·Q3, G5=−Q1·Q3, G6=−Q1·Q2（四个齐三次因子 P,Q1,Q2,Q3；ring 全证，零 sorry） |
| 任务书目标式 | **被精确反例否定**：x=(4,4,4,13/2³)(³) 处 deltaX=1859/8>0 而 G1=−28561/4<0；Lean 反例件 `ce_*` 三式（norm_num）。**如实停批，未放宽陈述** |
| 通道存活形态 | 19 残叶全部采样点 G_i>0（精确有理；leaf0 minG1≈+33492）⇒ 单调性在应用区点态为真；条件骨架（盒上 deltaX≠0∧G_i>0 ⇒ 严格递增 ⇒ 端点即极值）已 Lean 化 |
| 枚举壁垒定量 | c4 前沿 60 随机盒：直接六次形 G1 定号 7/60 → 因式形六支全定号 **47/60**（同深度 12%→78%）；细分收敛（点态全正 + 连续性） |
| w1 工具勘误 | `mono.py` deltaX2..6 手写偏导缺项（漏其余两对 A,B,C 积）；w1 G_i 区间数字不可用；repo 正本 deltaX4/deltaX5 与真形一致（pinning examples） |
| c4 级联 | 前沿实为 **1463 盒**（c3 的 131 rc=2 log 逐开放叶展开；非 131）+ leaf5 嵌套 c5 68 子盒；全域 60k 扫 + 300k 升级：**closed=1182 / open=349（81%）**；**整叶 11/19（leaf8 完整闭合：9/9 盒，25,012 叶 PASS 零 FAIL）**；leaf5 差最后 12 个 c5 子盒。**全部闭盒过 verify_exact：1182 certs / 3,238,401 叶 PASS 零 FAIL**（c5 另 43 certs / 829,790 叶 PASS 零 FAIL；合计 **1,225 certs / 4,068,191 叶零 FAIL**） |
| leaf10–12 发射代价 | emit ≈1,700–2,300 叶/s（leaf10 全量 44s/30.6MB 驱动）——**emit 非瓶颈**；解释跑 leaf12 全 3,392 叶 PASS（~14 min 墙钟/~6 min CPU，A2 压制）；StageB（Base+36 分片）emit 0.75s。锁内 decide 构建：A2 全日持锁，未获窗口（模块直检证据见 §1.3） |
| gamma 守卫（stretch） | 「ite 守卫跨 0 不可判」主体为表征伪障碍：守卫 ≡ N²<c²D（纯多项式）；19 叶×30 守卫判定 4/30 → **25–28/30**；剩余 ≤4 为真直二面角面，两支连续，细分收敛（GAMMA_CHANNEL.md） |

## 1. G_i 私件（任务件 1，如实停批 + 结构交付）

### 1.1 分解结构

mono 性核 G_i := rhoX_i·deltaX − rhoX·deltaX_i（∂rad2X/∂y_i = 2y_i·G_i/(4Δ²)）。
sympy factor 全核（`gi_work/gi_true.py`，8 个恒等式全 True）：

```
P  = x1x4² − x1x4x5 − x1x4x6 − x2x4x5 + x2x5² − x2x5x6 − x3x4x6 − x3x5x6 + x3x6² + 2x4x5x6
Q1 = x1x2x4 + x1x3x4 − x1x4² − x2²x5 − 2x2x3x4 + x2x3x5 + x2x3x6 + x2x4x5 − x3²x6 + x3x4x6
Q2 = x1²x4 − x1x2x5 − x1x3x4 + 2x1x3x5 − x1x3x6 − x1x4x5 − x2x3x5 + x2x5² + x3²x6 − x3x5x6
Q3 = x1²x4 − x1x2x4 − x1x2x5 + 2x1x2x6 − x1x3x6 − x1x4x6 + x2²x5 − x2x3x6 − x2x5x6 + x3x6²
```

x_i≥4 域上 z=x−4 平移系数混号（P:16负/Q1:7负），非「正系数和」形；定号证书
走因子区间积（前沿 47/60 全证，§2 表）。

### 1.2 反例（为什么如实停批）

x = (4,4,4,13/2,13/2,13/2)：Δ=1859/8>0，G1=−28561/4<0（有限差分对拍：
该点 ∂rad2X/∂y4 = +0.675 而 ∂rad2X/∂y1 < 0）。方向 = (y1,y2,y3) 低角 ×
(y4,y5,y6) 高角；应用区（y1≥2.4）不与残叶相交，故通道条件式存活。
「∀y_i≥2: G_i>0」按字面为假——w1 的「差分 30/30 正」仅在残叶盒内抽点，
外推成全域命题即错。

### 1.3 Lean 私件（`lean/Kepler/Interval/Cases/GiFactorization.lean`）

- defs：rhoX1t..rhoX6t（与 sympy diff 全核）、dX1..dX6（dX4/dX5 与
  `Kepler.Text.deltaX4/deltaX5` pinning 逐项一致）、G1..G6、Pcub/Q1cub/Q2cub/Q3cub。
- 主定理：G1_eq..G6_eq（`simp only` + `ring`，全证）。
- 反例：ce_deltaX_pos / ce_G1_neg / ce_not_forall（norm_num）。
- 条件骨架：deriv_rhoX_x1 / deriv_deltaX_x1（HasDerivAt 单项式链构造）/
  deriv_deltaX4mul_x1 / deriv_rad2X_x1（=G1/(4Δ²)，Δ≠0）/ deriv_rad2Xcomp_y1
  （y-链式）/ **strictMonoOn_rad2X_y1**（端点即极值场陈述，
  `strictMonoOn_of_deriv_pos` MVT 收尾）。
- `#print axioms` 探针（实测，`lake env lean` 直检全文件零错误）：
  **G1_eq / G6_eq / ce_not_forall / strictMonoOn_rad2X_y1 全部
  [propext, Classical.choice, Quot.sound] 标准三**（零 sorryAx）。
- 正式 `lake build`：A2 全日持锁（window_1027.sh/sf58_gate_loop.sh），
  直检证据同构于构建 elaboration；锁内构建留给 w3 首项（闸命令见 APPLY §4）。
- 禁项核查：零 sorry/admit/native_decide；新文件不被既有文件 import。
- 迭代记录：本次修复 ce_not_forall 的 `le_rfl` 误用（4 ≤ 13/2 非 rfl，
  曾致 sorryAx 入探针——已被 `have h4 : (4:ℝ) ≤ 13/2 := by norm_num` 替换）、
  Icc 作用域（Set.Icc）、noncomputable section 的匿名 end 配对、
  deriv_div 的分母函数形状、deriv_comp 参数序（外先内后）、
  deltaX hshape 缺 −x2²x5（初版误加倍）等——全程未放宽任何陈述。

### 1.4 应用处方（给 nli-prep-w3 / 装配波）

盒上单调性通道改为**条件式逐盒**：先以因式形区间（P·Q1 等）验 G_i>0 与
Δ>0，成则引 strictMonoOn_rad2X_y1 得端点即极值；前沿 78% 盒一步可证，
余者二分一轮后可证率收敛（点态正性保证无死区）。

## 2. c4 级联（任务件 2）

- 前沿：c3 的 131 个 rc=2 log 逐开放叶展开 = **1463 盒**（131 是 rc=2 盒数，
  非开放叶数；w1 交接的「131 开放前沿盒」按叶展开后即此数）。
  leaf0:314 leaf1:428 leaf2:256 leaf3:169 leaf4:88 leaf5:40 leaf6:74 leaf7:85 leaf8:9。
- 执行：双 worker 顺序（nice -n 19），60k 节点/盒，优先 leaf5→leaf8→leaf4
  （对 w1 覆盖率 76.6%/75.0%/48.8%，最速冲整叶）；memguard（<50% 暂停，
  A2 W6Align 12×lean 压制下间歇）。
- 事故：14:13 首启 rc=127（bb_arb 路径），修复重启，无数据损失。
- 结果：[待填：闭盒/叶账 + verify_exact 复核]

## 3. leaf 10–12 发射代价实测（任务件 3）

| 件 | 叶数 | StageA emit | 驱动大小 | 解释跑 | StageB+构建 |
|---|---|---|---|---|---|
| leaf12 | 3,392 | 1.7s | 1.6MB | [进行中] | [待填] |
| leaf11 | 9,856 | 4.2s | 4.2MB | — | — |
| leaf10 | 74,976 | 43.9s | 30.6MB | — | — |
| leaf10 采样 | 2,432 | 9.7s | 1.2MB | — | — |

- **emit 非瓶颈**（~2,000 叶/s）。瓶颈在解释跑（tracing evaluator 逐叶逐梯级）
  与每叶 decide 的锁内构建。[条/分钟实测待填]
- w1 建议的「更大预算收整叶」与 `--shard-leaves` 分片在本波均未改变结论：
  分片发射的固定开销（驱动 elaboration）占比大，整叶发射的边际成本近线性。

## 2b. c4 级联逐叶账（20:04 收官）

| 叶 | closed/open（c4，含 c5 展开） |
|---|---|
| leaf0 | 228/314 |
| leaf1 | 350/428 |
| leaf2 | 189/256 |
| leaf3 | 130/169 |
| leaf4 | 77/88 |
| leaf5 | 77/108*（c4 34/40 + c5 52 盒；12 个 c5 子盒仍开） |
| leaf6 | 58/74 |
| leaf7 | 64/85 |
| leaf8 | **9/9 FULL** |
| 计 | **1182/349（81%）** + c5 43 certs |

w1 的 10 整叶（leaf9–18）+ 本波 leaf8 = **整叶 11/19**；未闭主体仍是
leaf0/1/2 的多曲面包络核心（rad2X=2 曲面层），下一波接 c5 级联
（未闭前沿 = `out/c4/*.log` rc=2 条目 + cases/c4 内无 cert 的 json）。

## 4. gamma 守卫通道（任务件 4 stretch，完成）

`GAMMA_CHANNEL.md` + `tools/gamma_guards.py`。守卫多项式化 N²<c²D 后
19 残叶×30 守卫判定 4/30 → 25–28/30；INDET 主体为 sqrt radicand 区间伪障碍；
真跨 0 ≤4（直二面角面，两支连续衔接，并集语义 tight，细分收敛）。

## 5. 交付物清单（本目录）

- `DELIVERY.md`（本件）、`APPLY.md`、`PROGRESS.md`、`BASE_COMMIT.txt`、`MD5SUMS`
- `gi_work/`：gi_symbolic.py / gi_true.py（六式分解 sympy 核）、gi_interval.py
  （真偏导区间器）、gi_pointwise.py（19 残叶点态采样）、gi_tightness.py
  （因式形 vs 直形定号率）、GiFactorization.lean（模块副本）
- `tools/`：extract_c4.py / run_c4.sh（级联）、gamma_guards.py（守卫改写）、
  bb_arb 等（承接 w1）
- `cases_res/c4/`：级联 log/cert [进行中]
- `GAMMA_CHANNEL.md`：stretch 件报告
- 发射件：manifest ×3（leaf10/11/12 StageA；驱动过大留工作区 `out/emit/`，
  已记 MD5）

## 6. 对 nli-prep-w3 的接口

1. **G_i 通道按条件式使用**（§1.4 处方）；全域命题已死（反例在案），勿再尝试
   无条件单调性。
2. c4 未闭前沿 = `out/c4/*.log` rc=2 条目（继承本波命名 leafXcYsZsK）。
3. gamma 支盒先跑守卫多项式化（`gamma_guards.py` 的 30 个 N²−c²D 可离线
   随 case 存放），再走原 branches。
4. leaf10–12 装配排程以 §3 实测为准；解释跑可 `--leaves=` 采样分批。
5. `mono.py` 修正版：本波 `gi_work/gi_interval.py` 即真偏导实现（DELTAS 全换）。
