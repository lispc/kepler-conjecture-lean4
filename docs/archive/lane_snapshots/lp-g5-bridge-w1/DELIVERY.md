# DELIVERY.md — lp-g5-bridge-w1（G5 语义实例桥 spike）

> 车道：`lp-g5-bridge-w1`（2026-12-01 发车，当日收线）。任务 = R1 recipe 路线唯一
> 未标定成本项 **G5 语义实例前提层** 的 spike：族簇 `computeRow_sound` 共享定理 +
> sample_00 终端的 `rowsValid` 从假设变真证 ⇒ 第一个零假设零 sorry 完整终端证书 +
> 每族行数实测回填 RECON §1.4 的 5,600–10,000 [EST]。
> 工具链：Lean **4.32.2**（`.lake-432` 池只读、`LEAN_PATH` 指入；主仓零写入）；
> `~/c17_backup/orch_guard.sh` `guard_wait` 3 槽护栏、`nice -n 19`、岛协议
> `lean -o`、**零 `lake build`**/certtm/auto_gate/地图仪器；零新增
> `axiom`/`sorry`/`admit`/`native_decide`；主仓 tracked 零改动；永不设超时。
> 快照：`~/c17_backup/lane_snapshots/lp-g5-bridge-w1/`（DELIVERY.md + Evidence.md +
> src/ + gen/ + scripts/ + logs/ + SHA256SUMS；0 symlink）。

## 0. 一句话结论

**G5 语义桥 spike 全闸 PASS**：`LpG5Bridge.lean`（1316 行/1145 非空）给出**一次性的
外向取整核 + 79 族族表（4.7 行/族）+ 稀疏 Farkas 可靠性**；`LpG5Sample00.lean`
把 sample_00 的 core **由图数据 + recipe 现算**，`farkasCheckCol` 内核 `decide`
PASS，**`sample00_rowsValid` 真证**（pilot 的 `hrows` 假设消失），
`sample00_terminal_complete : checkRecipe = true ∧ sample00Sound` 是**第一个
零假设零 sorry 完整终端证书**；7 项探针 `#print axioms` 全 =
`[propext, Classical.choice, Quot.sound]`、零 `sorryAx`。**附带发现并修正
lp-r1-scale-w1 发射器一处成体系 ERRATA**（6 族 rhs 符号 + sol_sum 常数，§1）。

## 1. ERRATA：lp-r1-scale-w1 发射器行常数（6 族 + sol_sum）

**根因（file:line）**：LP-HL 的 `Inequality.Round`
（`reference/flyspeck/formal_lp/LP-HL/LP-HL/Inequality.cs:139-159`）只对 `Le`
正规形做外向取整；`Ge` 约束在 `SetSolution`（`LP.cs:97-113`）按负 marginal
经 `operator-`（`Inequality.cs:186-200`）乘 −1 翻转为 `Le` 后才存活再取整
（floor 系数 / ceil 移项后的 rhs；`Ge` 直接 throw）。`lp-r1-scale-w1` 的
发射器（`gen/emit_recipes.py`）对 ≥-族转录的是**原式常数**而不是翻转后的
rhs；`sol_sum` 又把 `Σaz − sol = (K−2)π`（`head.mod:240-243`；HOL
`sol_sum3/4/5/6` 同，`lp_head_ineqs.hl:243-254`）写成 `(K−1)π`。
**列系数不受影响**——列消去自检不含 rhs，故 scale lane 的自检抓不到；
本车道的语义桥（行 = 真线性式实例）抓到并给出修正。

| 族 | 参考行（Le 正规形） | 发射器 rhs | 正确 rhs |
|---|---|---|---|
| ineq108 | `az − 0.5y1 − 0.773y4 + 0.152Σ2356 ≤ rhs` | +0.099 | **−0.099** |
| ineq109 | `−az + 0.235y1 + 0.685y4 − 0.3639Σ ≤ rhs` | +2.302 | **−2.302** |
| ineq110 | `sol + 0.151Σ123 − 0.3232Σ456 ≤ rhs` | +0.4819 | **−0.4819** |
| ineq112 | `−tau + 0.18Σ123 + 0.125Σ456 ≤ rhs` | −1.831 | **+1.831** |
| ineq113 | `−tau + 0.507az ≤ rhs` | −0.724 | **+0.724** |
| ineq119 | `−tau + 0.453az ≤ rhs` | −0.777 | **+0.777** |
| sol_sumK | `Σaz − sol ≤ (K−2)π` | `(K−1)π` | **`(K−2)π`** |

**复验（`gen/errata_check.py`，10 张参考证书）**：列消去不变；**rhs 和全部仍
< 0**（最紧 `easy_1#11` = **−372,572**；原值 −10,229,773,572 的差额即错常数被
其它行掩盖的量级）。⇒ HOL 已验证证书在修正行下仍是有效 Farkas 证书；
sample_00 的 17 族不含上述任何一族，pilot/scale 对 sample_00 的发射**逐位不
受影响**（`sample00_residual = −51,786,948` 与参考证书一致）。
**落库影响**：`lp-r1-scale-w1` 的「10 证书全 PASS」只在自检口径（列消去 +
rhs<0）成立；其族形表须按上表修正后才可进 G5 全量战役（本车道无主仓写权限，
交编排者入账）。

## 2. 族簇与每族行数实测（回填 RECON §1.4）

### 2.1 族簇（79 族）

- **sample_00 所需 17 族**：azim_sum(_neg)、rhazim_sum、tau_sum3/4/5_neg、
  rho_def、tau4、tau5、ineq114/115/120、ln_hi、azim_hi/lo、rho_hi、tau_lo；
- **lp-r1-scale-w1 新钉形 35 族**：y1–y6_def(_neg) 12、y1–y6 lo/hi 12、
  edge_sym(_neg) 2、ineq106–113 8、ineq119 1；
- **发射器 VALIDATED 余集 27 族**：rhazim_sum_neg、tau_sum3/4/5/6、sol_sum3–6(_neg)、
  ln_def(_neg)、ln_lo、rhazim_hi/lo、rho_lo、tau_hi、yn_lo/hi、ye_lo/hi、RHA、RHB。

### 2.2 实测行数（`gen/line_counts.py`；语义层 = `semOf` 臂，模型层 = `modelOf` 臂）

| 层 | 行数 | 口径 |
|---|---|---|
| **语义层（79 族合计）** | **184** | `semOf` 每族一条真线性式实例（= LP 模型行陈述） |
| **模型层（79 族合计）** | **184** | `modelOf` 每族一条精确有理行（Le 正规形） |
| **每族均值** | **4.7 行** | 2–12（body ineq 族 10–12、sum 族 3、bounds/y_def 1–2） |
| 一次性取整核 | 115 | `emitRow_valid`（任意族任意 p，仅需变量非负） |
| 每族 `computeRow_sound` 接口 | 241 | §5.3b：79 条薄定理 `computeRow_<Fam>`（`rfl`，`Fam` 参数化的逐族具名接口） |
| 一次性 W1 图层 | 66 | HOL `list_hypermap` 直译（keep-last 元素序、darts/dartsK/nodes/faceMap） |
| 一次性 scatter+可靠性 | 260 | 稠密↔稀疏、`farkasCheckCol` 稀疏可靠性（复用已证 `farkasCheckCol_sound`） |
| 变量/和/常数 | 55+25 | LpVar、lsum、模型 π/sol0/spi/tgt（精确有理） |
| **p=3 字面行表（17 族）** | **353** | 内核可归约实例化 + `computeRow_sound` 规格证明（见 §3） |
| **sample_00 装配** | 309 | core 现算 + checker + Sem + rowsValid + 终端（不含字面行表） |

**关键测量结论**：**G5 的算术桥近乎免费**——79 族的整数化都吃同一条
`emitRow_valid`（floor 系数 ≤ 真系数、ceil rhs ≥ 真 rhs、×10^p 保序；变量非负
来自 LP 域）。每族真正的内容 = 把族语义写成 `head.mod`/`body.mod` 的精确有理
行（2–12 行）。pilot 的「每族 3–15 行」在 79 族上被证实，每族实例绑定实测
**≈2 行/族**（`semOf`/`modelOf` 各一条 + 共享 `rowValidOf` 的
`cases f <;> simp <;> linarith` 一次，见 LpG5Bridge §5.3）。

**内核可归约性（新发现，p=3 字面行表的由来）**：`Int.floor`/`Int.ceil` 在
`ℚ` 上**不**做内核归约（`Rat.num`/`den` 的规范化走 well-founded gcd，
`decide` 卡在 `Decidable` 实例；`#eval`/`norm_num` 可以，内核不行）。而
`native_decide` 被 §2 禁止。⇒ 终端 `decide` 必须跑在**整数数值字面**上：
`row3<Fam>`（§4b，17 族 × 20.8 行）+ 每族
`row3<Fam>_spec : row3<Fam> i = emitRow … 3 (modelOf g00 …)`（`norm_num`，
即 p=3 的 `computeRow_sound` 实例）+ `rowValid3_<Fam>`（1 行，转用共享
`rowValidOf`）。字面值是外向取整的精确整数（与参考证书逐位同）；指令口径
与 RECON §4.2 的 `decide` 闸一致。

## 3. 端点：第一个零假设零 sorry 完整终端证书

对象 = `sample_00`（`easy_4.dat #58 t0000`，规范 id `"105844038257_t0000"`，p=3）。

1. **core 现算**：`sample00Core = coreOfRows colOf 150 sample00Terms sample00Rhs
   sample00Mults`；rows 由 `segRow`（17 族 p=3 字面行）按 recipe 展开：
   `sample00Rows_length = 96`、
   `sample00_residual : dot sample00Mults sample00Rhs = -51786948`
   （与 pilot/scale 参考证书**逐位一致**，顺序无关对账）、
   `sample00_hcol`（150 列内）。
2. **算术闸**：`sample00_check : farkasCheckCol sample00Core = true`（内核
   `decide`）。
3. **rowsValid 真证**：`sample00RowsValid` = `∀ w, Sample00Sem (w∘colOf) →
   RowsSatisfy sample00Core w`；`sample00_rowsValid : sample00RowsValid` 由
   17 族逐族 `rowValid3_<Fam>`（= 字面行 spec + 共享 `rowValidOf`）+
   主行 `rowValid3_main`（contravening `12 ≤ Σln`）+ `rowsSatisfy_iff_sparse`
   组装。**pilot 的 `hrows` 假设已消失**；剩余前提 = `Sample00Sem`（17 族
   LP 模型行 + 变量非负 + 主行），与 HOL 侧 `lp_ineqs`/`lp_cond`/
   `lp_main_estimate` 假设接口同信任类别（§5）。
4. **零假设终端**：`sample00_terminal_complete :
   checkRecipe sample00Core = true ∧ sample00Sound`，其中 `sample00Sound :=
   ∀ w, Sample00Sem (w∘colOf) → 12 ≤ Σln → False`——**无任何证明假设、零 sorry**。
5. **验收**：`#print axioms`（logs/probe_axioms.log，7 项）：
   `emitRow_valid` / `rowValidOf` / `mainRow_valid` / `sample00_rowsValid` /
   `sample00_sparse_unsat` / `sample00_terminal_complete` 全 =
   `[propext, Classical.choice, Quot.sound]`；`sample00_check` =
   `[propext, Quot.sound]`（纯 `decide`）。零 `sorryAx`、零 `native_decide`。

## 4. 「182 族全量 G5 战役」外推表（回填 RECON §1.4 的 5,600–10,000 [EST]）

| 工作项 | RECON EST | 本车道实测 | 外推（216 族 = 182 约束 + 34 vb，逐项算术） |
|---|---|---|---|
| W1 list 函数层 | 400–800 | **66**（一次性） | 66（一次性）+ 每图结构事实 ~36 |
| W2 常数近似层 | 300–600 | **25**（π/sol0/spi/tgt 精确有理）+ 取整核 115 | 140（一次性） |
| W3/W9 每族实例绑定 | 300–600 + ~1,200 | **4.7 行/族**（sem 2.33 + model 2.33） | 216 × 4.7 ≈ **1,016** |
| 每族具名接口（§5.3b） | （含于上） | **3.05 行/族**（79 条薄定理） | 216 × 3.05 ≈ **659**（可选；单条参数化 `computeRow_sound` 已覆盖） |
| scatter + Farkas 可靠性 | （未计） | **260**（一次性） | 260（一次性） |
| p=3 字面行表（`decide` 税） | （未计） | **20.8 行/族**（17 族） | 216 × 20.8 ≈ **4,500**（机器生成；可计算取整后为 0，见 U-2） |
| W4–W8 几何语义层 | 4,000–7,000 | 未测（`Sample00Sem` 即接口） | **4,000–7,000（不变）** |
| **G5 总（推荐路线 = 可计算取整）** | **5,600–10,000** | — | **≈ 5,500–9,100** = (140+1,016+659+260+66) 2,141 + 4,000–7,000 |
| **G5 总（保字面行表路线）** | — | — | **≈ 10,000–13,600**（+4,500 字面税） |

**判读**：
① **行-桥层（本车道实测）= 1,500–2,150 行**：单条参数化
`computeRow_sound` + 4.7 行/族族表 + 260 行 scatter/可靠性 + 140 行 W1/W2 常数核；
RECON 的 W1/W2/W3/W9 合计 2,600–5,200 被实测**下调约一半**——整数化全部被
一条 `emitRow_valid` 吸收。
② **p=3 字面行表是 `decide` 的工程税**（每族 20.8 行）。实现**可计算取整**
（Q-pair：`Q.floor10 q p = (q.num·10^p)/q.den`，`Int.ediv` 内核可归约；
泛型证明 [EST] +80 行，本次未做，U-2）后该税整层消失，每族回到 4.7 行。
③ **几何语义层（W4–W8）4,000–7,000 行不变**——它才是 G5 的 bulk；本车道仅给
接口（`Sample00Sem` 的 17 族陈述）与每族 1–2 行的落位点。
④ 全量战役精确外推 = **5,500–9,100 行（推荐）**，中值 ~7,300；79 族已实测的
368 行族表可直接复用，剩余 ~137 族（ineq0–105 + yy + main/tau/crossdiag/
perimZ/yapex）每族按 4.7 行模型行 + 几何层对应件计。

## 5. 信任边界（与 HOL 同信任类别）

- `Sample00Sem` 的 17 族陈述 = LP-HL 的 `head.mod`/`body.mod` 模型行（精确
  有理常数，π 取 GLPK 模型 `param pi := 3.1415926535897932`），即 HOL 侧
  `lp_ineqs`/`lp_cond` 假设接口的 Lean 对应物（`lp_ineqs.hl:59-70`
  `add_lp_hyp`；`verify_all.hl:121-127` 对账 `hyp = [lp_ineqs; lp_main_estimate]`）。
- **未在本车道 discharge 的面**（不影响 axioms 面）：几何语义层（W4–W8：
  fan/hypermap 定理、y→ye/yn 替换、`lp_main_estimate` 主线）与真 π 对账
  （模型 π vs `Real.pi` 的向外取整一致性；Mathlib `pi_gt_d20/pi_lt_d20`
  可作，未接线）。接冻结签名（`lpArchiveCertificates`，A12）前须由几何层
  实例化 `Sample00Sem`——即 §4 的几何层计价项。

## 6. UNRESOLVED

| # | 项 | 限定 | 收口路径 |
|---|---|---|---|
| U-1 | 几何语义层（W4–W8）未移植 | 仅当前 `Sample00Sem` 接口 | 全量 G5 战役（§4）；优先 `LpIneqProps` 127 条 → y-空间行化 |
| U-2 | 可计算取整（Q-pair）未实现 | 现用 p=3 字面行表绕内核不可归约 | `Q.floor10 q p = (q.num·10^p)/q.den` + `Int.ediv` 不等式（[EST] +80 行，消 20.8 行/族字面税） |
| U-3 | 真 π 对账未接线 | 模型 π 与 `Real.pi` 的 floor/ceil 一致性（p=3..7） | `pi_gt_d20/pi_lt_d20` 逐常数证（[EST] 100–200 行） |
| U-4 | ERRATA 未回写 lp-r1-scale-w1 快照/文档 | 本车道只读主仓 | 编排者按 §1 入账（修正 `gen/emit_recipes.py` 6 族 rhs + sol_sum） |
| U-5 | 79 族之外的 ~103 族未落模型行 | 本车道族簇 | 按 `Fam` 扩展（每族 2–12 行 + 可计算取整后字面表可省） |
| U-6 | `sample00` 与 pilot 字面 core 的 Lean 级逐列对账 | 已做 residual 对账（−51,786,948） | 需要时加列重排桥（`decide`） |

## 7. 复放

```bash
cd /tmp/lp-g5-bridge-w1
bash scripts/run.sh LpG5Bridge.lean      # 共享桥 + 79 族（12.47 s / 5.85 GB）
bash scripts/run.sh LpG5Sample00.lean    # sample_00 现算 core + rowsValid + 终端（24.65 s / 8.22 GB）
bash scripts/run.sh probe_axioms.lean    # #print axioms（标准三、零 sorryAx；4.21 s）
python3 -I gen/line_counts.py            # 每族行数表
python3 -I gen/g5_rows_check.py          # sample_00 行系统 vs 参考证书（96 行逐位）
python3 -I gen/g5_rows_check_y.py        # 25 族 y 子系统 vs easy_1#11（749 行多重集）
python3 -I gen/errata_check.py           # ERRATA 10 证书复验（修正后 rhs 和全负）
python3 -I gen/gen_rows3.py              # p=3 字面行表生成器（可推广到其他终端）
```

## 8. 实测记录（编译/内核；guard 3 槽）

| 项 | wall | CPU | RSS | olean | 日志 |
|---|---|---|---|---|---|
| LpG5Bridge.lean（1316 行/1145 非空） | 8.52 s | 8.31 s | 5.86 GB | 6,700,264 B | logs/compile_final.log（步骤 1） |
| LpG5Sample00.lean（780 行/662 非空） | 23.61 s | 30.55 s | 8.18 GB | 1,884,576 B | logs/compile_final.log（步骤 2） |
| probe_axioms.lean | 4.32 s | 2.13 s | 5.49 GB | — | logs/compile_final.log（步骤 3） |
| 仓库路径版（`LPRecipeG5Bridge` / `LPRecipeG5Sample00`） | 9.27 s / 26.02 s | 9.06 s / 33.59 s | 5.86 / 8.22 GB | 6,701,760 / 1,885,208 B | logs/compile_final.log（步骤 4/5；`out/Kepler/Text/LP/`） |
