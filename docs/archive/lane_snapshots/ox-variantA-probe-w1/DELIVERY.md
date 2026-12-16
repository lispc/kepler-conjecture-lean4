# DELIVERY — `ox-variantA-probe-w1` (Variant A 换证书单位: Ox H11/H44 槽)

> 车道 `ox-variantA-probe-w1`（2026-12-03）。**零 Lean 数值探针 + 1 个数据级 Lean 证书**。
> 基线 `6bf2690b7`；工作目录 `/tmp/ox-variantA-probe-w1`；快照
> `~/c17_backup/lane_snapshots/ox-variantA-probe-w1/`。主仓 tracked/untracked **零改动**。
> Lean 4.32.2（`.lake` 池），单文件岛编译，≤1 lean，复制式，0 symlink。

## §0 判词（一句话）

**GO（有条件）**：Variant A 的**仿射部分**把 H11 槽的包络从 packed jet 的 **181.58 宽**
压到 **2×0.141 = 0.282 宽（643×；H44 为 966×）**，两个槽在 k=4 最坏盒上
**数值上可判**（H11 slack **+0.897**、H44 slack **+0.095**，各留 7.4×/1.94× 余量，
即 `fint.lo/infl`）；
**唯一卡点**是 `ValidA.h_mem` 所需的**全箱 ∂⁴F 包络**——手上三种方法（自然区间、
TM-2/TM-4、kit `e` 通道）都做不出 6× 以内的 sound 界，**这是 Phase 1 的未决项**，
不是数学。判词限定「Variant A / 当前包络机器 / 单槽单盒」。

## §1 槽与盒

- 盒：`n1_i30` pilot 覆盖的 **k=4 最坏盒 `(0,0,0,0)`**（E1E2 的 `max H11.hi`/`min H44.lo`
  就是它达到的）：`y1∈[63/25, 50727/20000]`、`y2,y3,y5,y6∈[2, 9529076379560685/2^52]`、
  `y4∈[26181/10000, 6627/2500]`。
- 槽函数：`E = ∂²F/∂y1²`（S5 `H11<0`）与 `∂²F/∂y4²`（S6 `H44>0`），`F` = pilot 的
  451 节点值 DAG（`emit_tight.build_F_tight`，`USE_EULER=False`，π/4 移位，`+10` 不改导数）。
- 证书形式：`TaylorCert.CertA 6`（HOL `m_taylor_interval`：仿射多项式 + 全箱 Hessian），
  `tmCheckA` 的 slack = `fint.lo − (Σ w|g| + err/2)`，`err = Σ_i w_i(w_i|H_ii| + 2Σ_{j<i}w_j|H_ji|)`。

## §2 Phase 0 数值（精确有理区间；Hessian 为采样）

### 2.1 点数据（**精确**，dyadic 2^-256 外向舍入，符号 AD 4 阶 DAG）

| 量 | H11 槽 | H44 槽 |
|---|---|---|
| `E(c)` | `[-1.03782523704804, -1.03782523249945]`（宽 4.6e-9） | `[+0.195033979474229, +0.19503398441349]`（宽 4.9e-9） |
| `∇E(c)`（3 阶导） | `(-0.595451, +0.266062, +0.266062, -0.585388, +0.266062, +0.266062)` | `(-0.532758, +0.170714, +0.170714, -0.411666, +0.170714, +0.170714)` |
| 梯度区间宽度 | ≤ 1.3e-8 | ≤ 9.3e-9 |
| `∂²E(c)`（4 阶导, 精确） | 最大 `-1.8373`（`H[1][1]`） | 最大 `-1.7617`（`H[1][1]`） |

符号 AD 已用**中心差分**独立校验：值/梯度/二阶导相对误差 1e-8 级（FD 截断），
见 `logs/02_fd_validate.txt`。

### 2.2 全箱 Hessian 幅值（采样：64 角点 + 582 内点，float AD）

| 量 | H11 | H44 |
|---|---|---|
| 槽值箱上范围（采样） | `[-1.14344, -0.97729]` | `[+0.12367, +0.23565]` |
| `max_{ij} sup|∂⁴F|`（采样） | **5.040** | **4.747** |

### 2.3 Variant A slack（k=4 最坏盒）

| 槽 | `fint.lo` | 梯度项 `Σw|g|` | `err/2` | infl | **slack** | 判定 |
|---|---|---|---|---|---|---|
| **H11**（目标 `0<−E`） | +1.037825 | 0.07610 | 0.06498（采样上界 +5%） | 0.14108 | **+0.89675** | PASS（`fint.lo/infl`=7.35×） |
| **H44**（目标 `0<+E`） | +0.195034 | 0.05065 | 0.04969（同上） | 0.10034 | **+0.09469** | PASS（`fint.lo/infl`=1.94×） |

⇒ **数值上两槽在 k=4 最坏盒上可判**，且 H11 比 H44 宽裕 9.5×（与任务「优先 H11」一致）。

### 2.4 与 packed jet 对比（同一盒、同一 DAG）

| 量 | packed jet（本车道复算 = E1E2 逐位一致） | Variant A（本车道） | 改善 |
|---|---|---|---|
| H11 区间 | `[-92.0635, +89.5157]`（宽 **181.58**） | `±0.141`（宽 **0.282**） | **643×** |
| H44 区间 | `[-96.7614, +97.0910]`（宽 **193.85**） | `±0.100`（宽 **0.201**） | **966×** |
| 可判性 | 需 `<0`/`>0`，两槽都**不可判**；E1E2 已证 k⁴ 极限 +0.9387/−5.4742（永不穿越 0），k⁶ 需 1e7+ 盒 | **k=4 单盒即判** | — |

## §3 卡点（本车道最硬的负结果）：全箱 ∂⁴F 的 **sound** 包络

`tmCheckA` 只核数据自洽与 slack；`ValidA.h_mem`（全箱 `∂²E = ∂⁴F` 包络）是生成器义务。
本车道试了三条路，**全部不足**：

| 方法 | 实测 | 与真值 5.04 之比 |
|---|---|---|
| 自然区间扩张（符号 4 阶导 DAG + 7 个 Δ 型 sqrt 参数用 TM 收紧） | `±1.5e5`（`logs/08_iv_hessian.txt`） | **3e4×** |
| TM-2 / TM-4（dyadic 精确系数 + 度数尾界） | `∂Δ`/`D4` 等**导数级**节点真实相对误差 ~600%（`D4(c)=0.079` 而 TM 余项 0.47；`Δ` 变幅 ±37% → `sqrt(Δ)` 的线性 TM 余项 3.6），链式累积后 `inv/sqrt` 域守卫失败（`logs/07_tm_test.txt`, `logs/10_tm4.txt`） | 失败 |
| kit `e` 通道（= `taylor-cert-gen-order2-w1` 的 Variant A H_int 生成法） | 导数 DAG 上 `invUnaryBox` 守卫失败（`(-0.0127, 2.03)` 跨零），与生成器车道的 `A_naive_error`（`sqrt of negative interval`）同类（`logs/09_kit_slot.txt`） | 失败 |

**根因（记录）**：F 的 intermediates 在 k=4 盒上变幅很大（`Δ∈[115,205]`，`4y²Δ∈[2958,5227]`），
而 F 的值只靠 ~1e3× 抵消保持平坦；**任何组合式（interval/TM）包络都无法利用这种抵消**，
且盒半径（Σw=0.256）已接近 `∂⁴F` 泰勒展开的收敛尺度（盒上 `|∂⁷F|` 量级 ~1e2–1e4，
三阶余项 `(1/6)|∂⁷F|(Σw)³` 落在 1–30）。这正是 E1E2 钉住的 `dMul` 的 `PB·PB` 放大在
四阶导上的同构现象，不是实现 bug（TM 的两个 scaling bug 已修，见 §6）。

**要闭 Phase 1 还差**：一个 `max|∂⁴F| ≤ 29`（H11 的判据线；H44 为 `≤ 4.4` 但按逐项
最大值实际为 `≲30`）的 sound 界。可行路线（建议下一车道）：**精确点值高阶 AD（抵消精确）+
高阶 Taylor 余项**，把 `|∂⁵F|`/`|∂⁶F|` 的界做成独立仪器；k=8 子盒（`Σw/2`）会把余项降 8×。

## §4 Phase 1 Lean 证书（数据级，实测已编过）

文件 `/tmp/ox-variantA-probe-w1/lean/OxSlotH11Probe.lean`（7,427 B，80 个有理数字段）：

- `slotBox`/`slotC`/`slotW`/`slotData`：k=4 最坏盒 + 精确中心/半宽 + 精确点区间
  （`fint`,`gint` 为 2^-256 dyadic 端点）+ `Hint`（采样上界 ×1.05 + 1e-3，对称）。
- `theorem slotCheck : tmCheckA slotCert = true := by decide +kernel` ✓
- 负控 1：`badBox_rejected`（`hi 0 = 12/5 = 2.4 < lo 0 = 2.52` → `Box.check` 拒）✓
- 负控 2：`wideHint_rejected`（Hessian 全部 ×64 → slack 转负，checker 拒）✓
- **实测**（raw `lean` + `LEAN_PATH`，cwd = lane，岛协议；lean=2 时取槽）：
  `RC=0`，olean **256,264 B**，**5.10 s wall / 5.75 GB peak RSS**；
  `#print axioms` 三条全部 **`[propext]`**（`logs/OxSlotH11Probe.log`）：
  ```
  'Kepler.Text.OxSlotProbe.slotCheck' depends on axioms: [propext]
  'Kepler.Text.OxSlotProbe.badBox_rejected' depends on axioms: [propext]
  'Kepler.Text.OxSlotProbe.wideHint_rejected' depends on axioms: [propext]
  ```
  无 `sorryAx`/`native_decide`（首轮试编时 `wideHint_rejected` 一度带 `sorryAx`，
  原因是负控 ×8 与 ×1 同值（分子分母同时乘）导致 `decide` 反证失败；修成
  `⟨64*m.n, m.d⟩` 后重编全绿，见 §6-4）。

**信任状态（必须原样转述）**：这是**数据级**证书（`tmCheckA`），与 `TaylorCert/Toy.lean`
同型；`ValidA`（尤其 `h_mem`）**未建立**，故**不得**把它当作「H11<0 已证」，也不得
据此减任何 SORRIED / 接 bank。`[propext]` ⊂ 标准三，符合 §1 验收措辞的最小要求。


## §5 交付物

| 文件 | 内容 |
|---|---|
| `probe/va/daglib.py` | 451 节点 AST→hash-consed DAG、符号微分、精确 dyadic 区间求值、float AD（1/2 阶） |
| `probe/va/validate_fd.py` | 符号导数 vs 中心差分（`logs/02`） |
| `probe/va/final_data.py` | Phase 0 最终数据 → `data/phase0_final.json`（`logs/11`） |
| `probe/va/emit_lean.py` | Lean 证书发射器 |
| `probe/va/tm*.py` / `measure_iv_hessian.py` / `kit_slot.py` | §3 的三路包络审计（负结果） |
| `lean/OxSlotH11Probe.lean` | Phase 1 证书 + 2 个数据级负控 |
| `logs/*` | 全部实测输出（编号见 §2/§3 引用） |

## §6 勘误/自纠（写进交付，供后续引用）

1. 本车道 TM 实现首版有两处 **2^-128 / 2^-256 scaling bug**（sqrt 斜率用 `BIG²` 应为 `BIG^{3/2}`；
   度数尾界乘积漏 `>>S`），均已修；修后仍不足以给出 6× 内的 sound 界（§3 的结论是在修后取得的）。
2. `IV.sqrt`/`TM` 的 sqrt 参数在 `Δ` 上首版得 `[-37,368]`，是**自然扩张**（不是 bug）；真值 `Δ∈[115,205]`。
3. 生成器车道 `A_naive_error = sqrt of negative interval [-1075.58, 7294.39]` 与本车道
   `logs/08` 的 sqrt 域失败**同源**，不是新问题。
4. 负控首版 `wideHint` 用 `⟨8*m.n, (m.d+1)*8-1⟩`，值与 `m` 相同（分子分母同乘）⇒ 负控
   空转、`decide` 反证失败并带 `sorryAx`；已修为 `⟨64*m.n, m.d⟩` 并重编全绿。
5. Lean 岛编译首两次失败信息 `input file must be contained in root directory`：**root
   directory = cwd**，故必须 `cd` 到 lane 目录再跑 raw `lean`（`lake env lean` 则只允许
   包内文件）。这是岛协议的可复现细节，已写进 `REPRO.md`。
6. `lake env lean` 不接受包外源文件；本车道的 Lean 源全程在 `/tmp/.../lean/`，主仓
   零改动（交付时 `git status --porcelain` 为空）。

## §7 UNRESOLVED（限定范围）

- **单槽单盒不外推**：本报告只测 H11/H44 两槽、k=4 **最坏盒 `(0,0,0,0)`**、单中心点。
  n1_i30 全域 256 个 k=4 盒里其余 255 个未测；「Variant A 可闭 107 条 `nli*`」**无任何外推依据**。
- §3 的 sound 全箱 Hessian 未取得 ⇒ **Phase 1 的 `ValidA` 未建立**；在它之前，本证书只证明
  「数据自洽 + 在该数据下 slack>0」，不证明 `H11<0`。
- 采样 Hessian 上界（×1.05+1e-3）不是 sound 界；若真实盒上 sup 超过该界 5% 以上，certificate 的
  语义义务会失效（数据检查仍会过）。
