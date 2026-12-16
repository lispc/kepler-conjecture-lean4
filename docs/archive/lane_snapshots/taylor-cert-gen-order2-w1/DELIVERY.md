# DELIVERY — `taylor-cert-gen-order2-w1`（order-2 证书生成器 · Ox y4 pilot + C549 标定）

> 车道 `taylor-cert-gen-order2-w1`（2026-12-02）。**零 Lean / Python 数据生成与测量车道**：
> 不编译 Lean、不改主仓 tracked、不新增 axiom/sorry。工作目录
> `/tmp/taylor-cert-gen-order2-w1/`；快照 `~/c17_backup/lane_snapshots/taylor-cert-gen-order2-w1/`。
> 主仓 tracked 零改动；0 symlink。
>
> **口径以编排者 2026-12-02 转达的 HOL T1 审计为准**（`taylor-cert-hol-t1-w1/SPEC_NOTE.md`
> §A/§B/§D + `PARITY_CARD.md` ERRATA；本车道已按该口径重排为 Variant A / Variant B 两条线）。

---

## §0 判词

1. **Variant A（HOL 同形，主验收线）**：点 `f(c)/∇f(c)` + **全箱** Hessian 区间
   `H_int[21]` + `err/2`。我方用 kit 的 `e` 通道（`jet6_v2` = `QitnpeaKit6` 的精确有理
   镜像）生成；C549 单箱 **slack = 0.25393418331904016**，与 `C549NLI0.lean` 注释
   逐位一致。Ox y4 族 kit 叶数 **8,608**（P0 控制 EXACT MATCH；本车道重跑收线时
   32/64 子箱 = 4,627 叶、min_lb 4.962e-7、guards 0，完整结果落 `repro/`）。`ε_H`（全箱 Hessian 包络宽度）= 4.07（fleet 叶中位）/ 197
   （oracle 72 叶中位）/ 257（depth-6 cell 中位）；`max|e|/max|H_true|` 中位
   52.5（fleet）/ 1.59e3（oracle）/ 3.18e3（d6），max 1.87e4。
2. **Variant B（新对象，`NO-COUNTERPART`）**：二次多项式 + 点紧数据 +
   **认证三阶余项**。`∂³f` 箱上界是唯一承重件：**naive interval-AD 在 depth ≤9 的箱上
   直接触发 `inv` 域守卫（无法给出箱上界）**；在能算的 depth 12–17 叶上，箱上界
   比采样真值大 **1e3–1e5×**（`T_inflation` 中位 8.3e4，`r3_inflation` 中位 8.4e4）。
   因此 Variant B 的 **认证**叶数在当前表示下不可达；但**采样代理**显示目标并不遥远：
   把抽样 `T` 界 ×1/2/4/8 喂给同分裂规则，叶数 = **8 / 15 / 28 / 46**（≤100 叶），
   且 oracle 72 叶与 29 个 fleet 叶全部通过，`r3_abs/true_rem` 中位 3.50（oracle）/
   2.05（fleet）。**第一个发散通道 = 三阶余项的箱上界**，不是点值误差（`ε_point_H`
   到 1e-3 仍只 1–4 叶），也不是分裂规则（同规则 oracle 72 / ptT 8–46）。
3. **oracle 72 = 上限探针，不是 parity 目标**（`PARITY_CARD` ERRATA 5）：它把箱
   Hessian 理想化为 64 角点采样 ×2，不是 sound 的箱包络；Variant A 的认证 kit 在
   同一批 72 叶上 **0 pass**（slack 中位 −7.11）。HOL 的每 pass 叶成本是 **1.402 /
   3.606 / 2.172 s**（全量/OXLZLEZ/TSKAJXY），不是 372.5 s/叶。
4. **≤100 叶判据（Variant B 代理）**：固定绝对 `ε_3` 扫描下，`ε_point_H ≤ 1e-3` 时
   `ε_3 = 1e-2` 给 3 叶、`1.5e-2` 给 13 叶（精确区间复算）；`ε_3 = 3e-2` 跳到
   1,473 叶（depth-20 / 20k eval 网格 + BUDGET），`ε_3 = 1e-1` 全域不可闭
   （f(c) 上界 ~0.04）。
   **≤100 叶的 ε_3 阈值 ≈ 1.5e-2–2e-2（绝对、常数口径）**；真实余项在 ptT 叶上
   ~2e-3，故只要箱上界做到 **≤ ~3–7× 真值** 即可（抽样 ×8 仍 46 叶）。
5. **C549 标定（格式车道指标 `agg_ratio_H`）**：C549 93 节点叶的 kit 全箱 H_int
   `agg_ratio_H = errq/(2·term2) = ` **17.15**，`ratio_H_max = max|e|/max|H(c)| =
   13.80`，`errq/2 = 0.27908`，`term2(point) = 0.016277`；**生成成本 0.0815 s/叶**
   （91 非零节点，5 次中位；0.0709–0.0841）。格式车道目标 `agg_ratio_H ≤13`
   ⇒ C549 只差 **1.32×**。Variant B 单箱 `r3_cube = 2.976e-3`、
   `r3_directional = 2.050e-3`、真余项采样 1.734e-3、`lb_cube = 0.5138`（f≈0.662，
   余量大）；naive interval-AD 箱 T 在 C549 全域 **FAIL（sqrt 域守卫）**——与 Ox 的
   `inv` 守卫同类。
6. **当前优先（编排者口径）**：C549 93 节点叶的全箱 `H_int` 生成器探针已报：
   `agg_ratio_H = 17.15`（目标 ≤13，差 1.32×），生成成本 **0.0815 s/叶**
   （91 非零节点，5 次中位 0.0709–0.0841）；下一步先把 93 节点叶做到 ≤13，再谈
   Ox 族（Ox fleet median 67.4，差 ~5.2×）。
7. **数据/成本**：格式车道的 packed 目标 = Variant A **582 B/叶**、Variant B
   **447 B/叶**（80 字段，共享 2^-48/56 bit）；本车道 50-bit 下界口径 = A 500 B
   （80 字段）/ 687 B（满矩阵 110），B 512 B（82 字段）。实测 exact-Q JSONL 远大于
   packed 目标（A 11.3 KB/叶，B 377 KB/叶；B 被 56 个 256-bit 点 T 字面量主导），
   量产必须走 packed schema。生成器 wall：C549 93 节点全箱 H_int **0.0815 s/叶**；
   Ox 736 节点 kit 0.66–0.71 s/叶 + 采样 H 0.8 s；Variant B 点数据 0.7 s/叶、
   naive 箱 T 1.8–2 s/叶（且浅箱失败）。

---

## §1 对象与两套语义

### 1.1 域与目标

- Ox pilot：`chain_idx2`/`c2_mfuna` 的 y4 目标 `-f''/S > 0`，box1
  `y1∈[4927/2000,63/25]`，`y2..y6∈[2,15397/6250]`，B=0.129913；
  736 节点精确有理 AST（0 sqrt/atn），fleet 8,608 叶、depth 12–17、
  min lb 4.962e-7（`ox-chainidx2-fleet-w1`）。
- C549 标定箱：`lo=[4]^6`，`hi=[11469/2500]^6`，`c=21469/5000`，
  `w=1469/5000`；93 节点（91 非零）`dihatn_x − 1.893` 取负，1 atan / 1 sqrt /
  2 inv（`C549NLI0.lean:20-27`）。

### 1.2 Variant A（HOL 同形；主验收）

HOL `m_taylor_interval` 的真实形状（`informal_taylor.hl:97-100`）：
`f(c)`、`∇f(c)` 用**退化点区间**求值；`∂²f` 用**全箱**区间求值。多项式部分只有
**一次**（`PARITY_CARD` ERRATA 4）。证书字段（SPEC_NOTE §A）：
`lo/hi/c/w`、`f_int`、`g_int[6]`、`H_int` 下三角 21（满矩阵 36 存、下三角读），
`w_i ≥ max(c_i−lo_i, hi_i−c_i)`；slack = `f_int.lo − (Σw|g| + err/2)`，
`err = Σ_i w_i(w_i|H_ii| + 2Σ_{j<i}w_j|H_ji|)`。**`H_int` 的全箱包含是 `ValidA.h_mem`
的义务，checker 不推导**；生成器必须输出箱包络，并带可审计证据（本车道用
kit `e` 通道 + 采样真值对照）。

### 1.3 Variant B（新对象；`NO-COUNTERPART`）

二次多项式 `f(c)+∇f(c)·h+½hᵀH(c)h` + 认证三阶余项
`R3 = (1/6)Σ_{ijk} max_ξ|T_ijk(ξ)| w_iw_jw_k`。`H(c)` 用点精确区间；`T` 的**箱上界**
是承重件（56 个三阶偏导，方向界即可）。HOL 该工具零三阶导机制
（`SPEC_NOTE` §B.3(b)），故不能标「HOL 同形/order-2 Taylor model」。
判定 `NO-COUNTERPART`。

---

## §2 生成器（`gen/`）

| 文件 | 作用 |
|---|---|
| `taylor_ad.py` | 精确有理区间 AD：`v/g/H/T`（对称存储 21/56），支持 `neg/add/sub/mul/inv/sqrt/atn`；箱路径每节点外向舍入到 2^-256；包含 `sqrt_iv`/`atan_iv` 的严格有理包围 |
| `float_ad3.py` / `float_ad3s.py` | float64 三阶 AD（修正版；对称 56 存储 + memo），只用于采样代理 |
| `common.py` | 箱/中心/w、term1/term2、抽样 T、`r3_abs`/`r3_signed`、真余项采样 |
| `search_taylor.py` | 同分裂规则搜索：`pt`（精确点数据 + 合成 ε_3）、`ptf`（float 点数据 + 点误差裕量）、`ptT`（点 + 抽样 T × safety）、`cert`（点 + naive 箱 T） |
| `run_sweep.py` / `run_sweep2.py` | ε_point_H × ε_3 网格 / ε_3 细化曲线（float 点数据 + 1e-9 裕量） |
| `gen_cert.py` | Variant B 证书（点 f/g/H/T + 三阶余项）JSONL + Lean draft 文本 |
| `gen_cert_A.py` | Variant A 证书（kit `v/g/e` + slack + ε_H + 采样 H 对照）JSONL |
| `emit_affine_data.py` | **adapter**：转成已落库 `TaylorCert.AffineData/CertA` 的 `QR/QI/Box` 线格式 |
| `c549_calib.py` | C549 单箱标定（Variant A kit + Variant B） |
| `variantA_naive_probe.py` | naive interval-AD 箱 H vs kit `e` 的实测对照 |
| `make_cert_spec.py` / `make_spec2.py` | 证书箱集（root、8 个 d6 cell、72 oracle 叶、fleet 采样、ptT 叶） |

**算术口径（显式）**：电子数据全部是精确 `ℚ`（`fractions.Fraction`），箱端点
由 fleet 分裂树的精确中点产生（`(lo+hi)/2`，不用 legacy C double 中点；与 HOL
`float_inv2*(x+z)` 上取整不混用——我们不用 float 中点，故不存在两套舍入混用）。
常数用 `qitnpeaemit/data/const_literals.json` 的 **Lean 已证** 有理包围
（`QitnpeaKit6.pi_mem/sol0r_mem` 等）；kit 路径每节点 `roundOut` 到 2^-256。
`pp`：无 base-200 float 路径；若格式化层需要，声明 `pp=exact-Q, rounding=outward
to 2^-256, base=none`。终止：搜索只认 pass 或 depth ≥200（默认 `search_taylor`）；
`run_sweep.py` 的历史网格用 depth 20（结果只作粗表），depth-200 细化 run 在
15+ min/格后按预算 STOP（BUDGET_EXHAUSTED；未完成，不是 NO-GO）。

**证书字段（Variant A，对齐 `56311c8e9`）**：
```
QR { n : Int, d : Nat }  -- value n/(d+1)
QI { lo : QR, hi : QR }
Box 6 { lo : Fin 6 → QR, hi : Fin 6 → QR }
AffineData 6 { c, w : Fin 6 → QR, fint : QI, gint : Fin 6 → QI,
               Hint : Fin 6 → Fin 6 → QI }   -- full matrix, lower triangle read
CertA 6 { box : Box 6, data : AffineData 6 }
```
`cert/affine_data.jsonl` 即该线格式（`Hint` 满 36 项、上三角镜像；显式
`field_encoding: full-110`，内容下界 80 字段 = 500 B）。`cert/variantB_certs.jsonl`
对应 Variant B 的 `TaylorData` 形状（`c,v,g,h,rem`；`rem=[-R3,+R3]`，R3 来源字段
分开标 certified/sampled）。

---

## §3 测量（全部带命令/出处）

### 3.1 复现锚

| 项 | 值 | 出处 |
|---|---:|---|
| oracle 72 叶 | **72**（evals 143，min_lb 2.8608e-4，wall 269.6 s） | `logs/oracle_repro.log`（本车道重跑） |
| kit box 8,608 叶 | **8,608**（depth 12–17，min_lb 4.9621e-7，guards 0） | `ox-s2a-box1-rescan-w1` EXACT MATCH / `ox-chainidx2-fleet-w1`；本车道重跑 32/64 子箱时 4,627 叶同 min_lb/guards |
| C549 Variant A slack | **0.25393418331904016** | `logs/c549_calib.json`；与 `C549NLI0.lean` 注释逐位相同 |

### 3.2 Variant B（点 + 三阶余项）

**(a) 抽样 T 代理（`ptT`，同分裂规则）**

| safety | 叶数 | depth | min lb |
|---:|---:|---|---:|
| 1 | **8** | 2–4 | 2.012e-3 |
| 2 | **15** | 3–5 | 2.085e-3 |
| 4 | **28** | 4–7 | 1.558e-3 |
| 8 | **46** | 4–9 | 4.127e-4 |

（`logs/search_ptT_s{1,2,4,8}.json`；safety = 抽样 per-entry max|T| 的乘子。）

**(b) 固定绝对 `ε_3` 扫描（精确区间点数据 + 常数 ε_3；fleet 分裂规则）**

| ε_3 | 0 | 1e-3 | 3e-3 | 1e-2 | 1.5e-2 | 3e-2 | 1e-1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 叶数 | 1 | 1 | 1 | 3 | **13** | 1,473+BUDGET* | 0+BUDGET*（不可闭） |

（`logs/search_pt_ideal.json`、`logs/search_pt_exact_e{0.01,0.015}.json`、
`logs/sweep_grid.json` 的 `ε_point_H≤1e-6` 行。`*` = 该格来自 depth-20 / 20k eval
网格；`logs/sweep_eps3_refined.json` 的 depth-200 / 50k 细化 run 在 15+ min/格后
按预算 STOP（BUDGET_EXHAUSTED，**不是** NO-GO；见 `results.tsv` 的
`variantB_eps3_curve` 行）。1.5e-2→13 与 3e-2→1,473 已把 ≤100 阈值夹在
**1.5e-2–2e-2**。）

**(c) `ε_point_H` 轴（Variant B 点数据精度）**：0/1e-9/1e-6/1e-3 在 ε_3≤1e-2 时
叶数 1–4（差异 ≤1 叶）；0.1 时 46–257 叶。**点值不是瓶颈**（`logs/sweep_grid.json`）。

**(d) oracle/fleet 叶的抽样界与真余项**：72/72 oracle 叶、29/29 fleet 采样叶通过
抽样 T 模型；`r3_abs/true_rem` 中位 3.50 / 2.05，max 6.49 / 3.04
（`logs/pt_model_boxes.jsonl`）。⇒ 一个 **≤3–7× 真值**的箱上界足够。

**(e) 认证 T（naive interval-AD）**：
- depth ≤9 箱（root、8 个 d6、12 oracle、14 ptT 叶）：**`inv` 域守卫**，无法给出箱上界
  （`cert/variantB_certs.jsonl` 的 error 行）；
- 能算的 **8 个 fleet 叶**（depth 12–17）：`T_inflation` 1.9e3–2.2e5（中位 8.3e4），
  `r3_cert/r3_sampled` 中位 8.4e4（max 2.6e5）；`pass_sampled = 8/8` 但
  `pass_certified = 0/8`（lb_cert −0.218 … −18.7）。其余 35 箱（root、8 d6、
  12 oracle、14 ptT）全部 `inv` 域守卫失败。
- C549：naive 箱 T **FAIL（sqrt 域守卫）**；单箱 Variant B 用抽样界仍过
  （`lb_cube = 0.5138`）。

### 3.3 Variant A（HOL 同形）

**(a) kit `e`（认证箱 Hessian）**：8,608 叶（P0 EXACT MATCH；本车道重跑 32/64 子箱）；oracle 72 叶 **0/72 pass**
（slack 中位 −7.11，max −0.847）；11 个 fleet 采样叶 **11/11 pass**（slack 中位
3.33e-3）。`ε_H` 宽度中位：fleet 4.07、oracle 197、d6 257；`max|e|/max|H_true|`
中位 52.5 / 1.59e3 / 3.18e3，max 1.87e4（`cert/variantA_certs.jsonl`）。

**格式车道指标 `agg_ratio_H = errq/(2·term2)`（`logs/agg_ratio_H.json`）**：

| 组 | n | min | median | max |
|---|---:|---:|---:|---:|
| fleet 采样叶 | 11 | 49.66 | **67.36** | 87.38 |
| oracle 72 叶 | 72 | 804.57 | 4,469.18 | 30,313.54 |
| depth-6 cells | 8 | 2,885.28 | 5,562.29 | 17,574.15 |
| C549 93 节点叶 | 1 | — | **17.15** | — |

格式车道目标 `agg_ratio_H ≤13`（≤100 叶）；C549 差 1.32×，Ox fleet 叶差 ~5.2×
（与其「kit 33–98、median 57，目标 13」的独立采样一致）。`ratio_H_max` 同表：
fleet med 63.0 / max 93.7；oracle med 3,794 / max 35,890；d6 med 6,321 / max 14,181。

**(b) naive interval-AD 箱 H（sound 但更松）**：tightest fleet 叶
`max|H| = 411.7`、`term2 = 9.04`、`lb = −11.2`（失败）；同一叶 kit `e` = 2.518、
`term2 = 0.0279`、slack +4.96e-7（通过）。deepest（d17）：naive 84.1 vs kit 5.53
（naive 失败、kit 通过）。oracle d5/d9 与所有 d6 cell：naive **`inv` 域守卫 FAIL**。
⇒ **Variant A 的箱 H 必须用 kit 的 VB/PB 居中传播（或符号重放），naive AD 不够**
（`logs/variantA_naive_probe.json`）。

**(c) 采样箱 H 探针（非认证，λ = 角点 max|H| 乘子；33 点采样）**：

| λ | 1 | 2 | 4 | 8 |
|---|---:|---:|---:|---:|
| 叶数 | **19** | **53** | **199** | **398+**（cap 800） |
| depth | 3–5 | 5–8 | 6–10 | 8–13 |
| min lb | 9.49e-4 | 7.56e-5 | 9.30e-5 | 2.13e-5 |

65 点采样的 λ=2 = 72 叶（oracle 复现）。λ 从 1→8 叶数 19→398+，
**Variant A 的叶数对箱 H 宽度极敏感**；这些是「若箱 H 能做到 λ×真值」的上限探针，
不是证书（`logs/variantA_curve.json`）。

---

## §4 第一个发散通道（数值）

| 通道 | 实测 | 目标/真值 | 膨胀 |
|---|---:|---:|---:|
| Variant A 箱 H（kit，fleet 叶） | 4.07 宽 | 真 H 范围 ~0.02–0.08 | 52–82×（max） |
| Variant A 箱 H（kit，d6） | 257 宽 | ~0.04 | 3.2e3×（中位） |
| Variant A 箱 H（naive AD，fleet 叶） | 411.7 max | 0.033 | 1.2e4× |
| Variant B 箱 T（naive AD，fleet 叶） | 8,088 max | 0.05–0.5 | 1.9e3–2.2e5× |
| Variant B 箱 T（naive AD，浅箱） | 域守卫失败 | — | 不可计算 |
| Variant B 真实余项 vs 抽样界 | 0.0002–0.0009 | 抽样界 3.5–6.5× | — |

**结论**：两条线的承重件都是「导数通道的全箱包络」，膨胀 1e3–1e5×；点值
（f/g/H(c)）精确到 ~5e-10，分裂规则同规则可到 8–46 叶（Variant B 抽样代理）/
72 叶（Variant A 采样探针）。Variant A 的修法是**箱 Hessian 的表示**（符号重放 /
Taylor model / 逐项包络）；Variant B 的修法是**三阶箱上界**（同一类表示 + 三阶）。
**不是叶公式、不是点值精度、不是分裂规则。**

---

## §5 与已落库 checker 的接口（`56311c8e9`）

映射表：

| 本车道字段 | 落库结构 | 说明 |
|---|---|---|
| `box.lo[6]`, `box.hi[6]`（`[num,den]`） | `Box.lo/hi : Fin 6 → QR` | `QR={n:Int,d:Nat}`，值 `n/(d+1)`；adapter `qr()` |
| `center[6]` | `AffineData.c` | 精确有理；`w` 显式给出并校验 `w_i ≥ max(c−lo,hi−c)` |
| `w[6]` | `AffineData.w` | 本车道 w = 精确 max，无 float 中点 |
| `f_int`, `g_int[6]` | `AffineData.fint/gint` | `QI={lo,hi}` |
| `H_int_lower[21]`（下三角） | `AffineData.Hint`（满 36） | adapter 镜像上三角；`full-110` 口径；内容下界 80 字段=500 B |
| `test.sum2q/errq_half/slack` | `tmCheckA` 的 `dSlackOk` | 公式一致（HOL `eval_m_taylor_error`） |
| `pp_meta` | 格式元数据 | `base=none, rounding=outward 2^-256, pp=exact-Q` |
| `eps_H_box_width_max` | 生成证据/元数据 | 全箱 H 包络宽度；`ValidA.h_mem` 的审计量 |
| `split_path` | 可选 | 本批未带；箱/中心由 fleet 精确中点产生 |
| Variant B `v/g/h/rem` | `TaylorData` | `rem=[−R3,+R3]`；R3 来源字段（certified/sampled）分开 |

`cert/affine_data.jsonl` = 91 条 `CertA` 记录（root 被 kit 域守卫 BLOCKED，如实记录）。
本车道零 Lean，**未跑 checker**；线格式已对齐，供格式 lane / 编排者复核。

---

## §6 Phase 1 建议

1. **Variant A 主line（格式车道指标）**：目标 `agg_ratio_H ≤13`（≤100 叶；
   耦合带 `ε_H + 0.24·ε_3 ≤13`，Hessian 主导）。当前 C549 93 节点叶 **17.15**
   （差 1.32×）、Ox fleet 叶 median **67.4**（差 5.2×）；真实逐项 sup 包络只需
   root ~5.46 / leaf ~2，工程余量 2.4–6.5×。**先把 93 节点叶的 `H_int` 生成器
   做到 ≤13**（kit/VB-PB 已 17.15；符号重放或 Taylor model 的下一步），再谈 Ox。
2. **Variant B（新对象）**：先做 `∂³f` 箱上界独立探针（56 个三阶偏导，方向界），
   用采样代理对标（当前真余项 2e-3 级、抽样界 3–7×）；只有箱上界做到 ≤3–7× 真值
   再谈叶数（抽样 ×8 已 46 叶）。naive interval-AD 不可用（浅箱域守卫 + 1e3–1e5×）。
3. **不要**把 oracle 72 当 parity 目标；Variant A 的 parity 对象是 HOL 每叶
   `m_taylor_interval`，成本锚 1.402–3.606 s/叶（checker 目标 ≤4.3 s/叶）。
4. **数据**：Variant A packed **582 B/叶**（格式车道 schema：共享 2^-48 / 56 bit，
   80 字段；本车道 50-bit 下界 = 500 B，满矩阵 = 687 B）；Variant B packed 447 B/叶
   （格式车道）。本车道 JSONL 是 exact-Q 调试格式（大），量产按 schema packed。
   格式车道的 Lean check 锚 ≈74 ms/叶（目标 ≤4.3 s 有 ~50× 余量）。
5. **Variant A 先在 Ox 上跑通 box-H 表示**，再谈 C549 量产；C549 的 sqrt/atn
   点数据已支持（`taylor_ad.sqrt_iv/atan_iv`）。

---

## §7 UNRESOLVED

- **Variant A 的 `H_int` 紧表示未实现**：kit `e` 是 sound 但 52–1.9e4× 松；符号/ TM
  表示是 Phase 1 工作。本车道只给出现状与上界探针。
- **Variant B 的认证三阶箱上界未实现**：naive AD 在浅箱不可用、深箱 1e3–1e5×；
  采样代理不是证书。`certified` 叶数为 0。
- **Lean checker 实测未跑**（零 Lean 车道）：`tmCheckA`/`tmCheck` 的 wall/负控由
  格式 lane / 编排者复核。
- **8,608 复现**：本车道重跑在 `repro/`（收线时 32/64 子箱 = 4,627 叶，
  min_lb 4.962e-7、guards 0；完整 8,608 以 `ox-s2a-box1-rescan-w1` 的 EXACT MATCH
  与 `ox-chainidx2-fleet-w1` 原表为准）。
- **HOL 生产 pp=6/base-200 的逐字对齐**：本车道用 exact-Q；若格式 lane 要求
  base-200 字面量，需要一层 `pp=6` 外向包装（未做；格式车道用 `ml_float_inv2`
  2^-48 二进理想化，与 base-200 的真实舍入差未量化）。
- **第三阶参考口径**：格式车道确认 `third_deriv.py` 的 T 值偏大 4.53×（`mul` 双计
  6 交叉项 + `inv` 末项符号）；与本车道的修正一致。本车道 `float_ad3(s).py` 与
  `taylor_ad` 的三阶值由 mpmath 中心差分独立验证。
- **C549 的 Variant B 箱 T**：naive 失败；只给了采样界与真余项，认证界 UNRESOLVED。

---

## §8 合规

- 主仓 tracked 零改动（`git status` 见 Evidence）；快照 **0 symlink**，
  `SHA256SUMS` 83 条全 OK（快照共 84 文件）。
- 快照：`~/c17_backup/lane_snapshots/taylor-cert-gen-order2-w1/`
  （`DELIVERY.md` / `Evidence.md` / `results.tsv` / `gen/` / `cert/` / `logs/`
  + `logs/repro/` 的部分 8,608 重跑）。
- 零 Lean；未跑 `lake build`/`auto_gate.sh`/地图仪器；未派子 agent。
- 无 `axiom`/`sorry`/`admit`/`native_decide` 新增（本车道不产 Lean 证明）。
- 所有数字带命令/出处；取不到标 UNRESOLVED，未估未编。
