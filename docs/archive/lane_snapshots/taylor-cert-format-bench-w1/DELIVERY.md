# DELIVERY — `taylor-cert-format-bench-w1`（Phase 0：证书格式 + 基准）

> 零 Lean、只读主仓的策略/基准车道（2026-12-02）。工作目录
> `/tmp/taylor-cert-format-bench-w1/`；快照
> `~/c17_backup/lane_snapshots/taylor-cert-format-bench-w1/`。
> **主仓 tracked 零改动**；未跑 `lake build` / `auto_gate.sh` / 地图仪器；
> 无新增 `axiom`/`sorry`/`admit`/`native_decide`；无子 agent。
> 已吸收 `taylor-cert-hol-t1-w1` 的 SPEC_NOTE §A/§B/§D 与 PARITY_CARD ERRATA。

---

## §0 判词

**格式**：TaylorCert 2.0 定义完成，**Variant A（HOL 同形：仿射 + 全箱 Hessian）**
与 **Variant B（二次 + 点 Hessian + 三阶余项，HOL NO-COUNTERPART）** 显式分开。
最小字段集 = 80 个有理数（`lo[6],hi[6],c[6],w[6],fint[2],gint[12],Hint[42]`；
SPEC_NOTE 别名 `f_int/g_int/H_int`）；
实测 packed **582 B/叶**（Variant A，56 bit/数），JSON 2,957 B/叶。
**目标 ≤600 B/叶达成（1.16× 内容下界 500 B）**。

**基准（≤100 叶阈值，实测）**：

| 变体 | 阈值 | 锚 |
|---|---|---|
| **A**（HOL 同形） | **ε_H ≤ 13.0**（ε_3=0） | ε_H=13 → 恰好 100 叶；12 → 77；14 → 122 |
| **B**（新对象） | **ε_3 ≤ 50.0**（ε_H=1） | ε_3=50 → 恰好 100 叶；30 → 35；100 → 300 |
| 耦合带 | **ε_H + 0.24·ε_3 ≤ 13.0** | ε_3∈[0,8] 的 100 叶交点拟合 |

**真实包络需要多少**（77 点 corner-sup 采样，绑定路径）：
- Variant A：**ε_H ≈ 5.46（根）→ ~2（叶）**；
- Variant B：**ε_3 ≈ 23.6（根）→ ~2.8（叶）**。
两者都在阈值内 ⇒ 用逐项真实 sup 包络直接跑 B&B：
**Variant A = 7 叶**、**Variant B = 8 叶**（safety 1.02；safety 2.0 时 16 / 15 叶）。
⇒ **≤100 叶在数学上可达，缺口 100% 在包络紧度，不在分裂/叶公式。**

**与现引擎的差距（唯一瓶颈）**：kit 在**叶上**的 Hessian 包络 ε_H = **33–98**
（median 57；201 叶抽样，`jet6_v2` 镜像），而 Variant A 需要 ≤13
⇒ **缺口 2.5–7.5×**。一阶通道精确（ratio = 1.0）。最坏 depth-6 cell 的
14,181× 是粗盒现象，不是叶现象。

**Variant B 不可行（当前表示）**：叶数很好（ε_3 ≤ 50 即可），但认证三阶余项需要
∂³f 的箱上界；朴素 order-3 区间 AD 的 `max|e₃| = 2.05e41` vs `|T| ≈ 0.3`
⇒ **ε_3 ≈ 4e41，比阈值 50 差 ~8e39×**；且 HOL 全树无 `nth_derivative 3`
⇒ `NO-COUNTERPART`。**Phase 1 应走 Variant A。**

**口径更正**（SPEC_NOTE §C.1）：本仓 recon 的「269.61–338.92 s/叶 = HOL 372.5 s 的
0.72–0.91×」是**单位错**（372.5 s 是每语句箱）。正确：每叶 **75–242×**
（269.61/3.606 … 338.92/1.402），总 378 族 **322–404×**。OVER-BAND 不变。

---

## §1 交付件

| 文件 | 内容 |
|---|---|
| `TAYLOR_CERT_FORMAT.md` | 格式规范（Variant A/B、80 字段、`Valid` 桥、`leafCheckWith` 对接、检查配方、负控、取舍、UNRESOLVED） |
| `schema.json` | JSON Schema 2020-12（TaylorCert 2.0；字段名与 `taylor-cert-checker-w1` 的 `AffineData{c,w,fint,gint,Hint}` 逐字对齐；含 G1–G7 的元数据块） |
| `bench/ad3.py` | 三阶前向 AD（float64 + 精确 Fraction；693 节点 DAG；7.0 ms/求值） |
| `bench/verify_ad3.py` | AD 验证（f/g/H 精确对表；T 精确中心差分） |
| `bench/sweep.py` | (ε_H, ε_3) 叶数扫描（split-path 缓存） |
| `bench/sup_profile.py` | 真实包络剖面（77 点采样，按 depth） |
| `bench/ideal_tree.py` | 逐项真实 sup 包络的 B&B（A/B 两变体） |
| `bench/kit_ratio.py` | kit 包络膨胀分布（201 叶抽样） |
| `bench/emit_cert.py` | 证书生成器（Variant A/B，JSON + packed） |
| `bench/check_cert.py` | 参考检查器（域/盒/cover/slack + 3 负控） |
| `bench/build_results.py` | 汇总 results.tsv |
| `results.tsv` | 230 行：anchors / thresholds / 2D grid / Variant B / sound profile / ideal trees / kit ratio / cert bytes |
| `out/certA_eH13.{json,bin}` | Variant A 100 叶（阈值点） |
| `out/certA_eH5p5.{json,bin}` | Variant A 16 叶（真实根 sup） |
| `out/certB_e3_24.{json,bin}` | Variant B 29 叶（真实根 sup） |
| `out/sweep_main.tsv` | 168 参数对主网格 |
| `out/sweep_variantB.tsv` | Variant B 单扫 |
| `out/sup_profile.tsv` | depth 0–8 的 ε_H/ε_3 剖面 |
| `out/kit_ratio.tsv` | 201 叶逐叶膨胀 |
| `logs/` | 全部命令输出 |

---

## §2 格式的三个关键取舍

1. **Variant A vs Variant B（最重要）**：
   A = HOL 同形（仿射多项式 + 全箱 Hessian，`second_bounded` 全箱），认证缺口
   2.5–7.5×；B = 二次多项式 + 点 Hessian + 三阶余项，叶数更好但认证缺口 ~1e40×
   且 HOL 无对应机制。**Phase 1 选 A**；B 只在出现新的三阶包络机制后重启。
2. **数据面 vs 信任面**：全链（693 节点 × 21 项 ≈ 0.9 MB/叶）能进标准三；
   纯数据（582 B/叶）是生成器 + manifest 信任类。**建议** pilot 走
   `generator_valid` + manifest + 抽样链审计（负控叶全链）。
   **注意**：本车道负控实测——一致地收窄 `H_int` 并同步改 `slack` 时，
   算术检查器**无法拒绝**；这条只能由 `Valid` 的 `e_mem` 拦住（格式文档 §10.5）。
3. **共享二进标度 vs 任意有理**：共享 `2^-48`（56 bit/数）让 Lean 端全退化为
   `Int` 运算，80 字段 = 582 B/叶；代价是根盒外向二进化（≤3.6e-15 扩大）
   与生成器外向舍入。**选共享标度**。

---

## §3 基准表（每叶字节 / 每叶 check wall / 是否过 3×）

| 变体 | 叶数 | 数字/叶 | packed B/叶 | JSON B/叶 | check wall/叶 | 3× HOL 目标 (4.3 s) |
|---|---:|---:|---:|---:|---:|---|
| A, ε_H=13 | 100 | 80 | **582** | 2,958 | 0.27 ms（Python 精确有理）；60–80 ms（Lean 预估）[EST] | **否**（~0.014–0.019×） |
| A, ε_H=5.5 | 16 | 80 | **581** | 2,989 | 0.22 ms / 同上 | 否 |
| B, ε_3=24 | 29 | 61 | **447** | 2,282 | 0.20 ms / 同上 | 否 |

- 字节：packed = `80 × 7 B + path/header`；内容下界 500 B（80 × 50 bit）的 1.16×。
- check wall：Python 参考检查器实测；Lean 侧由 `PilotLeaf`（28 通道 2 叶 =
  51.8 ms type-checking ≈ 25.9 ms/叶）按 80/28 线性外推 ≈ 74 ms/叶 [EST，未实测]。
- 「过 3×」按 SPEC_NOTE §D：目标 ≤4.3 s/叶（3× OXLZLEZ 3.606 s）。**均未过**。
- **注意**：上表是**证书检查**成本，不是数据**生成**成本。生成器要造出紧的
  `H_int` 全箱包络；本 bench 的 corner-sup 只是采样估计，不是可用的生成器。

### §3.1 总成本投影（100 叶族）

| 项 | 单价 | 100 叶 | 出处 |
|---|---:|---:|---|
| 搜索（Python 点 AD） | 7.0 ms/求值 × 1.99 求值/叶 = **13.9 ms/叶** | 1.4 s | 本 lane 实测（`sweep.py` 冷跑 ε_H=13：199 evals / 100 叶） |
| 证书检查（Lean 内核） | ≈74 ms/叶 [EST] | 7.4 s | `PilotLeaf` 28 通道 25.9 ms/叶 × 80/28 |
| 数据（packed） | 582 B/叶 | 58 KB | 实测 |
| 生成器（若沿用 kit 区间 AD） | 0.67 s/叶 | 67 s | `ox-s2a-box1-rescan-w1` 实测 0.6725 s/求值 |
| **合计（不含生成器）** | | **8.8 s ≈ 0.0024 CPU·h** | |
| **合计（含生成器）** | | **76 s ≈ 0.021 CPU·h** | |
| 现引擎同族 | | **645–810 CPU·h** | `ox-segchain-w1` 实测 |

⇒ 即使生成器沿用现在最贵的 kit 区间 AD，100 叶族的**总**成本也降到 0.021 CPU·h，
比现引擎低 **3.1–3.9 万×**；每叶 check（74 ms）是 HOL 3.606 s 的 **0.021×**，
远低于 3× 目标。**真正的未知量是「紧 Hint 的生成器」本身**（§6 UNRESOLVED 1），
上表按 kit 现价估算它，不假设它变便宜。

---

## §4 叶数曲线（摘要；全表 `results.tsv` 的 `grid` 段）

Variant A（ε_3=0）：ε_H = 1→1, 2→1, 3→4, 4→8, 5→12, 6→17, 7→26, 8→31, 9→34,
10→41, 11→59, 12→77, **13→100**, 14→122, 16→180, 20→315, 25→528, 30→824,
40→1405, 50→3004, 60→5387, 76→10460, 100→21726。

Variant B（ε_H=1）：ε_3 = 1→1, 2→1, 2.5→2, 3→2, 4→3, 5→4, 6→4, 8→8, 10→8,
15→16, 20→21, 30→35, **50→100**, 100→300。

耦合：ε_3 从 0→8（8×）只把 ε_H 阈值从 13.0 压到 11.1（−15%）⇒ **Hessian 通道主导**。

---

## §5 Phase 1 建议（按优先级）

1. **先做「H_int 全箱包含」的生成器探针，不要先写检查器**。
   格式与检查器已验证可复用（`leafCheckWith` 逐字复用，见格式文档 §8）；
   唯一的新义务是 `Valid` 的 `e_mem`。三条 sound 路线（SPEC_NOTE §B.3）：
   (a) 重放 ∂²f 的符号 DAG 区间求值（HOL 现状）；
   (b) 点值 + 认证三阶 Lipschitz 界（新义务）；
   (c) 细分到点值足够紧。
   **先用 C549 93 节点叶标定一条**（SPEC_NOTE §D），再谈 Ox 族。
2. **目标指标**：`H_int` 的 `agg_ratio_H` ≤ 13（kit 现在 33–98）⇒ 叶数 ≤100。
   真实 sup 只需 ~5.5（根）/2（叶）⇒ 有 2.4–6.5× 工程余量。
3. **检查器**：直接 `toJet cert` + `leafCheckWith`，只写 `taylorCheck_sound`
   （`leafBound_soundWith` 的实例化）+ 负控三件套。**不要重写 `dSlackOk`**。
4. **数据面**：`trust=generator_valid` + manifest（582 B/叶），
   负控叶用 `kernel_chain` 全链审计。
5. **Variant B 暂缓**：除非 (b) 路线意外给出便宜的三阶包络；否则 `NO-COUNTERPART`
   且缺口 ~1e40×，不是 Phase 1 的范围。

---

## §6 UNRESOLVED

1. **`H_int` 全箱包含的生成器**：本 bench 只证明「够紧的包络 → 7–16 叶」，
   没证明哪条路线能便宜地造出它。**这是 Phase 1 的全部风险所在。**
2. **`atan`/`acos`/`sqrt` 点值 enclosure**：pilot 常数含 `acos(1/3)`/`sqrt2`/`sqrt8`；
   本 bench 用 kit `REGISTRY` 中点（宽 ~1e-20），位数预算未定。
3. **Lean 侧 check wall 未实测**：60–80 ms/叶是 `PilotLeaf` 锚的线性外推 [EST]。
4. **`split_rule` 口径**：本 bench 用 `ml_float_inv2` 的 2^-48 二进理想化；
   与 HOL base-200 pp=6 的真实舍入差未量化。
5. **数据总量**：582 B/叶 × 100 叶 × 378 族 ≈ 22 MB（Variant A）；
   olean/源字节预算未定。
6. **Variant B 三阶包络**：若重启，先做 ∂³f 箱上界独立探针（56 个三阶偏导）。
7. **ERRATA（顺带发现）**：`ox-hol-faithful-engine-w1/bench/third_deriv.py`
   的 T 通道不可用（`mul` 双计 6 个交叉项、`inv` 末项符号错；实测 T max 比 4.53×、
   逐项 median 2.20 / max 26.21）。本车道的 `ad3.py` 已由精确中心差分独立验证。

---

## §7 与已落库检查器的对齐（`taylor-cert-checker-w1`，`56311c8e9`）

检查器线格式 = `AffineData{c, w, fint, gint, Hint}` + `Box{lo,hi}`，
`dErr = Σ_i Σ_j w_i w_j |eL i j|`（6×6 对称全和）= 本基准的 `½Σww|Hint|`。
本 schema 已把 `f_int/g_int/H_int` 改名为 **`fint/gint/Hint`**，形状逐字对齐，
Phase 1 集成不需要改名。

检查器车道 8 条格式缺口的处置（详见格式文档 §13）：

| 缺口 | 处置 |
|---|---|
| G1 `pp`/base-200 | `header.rounding{kind,outward,pp,base,min_exp,scale_bits}` |
| G2 分裂路径/叶序列 | `header.cover` + 叶 `path` + `split_rule` + `termination`；cover = 前缀码完备 |
| G3 满矩阵 vs 下三角 | `header.hess_layout` + `dead_fields`；80 vs 110 显式二选一，上三角不核 |
| G4 Variant B 链 | `header.chain_form{expr_dag,flat_steps,none}` |
| G5 缺失字段解码 | `header.decoding{lengths_checked,unknown_fields}` + 参考检查器逐字段长度断言 |
| G6 `w` 是上界 | 字段语义写明 `w_i ≥ max(c−lo,hi−c)`，禁等式校验 |
| G7 `ε_H`/`ε_3` | `header.generator.epsilon_H/epsilon_3`（本 lane 基准即按这两项分扫） |
| G8 6D 字节/≤4.3 s | **字节已补**：582 B/叶（A）/ 447 B/叶（B）；**Lean wall 仍 EST**（≈74 ms/叶），≤4.3 s 有 ~50× 余量 |

---

## §8 合规

- 主仓 tracked 零改动；只读 `docs/taylor-cert-layer.md`、`docs/priority-queue.md`
  与既有快照。
- 零 Lean 编译；未跑 `lake build` / `auto_gate.sh` / 地图仪器。
- 素材**复制式**入池（`cp`），`find /tmp/taylor-cert-format-bench-w1 -type l | wc -l` = **0**。
- Python 一律 `python3 -I`；脚本在 `bench/`，外部数据在 `data/`。
- 所有数字带命令/出处；取不到写 UNRESOLVED，不估不编。
