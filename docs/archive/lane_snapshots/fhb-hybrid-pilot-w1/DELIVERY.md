# DELIVERY — `fhb-hybrid-pilot-w1`（Gate-A/B 双探针，非量产）

- 日期：2026-12-01。工具链：**Lean 4.32.2**；池 = `.lake-432/build/lib/lean` 的 APFS
  clone（`/tmp/fhb-hybrid-pilot-w1/pool432`，0 symlink）+ HEAD 源重编 NLI6 kit
  （9/9 rc=0，+ QitnpeaTaylor6/QitnpeaKit6）。
- 工作区 `/tmp/fhb-hybrid-pilot-w1/`；快照 `~/c17_backup/lane_snapshots/fhb-hybrid-pilot-w1/`。
- **主仓 tracked 零改动**；无 `lake build`、无 certtm、无新增
  `axiom`/`sorry`/`admit`/`native_decide`；全程未设任何超时。
- 输入依据：`fhb-hol-arch-w1/PARITY_CARD_FHB.md`（R2-Hybrid = `PARITY` 预估，D5 2–9 CPU·h）
  与其 ARCHAEOLOGY / logs；本车道只回答卡片 §UNRESOLVED 1–2 的两条实测问号。

## 0. 判词（一句话）

**Gate-A：闭合，叶率 1.51× HOL（411 vs 273 叶，帽 ≤550 ✓），但单叶内核 151 s > 45 s 帽
（3.35×）——G2 单叶预算未达；缝合区成本实测收敛到 7.4–12.3 CPU·h（B_seam_tiny 外推）。
Gate-B：vol 分量证书（因子化形态）96 叶 / 0.21 MB / 248 s / 6.3 GB，五条全标准三
（见 §2）。两 Gate 合计 R2-Hybrid D5 ≈ **7.9–13.1 CPU·h** vs HOL 全债 31.39 h ⇒
相对 HOL 仍 `PARITY`（0.25–0.42×），但按车道内预算判 **`CONDITIONAL`（12–30 带，
待用户）**——G2 单叶帽被 151 s 破（3.35×）且 12 CPU·h 上限被上端擦破；
R1 备选路线被实测 864 CPU·h 否决。**

## 1. Gate-A（缝合盒探针）— 已完成

- **搜索闭包**：HOL `case 14287`（`prep-FHBVYXZv2 a split(1/2),104`，273 HOL 叶锚）
  以现役 jet6_v2 精确有理守卫 B&B 闭包 = **411 叶**（γ4 支 316 / rad2 支 0 / eta 支 95），
  depth ≤ 21，821 cells，搜索 347 s ≈ 0.10 CPU·h；411/411 叶经 30 万样本/叶
  Monte-Carlo 复核（closer 析取全部严格 < 0）。
- **代表叶内核实测**（NLI6 格式 = C549 fleet 同款 `checkNLI6 … := by decide +kernel`；
  六命名常数 tag-7 外括 + kit `*_mem` widening；全部 `#print axioms` ⊆ 标准三、零 `sorryAx`）：

| 叶 | DAG | rc/error | wall | CPU | RSS | axioms |
|---|---|---|---|---|---|---|
| γ4 `…L57` | 407 | 0/0 | **150.54 s** | 150.12 s | 10.21 GB | 标准三 |
| γ4 `…L162` | 407 | 0/0 | **151.57 s** | 151.12 s | 10.21 GB | 标准三 |
| η `…L132` | 48 | 0/0 | **7.44 s** | 7.41 s | 6.22 GB | 标准三 |

- **单叶率回答**：γ4 叶（407 节点 / 60.4 KB 源）**≈151 s / 10.2 GB**、η 叶（48 节点 / 29.8 KB）≈7.4 s / 6.2 GB；G2 叶数帽 ✓、
  单叶时间帽 ✗（3.35×）。`case 14287` 单盒内核总成本 = **13.37 CPU·h**（=158× HOL 该盒）。

## 2. Gate-B（凹性证书探针）— 已完成

- 载体：in-tree `Gamma4Concave.volY_hasDerivAt2_y4` 的 atan-free 闭式 ⇒
  `EXPR = −8·NUM_y4 − 24·Δ > 0` 的**纯多项式**证书（`TMParams.empty`）；板 = S_y4
  （split(1/2) 片，外盒 y1∈[2.52,2.6508]、y4∈[17/8,2.46352]、其余∈[2,2.46352]）。
- **形态选择（本 Gate 最重要工程发现）**：展开式（99 单项/2.62 MB）单叶 decide ≈50 s、
  树 1,279 叶、整模块 ~2 h [EST]；**因子化**（`EXPR = 8·(4y4²y1²Δ − D4Δ + y4²D4²) − 24Δ`，
  689 节点/0.21 MB）**同板同多项式**只需 **96 叶 / 191 节点**。
- **实测（采用因子化）**：RC=0 / 0 error / wall **247.79 s** / CPU 247.73 s / RSS **6.29 GB** /
  olean **4.13 MB** / 源码 0.21 MB；五条定理 `#print axioms` 全 ⊆ 标准三
  （`fhbVolTree_covers` = `[propext, Quot.sound]`），零 `sorryAx`。
- **G3：96 叶 ≤2,500 ✓、0.069 CPU·h ≤1.5 ✓（双帽全过）**。与 5 条 `g4wB5` 债摊销后
  单债摊 ≈0.01 CPU·h。dihedral/sol 分量按分量独立树（结构同构，×4 上限估 ≈0.3 CPU·h；
  `ztg-g4-concave-closure-w1` 的合并式负结果被分量分树绕开，但未实测——诚实边界）。

## 3. 回填判定（依据本车工单第三节）

| 判据 | 实测 | 判定 |
|---|---|---|
| 收敛 ≤12 CPU·h → GO | **7.9–13.1 CPU·h**（缝合 7.4–12.3 + 搜索 0.1–0.4 + 凹性实测 0.07–0.3 + 角点 ~0.1） | 区间跨 12 上限 |
| 12–30 CPU·h → CONDITIONAL | 中值 ~10–11、上端 ~13 | **取 CONDITIONAL**（上端擦破 12；G2 单叶帽 3.35× 超） |
| >30 → 退 R1 | 未触发；且 R1 实测 ≈864 CPU·h（20,735 叶 × 150 s）远劣于 HOL | R1 不构成可行 fallback |
| G2 硬闸 | 叶数 ✓；单叶 151 s ✗（帽 45 s） | 记 `PAUSE_COST`（工程预算，非数学 NO-GO） |

**给编排者/用户的一句话**：R2-Hybrid 仍是唯一可行路线且相对 HOL 全债 `PARITY`
（0.25–0.42×）；量产的真正杠杆是 **γ4 单叶率**（现 151 s，占缝合区成本 96%；η 支仅
7.4 s、Gate-B 已压到 0.069 CPU·h/板）——在 `CONDITIONAL` 下建议：或用户明批该成本带，
或先派 ≤0.5 车道日探测 γ4 叶成本削减（类 Gate-B 的“因子化/通道压缩”思路：407 节点
DAG 的 mul 子树去重与 UFB 级共享；gate-B 实测已证明表达式形态可带来 >100× 单叶差）。

## 4. 交付物清单

| 路径 | 内容 |
|---|---|
| `DELIVERY.md` / `Evidence.md` | 本文件 + 全部实测证据（命令、时间、RSS、axioms 原文路径） |
| `gen/` | `fhb_exprs.py`（azure 三析取镜像）、`gate_a_search.py`（守卫 B&B）、`gate_a_validate.py`（MC）、`gen_gate_a_emit.py`（NLI6 发射器，六常数泛化）、`const_brackets.py/.json`（kit 字面量包含验证）、`gate_b_poly.py`（NUM/EXPR 多项式）、`gate_b_measure.py`（数值先验）、`gate_b_tree.py`（HullTreeC 规划+发射）、`recon_fhb/`（ZTG 树/发射模板复用件）、`env432.sh`/`compile432.sh`/`chain_kit.sh`（池与护栏） |
| `src/` | 三片 NLI6 代表叶 + Gate-B 证书模块（完整源码） |
| `logs/` | `kit_stats.tsv`、`gate_a_search.log`、`gate_a/mc_validate_300k.log`、`leaf/*`（逐叶 .out/.time + 驱动日志）、`gate_b/*`（规划/编译） |
| `SHA256SUMS` | 快照内全部文件（0 symlink） |

## 5. 复现

```bash
# 池：cp -cR lean/.lake-432/build/lib/lean /tmp/fhb-hybrid-pilot-w1/pool432 && rm -rf pool432/shadow
bash gen/chain_kit.sh                       # NLI6 kit 重编（9 模块，~1 min）
python3 -I gen/gate_a_search.py             # → 411 叶（~6 min）
python3 -I gen/gate_a_validate.py 300000    # → 411/411 OK
python3 -I gen/gen_gate_a_emit.py           # → 3 片代表叶
bash gen/compile432.sh <root> src/FhbSeam14287L57.lean ...   # 151 s
python3 -I gen/gate_b_poly.py && python3 -I gen/gate_b_measure.py 8000
python3 -I gen/gate_b_tree.py --emit src/FhbSy4VolCert.lean      # 1279 叶
bash gen/compile432.sh <root> src/FhbSy4VolCert.lean ...     # 见 Evidence §2.3
```

## 6. 纪律自检（收工实测，2026-12-01 18:49）

- [x] `git status --porcelain` 主仓 = **0 行**（HEAD `fb01dc1de`；本车道全程只读主仓，
      中途看到的 12 处 modified 为编排者文档更新，已由其提交）
- [x] 快照 `find -type l` = **0**
- [x] 生成源禁词（`sorry|admit|native_decide|^axiom`）= **0**（4 个 leaf/证书模块逐文件 0 命中）
- [x] SHA256SUMS 生成（96 文件）且 `shasum -c` 全 OK
- [x] 全程未设任何超时；无 `lake build`；无 certtm；车道 ≤1 lean（窗口内全局 lean 数
      瞬时达到 4 一次（18:35–18:40，他车道并发所致，本车道仅 1 个；pressure=1、
      RSS 23.6 GB < 24 GB），已在证据中记录
