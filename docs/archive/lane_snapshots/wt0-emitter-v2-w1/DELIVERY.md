# DELIVERY — `wt0-emitter-v2-w1`（2026-11-28）

## 判词

**A0 gate PASS（路线 ii 网格化）；A1 发了一枚 264 节点叶（3 模块），
3/3 模块 `RC=0`、`error=0`、olean 名=模块名，`#print axioms wt0_leaf_pass`
= `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。**
即 **RECONSTRUCTED-LEAF 机制样例单叶 PASS**。

同时明确边界：

- 该叶是 **case 13067 / `LLLLLLLL` 的重建候选叶**，**不是原 80 认证成员**；
  不代表 case/bank/债闭合；**`SORRIED −0`**（48 条 sorry 一条未动）。
- 六维桥 `wt0_13067_LLLLLLLL_pass`（= `gamma3f_x_div_sqrtdelta 1 1 1 x1..x6 * (-1) < 0`）
  **未证**：`fTop_eq` 的 `ring` 打不过（1 条 error，见 `RESIDUAL.md`）。
  这条桥在本轮之前**从未类型检查过**（arith 叶的 `fTop_eq` 陈述本身少 3 个参数，
  compile9 报 type mismatch），属**新暴露的缺口**，不是本轮回归。
- D3 = 3,576,945 B / HOL 314,875 B = **10.9×，OVER-BAND**（>2× 未获明批）：
  **不落库、不做 patch**，只交 `CANDIDATE.md` 等用户裁决。

## 已覆盖 / 未覆盖（逐项）

| 项 | 状态 | 证据 |
|---|---|---|
| A0.1 compile9 错误普查（60 = 41+3+11+4+1） | ✅ 复核一致，无须 ERRATA | `A0_REPORT.md` §1 |
| A0.2 膨胀归因（top-3 机制 + 20 抽样） | ✅ | `A0_REPORT.md` §2 |
| A0.3 网格判定（264 节点全通道） | ✅ 非网格（2-adic ≤85 < 256） | `A0_REPORT.md` §3 |
| A0.4 `Wt0RoundKit` + 6/30 节点双路线探针 | ✅ 4/4 RC=0，全标准三 | `A0_REPORT.md` §4；`logs/probe{G,E}4{4,6}_final.log` |
| A0 gate：≤1.5 KB/lemma ∧ ≤8 MB | ✅ 0.46 KB/lemma，3.58 MB（实测生成） | `A0_REPORT.md` §4 |
| A1 发射器 `src/emit_leaf_wt0_v2.py`（264 节点、盒/DAG/CSE/kit 不动） | ✅ | 快照 `src/` |
| 3 模块 `Wt0V2Leaf_P1..P3` 串行岛编译 | ✅ 3/3 RC=0，error=0 | `logs/final_P{1,2,3}.log` |
| `#print axioms wt0_leaf_pass` = 标准三 | ✅ 双证据（P3 编译尾 + 独立 `Audit.lean` 探针） | `logs/final_P3.log`、`logs/audit.log` |
| 六维桥 `wt0_13067_LLLLLLLL_pass` | ⛔ 未证（1 error：`fTop_eq` ring） | `RESIDUAL.md`、`logs/bridge_P3.log` |
| sibling / 第二叶 / glue / 80/79 / bank / Assembly / 债 | ⛔ 授权外 | — |

## 六维口径（回填卡，详表 `PARITY_CARD.md`）

- **D1**：义务 80/79 沿用；本轮 Lean 覆盖 **1/80 pass**（重建候选叶）、0/79 glue。
- **D2**：表示 = 严格 HOL 二阶（中心 f/∇f、盒 ∇²f、`eval_m_taylor_bound`/
  `partial_bound` w-膨胀交叉项、SAFE-CSE DAG），**新增**逐节点 2^-256 外向舍入
  （`gridJet`，外层仍 sound：`mem_roundOut`）。
- **D3**：emitter diff（`emit_leaf_wt0_v2.py` 52,042 B）+ 叶 3,576,945 B ≈ **10.9× HOL
  314,875 B** ⇒ **OVER-BAND**（10.9×，未获明批）。对照：精确表示 54,550,801 B = 173×。
- **D4**：叶 olean 37,903,376 + 52,236,808 + 64,612,584 = **154,752,768 B**。
- **D5**：叶编译 **132.8 s**（36.17 + 43.32 + 53.30），峰值 RSS **8.43 GB**
  （对照：arith 表示 compile9 911.98 s / 9.17 GB；QITNPEA v2 416 节点 444 s / 9.55 GB；
  HOL 原 cell0 147.508340 s 仅引用，口径不同不比倍率）。
- **D6**：`wt0_leaf_pass` = `[propext, Classical.choice, Quot.sound]`（零 sorryAx、
  零 native_decide、零新公理）；`wt0_13067_LLLLLLLL_pass` **无**（桥未证）。

## 硬规则自查

- 主仓 `git status --porcelain` **空**（开工、收工各一次）；未 commit/push；未改 docs。
- kit `Wt0HOL2Kit.lean` sha256 `c7a448cf3842c7ab…` 与输入**逐字节相同**。
- 禁造边：叶源 `^(axiom|sorry|admit)` = **0**；`native_decide`/`maxRecDepth`/
  `maxHeartbeats`/`skipKernelTC` 只出现在头注释的**否定声明**里；`decide` 仅
  Fin 索引（`(by decide)`，每模块 792 行）；**无 ℚ 算术 `decide`/`rfl`**。
- 未改陈述/定义/盒/DAG/CSE/kit；未提 limits。
- 岛池复制式（`cp -Rc`，0 symlink）；全程单 lean + `guard_wait` + `nice -n 19`，
  未 `exec`、未 `lake build`、未碰其它车道。
- `SORRIED −0`：48 条 sorry（47 `nli*` + 1 hLP）一条未动。

## 本轮改动（只在车道内）

1. 新 `probes/Wt0RoundKit.lean`（117 行）：`roundB/roundOut/outer_roundOut/
   mem_roundOut/gridJet/QI_eq_of/qB/floor_eq_of/ceil_eq_of/floor_div_eq_of/
   ceil_div_eq_of/roundOut_idem`，全标准三。
   **`roundJet` 改名 `gridJet`**：`Kepler.Text.TaylorSecond.roundJet` 已被
   `W1aFJet.lean:266` 占用（`WholeBoxJet`），同名会静默选错（实测）。
2. 新 `src/emit_leaf_wt0_v2.py`（双模式 `--mode grid|exact`）：从 `gen_emit2.py` 改，
   不重写 DAG/盒/CSE；通道字面量全部 `qB z` + `floor_div_eq_of`/`ceil_div_eq_of`
   + `norm_num [roundB, qB]`；`VB/PB/sum/err/iabs` 保持精确小分母；一元盒
   （sqrt 精确 isqrt / inv 精确符号 / matan kit-true P9/PU9/DDp）逐字面量保留。
3. 修掉 3 个**继承的**生成器缺陷（均为本叶必需，非改数学）：
   - unary 盒 `uC/uB` 的 `first/second` 字面量整块缺失（盘上 gen_emit2 回归）；
   - matan PU9 分支缺 `rw [e]`，且 `PU9_mem` 见证用了非 qB 端点；
   - `hIhi` 只在 `Iv.hi ≤ 1` 时发射却被无条件引用。
4. matan `first` 的 5 层规范链改成 6 步 `have h1..h6` + 末尾 `norm_num`
   （单条深链打爆 norm_num 递归；分步后逐段可证）。

## 停止声明

- 不做第二叶/glue/量产/bank/Assembly/债闭合；不落库（OVER-BAND 未获批）。
- 六维桥按 `RESIDUAL.md` 交回：**是公式桥的证明工程缺口，不是数学 NO-GO**
  （DAG 语义与 HOL 通道已由 `wt0_leaf_pass` 与 A0 的 pp6 复放独立支撑）。
- 后续由编排者验收并交用户裁决。
