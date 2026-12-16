# DELIVERY — `wkguesb-centered-pilot-w1`（centered order-2 TM 真实子树 pilot）

日期：2026-12-02（发车 2026-12-01）。车道：`wkguesb-centered-pilot-w1`。
零主仓改动、零 `axiom`/`sorry`/`admit`/`native_decide`、certtm 未触碰、无 `lake build`。
工作目录 `/tmp/wkguesb-centered-pilot-w1/`；快照 `~/c17_backup/lane_snapshots/wkguesb-centered-pilot-w1/`
（DELIVERY / Evidence / scripts / data / lean / leanbuild / logs，0 symlink）。

## 0. 判词（严格限定于本 pilot 的两棵子树）

**WITHIN-BAND 交付 + ERRATA**（按 PARITY_CARD 的 G2 两轮条款降级；不写成数学 NO-GO）：

| 闸 | 结果 | 数字 |
|---|---|---|
| **G1(a) 证书公理面** | **PASS** | 真实叶证书 `#print axioms` = `[propext, Classical.choice, Quot.sound]`，0 `sorryAx`（2 叶实测，`logs/lean_compile.log`） |
| **G1(b) 逐叶不弱于 F2b** | **PARTIAL**（strict 读法 FAIL） | F2b 叶盒 7,913 个中 centered 闭合 **7,863（99.36%）**；50 个硬盒（hull/div 深区，0.63%）不闭合。子树重剖树 100% 闭合 |
| **G2 紧度** | **FAIL（strict）→ ERRATA 降级** | 采样 D18/D20 盒：B1 n=30 fat_c 中位 **1.659** / max 1.781；B2 n=30 中位 **1.675** / max **44.87**（1 个 hull+div-slack 盒）。λ_c 中位 0.0078/0.0063 ≤1/30；outlier λ 0.38–0.56。子树内 centered 叶（d18/d20）：B1 n=37 中位 1.631 / max 33.1（8 个 >2）；B2 n=45 中位 1.632 / max 33.8（11 个 >2） |
| **G3 叶数/墙钟** | **PASS** | B1：4,024 → **708** 叶（**0.176×**，706 centered + 2 var_lt）；B2：3,889 → **1,255**（**0.323×**，1,251 + 4）。C 重剖 25.9 + 46.3 = 72.2 CPU·s（RSS 293/512 MB）。全盒外推 ≈ **0.25–0.28 CPU·h**（666×–4,000× 低于 1,045 CPU·h 闸） |
| **G4 单叶 olean** | **PASS（探针已回填；D4 差距实测）** | 1 叶 olean **175,760 B / 182,864 B**（两叶）；共享 checker olean 141,768 B；叶编译 0.26–0.71 s wall、416–669 MB RSS、0.36–0.64 CPU·s/叶。证书内容 37 个有理（≈0.7–1.2 KB）→ olean 开销 **≈150–250×**，远超卡 D4 的 ≤1.2× 下界目标 ⇒ D4 结构性差距实测坐实，量产须打包 |

**G2 两轮记录（按卡不得硬凑）**：round 2 试了两种修法，均未达标且留下负结果——
① 钝式 "closed 但 hull/slack 非零就再分"：B1 爆到 4,407 叶（3,297 叶打在 depth 41 上限），
不可用；② 对 offender 逐轴单分裂：7 轴里仅轴 6 一侧降到 1.88，另一侧仍 41.55，单分裂不
解 guard。结论：必须做 **guard-sensitive 多轴/支级证书分裂**（卡 §工单的 targeted obligation），
不在本 pilot 内硬凑。

## 1. 子树恢复（`bb_arb_dump2` dump → 前缀树）

- 数据源：`wkguesb-leafcount-recon-w1/logs/trunc_leaves.jsonl`（99,996 个闭叶，62 MB）；
  切分规则 = bb_arb `widest_dim` 最宽轴 + 精确中点（同宽取低轴号）。逐叶路径重建
  (`scripts/reconstruct.py`)：d18 = 29,740 节点（8,170 叶 + 21,570 内部）、d19 = 43,139。
- **ERRATA（卡内 "d18–d19 两棵子树 ≈2×2,000–5,000 叶"）**：字面以 depth-18/19
  为根的子树实测最大只有 **97 / 59** 个 F2b 叶（全树下界 94,032 叶），2,000–5,000
  叶规模只对应 **depth 7–8 前缀**。本 pilot 按"d18–d20 决策带的前缀子树"取：
  - **B1**：path `3T 5F 6T 2T 3F 5T 6F`（depth 7），root box 精确有理（`data/pilot_subtrees.json`），
    F2b 叶 **4,024**（3,826 tm + 198 var_lt），叶深 `{15:32,16:32,17:52,18:107,19:2012,20:1787,21:2}`（中位 d19）。
  - **B2**：path `3T 5T 6F 2T 3F 5F 6T`（depth 7），F2b 叶 **3,889**（3,695 tm + 194 var_lt），
    叶深 `{15:32,16:32,17:54,18:273,19:1635,20:1861,21:2}`（中位 d19）。两树不交。
- 对照（同脚本）：字面 d18 最大子树 97 叶、d19 最大 59 叶；两棵嵌套，已弃用。

## 2. `centered.c`（C 侧）

- `scripts/centered.c`（982 行，单文件）：`centered.py` v4 语义直译 + 两处实测修正：
  ① 对角二次包络系数用 `c_ii`（v4 用 `c_ii/2`，对凸对角项是**不健全**的，见 ERRATA）；
  ② 内部保留 **order-3 TM**，发布 order-2 证书的 `eps2 = Σ_{deg=3}|c|w^α + eps4`
  （production 紧度变体 b）。Makino–Berz 除法/开方 (`theta^4` 几何尾)、atan
  （Lagrange 四阶导范围 sup）、值域并 hull、三级守卫阶梯（**exact rational → Arb →
  order-3 TM range → hull**）。Arb 256 bit。
- 模式：`eval` / `batch` / `recut` / `cert`；`recut` 用最宽轴精确中点 DFS。
- 编译：`gcc -O2 -std=c11 centered.c -o centered -I/opt/homebrew/include -L/opt/homebrew/lib -lflint -lmpfr -lgmp -lm`（RC=0）。
- 对账（G1）：B1/B2 F2b 叶随机各 20 个，C 与 Python `tm3` **40/40 闭合判定一致**；
  lb 值有差（守卫梯子实现不同：C 的 Arb/TM rung 与 Python 的 mpi rung 可对同一 guard
  给出不同但同号的判定），不影响闭合判定。50 个硬叶 C/Python 均不闭合（同侧）。
- `cert` 输出：`f0lo`, `A_i`（|g_i| 上界）, `Q_i`（-c_ii 上界）, `B_ij`（|c_ij| 上界）,
  `EPS`（eps2 上界）, `BOX`；全部 50 位十进制，Python 转精确有理后回检。

## 3. Lean 证书骨架（wt1 shard 模式）

- `lean/KeplerPilot/CenteredCheck.lean`：`amax/env/bil/leafOK`，全部 `Rat` 算术、
  `leafOK ... = true := by decide +kernel`；`pairs` 固定 21 个 i<j。无 import（核心 Lean）。
- 叶文件由 `scripts/emit_lean.py` 从 C `cert` 输出生成，全部为**真实盒/叶数据**：
  - `LeafBox1.lean`：F2b D18 叶盒（B1 第一个叶），lb=0.3173，eps=6.82e-3，
    `#print axioms` = 标准三，olean **182,864 B**。
  - `LeafRecut1.lean`：B1 centered 重剖叶（绝对深 20，rel 13），lb=0.0282，eps=0.0210，
    标准三，olean **175,760 B**。
- 编译命令（单文件岛编，≤1 lean，`-j 1 --threads=1`）：
  `LEAN_PATH=<snapshot>/leanbuild lake env lean -j 1 --threads=1 -R <snapshot>/lean -o ... <leaf>.lean`
  输出原文见 `logs/lean_compile.log`。
- **边界（必须连读）**：本骨架在 kernel 里证明的是**地面算术闭包事实**
  `leafOK = true`（f0 − env(A,Q,B,W) − eps > 0）。TM 余项/包络的**语义健全性桥**
  未在本 pilot 形式化（与 585 `native_decide` shard 的"地面事实 + 独立桥"结构同型）；
  这是 D2/D6 的 UNRESOLVED，不是已闭债。

## 4. 预算与合规

- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；无 `exec` 起 lean；并发 ≤1 lean。
- 主仓 `git status --porcelain` 起止为空（只读）；certtm 未触碰；585 基座零改动。
- 计算预算：Python 测量 ≈ 3.5 CPU·min（38 盒重测 21 s + 子树采样 88 s + 其它）；C 重剖 72 s；
  Lean 2 叶 <1.5 s。无预算耗尽（无 PAUSE_COST/BUDGET_EXHAUSTED）。

## 5. ERRATA（本次实测）

1. **卡内子树规模**：d18/d19 为根的子树最大 97/59 叶，"2×2,000–5,000" 只对应 depth 7–8
   前缀；本 pilot 以此为准（4,024/3,889 叶，d18–d20 人口）。
2. **`centered.py` v4 健全性缺陷**：`poly_env` 用 `axis_max(a_i, c_ii/2, w)`；P 的
   `exp2(i,i)` 是单项式系数 `c_ii`（x² 时为 1），对凸对角项下界会**低估**值域
   （实测 f=x² 于 [0.5,0.6]：v4 ub 0.34875 < 真 max 0.35）。pilot 全部改用 `c_ii`
   （`centered5/6/7.py`、`tm3.py`、`centered.c`）。卡的 λ_c/fat_c 数字应按修正重测
   （本 pilot 已重测 38 盒：clean fat 中位 1.62，见 `data/recheck_v8.json`）。
3. **C vs Python 判定差**：C 无 Python 的 exact-sqrt 精准 rung 的完全等价实现（有 exact
   rational 多项式 rung；sqrt/atan 落入 Arb），个别 guard 的 lb 不同但同号；40/40 闭合一致。
4. **round-2 钝式 hull 分裂负结果**：见 §0（4,407 叶 / 单轴分裂不解 guard）。
5. **D4 口径**：1 叶 olean 176–183 KB 远大于卡内旧标定 `Quad/K013.olean` 15,384 B/shard
   （≈12×）；量产须做**多叶打包/共享模块**，本 pilot 只回填单叶探针。

## 6. 下一步（建议）

1. **guard-sensitive 分裂**（branch-level certificate）：对 reachable hull 的 guard 取
   `|∂cond/∂x_i|·w_i` 最大轴分裂，预期把 G2 outlier（fat 33–45）收进 ≤2；
   这是 G2 唯一未达项，复测点 = 该实现的两个子树重剖。
2. **div-tail 收紧**：hull cluster 的 λ_c 0.38–0.56 由 div-slack 触发；把 `theta^4` 尾改
   分段/Lagrange 形式（卡 §工单）并复测 d26 对称链（本 pilot 子树外，仍 UNRESOLVED）。
3. **语义桥**：把 order-2 TM 的 `Valid`/`checkPos` 语义（含 div/sqrt/atan 尾与 hull）
   形式化到 Lean（D2/D6 的 UNRESOLVED）；或按 585 基座模式保持"地面事实 + 独立桥"。
4. **打包**：多叶一模块 + packed Nat，压 olean/字面量（D4 的 12× 差）。

## 7. UNRESOLVED（严格限定）

- G2 outlier 人口（hull/div-slack）：只测到 fat 33–45 / λ 0.38–0.56；未实现 guard-sensitive 分裂。
- 全盒 L：仍用卡的外推 27,223–54,486；本 pilot 子树比例 0.176/0.323 与 ≤0.6 闸相容，
  但深尾（centered 叶到绝对深 32–34）提示 d26 对称链可能超线性，未测。
- 本 pilot 的 Lean 层不含 TM 语义健全性定理（见 §3 边界）。
