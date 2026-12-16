# DELIVERY — `wt0-cells7-r1-w1`

车道 `/tmp/wt0-cells7-r1-w1`；快照 `~/c17_backup/lane_snapshots/wt0-cells7-r1-w1/`。
主仓 tracked **零改动**（终检 `git status --porcelain` 见 `GATE.md` §5）。
工具链 **Lean 4.32.2**，island `lean -o`，串行 ≤1 Lean，`nice -n 19`，`guard_wait`。
无 `lake build` / `auto_gate.sh` / `exec` / 地图仪器；无 `axiom`/`sorry`/`admit`/
`native_decide`；无陈述/定义改动。

## 0. 判词

| 件 | 结果 |
|---|---|
| Phase 0（零 Lean） | **DONE** — `PLAN.md`；7 个 sibling 盒机器可读（`ineqs1_trig.txt:84-91`，cell0 回归逐字节一致） |
| **Phase A — 7 sibling cells** | **BLOCKED（表示缺口）**：cell1（repair 66/65）与 cell3（59/58）**kernel 真件**；cell2/4/5/6/7 在 shipped tag-8 `dMatan` 下不可认证（§2）。440/433 的重建全部完成（8 案计数逐案 = urban） |
| **Phase B — R1 `hbridge`** | **DONE（GO）** — `NliWt0Bridge.wt0_pc3_eq_f263`，全域 `0<y4,y5,y6` 版，标准三、零 `sorryAx` |
| **Phase C — `hrest`/bank** | **PARTIAL（条件版）** — `Wt0SibCover` 三定理全部标准三：`cover8`（8 盒覆盖）+ `hrest_cells7` + `nliCell3QZECFICwt0_cells7`（bank 只余 5 个 cell root 假设；`hrest`/`hbridge` 已消） |
| D1 增量 | cell1 66/65（HOL 63/62，+3 leaves，1.048×）；cell3 59/58（= HOL） |
| D5 增量 | 见 §4（cell1 4 模块、cell3 3 模块、glue、审计，逐项实测） |
| SORRIED | **0**（本 lane 未新增/未删除任何 `sorry`；新文件全部真证） |

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `lean/NliWt0Bridge.lean` | R1：`wt0_f263_eq_slots`、`wt0_pc3_eq_slots`、`wt0_pc3_eq_f263`（96 行） |
| `lean/Cell1Passes1..4.lean` | cell1 的 66 个 pass（生成的证书，每 20 个一模块） |
| `lean/Cell1Glue.lean` | cell1 的 65 glue + `cell1_root` + `cell1_hcell` |
| `lean/Cell3Passes1..3.lean` | cell3 的 59 个 pass |
| `lean/Cell3Glue.lean` | cell3 的 58 glue + `cell3_root` + `cell3_hcell` |
| `lean/Wt0SibCover.lean` | `cover8` / `hrest_cells7` / `nliCell3QZECFICwt0_cells7`（手写 215 行） |
| `gen/` | `gen_cell7.py`（逐 pass 发射 + 精确模型 check）、`gen_glue7.py`、`emit_cell_all.py`、`check`/`repair`/`export` 脚本（复用 cell0 模板） |
| `replay/` | 原版复放/指纹/隐形分裂/树导出（从 `wt0-hol-replay-w1` 复制并参数化） |
| `data/` | `cell{0..7}_tree.json`、`hol_trees8.pkl`、`urban_seqs.json` |
| `CELLS7.md` / `R1.md` / `GATE.md` / `PLAN.md` | 分件报告 |

## 2. Phase A：为什么 5 个 cell 是 BLOCKED（不是数学 NO-GO）

**对象**：HOL `prep-QZECFIC wt0` 的 8 个 cell（`azure` case 13067–13074），
`pass/glue = 520/512`。本 lane 的树重建 8 案计数逐案 = urban
（80/63/57/59/62/83/39/77；cell0 与已落库 `cell0_tree80.json` 逐字节一致）。

**卡点**：shipped tag-8 `dMatan` 的值通道只有 `dP3`（order-5/7 级数括号）。
失败叶的 DP `matan` 实参 `4·a1·Δ/Δ4²` 在下半区达 **2.0–2.7**，`dP3` 在该处的
**点态**下界误差 0.1–1.5（cell5 pass0 m3：t=2.541，P3 下界 −0.897 vs 真值 0.634）。
`f263` 的 DP 系数 `8·mm2/π ≈ 0.0647`，单槽误差即 0.01–0.1；下半区真值只有 ~1e-2。

**细分无解（机器实测）**：cell5 pass0 沿三轴各分裂，两子 m3 仍 2.515/2.566、
slack −1.59e−2/−1.60e−2（原 −1.68e−2）。P3 误差由点值决定，与盒宽无关。
`repair_leaves` 到 depth 10 仍失败。

**cell1 为什么能修**：它的真值 ~5e-3 大于自身的 P3 误差；只有 2 个叶差 5e-4/3e-4，
沿最优轴 split 3 次（pass0 2 层、pass3 1 层）即全过（66/66）。

**修法（需用户明批的 DEF-FIX，本 lane 未做）**：`dMatan` 值通道加 `1 < t.lo` 支，
w-form（`atan(q)=π/4+atan((q−1)/(q+1))` + landed `a5/a7`），正支/负支逐字节不变；
一阶/二阶通道 `dB13`/`dB2` 在 `t>0` 全域本来 sound，不用改。
w-form 需要 `ql²≤t≤qh²` 的**有理 sqrt 数据**（`dSqrt` 已有同款机器），
负支 order-9 的无 sqrt 技巧不能平移到 `t>1`。

**模型外证（`gen/wmodel.py`，零 Lean）**：换成 w-form 值通道后，
cell2/4/5/6/7 的失败叶从 39/39/46/28/74 降到 **3/2/1/1/24**（最坏缺口
−3.3e−4/−6.2e−4/−4.4e−4/−1.4e−4/−1.1e−3），剩余 ~31 叶预期 1–2 次细分即可。
这证明修法有效且成本可控，但**不是**验收。

按 AGENTS §7.2：这是**当前表示/当前引擎**的失败，不判原命题为假、不判 route R
不可行。模型侧对 cell0 的 80/80 与负支 lane 的已落库数字逐位一致，说明模型可信。

## 3. Phase B：R1 桥（DONE）

见 `R1.md`。三点：

1. `pc3` 用**公开** `nb18_unfold` 展开（不引用 private `nb18_pc3_unfold`）；
2. `f263` 的 264 个 `f` 定义 `simp only` 展开后 **`ring_nf` 一次收口**——关键实测：
   `ring_nf` 会下潜到 `Real.sqrt`/`matan`/`lfun` 的参数做环规范化（探针 `ProbeR1b`），
   所以不需要旧的“逐原子 congr + field_simp”手工路线；
3. 最终 `wt0_pc3_eq_f263` 对**任意** `y4,y5,y6>0` 成立（比 `inCell0` 版更强）。

## 4. D5 / D3 / D4（实测，串行）

见 `GATE.md` §4。汇总：

- **cell1**：66 pass + 65 glue = 5 模块，**1,254.66 s**（pass-only 1,236.42 s，
  18.7 s/pass；glue 18.24 s）；olean 4×~5.5 MB + 5.21 MB。
- **cell3**：59 pass + 58 glue = 4 模块，**1,091.89 s**（pass-only 1,077.03 s，
  18.3 s/pass；glue 14.86 s）。
- **R1**：4.87 s / 5.81 GB；**cover**：5.74 s；**audit**（258 `#print axioms`）：3.73 s。
- 源（D3）：`NliWt0Bridge` 96 行/5,581 B；生成 pass 模块 262 行/模块；`Wt0SibCover`
  215 行。
- 全 7-cell 外推（shipped dMatan）：按 18–19 s/pass ≈ **7,900 s** [EST]；
  若 t>1 DEF-FIX 落地，`dMatan` 多一条比较 + w-form 括号（sqrt 内部计算），
  预计 +10–20%，再按新 checker 复测。

## 5. Phase C：`Wt0SibCover`

- `cover8`：8 个 x-盒并集 = `[A,B]×[C,B]×[C,B]`（`cover_check.py` 精确复算；
  分割面的 pp=6 外向重叠 ~1e-11–1e-22，不是空洞）。
- `hrest_cells7`：从 7 个 sibling root 证 bank 盒减 cell0；`(2hminus)² ≤ B` 用
  `two_hminus_bounds_tight18`（margin 6.249e-12，`Fraction` 复算）。
- `nliCell3QZECFICwt0_cells7`：`bank_QZECFICwt0` 只余 5 个 cell root 假设
  （cell2/4/5/6/7），`hrest` 与 `hbridge` 均已消。
- 若 t>1 DEF-FIX 落地，把 5 个假设换成 `cell2_hcell` … `cell7_hcell` 即闭 bank
  （cover/装配代码不变）。

## 6. 未做 / 交班

- t>1 `dMatan` 分支（DEF-FIX，需用户明批）——本 lane 未动定义。
- cell2/4/5/6/7 的 kernel 证书（同上）。
- Assembly 接线、commit/push、主仓任何改动。
- `GATE.md` 的根面 `#print axioms` 只覆盖本 lane 新件；bank 根面审计由编排者跑。
