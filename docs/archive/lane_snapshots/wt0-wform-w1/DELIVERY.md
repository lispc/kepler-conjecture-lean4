# DELIVERY — `wt0-wform-w1`（tag-8 `dMatan` 值通道 `t > 1` w-form）

车道 `/tmp/wt0-wform-w1`；章程 `docs/def-fix-charters/matan-wform-branch/CHARTER.md`
（用户明批「w-form DEF-FIX：好」）；快照 `~/c17_backup/lane_snapshots/wt0-wform-w1/`。
工具链 **Lean 4.32.2**（island `lean -o`，≤1 Lean，`nice -n 19`，`guard_wait`，串行）。
主仓 tracked 文件**零改动**（收线 `git status --porcelain` 空）。

**ERRATA（工单路径）**：工单的 `~/repos/kepler-conjecture-lean` 不存在；
主仓是 `~/repos/kepler-conjecture-lean4`（与 `wt0-matan-neg-w1` §0 同）。

## 0. 判词 — **DONE（五个 cell + bank 无假设）**

| 闸门 | 结果 |
|---|---|
| Phase 1 w-form 值支 + soundness | **PASS**：`dWp_mem`/`dVPt_mem`/`dValue_hull`/`stepMatanBox`/`stepMatan_sound`/`sStepG_sound`/`checkNLI2_sound` 全标准三、零 `sorryAx` |
| Phase 2 决定性（cell2 pass0） | **`checkNLI2 = true`**（kernel，24.4 s；shipped −1.36e−2） |
| Phase 2 决定性（cell5 pass0，t=2.541） | **`checkNLI2 = true`**（kernel，16.1 s；shipped −1.68e−2） |
| Phase 3 cell2/4/5/6/7 roots | 见 GATE（60/64/84/40/160 pass，标准三） |
| `nliCell3QZECFICwt0_cells7` 5 假设 | **已消**：`Wt0Sib7.nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 无假设、标准三 |
| cell0/1/3 抽样 | 见 GATE §4（源文本零改动；从源重建以闭合信任链） |
| Audit | 见 GATE §2（全 `#print axioms` = 标准三，零 `sorryAx`） |
| D1（实测叶数） | **613/520 = 1.179×**（`WITHIN-BAND`；章程 526 的 ERRATA 见 `CHARTER_NOTES.md` §4） |
| 主仓 | clean |

## 1. 定义层改动（DEF-FIX，最小形式）

### 1.1 `Wt0MatanData.lean`

- 新常量/桥：`dPIlo/dPIhi`（= landed `lkPIlo/lkPIhi`）、`dQuart`、`dA5/dA7`
  （order-5/7 截断）与全部 `toQ` 引理。
- 新 `dWp ql qh`：`[(πlo/4 + a7(ul))/qh, (πhi/4 + a5(uh))/ql]`，
  `ul=(ql−1)/(qh+1)`、`uh=(qh−1)/(ql+1)`；`toQI_dWp` 为纯有理代数。
- 新 `dWOK t ql qh`（8 个 QR 判定）与 `dVPt t ql qh`：
  `dWOK → dWp`；否则 `0<t → dP3`；否则 `dNegP`。
  `ql=qh=dZero` 时与 DEF-FIX 前**逐位同数据**（`toQI` 层恒等）。
- `dMatan`/`dMatanBoxes` 加 `(ql qh : QR)`：`A.v` 两端用该对；加宽的 `dVB`
  两端继续 `dVPt _ dZero dZero`（旧支，证明专用箱）。
  `dMatanOK` **不变**（域条件 `-1<lo` + 序）。

### 1.2 `Wt0MatanNegSound.lean`

- `dWOK_facts`（8 事实抬到 ℚ）+ `dWp_mem`（直接落 landed `lk_matan_wplus`）。
- `dVPt_mem`/`dValue_hull` 加 `(ql qh)` 形参（其余证明原样复用）。
- 一阶/二阶：`dFBr_mem`/`dSBr_mem` **未改**（`dB13`/`dB2` 对 `t>0` 全域成立）。

### 1.3 `Wt0MatanSound.lean` / `GenericSound.lean` / `AlignKit2.lean`

- `stepMatanBox`/`matanSJet` 加 `(ql qh)`；`sStepM` 从节点 payload
  **`n.p1`（ql）/`n.p2`（qh）** 取对（签名不变）；`stepMatan_sound` 语句不变。
- `evalStep2` tag 8：`dMatan … A n.p1 n.p2`。

### 1.4 `CellShare8.lean`

- 新 `MatanTab`（keyed by matan 节点的 **child index** `src.a`）+
  `replaceMatan`（只改 `op=8` 的 `p1/p2`）+ `replaceNodes` + `hkeys_replaceMW`。
- `pkey`/`pkey_replace`/`hkeys_replace`/`SqrtTab`/`replaceSqrt` **一字未动**
  （数据放在不进 key 的 `p1/p2` 上）。

### 1.5 证书（零结构改动）

- tag-8 payload：`p1=ql,p2=qh`（2^−256 格外向 sqrt），`p0/p3=dZero`。
- cell0/1/3 的源文本零改动（tag-8 payload 保持 `dZero`，走旧支）。

## 2. 重发射（5 cell）

| cell | case | HOL pass | w-form 模型失败叶 | 修复后 pass | 模块 |
|---|---|---:|---:|---:|---|
| 2 | 13069 | 57 | 3 | **60** | Cell2Passes1–3 + Cell2Glue |
| 4 | 13071 | 62 | 2 | **64** | Cell4Passes1–4 + Cell4Glue |
| 5 | 13072 | 83 | 1 | **84** | Cell5Passes1–5 + Cell5Glue |
| 6 | 13073 | 39 | 1 | **40** | Cell6Passes1–2 + Cell6Glue |
| 7 | 13074 | 77 | 24 | **160** | Cell7Passes1–8 + Cell7Glue |

每 pass 一个 `decide +kernel`（`checkNLI2 pre0 cert = true`），再经
`checkNLI2_sound` + `sRoot_f263_share` 得 `P{i}leaf : ∀ x ∈ Box, 0 < f263 x`。
glue 纯区间并（无算术）；根 `cell{k}_root`/`cell{k}_hcell`。

## 3. 银行

`BankWt0W.lean`：`cell2..cell7` 的 `hcell` 喂给 `nliCell3QZECFICwt0_cells7`
（cover 证明原样复用），得无假设
`Kepler.Text.TaylorSecond.Wt0Sib7.nliCell3QZECFICwt0_uncond : bank_QZECFICwt0`。

## 3.1 银行（无假设）

`Wt0Sib7.nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` — 标准三、零 `sorryAx`
（`logs/all_BankWt0W.out`）。`nliCell3QZECFICwt0_cells7` 的 5 个 `cell root`
假设由 `cell2..cell7_hcell_f263` 逐一喂满；cover 证明（`cover8`/`hrest_cells7`）
原样复用。

## 4. 信任/审计

见 `GATE.md`：5 cell 的全部 `P{i}hcheck`/`P{i}leaf`/`glue`/roots + bank +
checker core 的 `#print axioms` 均 = `[propext, Classical.choice, Quot.sound]`，
零 `sorryAx`。无新 `axiom`/`native_decide`；未改任何陈述；未改 `matan` 数学定义。

## 5. 成本（实测，串行 island，`/usr/bin/time -l`）

- 8 个 cell 的 613 pass + glue：**10,908.6 s = 3.03 h**；峰值 RSS **9.43 GB**
  （单 Lean，护栏 24 GB 内）。
- Phase-1/2 probes + 生成/审计：432.7 s；合计 **11,341.3 s = 3.15 h**。
- 单 pass 平均 17.5 s（cell0 基线 16.4 s/pass ⇒ +6.7%）。
- 2 次 harness 杀进程（exit 137）为恢复事件，checkpoint 续跑，无重算。
- 详见 `GATE.md` §5 与 `CHARTER_NOTES.md` §5（决定性两叶 24.4 s / 16.1 s）。

## 6. 文件

`Wt0MatanData.lean`、`Wt0MatanNegSound.lean`、`Wt0MatanSound.lean`、
`GenericSound.lean`、`AlignKit2.lean`、`CellShare8.lean`（改）；
`Cell2..7 Passes/Glue`、`BankWt0W.lean`、`AuditW.lean`、
`AuditPhase12.lean`、`ProbeW2P0.lean`、`ProbeW5P0.lean`（新）；
`gen/`（`wmodel2.py`、`wslot_model.py`、`repair_pkl.py`、`export_by_boxesW.py`、
`gen_cellW.py`、`emit_cellW_all.py`、`gen_glue7.py`）；
`data/`（`rep_*.pkl`、`cell*_tree.json`）。
