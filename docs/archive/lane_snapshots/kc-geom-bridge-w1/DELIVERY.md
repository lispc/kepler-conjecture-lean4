# DELIVERY — `kc-geom-bridge-w1`（2026-12-01）

## 判词：**DONE — 闭合 2 条 Kc azim 原子债（SORRIED 445 → 443，Assembly 443 + Text 0）**

基线：`lean/` 源态 = `beef03269` / `8effc387c`（`git diff beef03269..8effc387c -- lean/` 为空；主仓 tracked 零改动、零未跟踪文件）。
工具链：**Lean 4.32.2**（复制式 CoW 池 `/tmp/kc-geom-bridge-w1/pool/`，0 symlink，Kepler olean 13,707 → 13,708）。

---

## 1. 闭合件表

| # | 全名（FQN） | 原债位 | 对应机器 ineq | 证法一句 | `#print axioms` |
|---|---|---|---|---|---|
| 1 | `Kepler.Assembly.nliKcblrqcAzimTriHi` | `NliKcblrqcSplit.lean:50-54` | `5490182221` (`dihY < 1.893`) | `contravening_azimDart_eq_dihY` + `tri_face_sigma_edge` 证六长度 ∈ `[2.0, 2.52]` → 接 `C549StmtBridge.c549_bank_bridge_089 C549G5.Close.hleaf549` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `Kepler.Assembly.nliKcblrqcAzimNontri` | `NliKcblrqcSplit.lean:57-61` | `2570626711` (`dihY > 1.15`) | `contravening_azimDart_eq_dihY` + `PROPERTIES_TRIANGLE_FAN` 排除对角边 `{w,u} ∉ ESTD V` 得 `dist w u ≥ 2*h0` → `C2570626711.bank_bridge_123 hleaf257` 钉死切片 + `dih_y_mono_p22`（`deltaX_ge_128` + `DELTA_Y_POS_4POINTS_B`）抬升至实际 `y4' = dist w u` | `[propext, Classical.choice, Quot.sound]` |

**口径说明（SORRIED 445 → 443）**：
- `NliKcblrqcSplit.lean` 实测 `sorry` 警告 **27 → 25**（−2）；
- `Nli.lean` 未改动，实测 `sorry` 警告 **415** 不变（工单 §2 笔误写为 `415→413`，实际两件直挂位在 `NliKcblrqcSplit.lean`）；
- 文件直挂桩总计 `415 + 27 = 442` → `415 + 25 = 440`，加 3 条锥内非桩 = **SORRIED 445 → 443**（Assembly 443 + Text 0）。

---

## 2. 新增模块与复用接口（`lean/Kepler/Nli/Kc/AzimBridge.lean`，454 行）

命名空间：`Kepler.Nli.Kc`（纯新增；无 `axiom`/`sorry`/`admit`/`native_decide`；仅设 `set_option autoImplicit false`）。
全部 9 个公开导出定理均经 `#print axioms` 实测为 `[propext, Classical.choice, Quot.sound]`：

1. **通用几何桥（三角/非三角共用）**：
   - `Kepler.Nli.Kc.contravening_azimDart_eq_dihY`（HOL `CONTRAVENING_AZIM_DART_EQ_DIH_Y`）：
     `Contravening V → (v, w) ∈ dartOfFan V (ESTD V) → azimDart V (ESTD V) (v, w) = dihY ‖v‖ ‖w‖ ‖u‖ (dist w u) (dist v u) (dist v w)`，其中 `u = sigmaFan 0 V (ESTD V) v w`。
2. **三角面桥与 `5735387903`（TriLo）一行复用接口**：
   - `Kepler.Nli.Kc.tri_face_sigma_edge`：3 元面下 `(w, sigmaFan 0 V E v w) ∈ dart1OfFan V E`（经 `PermutesOn.pow_ncard_orbitMap_apply_self` + `faceMapTl_apply` + `inverseSigmaFan_eq` + `mono_sigma_fan` 自证，规避主池 4.32 `TameLp.olean` 未导出 `wk_fan3` 的池快照差异）。
   - `Kepler.Nli.Kc.contravening_tri_box6`：三角面六长度全部落入 `[2.0, 2.52]`。
   - `Kepler.Nli.Kc.contravening_azim_tri_of_dihY_bound`：泛型传递器——任一 `[2.0, 2.52]^6` 上的 `P (dihY …)` 自动传递到 `P (azimDart V (ESTD V) y)`。
   - `Kepler.Nli.Kc.kcAzimTriLo_of_lp573`：**`nliKcblrqcAzimTriLo` 预留接口**——后续车道一旦闭合 `5735387903`（`lpIneqStatement_090`），仅需一行 `Kepler.Nli.Kc.kcAzimTriLo_of_lp573 h573` 即可闭 `nliKcblrqcAzimTriLo`（本车道未接线）。
   - `Kepler.Nli.Kc.kcAzimTriHi`：`nliKcblrqcAzimTriHi` 的逐字陈述放电定理。
3. **非三角面对角线排除与 `y4` 单调抬升桥**：
   - `Kepler.Nli.Kc.contravening_nontri_diag_not_mem_estd`（HOL `fully_surrounded_diag_not_in_dart`）：`3 < face.ncard → w ≠ u ∧ {w, u} ∉ ESTD V`（经 `PROPERTIES_TRIANGLE_FAN` + `card_orbit_le` 反证）。
   - `Kepler.Nli.Kc.contravening_nontri_box6`（HOL `contravening_non_triangular_face_dist`）：五边 ∈ `[2.0, 2*h0]` 且 `2*h0 ≤ dist w u`。
   - `Kepler.Nli.Kc.kcAzimNontri`：`nliKcblrqcAzimNontri` 的逐字陈述放电定理（不依赖 `fully_surrounded_delta_pos`，仅需 `dih_y_mono_p22` 的弱前提 `0 ≤ deltaY`，由 `DELTA_Y_POS_4POINTS_B` 直接供给）。

---

## 3. Import DAG 与冻结/红线自查

- **陈述冻结**：`NliKcblrqcSplit.lean` 仅 +1 条 `import Kepler.Nli.Kc.AzimBridge` 与 2 处 `:= sorry` 替换为 `:= Kepler.Nli.Kc.kcAzimTriHi` / `:= Kepler.Nli.Kc.kcAzimNontri`；所有定理签名与注释零改动。
- **BFS 无环与闭包漂移核**：
  - `Kepler.Nli.Assembly.Nli` 与 `Kepler.Final` 均无环（cycles = `[]`）；
  - `Kepler.TextCapstone` 闭包：**886 → 886**（零漂移）；
  - `Kepler.Nli.Assembly.Nli` 闭包：**12,510 → 12,511**（仅新增 `Kepler.Nli.Kc.AzimBridge`，`C549G5.Close` 与 `C2570626711.Root257` 原已在 `Nli.lean` 闭包内）；
  - `Kepler.Final` 闭包：**13,426 → 13,427**（仅新增 `Kepler.Nli.Kc.AzimBridge`）；
  - `NliKcblrqcSplit` 实例盾兼容：`C549G5.Close` / `C2570626711.Root257` 无 `DecidableEq` 实例泄露，wired `NliKcblrqcSplit.lean` 与 wired `Nli.lean` 均 0 error。
- **验收根面**：lane 池逐级重编 `AzimBridge` → `NliKcblrqcSplit` → `Nli` → `Assembly` → `Final` 后，`#print axioms Kepler.the_kepler_conjecture_e2e` 输出 **589 行**，sha256 **`b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069`**（与基线逐字节一致）。
- **`git apply --check`**：在主仓只读运行 `PASS`（`2 files changed, 457 insertions(+), 2 deletions(-)`）；主仓 `git status --short` 为空。

---

## 4. 预算自报

- 编译次数：**13 / 30**（含基线探针、签名/公理预检、2 次模块试错修正、全链 wired 编译与 3 次公理/根面探针）。
- 峰值资源：wired `Nli.lean` 单次 **243.61 s / 11.02 GB RSS**（`orch_guard.sh` 全程生效，pressure = 1，0 swap，并发始终 ≤ 1 lean）。

---

## 5. 残件与风险

- **残件（本车道明确不做）**：
  - `nliKcblrqcAzimTriLo`（`5735387903`）：仅缺机器证书 `hleaf573`（详见 `docs/nli-5735387903-double-bridge-2026-12-01.md` §2-A）；几何桥已就绪（`Kepler.Nli.Kc.kcAzimTriLo_of_lp573`），证书落库后 1 行接线即可闭。
  - `NliKcblrqcSplit.lean` 其余 24 条（切片② 17 条 r=0 行 + 切片③ 6 条 False 行 + 切片④ `Tausum`）。
- **池快照注记（供编排者参考）**：
  - 主池 `lean/.lake/build/lib/lean/Kepler/Text/TameLp.olean`（Dec 1 06:36，单文件 13 MB）不含 C1b 拆分后的 `Kepler/Text/TameLp/Part01.olean` 子目录，且未导出 `wk_fan3` / `wk_estd_dist_le`。本模块已自证 `tri_face_sigma_edge` 与 `estd_dist_le`，与 4.32 主池及 4.36 拆分版 `TameLp` 双向兼容。
  - 本快照 `oleans/` 仅包含 5 个新增/重编 olean（~24 MB，0 symlink），编排者落库闸通过后可用 `rsync -a --update oleans/ lean/.lake/build/lib/lean/` 并亲跑 `#print axioms` 核验（PR-74）。
