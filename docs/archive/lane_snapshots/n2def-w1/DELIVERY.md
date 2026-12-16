# DELIVERY — n2def-w1（N2 = IUNBUIG 腿三 `deform_planar_p21` 真身侦察 + 真证）

日期：2026-11-13　车道：n2def-w1　基线 HEAD：`d167e0c0`（worktree 同基线）
状态：**已真证，闸全绿**（直编 RC=0 / 0 error；探针见下；根面 md5 见下）

## 1. 真身定位（勘误结论）

IUNBUIG 消费侧 = `deform_pent_exists_p18`（LA18:644，自身仍 sorry，属后续车道），
其文件头注明 needs Cuxvzoz 的 `deform_684_pent_exists` / `deform_planar_exists`。
Lean 侧对应件：

| 件 | 位置 | 状态 |
|---|---|---|
| `deform_684_pent_exists_p21` | LA21:1199 | 证明体完整、真证（早前 lane 已落） |
| `deform_planar_exists_p21` | LA21:1799 | 证明体完整，但引用 `deform_planar_p21` 的 sorry ⇒ **带 sorryAx 债**（handoff §2 勘误与此一致，k4cprep-w3「已真证」判词作废） |
| **`deform_planar_p21`（真身）** | **LA21:1773（旧 1795 行 sorry）** | **本工单真证对象** |

- 全树 Grep `deform_planar`：仅 LA21/LA18 命中；LA18 侧只有消费点注释。LA21 全文件
  实测仅剩 2 处 sorry：本件 + `deform_planar_second_version_p21`（1841，**不在本工单范围**）。
- 陈述与 HOL `deform_planar`（CUXVZOZ.hl:1030-1060）逐条对表一致（假设序 h1/h2/hc1/hc2/hne/he
  + g23/g01/g02 连续与零点；结论 ∃e' Deformation/不动点/coplanar+五距离恒等式），
  `planarF1_p21`/`planarF_p21` 与 HOL 两个 let 绑定逐字对应。**无需 SF。**
- 装配注记：HOL `let f` 的 `mk_planar2 (vec 0) v0 (f1 v2 t) …` 即 Lean 真实定义
  `mkPlanar2 0 v0 (planarF1 …) …`（v0 是 u1 锚点、f1 v2 t 是 u2——初读源码行时
  两参数视觉顺序易看反，已以编译器 unfold 输出为准勘正）。

## 2. 修法

HOL 340 行双阶段结构，照仿同文件已证的 `deform_simplex_684_pent_p21`（双阶段范式）：

- **Stage 1（v2 腿 = planarF1 = mkSimplex1 0 v3 v0，x4=(dist v0 v2+g02 t)^2、
  x5=(dist v3 v2+g23 t)^2 双变）**：`w2b_ncop_ne_all` 拆非共面 ⇒ 集合置换
  (`hnc_s1`/`hnc_d1`/`hncol023'`) ⇒ `w2b_deltaX_pos_of_ncop` + `continuous_nbd_pos`
  (e1) ⇒ 三边长和正 `epsilon_triple` (e2) ⇒ `hf1_0`（`mk_simplex_uniq_p21`）⇒
  E = min e e1 e2 ⇒ `PQCSXWG2_ATREAL_p11` 连续（deltaX 按位用 `w2b_deltaX_sym` 对换）
  ⇒ `hstage1`（`PQCSXWG1_SYM_p21` 给 ‖·‖/两条 dist）。
- **Stage 2（v1 腿 = planarF 的 mkPlanar2 s=-1）**：两套 `ups_x` Gram 正性
  （新私 lemma `w2b_upsX_pos`，仿 LA17:184/LA38:1378，因两条 import 车道均 private）
  + `continuous_nbd_pos` (e3a/e3b→e3) ⇒ `NONPLANAR_OPEN_p14` (e4) 保住
  ¬coplanar{0,v0,v3,f1 v2 t} ⇒ ¬collinear{0,v0,f1 v2 t} ⇒ E2 = min E e3 e4 ⇒
  `mk_planar2_continuous_p21`（hu1/hu2 吃 e3 邻域）⇒ 每 t 用 `EYYPQDW_p17`
  （v0:=0, v1:=v0, v2:=f1 v2 t, s:=-1）拿 coplanar + ‖f v1 t‖ + dist(v0, f v1 t) + cross 射线。
- **f v1 0 = v1**：`mk_planar_unique_p21`（面 {0,v0,v2}、两距离、cross 射线）；
  射线见证 = EYYPQDW 的 t' 经 `collinear_expand_p21` 展开 v2 = t1•v0 + t2•v1，
  hc2 推出 t2 > 0（新证法：`simp only [← inner_eq_dot]; rw [real_inner_smul_right]`，
  再用 `pos_iff_pos_of_mul_pos`），见证 t'/t2。
- **装配**：Deformation 三分支（v1 连续 / v2 归 stage-1 / 其它常值；v2 分支先
  `obtain ⟨hr1,hr2⟩ := hr` 再 linarith——`hr : r ∈ Ioo` 未解构时 linarith 看不进成员式）、
  不动点、点态六件（EYYPQDW 三件 + hstage1 三件经 `hf2eq` 改写到 f v2 t）。

新增私 lemma（5 个，均组件级 `ext i; fin_cases i <;> simp [cross3, crossProduct] <;> ring`
或 Gram 恒等式）：`w2b_cross3_zero_left` / `w2b_cross3_neg` / `w2b_cross3_smul_right` /
`w2b_cross3_add_right` / `w2b_upsX_pos`。

## 3. 闸验记录

- 直编：`lean -R <wt> -o … LocalAuto21.olean LocalAuto21.lean`（单 lean，guard 通过）
  **RC=0，error 0**；唯一 sorry 告警在 2358 = `deform_planar_second_version_p21`（在案第二债，非本件）。
- 装池：主池 `LocalAuto21.olean` 已备份至 `bak/LocalAuto21.olean.prebak` 后换新。
- 探针：`logs/probe.log` ——
  - `#print axioms Kepler.Text.deform_planar_p21` = `[propext, Classical.choice, Quot.sound]`
  - `#print axioms Kepler.Text.deform_planar_exists_p21` = `[propext, Classical.choice, Quot.sound]`
    （原带 sorryAx 的同名近似件债务清除，但**注意：它是「项证明已完整 + 上游已真证」的双重
    清债，不是新证它本身**。）
- 根面：`logs/rootprobe.md5` = **246e952cde4498a802ca0aabe6842d79**（与基线逐字节同）。

## 4. ERRATA / 勘误入档建议

1. `docs/handoff-2026-11-13.md §2` 的装债勘误已闭环：`deform_planar_exists_p21` 的
   sorryAx 源（`deform_planar_p21` 的 sorry）已真证，该件恢复可消费状态
   （但 `deform_pent_exists_p18` 本身仍 sorry，IUNBUIG 腿三还差 N1/N3/N4 与其自身施工）。
2. LA21 文件头 FILE MAP（13-50 行）此前已滞后（`PQCSXWG1_SYM_p21`、两个 giant、
   `mk_planar_unique_p21`、`mk_planar2_continuous_p21`、`collinear_expand_p21` 均标 sorry 实则已证）——
   本次 diff 已一并刷新 Section A/C 相应条目。
3. 施工雷区补遗（§7.1 候选）：
   - `planarF_p21`/`planar2F_p21` 的 `mkPlanar2` 实参序是 `(0, v0, f1 v2 t, …)`（锚点在前），
     与 HOL 书写顺序一致，视觉上易看反——以编译器 unfold 为准，勿凭源码行直觉。
   - 含 `•`/`⬝ᵥ` 的 `have` 陈述中，WithLp 强制的 coercion 落点（`↑(t₂•x)` vs `t₂•↑x`）
     随 elaboration 上下文漂移，`rw` 匹配会假阴性；正解是绕开 `⬝ᵥ`-陈述，改
     `simp only [← inner_eq_dot]; rw [real_inner_smul_right]`（inner 的参是 V3 型、无 coercion）。
   - 目标里 `r ∈ Ioo (-E2) E2` 未解构时 `linarith` 看不进成员式（假失败）——先 `obtain` 解构。
   - `-1 • x` 里的 `-1` 无类型锚点会默认 ℤ；跨 smul 等式里写 `(-1 : ℝ)`。

## 5. 产物

- `patch.diff`（598 行：+552/−12，单文件 `lean/Kepler/Text/LocalAuto21.lean`，a/b 同路径）
- `b/LocalAuto21.lean.orig`（基线原文件）、`b/LocalAuto21.lean.wip1..3`（里程碑 WIP）
- `bak/LocalAuto21.olean.prebak`（主池旧 olean 备份）、`b/recon-notes.md`（侦察笔记）
- `logs/compile.log`（RC=0/0 err）、`logs/probe.log`、`logs/rootprobe.log`、`logs/rootprobe.md5`

## 6. STOPPED / 未做

- 无 STOPPED。`deform_planar_second_version_p21`（LA21:1841）在案未动（不在工单）。
- `deform_pent_exists_p18`（IUNBUIG 直接消费件）仍 sorry：需 N1（vv_split）+ N3
  （coplanar_cross_reduction）+ N4（xrr_le_1553）齐后由其专属车道施工。
