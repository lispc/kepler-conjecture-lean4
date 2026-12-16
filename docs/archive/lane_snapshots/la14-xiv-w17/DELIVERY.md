# la14-xiv-w17 交付

## 一句话结论

`XIV_DEFORMATION_p14` 的 SF-99 严格形私证 **`w17_xiv_deformation_strict` 已闭**：陈述 = 冻结陈述 + `ha : a < 0` + `hb : 0 < b`（脚本逐行比对，除名字与插入的 ha/hb 行外 21 行逐字一致），`#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`；**LA9 以 0 删除的纯转发公版 `fw5_continuousAt_dihV_p9` 完成 `fw5_continuousAt_dihV` 公开化**（私有件一字未动，无环）；LA14 为 **+422 / −0**（唯一非证明改动：新增 `import Kepler.Text.XivphksKit`），LA14 own-sorry **6 → 6**（同一 6 件，无新增/无搬移）。**公共 `XIV_DEFORMATION_p14` 按令未闭，仍 `sorry`**；SF-99 落地后它是 1 行转调。

## §1 严格形证明结构（`w17_xiv_deformation_strict`，6 个 private 件 + 主件）

| 件 | 内容 | HOL 对应 |
|---|---|---|
| `w17_pairs` / `w17_triples` (+`_finite`) | 索引窗口 `(Icc 0 (r+1))² ∪ (Icc 1 (r+2))²` 去对角 / `(Icc 1 (r+1))³` | ZLZTHIC.hl:2275–2305 的有限 skolem 域 |
| `w17_nc_window` | 一致非共线半径 `dc`：`CONTINUOUS_PRESERVE_COLLINEAR`（LA6，公开、标准三）+ `SKOLEM_EPSILON_p14` 有限 min | `NONCOLLINEAR_OPEN` 段（:2282–2306） |
| `w17_continuousAt_dihV_comp` | `t ↦ dihV 0 (v2 t) (v3 t) (v4 t)` 的 `ContinuousAt`（LA9 `fw5_continuousAt_dihV_p9` ∘ 三条变形曲线） | `REAL_CONTINUOUS_ATREAL_DIHV_COMPOSE` |
| `w17_dih_window` | `dh = 0` 三元组在 `w17_triples` 上的一致 `dihV < c/2` 半径 `dd`（SKOLEM 有限 min） | dih epsilon 段（:2310–2350） |
| `w17_azim_floor` | 全局 azim 下界 `c`（`h6` 的有限 min，每点取 `azim/2`） | azim lb 段（:2395–2410） |
| `w17_azim_floor_window` | 下界 `c` 沿变形持续（`w5cA3_continuousAt_azim`）的一致半径 `daz` | `REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE` 段 |
| `w17_azim_pi_window` | `h5` 的 `azim ≤ π` 一致半径 `d2`（无需 Deformation） | skolemize azim≤pi 段 |
| `w17_xiv_deformation_strict` | 4 元 `min` + `XIVPHKS_SHIFT_p16` 于 `j = 1, k = r` | `d'3 = min {d,d',d2,dc}` + 末段（:2509–2518） |

- 数学内容与 HOL 逐步对应，无新增引理前提；`ha`/`hb` 在证明体内不被实质使用（HOL 的 `XIV_DEFORMATION` 只用 `0 ∈ interval` 的连续性与 `f v 0 = v`），它们只为匹配 SF-99 后的公共陈述形状而携带（`have _ha := ha; have _hb := hb` 仅消 lint）。
- 实现注记（供后续 lane）：Skolem 实例化必须在本地 `let Q : ℝ → A → Prop` 下进行；把 `Q` 展开写进 `hm`/`hmono` 并以内联 lambda 传给 `SKOLEM_EPSILON_p14` 会触发 whnf 超时（5M/20M 心跳均超；20M 实测 9 分 36 秒）。拆件 + `let Q` 后全文件 19.8 s 编译、零错误。

**axioms（逐字，`logs/final_la14.log`）**：9 个新声明全部
`depends on axioms: [propext, choice, Quot.sound]`（`w17_xiv_deformation_strict` 在内，无 `sorryAx`）。

## §2 LA9 公开化结果（选路 A：公版转发，不改私有件）

- 新增（+11 / −0，`la9_w17.patch`，插在私有 `fw5_continuousAt_dihV` 之后、`SEQUENTIALLY_DIVH_p9` 之前）：

```lean
theorem fw5_continuousAt_dihV_p9 (a b c : V3)
    (hab : ¬ Collinear ℝ ({0, a, b} : Set V3))
    (hac : ¬ Collinear ℝ ({0, a, c} : Set V3)) :
    ContinuousAt (fun q : V3 × V3 × V3 => dihV 0 q.1 q.2.1 q.2.2) (a, b, c) :=
  fw5_continuousAt_dihV a b c hab hac
```

- 选路理由：LA14 已 `import Kepler.Text.LocalAuto9` → 无环；改动面比 LA14 本地同构（~30 行）小一个数量级。
- `#print axioms fw5_continuousAt_dihV_p9` = `[propext, Classical.choice, Quot.sound]`（`logs/probeax.log`）。
- LA14 侧消费点仅 `w17_continuousAt_dihV_comp`（`ContinuousAt.comp (x := t₀) (f := fun t => (v2 t, v3 t, v4 t)) (g := ...) ... (hc2.prodMk (hc3.prodMk hc4))`）。
- 注意：**两件必须同时落库**；LA14 新件引用 LA9 新名，单落 LA14 会 `unknown identifier`。

## §3 剩余缺口（SF-99 后）逐条 + `XIV_ECAU(_BACK)` 组装工单

1. **SF-99 本体**（`Deformation` Icc→Ioo / 22 消费站适配 + 构造站补 `a<0<b`）：本车道外，待裁决。
2. **`XIV_DEFORMATION_p14` 转调（1 行）**：SF-99 落地后
   `exact w17_xiv_deformation_strict f dh r w a b h1 ha hb h2 h3 h4 h5 h6 h7 h8 h9`。
   若 SF-99 走 (a)（`Deformation` 内部携带 `a<0<b`），`ha`/`hb` 直接取 `h1` 的新投影即可，仍是 1 行。
3. **`XIV_ECAU_p14`（HOL ZLZTHIC.hl:2562；HOL 证明即 `MATCH_MP_TAC XIV_DEFORMATION`）**——纯组装，无新数学：
   - `dh := fun i j k => dihV 0 (w i) (w j) (w k)`（`h4 : (…) = dh` 为 `rfl`）；
   - XIV_DEFORMATION 的 `h2/h3 ← XIV_ECAU 的 h5/h6`（同一 Pairwise）；`h5/h6 ← h7/h8`；
   - 真工作是把 XIV_DEFORMATION 的 `h7/h8/h9`（`dh = 0`）从 `h2 affGt` / `h3 cyclicSet` / `h4 azimCycle` 推出来：
     两段式 `azim 0 (w i) (w j) (w k) = 0`（HOL 用 `KCZXLLE_SYM` 把族移到 `u i := w (i+1)`，再由 cyclic/azim-cycle 的三种索引型 `(p,q,q+1)` / `(p,p+1,q≥p+2)` / `(p+1,p,q<p)` 得 azim=0）→ `dihV = 0`（`AZIM_DIHV_SAME_STRONG`，LA7:588，公开、标准三）。
   - 先决全部就绪且 sorry-free（已探针核实）：`KCZXLLE_p14`/`KCZXLLE_SYM_p14`（LA14:2425/2436）、`AZIM_DIHV_SAME_STRONG`（LA7:588）。
   - 估计 ~120–200 行（HOL 该段 ~75 行，主要是 SUC/PRE 索引算术与 `Set`/`Finset` 区间换算）。
4. **`XIV_ECAU_BACK_p14`（hl:2938；同样 `MATCH_MP_TAC XIV_DEFORMATION`，反向族 `u i := w ((r+1)-i)`）**——纯组装：
   - 先从 `h5` 在 `i = r` 取 `0 < (w r × w (r+1)) ⬝ (w 1 × w 2)`；
   - 反向族的 pairwise（`h9/h10` + 区间算术）、`affGt`（`h3` 的下标替换）、
     `cyclicSet` 换法向 `w (r+1) × w r`（`coplanar_cross_scale_p14` LA14:4631 + `cyclic_set_scale_p14` LA14:4386）、
     `azimCycle` 取反（`azim_cycle_scale_p14` LA14:4534 + `azim_cycle_neg_p14` LA14:4948，均为公开件）；
   - 再走与 §3.3 相同的 `azim = 0 → dihV = 0` 组装。
   - 先决全部就绪且 sorry-free（探针核实，全部标准三）。估计 ~150–250 行。
5. **`zlz_azim_p14`** 仍等 SF-99（w9 已有私证 `w9_zlz_azim_strict`，落地后 1 行转调）；`zlz_wedge_boundary_p14` / `ZLZTHIC_p14` 依赖 XIV_ECAU(_BACK) + zlz 链。
6. **建议装配序**：SF-99 → `XIV_DEFORMATION`（1 行）→ `XIV_ECAU` → `XIV_ECAU_BACK` → `zlz_azim` → `zlz_wedge_boundary` → `ZLZTHIC`。

## §4 kit 删除面核对

- `la14_w17.patch`：**+422 / −0**；`grep '^-' | grep -v '^---'` 计数 0 → 无删除行、无 sorry 行删除、无过时注释删除。
- `la9_w17.patch`：**+11 / −0**。
- LA14 唯一非证明改动 = `+import Kepler.Text.XivphksKit`（+1 行，无环，见 Evidence §8）。
- own-sorry：base 6 ↔ new 6，逐一声明对应（`zlz_azim_p14`, `XIV_DEFORMATION_p14`, `XIV_ECAU_p14`, `XIV_ECAU_BACK_p14`, `zlz_wedge_boundary_p14`, `ZLZTHIC_p14`），**无新增、无搬移**。
- 冻结陈述：公共 `XIV_DEFORMATION_p14` 21 行逐字未动；严格形 21 行（改名 + 插入 ha/hb）程序化比对 `IDENTICAL`。
- apply-check：对当前 HEAD `7cc50647` 的原始两文件 `patch -p1` 干净应用，结果与交付文件逐字相同（`HEAD_APPLY_OK`）。

## §5 预算自报

- 约 **70 次工具调用 / 约 55 分钟**（04:58 → 05:52），预算 ~120 调用 / 3h 内。
- 2-strike 记录：单块大定理版 2 次心跳超时（5M → 20M），二分定位到 Skolem beta/whnf 后拆件；随后 3 轮语义修正（`ContinuousAt.comp` 显式实例、`h7/h8/h9` 显式 `p q`、`rw`/`abs_lt`/`ne_of_gt` 细节），第 6 轮全绿。**未做** `lake build` / auto_gate / 官方地图仪器；编译只用 `nice -n 19 lake env lean`，自有并发 ≤2。

## §6 风险

- **两件必须同批落库**（LA9 先、LA14 后）；只落 LA14 会因 `fw5_continuousAt_dihV_p9` 未定义而红。lake 依赖序会自动先编 LA9。
- **新 import**：LA14 新增 `Kepler.Text.XivphksKit`；已核实无环（其依赖 LocalAuto5/7/TopologyFan/Geom 均不 import LA14/16/27/LocalConcl）。若上游重命名该模块，需同步。
- **SF-99 形状**：本严格形按 w9 先例把 `ha/hb` 作为显式假设；若最终采用「`Deformation` 内部携带 `a<0<b`」的方案，`ha/hb` 由 `h1` 新投影供给，转调仍 1 行——两种方案都兼容。
- **`ha`/`hb` 未被实质使用**：这是 HOL 事实（`XIV_DEFORMATION` 证明只依赖 `0 ∈ interval` 的连续性与 `f v 0 = v`），不是证明缺口；它们的存在只为陈述形状。
- **验证环境**：LA14 在 mirror（硬链接克隆主仓 `.lake`、patched LA9 olean）中全文件编译；主仓 `.lake` 未被写入（inode/mtime 复核）。主仓 HEAD 已由 `bb0e35b4` 推进到 `7cc50647`，LA9/LA14 未被他人改动，patch 以 `7cc50647` 复核通过。
- **`XIVPHKS_SHIFT_p16` 的 `Finset.Icc` vs 冻结陈述的 `Set.Icc` 换算**已在本件内一次性封口（`Finset.mem_insert`/`mem_singleton` + `tauto` + `simpa`）；后续 XIV_ECAU 组装可复用同一模式。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-xiv-w17/DELIVERY.md`
- `…/Evidence.md`
- `…/la14_w17.patch`（+422 / −0）、`…/la9_w17.patch`（+11 / −0）
- `…/Work.lean`（LA14 插入块逐字；非独立可编译，消费 LA14 private kit）
- `…/LocalAuto14.lean` / `…/LocalAuto9.lean`（交付后全文）、`…/LocalAuto14.base.lean` / `…/LocalAuto9.base.lean`（基）
- `…/logs/`（baseline、c1–c6、bisect_*、probe1–4/A–E、probedc、final_la14/la9、probeax 的 `.log`/`.time`）
