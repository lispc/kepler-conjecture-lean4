# DELIVERY — PA18 cc_pe_exists 链 Wave A1+A2+A3（lane pa18fill1）

日期：2026-10-23。lane 文件：`Kepler/Text/PackingAuto18.lean`（/tmp/p4pA clone）。
基线：main @ c63e2f4b 的侦察快照工作区；原文件备份 /tmp/origPackingAuto18.lean
（md5 a60669a833156d9e9bf5adcd51ef4141）。

## 1. 填证清单（按文件内新行号顺序）

| 件 | 新行号 | 证法一句话 |
|---|---|---|
| `pa18_affDim_zero_sing`（新私有 helper） | 1281 | affDim=0 ⇒ finrank(vectorSpan)=0 ⇒ vectorSpan=⊥ ⇒ 全点重合（`Submodule.finrank_eq_zero`+`vectorSpan_def`），替代 PA12 私有 `p12_affDim_eq_zero` |
| `pa18_facet_segment`（新私有 helper） | 1305 | 面的 affDim ≤ seg-1=0 ⇒ 单点（上一 helper）+ `faceOf_sing` + `EXTREME_POINT_OF_SEGMENT` ⇒ 端点二选一 |
| **`YBZFUPO`（A1）** | 1328 | leaf 的 voronoiList 是 affDim=1 的有限凸 polytope（`AFF_DIM_VORONOI_LIST`+`POLYTOPE_VORONOI_LIST_BARV`+`CONVEX_VORONOI_LIST`），经 `EXPAND_EDGE_POLYTOPE`（PolyAuto7，已证）得 = segment，`convexHull_pair` 换形；facet 分类用 `pa18_facet_segment` |
| `pa18_dist_lt_half_plane`（新私有 helper） | 1661 | `DIST_LE_HALF_PLANE` 反证 + `(a-b)⬝v = -((b-a)⬝v)`（neg_dotProduct）得严格版 |
| **`FUZBZGI_0`（A2）** | 1685 | `NWVRFMF` 取 4 点 vl，`truncate_set_of_list`+`SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`+`MHFTTZN1` 证第 4 点在叶外；`VORONOI_LIST_3_SINGLETON_EXPLICIT`+`HL_PROPERTIES`+`DIST_EQ_HALF_PLANE` 得 d1=0；`VORONOI_LIST_SUBSET_VORONOI_CLOSED`+`DIST_LE_HALF_PLANE` 得 d2≥0；`XYOFCGX`（PA7，已证）给 circumcenter 处严格 gap ⇒ 0<t2·d2 ⇒ 0<t2 |
| **`FUZBZGI_1`（A3，超预算目标）** | 1819 | `YBZFUPO` 取端点，`MHFTTZN3` 把 circumcenter 钉进 affineSpan，`mem_affineSpan_pair_iff_exists_lineMap_eq` 参数化 r（t1=1−r, t2=r，`AffineMap.lineMap_apply_module` 展开），`FUZBZGI_0` 两次（端点互换 + `Set.pair_comm`）逼出 0<t1、0<t2 |

A1/A2 证明体 = 侦察探针逐字落地（probe_ybzfupo.lean / probe_fuzbzgi0.lean，
探针 EXIT=0 且 `#print axioms` 无 sorryAx）；A3 按 WAVES A4 处方新写。
新增 import：`Kepler.Text.PolyAuto7`（原位带闭包注记，无环）。

## 2. sorry 计数

- 代码 sorry 行（`^\s*sorry`）：**38 → 35**（本波清偿 3，全部是定理证明 sorry；
  未触任何 def 桩）。
- 全文件 "sorry" 字样（含注释）：52 → 48（差 4 = 3 个 bare sorry + 1 条
  NEEDS 注记里的 "still sorry" 字样）。
- 三个新 helper 自身完全证明（0 新增 sorry/admit/native_decide，
  新增行禁词 diff 审计 0 命中）。

## 3. 三分类统计（本轮目标集）

- 机械可填并已填：3（YBZFUPO、FUZBZGI_0、FUZBZGI_1）——侦察"中等件、无新几何"
  定级准确，全部一次/两次迭代内闭合。
- 卡具名桥或外部锚：0（两座桥 XYOFCGX@PA7:1234、EXPAND_EDGE_POLYTOPE@PolyAuto7:381
  均为已证状态，直接引用；PA18 文件内旧 NEEDS 注记确系 stale）。
- 疑似假陈述：0（三条陈述与 HOL 逐字同义，未发现新问题）。

## 4. 陈述问题清单

无新发现。（文件头/文件内多处 NEEDS 注记对 XYOFCGX、EXPAND_EDGE_POLYTOPE、
VORONOI_LIST_3_SINGLETON_EXPLICIT 的"仍 sorry"描述已过时——侦察报告 §1 表
已逐条核实，本轮在原位注释中一并刷新为已证状态。）

## 5. 给下一波的地图笔记

1. **下一波目标新行号（本文件）**：`JDHAWAY_0` :2077（sorry 在 2085）、
   `JDHAWAY_1` :2089（sorry 2106，注：任务书旧行号 1827 对应的即是它）、
   `JDWAWAY` :2098（sorry 2275 待核，实际 sorry 行 2106/2275 见下）、
   `cc_pe_exists` :213（sorry 224）、`pa18_ccCell_swap` :3728（sorry 3731）。
   —— 精确 sorry 行清单（35 个）：224, 784, 792, 799, 805, 813, 1177, 1239,
   1397, 2085, 2106, 2275, 3124, 3731, 4326, 4335, 4357, 4364, 4372, 4380,
   4389, 4397, 4437, 5676, 5876, 5888, 5894, 5900, 5905, 5980, 5992, 6018,
   6037, 6042, 6052。
2. **Wave-2（A5+A6）解锁状态**：`FUZBZGI_1` 已真证 → `JDWAWAY` 只差
   `JDHAWAY_0`（反证 chiMsb=0 ⇒ 共面 ⇒ MHFTTZN3 交集 ⇒ p1=circumcenter 矛盾，
   WAVES A3 处方，kit 全在且同文件已示范）→ `cc_pe_exists` 装配（by_cases
   chiMsb ul p1 符号，`Set.pair_comm` 换 hull 序）。A6 落地时 e2e 133→132。
3. **新 tactic 雷（重要）**：本版 `AffineMap.lineMap_apply` 是 `c • (p₁ -ᵥ p₀) +ᵥ p₀`
   （vadd/vsub 形）——rw 后 `module` 报 "ring failed, ring expressions not equal"。
   V3 上展开 lineMap 一律用 **`AffineMap.lineMap_apply_module : lineMap p₀ p₁ c =
   (1 - c) • p₀ + c • p₁`**（一步 rw、rfl 自动收尾），配套换序用 abel。
   建议编排者录入 §5.3。
4. **可复用私件**：`pa18_affDim_zero_sing`（affDim=0⇒单点，全仓缺公开件，
   PA12 同名件私有）、`pa18_facet_segment`、`pa18_dist_lt_half_plane`——后续
   JDHAWAY/WAVE-2 直接引用，勿重写。
5. **e2e 账目**：本轮 A1–A3 落地按侦察 §5 表 e2e 恒 133（A6 前不可达）；
   DEBT 文本债 −3。两道账已分开记。
6. PA18 与 PolyAuto7 的 import 边已建：下游（PA25 等）如需 EXPAND_EDGE_POLYTOPE
   可经 PA18 传递引用，无需各自加 import。

## 6. 验证记录

- 自查（lake env lean，双格式 grep `(^|[ :])error:`）：
  - check1（A1 后）：EXIT=0，error=0
  - check2（A1+A2+A3 首版）：EXIT=1，error=1（:1838 module/ring 失败）
  - check3（lineMap_apply_module 修复后）：EXIT=0，error=0
- 终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build lake build
  Kepler.Text.PackingAuto18`（/tmp/p4pA/lean 下，共享锁内自然退出）：
  - RESULT: **EXIT=0, error=0**，lake 收尾行
    `Build completed successfully (8707 jobs)`（日志 /tmp/pa18fill1_final_build.log；
    首次后台调用因未 cd 进 lean/ 目录而报 no-configuration，已带 cd 重跑，
    该失败与本 lane 文件无关）。
- 快照一致性：~/c17_backup/lane_snapshots/pa18fill1/PackingAuto18.lean
  md5 d38343dc296e403e01089ddc6ea880af = /tmp/p4pA 工作文件逐字节一致。
