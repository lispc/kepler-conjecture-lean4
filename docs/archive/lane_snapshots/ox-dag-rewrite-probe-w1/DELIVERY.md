# DELIVERY — `ox-dag-rewrite-probe-w1`（2026-12-04）

**判词：`REWRITE-NO-GO`**（钉对象：4 类 DAG 解析改写 × 当前 order-3 Taylor-tower
sound AA × `i7_leafL`/`i7_leafR`/`i30_root`(+`i7_root`) 整箱；不是数学 NO-GO）。
详见 `DAG-REWRITE.md` §0/§4/§5。

## 一句话

`sqrt(4·x1·Δ) = 2·y1·√Δ` 的分离（`sqrt`/`sqrtsep`）把根面 sound Hessian 半径压了
**5.6–179×**（i30 1.47e4→82.1；leafL 254→21.8），5 节点树第一个 mono 的 used
从 **1.56e3–9.28e4** 压到 **127–554**、pass slack 从 **−70.4…−5633** 压到
**−6.22…−33.9**——**但所有候选仍 >5×、树全 FAIL**。`solY` 重构恒等式与 Δ4
因式分解**半径中性**（多项式规范形不变）；half-angle / π/4 range-reduction
被机器原语卡死（`sqrt(1+t²)` 值域跨 0；`atan` 10 项级数在 |u|≈1 只有 1e-2 精度）。

## 关键数字

| 项 | 结果 |
|---|---|
| 基线复现（四盒） | 与 `AA-HESSIAN.md` **逐位一致**：rhmax 254/269/2208/14690；ratio 57.2/66.4/376/1000（min）；mono used 1.56e3/1.59e3/1.45e4/9.28e4；pass −70.41/−77.08/−868.35/−5632.66 |
| 逐点精确性 | 12 改写 × 4 盒 × 89 点 × (v,g,H)：**48/48 EXACT，max 3.8e-50**（门槛 1e-12） |
| 最好改写 `sqrtsep` | rhmax **21.8 / 19.8 / 48.4 / 82.1**；ratio min **13.1 / 13.3 / 26.2 / 32.7**；max **505 / 362 / 919 / 1180** |
| 5 节点树（`sqrtsep`） | mono used **137 / 127 / 337 / 554**（base 1.56e3/1.59e3/1.45e4/9.28e4）；pass slack **−6.22 / −6.57 / −20.5 / −33.9**（base −70.4/−77.1/−868/−5633）→ 全 FAIL；pass 的 `err/2` 还需压 **146–2842×** 才到 margin `v−infl`（0.0072–0.0452） |
| guard | Δ 包络 [85.57,508.68]/[113.43,417.34]/[132.20,485.16]/[100.78,488.46]；`4x1Δ` 最差下界 396/1119/1300/710 — 全 PASS |
| 失效定位 | base 的 `q=4x1Δ` 真 \|v\|=1.19e4（F 的 4.4e4 倍），rh=2069 → `sqrt`→`inv`→`t` rh=1835 → `dih` 1.26e4。`sqrtsep` 后 `sqrtΔ` rh 19.8（0.81× 真 H）、`inv√Δ` 0.55、`Δ4/(2y1)` 3.9、`t` 11.2、**`atan` 29.3（25× 真 H）** → 根面 82 |
| 类 b/类 d | `solsum` 与 base 逐 entry 相同；`solcomb` 仅 −4%；`d4f` 与 base 差 <1e-4 相对（多项式 AA 规范形） |
| 类 c | `half` 四盒全 `AssertionError ('sqrt iv', …)`；`pi4` i30 断言、leafL 能建但 `rv=38.06`、`rhmax=7.18e4`（atan 10 项级数在 |u|≈1 的 2.6e-2 宽度） |

## 产物

* `DAG-REWRITE.md` — 全报告（改写定义/恒等式、精确性、逐改写 metrics、链条分解、
  树、失效机理、判词边界、未测）。
* `out/rewrite_metrics.tsv` — 945 行逐盒逐改写逐 entry（21 entry/组）。
* `out/rewrite_summary.tsv` — 45 行组级汇总（rhmax / ratio / guard / mono / pass）。
* `out/metrics_<box>_<variant>.json`、`out/chain2_*.json`、`out/stage2_*.json`、
  `out/exactness.json`、`out/exactness.log`、`logs/repro_*.log`。
* `probe/` — `aajet.py`（+record/AA_COMP 钩子）、`node_ad.py`、`rewrite_ast.py`、
  `probe_exactness.py`、`probe_metrics.py`、`probe_chain2.py`、`probe_stage2.py`、
  `make_rewrite_tsv.py` + 前车道逐字复制的 lib/va/6 探针。

## 复用/未测声明

* 复用（逐字）：`fexpr.py`、`adprobe.py`、`emit_gamma4.py`、`jet6_v2.py`、
  `daglib.py`、`boxes.json`、`truth.json`；AA 机器 `aajet.py` 仅加 `record`
  钩子与 `AA_COMP` 组件打印（加法、不改语义）。
* 未测：107 条其它债的盒；切盒 >k=4（前车道 k=4 仍 16×）；atan2 联合余项 /
  梯度感知余项（机器侧）；顶点坐标/面法向几何改写；degree-4+ Taylor（估算 2–4×）。
* 不外推 107；不把 `REWRITE-NO-GO` 写成数学 NO-GO；不把预算写成不可行。

## 纪律

零 Lean / 零 `lake` / 零 build；单进程 `nice -n 19`，RSS < 200 MB；主仓 tracked
零改动；未设 agent 超时；采样标 `sup`、sound 标 `SOUND-PROTOTYPE`；快照
`~/c17_backup/lane_snapshots/ox-dag-rewrite-probe-w1/`（`SHA256SUMS`、0 symlink）。
