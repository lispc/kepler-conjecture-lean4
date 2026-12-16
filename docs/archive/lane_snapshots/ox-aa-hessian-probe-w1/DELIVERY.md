# DELIVERY — `ox-aa-hessian-probe-w1`（2026-12-04）

**判词：`AA-NO-GO`**（钉对象：三张当前 F DAG × 整箱 order-3 Taylor-tower AA，
不切盒；不是数学 NO-GO）。详见 `AA-HESSIAN.md` §0/§7。

## 一句话

sound AA 二阶 jet 能**打通全部 guard**（Δ / `4·x1·Δ` / sqrt / inv，含 i30 前车道
差 6.4 的那件：AA 给 Δ ∈ `[85.57, 508.68]`，下界 +85.6），Hessian **模型**也准
（真 H 与 3 次模型的偏差 0.031–0.097，真包络 ~1.0），但 **sound 余项比实际需要宽
4e3–1.5e5 倍**（padding），致逐 entry Hessian 包络 = **57×–1.96e5×** 真包络
（目标 2.14×），5 节点树在第一个 mono 即 FAIL（used 1.56e3×–9.28e4×，
pass slack −70.4…−5633）。

## 关键数字

| 项 | 结果 |
|---|---|
| kit 对照（同 DAG/盒） | **0/3 构造**，guard `[-243.336,405.062]` / `[-455.002,628.729]` / `[-12.7526,597.511]`，k4 slack −1.0258/−0.2055/−2.8612，max\|e\| 64.135/8.417/97.091 —— 与前车道逐位一致 |
| AA soundness | 4 盒 × 25 个 50-dps 点 × 49 项包含 = **4,900 检查，0 违例**（含 1 条 bound_mul ERRATA，见 AA-HESSIAN §2.2） |
| AA 逐 entry Hessian ratio | i7_leafL 57.2–6.03e3（med 634）；i7_leafR 66.4–4.35e3（med 725）；i30 1.00e3–1.96e5（med 1.67e4）；i7_root 376–3.94e4（med 4.56e3） |
| Δ 包络 | `[113.43,417.34]` / `[132.20,485.16]` / `[85.57,508.68]` / `[100.78,488.46]`，宽度 1.13–1.16× 真宽，**下界全 > 0** |
| `4·x1·Δ` 最差下界 | 1119 / 1300 / 396 / 710（14 置换全 > 0） |
| 5 节点树 | 4 盒全 FAIL（mono y3 used 1560/1589/9.28e4/1.45e4；pass −70.41/−77.08/−5633/−868） |
| 切盒 scaling（i30） | k=1 used 9.28e4 → k=2 167.4 → k=4 33.94（k=4 仍 16× 超；外推 1e5–3e8 子盒/债） |
| Lean 落地 | `AffineData` 接口零改动（AA 是生成器，`Hint`=21 项整箱 H）；若要把机器本身搬进 Lean **~970 行（EST 900–1400）** |

## 产物

- `AA-HESSIAN.md` —— 全报告（机器 spec / 对照 / 逐 entry / guard / 树 / 失效机理 /
  Lean 落地）。
- `out/aa_hessian.tsv`（84 行逐盒逐 entry）、`out/aa_summary.tsv`。
- `out/aa_hessian_<box>.json`、`out/soundcheck.json`、`out/kit_control.json`、
  `out/chain_i30_root.json`、`out/subdiv_i30_root.json`、`out/stage_*.json`（可选）。
- `probe/`：`aajet.py`（AA 机器）+ 6 个 probe + `make_tsv.py` + `run_all.sh`；
  `probe/lib`、`probe/va` 为前车道快照的逐字复制（provenance 见 AA-HESSIAN §1.1/§10）。

## 复用/未测声明

- 复用：前车道 `fexpr.py` / `adprobe.py` / `emit_gamma4.py` / `jet6_v2.py` /
  `daglib.py`（逐字）；`boxes.json` / `truth.json`（原样）。
- **未测**：DAG 解析改写（§7.3，唯一有希望的方向）；degree-4+ 多项式（估算不救）；
  切盒方案（只测到 k=4）；其余 104 条债的盒。
- 不外推 107 全量；不把「当前原型」写成数学 NO-GO。

## 纪律

零 Lean / 零 `lake` / 零 build；单进程 `nice -n 19`，RSS < 200 MB；主仓 tracked 零改动；
采样标 `sup`、sound 标 `SOUND-PROTOTYPE`；未设 agent 超时。
