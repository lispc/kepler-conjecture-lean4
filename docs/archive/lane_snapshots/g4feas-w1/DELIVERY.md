# DELIVERY — g4feas-w1

> 车道 `g4feas-w1`，2026-11-15 20:18 发车 → 23:05 收线。纯 Python/mpmath，
> **零 lean 编译、零主仓改动、零 commit/push**。工作区 `/tmp/g4feas-w1`。
> 本文件是给编排者的交接；细节见 `OX3Q1H_SUMMARY.md` / `G4_FEASIBILITY.md` /
> `Evidence.md`；机读数据见 `OX3Q1H_MARGINS.tsv` / `BOXSTATS.tsv`。

## 1. 工单要求 vs 交付

| 工单 | 交付 | 位置 |
|---|---|---|
| §2 解析 230 条、核对 19/48/67 | 46 LINEAR + 184 GAMMA4；**48 盒 ✓**；22 个 dihY 系数 / 44 个 (γ4,dihY) 对 / 71 个 (盒,对) / 125 全签名 / 144 (盒,全签名) —— 19/67 与机器解析不符，记 ERRATA | `OX3Q1H_SUMMARY.md` §2、`CENSUS.tsv`、`SIGS.tsv`、`BOXES.tsv` |
| §2.2 区间/40 dps 求真实余量 + argmin | 230/230 余量 > 0；LINEAR 精确有理（min **1.416e-7**）；GAMMA4 60 dps + 本地区间（min **3.020e-4**，中位 1.975e-3） | `OX3Q1H_MARGINS.tsv` |
| §2.3 覆盖实验（γ4≥0 / dihY≥arccos(1/3) / bump / 每盒 / 每(盒,签名)） | C0/C1/C2 = **0/184**；C3 = **184/184**；LINEAR 46/46。前两个"全局界"被**单点证伪**（18/48 盒、25/48 盒） | `OX3Q1H_SUMMARY.md` §3 |
| §3.1-3.2 ZTGIJCF4 4 箱 + 4 个 ox3q1h 箱的二阶 centered form | 全部实算；`f(c)`/`∇f(c)` 用二阶 AD，`L` 采样估计 | `G4_FEASIBILITY.md` §2-3、`TAYLOR_*.json` |
| §3.3 2^k 细分到 k=1..6、叶数/CPU·h/行数 | ZTGIJCF4：**k=2（4 段/维）够**，32,768 叶/箱；ox3q1h：需 **16 段/维**（16⁶=1.68e7 子盒/条）⇒ 不可行 | `G4_FEASIBILITY.md` §4 |
| §3.4 对照角点表/TM | 角点表 ~10⁵ 行 / 5-7 天；TM ~1,100 CPU·h/条；Taylor k=2 = 131,072 叶 / 1.3-5×10⁷ 行 / 36-983 CPU·h | `G4_FEASIBILITY.md` §4 |

## 2. 三个必须知道的新事实

1. **`γ4 ≥ 0` 与 `dihY ≥ arccos(1/3)` 在 ox3q1h 的盒上是假的。**
   * `γ4(2.52,2⁵) = −0.0055589354`（18/48 盒）；
   * `dihY(2.4635,2.46352,2.46352,2,2.46352,2.46352) = 0.9756789881`（25/48 盒）。
   ⇒ 任何"用全局标量界把 184 条 γ4 一次覆盖"的方案从一开始就不成立。
2. **即使 γ4 侧的每盒下界是完美的，共享 dihY 界仍然不够**：
   残差 9.0e-4 … 0.20（中位 0.068，margin 单位）——因为 γ4 的极小点与 dihY 的极值点
   不在同一点。⇒ **必须做 (盒,签名) 的联合证书，不能拆侧条件。**
3. **18/184 的余量极小点在 y4 的内部**（其余 5 坐标贴面），角点集会高估 6.02e-4；
   这 18 条的函数在 y4 上不是凹的 ⇒ "角点表 + 分段凹性"模板对这 18 条**无效**，
   需要一维补丁。（`ztgmain` 的 `main` 凹性结论不能直接移植到 ox3q1h 的签名。）

## 3. 对下一步排产的建议

1. **立刻可落**：46 条 LINEAR（`linarith` 级，最小余量 1.4e-7，纯有理 + π 界），
   不引入任何新证书。
2. **184 条 γ4**：走 **(盒,签名) 联合角点表**（每盒 216 角点、同点共用 `(γ4,dihY)`），
   合计 **3,456 个角点求值 / 1,056 个不同点**，48 盒。**不要**拆 `γ4≥G` + `dihY≥D`。
   先做**一个盒**的端到端 pilot（建议 #147/#149 的盒），再放量。
3. **ZTGIJCF4 4 条解耦**：**不要**换 Taylor 路线（k=2 可行但贵 130-500 倍）；
   继续 `ztgmain` 的角点表 + Kit A。Taylor 只作 fallback。
4. 若未来需要**叶级 γ4 下界**（QITNPEA1/TSKAJXY 那类直径 ≤0.06 的盒），
   本单的 centered form **一片叶子就够**（损失 ≈½·L·r² ≤ 1e-3），可直接复用
   `scripts/jet2.py` + `margin_engine.py`。

## 4. 纪律与状态

* `lean`/`lake` 进程：**0**；`/tmp/lean_global_lock`：**未触碰**（`rulep-replay-w2` 槽位完好）。
* 主仓 tracked 文件：**0 改动**；无 commit/push。
* `nice -n 19`，单进程（≤2 worker 限额内）。
* 数值口径：LINEAR = VERIFIED（精确有理）；GAMMA4 余量与本单所有 Taylor 下界 =
  ESTIMATE（60 dps + 本地区间佐证；`L` 为采样估计）；已在文件名/表头/正文分栏。
* 未伪造下界：所有 centered-form 下界都 ≤ 对应真值（自检见表 `Evidence.md` §6.4）。
* 24 h 止损未触发（实际 ~2 h 50 min）。

## 5. 文件清单（快照 `~/c17_backup/lane_snapshots/g4feas-w1/`）

```
DELIVERY.md  STATUS.md  Evidence.md
ORDERS.md
OX3Q1H_MARGINS.tsv   (230 行)
OX3Q1H_SUMMARY.md
G4_FEASIBILITY.md
BOXSTATS.tsv (48)  CENSUS.tsv (230)  SIGS.tsv  BOXES.tsv  SUMMARY.json
TAYLOR_ZTGIJCF4.json  TAYLOR_OX3Q1H.json  TAYLOR_REFINE.json
MARGINS.json  conjuncts.json
scripts/  (leanexpr.py g4core.py jet2.py margin_engine.py parse_ox3q1h.py
           census.py part1_margins.py part1_analysis.py part2_taylor.py
           part2_run.py part2_refine.py run_margins.py)
logs/     (part1_margins.log part2_refine.log)
```
