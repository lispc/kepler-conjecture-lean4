# DELIVERY — lane `taylor-rung`

**工单**：让闭常数 `trans` 的 Taylor 阶数逐参数可调，并给出实测加速比。
**基座**：`62b3ce56`（主仓 tracked 零改动；patch 相对该 HEAD 生成）。
会话期间 HEAD 推进到 **`2ef062e8`**（编排者 goodList 两笔 `f686ca1a`/`2ef062e8`）；
两个目标文件的 blob 未变（`emit_lean.py` md5 `ae146299…`），
`git apply --check` 在 `2ef062e8` 上**仍 PASS**。
**状态**：✅ 代码 + 残差论证 + 实测齐备。⚠️ 工单的核心前提被机器证据推翻（见 §3）。

---

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 相对 `62b3ce56`，2 文件 +474/−49：`pipeline/interval/emit_lean.py`（逐参数 rung 表）+ `pipeline/interval/mono_witness_rung.md`（gen-12 节） |
| `Evidence.md` | 代码事实复核、rung 表与阈值、有理残差、同 shard 实测、节点级加速比、作废记录、复算清单 |
| `TIMING.tsv` | 17 条数据 + 5 行注释表头：shard 512 叶 × 7 次（old×3 / table×3 / flat128×1）、节点探针 × 5、import 基线 × 1、作废 diag × 4 |
| `logs/` | 每次 run 的 `.out`（含 `#print axioms`）+ `shard_runs.log` |
| `artifacts/` | `old/`、`new/`、`flat128/` 三个 512 叶变体；`probes/`（节点探针 + 基线 + `#eval` 包围盒）；`smoke_case/`（CLI 端到端冒烟）；`diag12/24`（已作废，留档） |
| `scripts/` | `parse_shard.py`（从落库 shard 读回叶/证书）、`make_variant.py`（生成变体）、`run_timed.sh`、`test_rung.py`、`residuals.py`、`exactnums.py` |

应用：
```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check patch.diff      # 62b3ce56 与 2ef062e8 上都 PASS
git apply patch.diff
```
> 会话期间主仓另有 2 个**非本车道**的 dirty 文件（`docs/priority-queue.md`、
> `docs/handoff-2026-11-06.md`，编排者 19:05 记账）。patch 不含、也未触碰它们。

## 2. 代码改动（只动发射器 + 文档）

1. `RPN(closed_trans=...)`：**只有** var-free 的 `trans` 节点走逐参数表
   （`closed_rung_params`）；开放节点仍走调用方的 `trans`
   → **stage-A ladder / params `RUNG` 一行未动**（工单硬约束）。
2. 逐参数分类：对**已发射的常量文本**做精确有理区间求值（`.const`、`+−×`、
   `.abs/.neg`、`.div`、`.sqrt`(isqrt 2^-96)、`.ite`），再按 `arctanI` 的约减
   分支取 `r = |x|` 或 `1/|x|_lo`，取最小 `N ∈ {128..2048}` 使
   `r^(2N+1)/(2N+1) ≤ 2^-64`；不可界定 → 2048 cap（无证明不降）。
3. `atan(1)` 字面量仍走 `TKind.atan1K`（`pi4D`），未改。
4. 新开关 `--closed-const-rung=N[,OUT]`；`2048,-64` = pre-lane 逐字节输出。
5. sin/cos/ln floor 128（模型自带 `|x|≤1`/`d≤3/8` 门 + 阶乘/atanh 尾，
   1/256! = 1.17e-507、5.88e-110 ≪ 2^-64）。
6. 修正过期注释（`N=128` / `N=1024` / `N=2048` 三处互斥的说法）与 4 个
   hull/stage 头注释，使工件头不再撒谎。

## 3. 实测结论（必须直说）

1. **同 shard（Shard1254，512 叶）换 rung：加速比 1.00×，512/512 叶全过，
   `#print axioms` 标准三。** 原因是文本恒等——本 case 的闭常数只有
   `atan(1)`（`pi4D`，N 被忽略），3 个 trans 是开放节点、ladder 在 **N=12**。
   同一文件重复的墙钟跨 382.5–463.2 s（±21%），任何 <5% 的差异都不可分辨。
2. **真实非 1 闭常数节点的加速比 = 27×**（`atan(5/7)`，out=-64，kernel 时间
   6.32 s → 0.23 s；这是 rung 表实际作用的对象）。
3. **全树普查**：`lean/Kepler/Interval/Cases` 的 598 个闭常数 `trans` **全是
   `atan(1)`**。⇒ 2048→128 这条杠杆**在当前锥上不存在**；它对 549/mnt11 那类
   带 `atan(1/√2)` 的 bank 才有效。任何"某 shard 因降 rung 快 N×"的说法，
   先跑：
   `rg -o "trans \.\w+ \(\.const ⟨[^⟩]*⟩\)" lean/Kepler/Interval/Cases | sort | uniq -c`
4. 残差（有理数）：`r ≤ 5/7` 时 N=128 截断余项 1.0843e-40 = **2.0e-21 ulp**
   （`u=0`，与 N=2048 的余项项完全相同），两档包围盒端点差 ≤ **1.18e-16**，
   是最紧实测叶余量 3e-4 的 **3.9e-13**；实测 N=128 盒子还**严格内含**于
   N=2048 盒子（2054 ulp → 134 ulp）。
5. 降 rung **不可能**制造假证书：`arctanInterval_sound_core` 的余项是定理假设，
   任意 N sound；只会让叶子 decide **失败**。本 shard 失败 0。

## 4. 未完成 / 需要编排者裁的

- **UNRESOLVED**：cert JSON（964,984 叶）不在库，无法用原 pipeline 重发；
  本车道从落库 shard 反读 512 叶（叶盒/证书 md5 三变体一致，见 Evidence §4.1）。
  若需"真 pipeline 重发"，需先找回该 cert（或在 `out/` 落一份）。
- **工具现状**：`--closed-const-rung` 的 `auto` 默认只在 **闭常数** 上生效；
  若 549 系 bank 重发，建议先跑一次 stage-A 看 stderr 的
  `emit_lean: closed-const trans .arctanK rung N=... (...)` 行确认选档。
- 本车道**未**改 `decide_mode`、开放 ladder、任何判据；未跑 `lake build` /
  `auto_gate.sh` / 地图仪器（AGENTS §3）。
- 落库闸（`auto_gate.sh`）与 §1/§8 对表属编排者动作。

## 5. 主仓 cleanliness

`git -C … status --porcelain` 中仅有编排者的两个 docs 文件；本车道：
- 未执行 `git commit`；
- 未写 `lean/` 下任何文件（所有 `.lean` 变体都在 `/tmp/taylor-rung/` 与快照目录）；
- `patch.diff` `git apply --check` PASS（62b3ce56 与本会话末的 2ef062e8 都是）。
- patch 回灌校验：把 patch 打到 HEAD 版 `emit_lean.py` 上得到 md5
  `ab0dfd4149385d7a9e5c6a6be6fbbf61`，与全部实测所用文件**逐字节相同**；
  回灌后重跑 CLI 冒烟仍输出 `.trans .arctanK (.const ⟨3, -2⟩) 128 (-64)`。
