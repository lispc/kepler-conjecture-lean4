# DELIVERY.md — certtm2-emitter-w1 交付

> 2026-11-16。三行结论 + WBS 偏差 + Gate-0 两分支下一步。
> 详细测量：`VALIDATION.md`；字段契约：`SCHEMA.md`；工件：`out/*.json`。

## 0. 三行结论

1. **生产发射器落地**：`patch.diff` 新增 `pipeline/interval/certtm2/`（10 文件、
   2,581 行 Python、零主仓 tracked 改动、零 lean/lake）。确定性（同输入双跑
   SHA-256 一致，`DETERMINISTIC-IDENTICAL`）、证书数据全精确（dyadic 对 +
   精确分数；tmexact.py 复刻纪律，零新区间算术，π 由 Machin 公式从同一
   arctanI 基元派生）。
2. **导航面逐字节复现 g4port s=10**：三 pilot 叶数 **81/60/47**
   （T2:79+MONO:2 / T2:57+MONO:3 / T2:44+CONC:3），逐叶 box/kind/depth/bound
   对 `g4port-w1/out/leaves_*.tsv` 零失配（先重跑原型基线排除平台浮动）。
   采样审计（float 原型口径 300 点/叶 + mpmath 60dps 高精度复核）：**零违例、
   worst gap 0**（float 全 188 叶；mpmath p3 全 47 叶 + p1/p2 前 25 叶与全部
   MONO/CONC）。
3. **主测量产出——C1 紧度墙**：`certOk = 0/188`（47+60+81 全不闭合）。
   纯区间求值的 C1 盒包络在宽叶（自由维 0.12–0.23）上 wrap：GB ~500×、
   HB ~5000×（宽 MONO 叶实测：HB[2][2] = [−655,+1200] vs 真值 −0.369）；
   自由维 2^s 细分每级仅 ×2 收敛（28.07→10.55→4.08→1.96，s=0..3）⇒
   细分路线不可行。归因：rad 分子/分母相关性丢失 + 二阶链式 (∂)² 复利 +
   19 dihY 项无关联求和。**soundness 无恙**（证书是保守包络，采样零违例）。

## 1. 与 WBS 估计的偏差

| WBS/工单项 | 估计 | 实际 | 说明 |
|---|---|---|---|
| 发射器行数（WBS 行 4） | 400–600 | **2,581**（10 模块） | WBS 的 400–600 只覆盖发射器本体；C1 供给器（dyadic 后端 `dyad.py` + 符号偏导树 `symtree.py`）与 pilot 表达式库（`exprs/pilots/jetlib/nav`）在 WBS 里计入 Lean 侧对应物，本车道提前以 Python 交付 |
| C1 供给器形态（JET3_PLAN §2.3） | derivIExprM 两连 + **evalTMHullD2（TM-hull）** 盒求值 | 符号偏导树 × **纯 dyadic 区间**求值（另附 `--cert-mode ad` 对照） | 纯区间版 wrap 实测见结论 3——反向确证了 TM-hull 是 C1 的必要载体（原设计的量化背书） |
| 输出面（WBS §5 (a)） | 每件数据模块 Lean 文本 | schema JSON（`SCHEMA.md`） | Lean 数据模块文本生成属 Gate-0 后 W6/W7（`--emit-lean` 待 Lean 侧定形）；JSON 契约已冻结（`certtm2-leaf-cert/1.0`） |
| 引擎复用 | tmexact.py | ✓（DInterval/sqrtI/arctanI/halfPiI 全复用；π 走 Machin 从 arctanI 派生） | 无重造 |

## 2. Gate-0 两分支下的下一步

**判 GO**（Lean 侧 C1 紧度达标）：
- 本发射器直连 W6/W7：`--emit-lean` 按 `TMParams2`/`loBound2B` 定形生成
  数据模块文本；`sqrtQueueThin/Full` 映射 `jet3Certs` 回放队列；叶盒 dyadic
  字面量已就绪（`box/center/w`）。
- **但必须先解紧度墙**：按结论 3 的三选一改 C1 载体（建议顺序：
  Δ-族精确值域机器 → TM-hull 求值 → 有理化扁平化），然后以
  `--cert-splits/--cert-mode` 复跑本车道同批命令取 certOk 基线。

**判 NO-GO**（Jet3/TM-hull 路线止损）：
- 仍可复用的部件：`engine.py`（确定性 B&B，已逐字节对齐 g4port——任何
  后续生成器路线的导航基座）；`dyad.py`（dyadic 区间后端 + Machin π，
  任何需要 certified 区间算术的 Python 侧通用件）；`audit.py`（采样审计
  口径，与原型 leaf_valid 同构）；pilot 注册表与角点提升机器（`exprs.py`
  的 delta_corner_min/逐维凹顶点极小，在角点表路线同样要用）。

## 3. 交付清单（快照 `$S`）

| 文件 | 内容 |
|---|---|
| `patch.diff` | 对 `pipeline/interval/certtm2/` 的纯新增（10 文件；`git apply --check` 对主仓 HEAD PASS） |
| `DELIVERY.md` / `SCHEMA.md` / `VALIDATION.md` | 本文 / 字段契约 / 测量记录（本文 §0 即三行结论） |
| `out/p1_s10.json` `out/p2_s10.json` `out/p3_s10.json` | 三 pilot 完整证书（81/60/47 叶；SCHEMA §2 的完整样例可取 p3 叶 0 或 `out/oneleaf.json`） |
| `out/oneleaf.json` | 单叶模式样例（宽 MONO 叶，VALIDATION §3 的测量对象） |
| `out/proto_p{1,2,3}.tsv` | 原型基线本机重跑 TSV（与 g4port 快照逐字节一致的平台浮动排除凭据） |
| `logs/*.log` | emit/audit 全部运行日志 |
| `pkg_snapshot/` | 交付代码的整目录镜像 |

## 4. 工单四项验收对照

| 工单 §4 项 | 结果 |
|---|---|
| patch 路径 | `$S/patch.diff`（10 新文件，2,643 diff 行） |
| 发射器行数 | 2,581（Python，10 模块） |
| 3 叶校验 | 叶数一致性 81/60/47 ✓（TSV 零失配）；采样违例 0（float 188 叶全量 + mpmath 98 叶块）；确定性 diff 空（SHA-256 一致） |
| WBS 偏差 | 行数 +2k（见 §1 表）；C1 形态偏差见 §1（已量化归因） |
