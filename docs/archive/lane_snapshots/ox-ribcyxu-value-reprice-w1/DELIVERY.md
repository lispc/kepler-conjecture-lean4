# DELIVERY — `ox-ribcyxu-value-reprice-w1`

> 车道 2026-12-05（编排者派发，用户明批「发」）。**零 Lean、零 `lake build` /
> `auto_gate.sh` / 地图仪器**；主仓 tracked 零改动；只读既有快照/源码。
> 工作目录 `/tmp/ox-ribcyxu-value-reprice-w1/`；快照
> `~/c17_backup/lane_snapshots/ox-ribcyxu-value-reprice-w1/`（SHA256SUMS、0 symlink）。
> 不设 agent 超时；单进程 `nice -n 19`、RSS < 100 MB；预算/样本不足处标 UNRESOLVED，
> 不写数学 NO-GO（AGENTS §7.2）。

## §0 判词：**REPRICE-WITHIN（value-check-only）**

RIBCYXU aware 锥（**N = 13,797 叶**）按**真实值证书路径** `pCheckFuseTPS`
（9.77–10.57 s/叶）重算：**37.4–40.5 CPU·h = 2.40–2.60× HOL 15.59 h**，
在 3× 带（46.78 CPU·h）内 ⇒ **可发闭债车道（前提：共享 shape-fold 语义终端先落地）**。

> **semantic terminal not included**（`n1_i30` 449-node DAG: `sStepX` fold
> **54.83 s / 8.83 GB**; packed 全链 **52.15 s / 8.98 GB per leaf**; exact
> **264.25 s / 12.33 GB per leaf**）。37.4–40.5 CPU·h 只是 **值证书 check** 口径；
> 逐叶 T1 终端 13,797 叶 = **199.9 CPU·h = 12.8×（packed）/ 1,012.9 CPU·h = 65.0×
> （exact）**。**不是** 107 家族或 RIBCYXU 全叶成本的最终口径。唯一可量产终端 =
> rad2 式共享 shape fold（`QitnpeaTermSound.pCheckTerm_sound` 的 RIBCYXU 版；
> 约 0/叶，150–300 行，**未建**，见报告 §3.5/§4.2-5b）。

关键修正（工单前提）：`tight 只对 |t|≤1/2 生效、26–35% 样本回落 wide` 是 **box-wide
参数**统计；两个 checker 的 guard 都读 **TM 中心值 `A.v`**，不是 box-wide 区间。
按真实值证书新路径（guard 仅 `|center|<1`，无 wide 回落），13,797 叶**全 tight**
（全量实测中心 `max|Ic|` = **0.7232** < 1；0 个节点 ≥1）。

## §1 做了什么（全部零 Lean）

1. 从 `ox-cone-aware-w1` 的 `aware_shard{0,1,2}.jsonl` 取 **13,797 条 cert 记录**
   （B′ = `bp`），用同一 413 节点 replica 引擎逐叶重建 DAG，提取 14 个 tag-11
   atan 的**中心值区间 `Ic`** 与 **box-wide 值界 `Ib`**（`scripts/extract_t2.py`，
   单进程 nice 19，0 fail）。
2. 重定价：N_aware / N_base × {9.77, 10.0, 10.2, 10.57, 18.51}，按三种回落模型
   （新路径无回落 / 旧 `pCheckXT` 逐节点 1/2 回落 / 工单 box-wide 回落）出表；
   算 CPU·h、vs HOL 比值、per-leaf D5、3× 阈值（`scripts/reprice.py`）。
3. 量化 cover/MTree/9 析取/接线缺口（行数、CPU·h、两个场景），复用资产对表
   （`QACoverAssembly` 270 / `OxPrepCover` 254 / `CoverTree1983` 326/96 叶 /
   `FleetR2` 68 行/叶 / `OxLeafTight` 144 行/叶）。

## §2 关键数字（实测，详见 `RIBCYXU-REPRICE.md`）

* **t 分布（全量 13797 叶，0 fail）**：中心值 `max|Ic|` = **0.7232**（节点 |Ic|>1/2: 23263；≥1: **0**）；47.0% 的叶有节点中心 >1/2（旧 1/2 guard），mean cwide 1.69；box-wide `max|Ib|` = 0.7870，84.2% 的叶有节点 box-wide >1/2（**非 guard**），mean nwide 3.71。
* **新值证书全 tight**：13,797 × 9.77–10.57 = **37.44–40.51 CPU·h = 2.40–2.60×** HOL（分块 10.2 ⇒ 39.09 h = 2.51×；同 DAG 真实叶 10.227 ⇒ 39.20 h = 2.513×）。
* **旧路径敏感性（1/2 逐节点）**：Ic-mix 41.48–44.17 h = 2.66–2.83×，仍在带内；**box-wide 模型（非机制）**：Ib-mix 46.32–48.58 h = 2.97–3.12×，超 3× 3–7%。
* **3× 阈值**（46.78 CPU·h，均值 12.207 s/叶）：@10.2 允许 **24.1%** 回落；实测 mean cwide 1.69 < 3.38 ⇒ 旧模型也在带内。base 24,211 即使全 tight 也 **68.60 h = 4.40×（OVER）**。
* **口径（ERRATA）**：37.4–40.5 CPU·h 是**值证书 check**口径；**semantic terminal not included**（n1_i30 449-node 实测 `sStepX` fold **54.83 s / 8.83 GB**；packed 全链 **52.15 s / 8.98 GB/叶**；exact **264.25 s / 12.33 GB/叶**）。逐叶 T1 终端 13,797 叶 = **199.9 CPU·h = 12.8×（packed）/ 1,012.9 CPU·h = 65.0×（exact）**，均不可量产。唯一可行终端 = rad2 式共享 shape fold（§4.2-5b，150–300 行，未建）。
* **缺口**：手写装配 250–370 行 + `coneEnv` 30–50 + fused 终端 soundness 150–300（一次性）+ 叶 fleet 0.83–1.24M 行（38–40 CPU·h）+ MTree 50–70k 行（0.2–1.5 CPU·h）+ 接线 2 行。场景 A 总 CPU ≈ **40–42 h**；wall 2 并发 ≈19–20 h / island 3 并发 ≈13 h。
## §3 交付物

| # | path | 内容 |
|---|---|---|
| 1 | `RIBCYXU-REPRICE.md` | 主报告：判词/口径/分布/重定价/缺口路线/ERRATA |
| 2 | `out/leaves_t.jsonl` | 13,797 叶 × 14 节点 × (Ic,Ib) 原始数据（逐叶一行） |
| 3 | `out/leaves_t_summary.tsv` | 逐叶汇总（id/shard/depth/maxabs_ic/maxabs_ib/nwide/cwide/flags） |
| 4 | `out/reprice.txt` / `out/reprice.json` | 重定价计算原文输出 |
| 5 | `scripts/extract_t2.py` / `scripts/reprice.py` / `scripts/make_tsv.py` | 可复算脚本（`python3 -I`） |
| 6 | `logs/extract_t.log` | 提取运行日志（单进程 nice 19） |
| 7 | `SHA256SUMS` | 快照校验（0 symlink） |

## §4 纪律核对

- 零 Lean、零 `lake`/`auto_gate.sh`/地图仪器；未跑任何 Lean 命令。
- 主仓 tracked 零改动（只读 `Kepler/Text/TaylorCert/*.lean`、`docs/*.md` 与快照）。
- Python 单进程（`nice -n 19`），RSS < 100 MB；无 timeout；无并发写入主仓。
- 快照 0 symlink；SHA256SUMS 覆盖全部交付物。
- 不判数学；所有 cost 结论限定「当前表示 + 当前终端」。

## §5 UNRESOLVED

1. **语义终端（load-bearing，编排者 ERRATA；同日二次更正）**：37.4–40.5 h 是
   value-check-only。T1 逐叶 packed 全链实测 **52.15 s / 8.98 GB/叶**（fold 单独
   **54.83 s / 8.83 GB**）、exact **264.25 s / 12.33 GB/叶** ⇒ 13,797 叶 =
   **199.9 CPU·h = 12.8×（packed）/ 1,012.9 CPU·h = 65.0×（exact）**，均不可量产；
   T2 rad2 式共享 shape fold（`pCheckTerm_sound` 的 RIBCYXU 版，≈0/叶）**未建**
   （报告 §4.2-5b，150–300 行）。T2 落地前本 reprice 不可执行。
2. 新 tight 的 9.77 s 实测在 `n1_i30` **449 节点 pi4** DAG；RIBCYXU 是 **413 节点
   plain atan**（少 36 节点，预期不高于是；UNRESOLVED-Lean，建议 3–5 叶 pilot）。
3. MTree `coversB := rfl` 在 ~300 节点/shard 的内核时间（类比 96 叶 4.88–6.62 s；
   预算 0.2–1.5 CPU·h；建议 1 个 shard 探针）。
4. 3 并发 × ~8 GB = 24 GB 正好触及全局护栏；fleet 建议 2 并发（wall ≈19–20 h）
   或 Mathlib-free 岛（低 RSS 2.38 GB/叶，但不解终端 CPU）。
