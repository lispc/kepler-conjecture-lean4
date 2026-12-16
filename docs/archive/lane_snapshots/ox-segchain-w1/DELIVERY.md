# DELIVERY — `ox-segchain-w1`（Ox 角点表 `chain_idx2` 8,608 叶的 AccKit 分段累加链定标 + 实测；PAUSE_COST）

日期：2026-12-01；工具链：Lean 4.32.2（`.lake-432` 池 APFS 克隆 + 补件，0 symlink）。
工作区 `/tmp/ox-segchain-w1/`；本交付 `~/c17_backup/lane_snapshots/ox-segchain-w1/`。
**主仓 tracked 零改动**（收工 `git status --porcelain` = 空；过程间曾出现的 `lean/Kepler/Nli/Assembly/Nli.lean` 脏文件属并发车道，非本车道所动，其后由其车道收走）；**不落库、不 push**；`patch.diff` 只交付、未 apply。
判词对象：**Lean 4.32.2 + NLI6 kit（.lake-432 池 oleans，pre-`68643172`，见 §4 口径注）+ AccKit 分段累加链（k=88, m=8）+ 默认选项**。

## 0. 判词（一句话）

**Phase 0 定标 + Phase 1 实测完成：AccKit 分段累加链把 Ox `chain_idx2` 单叶从 967.10 s（未分段）压到 ≈ 274–345 s（k=88, m=8, 单文件叶；8 链 decide + 装配 + `leaf_pos` 全部内核通过，链接/装配 `[propext]`、`leaf_pos` 标准三、模拟器逐字面核验），全量 8,608 叶 ≈ 708–740 CPU·h ≈ 9.8–10.3 3-slot 墙日——落入工单闸门 >200 s 档 ⇒ `PAUSE_COST`（限当前分段表示，非数学 NO-GO；两张代表叶含最紧叶 `leaf_pos` 已标准三闭合）。**

| 闸门档 | 结果 |
|---|---|
| ≤60 s（GO：全量发射+cover+桥闭账） | **未达成** |
| 60–200 s（交付叶表+实测待批） | 未达成 |
| **>200 s（PAUSE_COST 记录+下一步建议）** | **命中：单叶 274–345 s（两片 rc=0 全绿叶实测）** |

## 1. 核心结果

1. **模拟器逐字面核验（本车道最大的信任增量）**：前车道 `ox-chainidx2-fleet-w1` 的 Python 模拟器（`jet6_v2`）从未被字面等价验证过（其叶只做 slack>0 单边判定）。本车道把 700 节点全 DAG 的 outs 字面按 `Acc.qiB` 形发射、由内核 `jetListEqB` 逐 cell 43 通道精确比对——**m=8 全 8 链 + m=4 全 4 链 + KProbe 三探针全部 decide PASS**（合计 >2,000 cell 级核验，0 失配）。发现并修正模拟器一处真偏差：`j_inv` 的 UB 通道用了 rounded VB，而 Lean `dInv` 用未 rounded 的 `dVB w A`（`jet6_v2_lane_patched.py`，lane 本地副本，未动库）。
2. **分段成本解剖（leaf0，700 节点，k=88, m=8）**：
   - import floor **4.94 s / 5.19 GiB**；数据模块（2.15 MB outs + 证书 + ctx 证明）**35.44 s / 6.50 GiB**（elab ≈ 30.5 s，≈14.2 s/MB）；
   - 链接（4+4 链，每链 88 cell）：轻载复测 **102.08 s + 191.57 s**（首轮重载 144.14/191.13；深链接贵：acc 重 forcing γ ≈ 0.03–0.06 s/acc-cell）；
   - **单文件叶（fleet 形，全 8 链 + 装配 + leaf_pos，rc=0）：345.37 s wall / 338.92 CPU-s / 8.78 GiB（leaf0）；273.60 s / 269.61 CPU-s / 9.57 GiB（leaf760 最紧叶）**；同内容多轮实测 wall 274–345 s 区间（机器并发负载方差，user CPU 稳定）；
   - fold 纯算术仅 ≈0.027 s/cell（KProbe：88+175+350 cell 三个单 decide 共 16.6 s）；**墙 = outs 比对/forcing β ≈ 0.31–0.47 s/cell**（每 cell 43 通道 `jetEqB` 一次，landed kit 表示的固有成本）。
3. **k-扫描（分段数 vs 单叶秒）**：m=8/k=88 ≈ **274–345 s（两片全绿叶实测）**（最优邻域）；m=4/k=175 = 528.5 s 链接（每 decide 强制随 k 超线性，per-cell 指数 q ≈ 0.65–0.70）明显更差；m=14/k=50 被 γ 项反噬（模型 ≈ 380 s）；m=1 退化到 composed acc ≈ 2× 未分段。**曲线与推荐 k=88 见 `logs/curve.txt`**。
4. **全量外推**：8,608 × mean user-CPU 304 s ≈ **708–740 CPU·h ≈ 9.8–10.3 3-slot 墙日**（未分段基线 2,312 CPU·h / 32.1 天 → 3.1× 改善）。工单 GO 线为 ≤60 s/叶（≈150 CPU·h），实测差 **4–5×**。
5. **磁盘口径**：本车道开工时卷余 27 GiB（全量 8,608 源 ≈18.5 GB + 叶 oleans 同量级，GO 分支在磁盘上不可行）；收工时卷余已回升至 ≈143 GiB（外部清理）——磁盘不再是硬约束，约束回到 CPU·h 预算本身。

## 2. 交付清单（本目录）

- `DELIVERY.md` / `Evidence.md` / `SHA256SUMS`（0 symlink）
- `patch.diff`：纯新增 12 文件 8.64 MB（`lean/scripts/qitnpeaemit/gen_ox_segchain.py` 生成器 + `lean/Kepler/Text/TaylorSecond/NLI6/OxSeg/` 下 11 个全绿模块：2 fleet 叶 + leaf0 探针组 6 件 + K175 对照组数据/链接 3 件；`diff --git a/… b/…` 头；`git apply --check` **PASS**，日志 `logs/apply_check.txt`）。**不接线 `Nli.lean`**（按工单，接线等角点表路线整体就绪）。K175 的 KProbe/LeafProbe 两件源随 `leaf_sources/` 存档但**不入 patch**（未编译验证）。
- `leaf_sources/`：fleet 形叶 `ChainIdx2Seg0.lean` / `ChainIdx2Seg760.lean`（最紧叶，各 2.15 MB，8 链 + `chainOK`/`leafAccCheck`/`leaf_pos`）+ 探针组（Data/Floor/LinksA/LinksB/KProbe/LeafProbe + K175 m=4 对照组）。
- `scripts/`：`gen_seg_leaf.py`（发射器）、`profile_leaf.py`（DAG 剖面）、`calibrate_run.py` + `fleet_model.py`（成本模型）、`compile_one.sh` / `run_probe.sh` / `run_fleet.sh`（护栏编译/队列/幂等恢复 + heartbeat，PR-72 材料）、`jet6_v2_lane_patched.py`（模拟器偏差修正）。
- `logs/`：逐模块 `.err`（wall/user/sys/RSS）/`.out`（0 error + `#print axioms` 原文）、`probe_measurements.json`、`curve.txt`、guard 等待记录。

## 3. 合规与信任

- 零 `axiom` / `sorry` / `admit` / `native_decide`（新增源 grep 0）；`decide +kernel` 全部内核判定；`set_option` 仅 `autoImplicit false`；无 `maxRecDepth`/`maxHeartbeats` 提升。
- 公理面（编译日志原文）：链接/数据 decide 定理 = `[propext]`；**`leaf_pos` = `[propext, Classical.choice, Quot.sound]`（标准三，两片叶）**。`leaf_pos` 取**存在形** `∃ r : SJet …, r.X = rootJet ∧ ∀ x ∈ ctxC.D, 0 < r.f x`（经 `checkNLI6AccRoot_sound`，repr-lane 对具体叶的标准形）——`sRoot` 全称形在具体实例化时撞已档的 Step-4 elaboration wall（本车道实测复现 maxRecDepth）。全 8+4+4 链、2 全叶 rc=0 / error=0（核对面见 `Evidence.md` §3）。
- 主仓 tracked 零改动；`.lake-432` 只读（池为 APFS 克隆副本，`rm shadow/` 后 0 symlink；补 `CellSound.olean`（ox-chainidx2 池提取）与 `Wt0MatanData.olean`（c549-fleet oleans.tar.gz 提取，均为复制式））；无 `lake build` / `auto_gate.sh` / certtm / 地图仪器。
- 护栏：编译前 `guard_wait`（GUARD_LEAN_MAX=2 / MEM 16 GB，全局 3 槽 + RSS ≤24 GB + pressure<2 全程未破）。**纪律事故入档**：15:18:35–15:24 两个本车道队列并发（~6 min 双 lean，全局 ≤3 未破，但违反车道 ≤1 lean 规则）——已停一队并在后续全部串行（见 `logs` guard 时间线）。
- 永不设超时：全部编译无 timeout 参数；长队列 `.done` 幂等标记 + heartbeat（PR-72 材料，`run_fleet.sh` 为全量发射预留）。

## 4. 口径与边界

- kit 池 oleans（Sound/AtanN/SegKit）为 **pre-`68643172`**（tag-11 wide-atan 之前；源码侧该 commit 为纯新增 arm 11 + 新定理，本叶 op ⊆ {0..5,7}，两版 `evalStep`/`stdStep_sound_atan` 逐字一致 ⇒ 证书算术等价）。叶源在 HEAD 源上可复编（编排者闸口按纯新增 diff ①②③ 口径验）。
- `leaf_pos` 陈述与未分段叶完全同形（`∀ x ∈ ctxC.D, 0 < (sRoot leafCert ctxC sStepC).f x`），信任类别不变；**不声称**该语义函数与解析 `-f''(y)/S` 的对齐（那是角点表路线 stmt-bridge 的件，本车道未涉及）。
- cover 树 + `chain_idx2` 符号证书桥属 GO 分支产物，本车道未产出（闸门未开）。
- 判词限定：4.32.2 + 默认选项 + k=88 分段表示 + `AccKit.checkNLI6Acc`/`checkNLI6AccRoot` 既有形状。

## 5. 下一步建议（PAUSE_COST 限当前表示）

1. **接受 ≈709 CPU·h 预算则可续**：`run_fleet.sh`（幂等分片 + heartbeat，≤45 min/片）已备好；8,608 叶 × k=88 单文件 ≈18.5 GB 源 + 同量级 oleans，卷现余 143 GiB 可容纳；约 9.8–10.1 3-slot 墙日。**需用户明批预算**（工单 150 CPU·h 闸的 4.6×）。
2. **压 β（0.31–0.47 s/cell，代表墙）需动表示层**：outs 比对逐 cell 43 通道是 landed `AccKit`+`Jet/QI` 形状的固有成本。可提案的新形状（DEF-FIX 章程）：按 DAG 割成 ≈90–130 节点的独立子证书 + 字面 join 的两级 checker（对标 C549 93-node 10.5 s 锚，理论上单叶可到 50–80 s 档）——需新章程，非本车道可动。
3. **γ 项小改（无需章程）**：链接 acc 以右嵌套字面传时可把 acc 重 forcing 从 28×88 jet 降到每链一次共享（发射器侧 `acc_i` 作为 def 复用）——预计再省 5–10 s/叶，收益有限，未单独实测。
4. m=8/k=88 已是 landed kit 下的近优分段；再加密分段（m≥14）因 γ 反噬更差，不再扫描。
