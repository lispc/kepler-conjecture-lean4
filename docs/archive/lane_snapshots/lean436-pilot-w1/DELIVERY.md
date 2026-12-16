# DELIVERY — lean436-pilot-w1: Lean 4.32.2 → 4.36.0 升级评估试点

日期: 2026-11-20 | 性质: 评估（只出判据，主仓零改动）| 车道: /tmp/lean436-pilot-w1
预算实耗: ~08:30–12:00（含工具链下载、Mathlib 缓存、四轮编译战役、对照实测）

## 判据结论行

**「留 4.32」判据成立。** 代表闭包 139 模块（21 个根的联合 import 闭包，覆盖任务指定
全部 7 类样本）在 4.36 下 out-of-box 仅 43/139 编译通过；经 5 处源码小补丁 + 全局
`maxHeartbeats=4M`/`maxRecDepth=1M` 提升后也只能到达 **59/139**；**80/139 BLOCKED**。
其中存在**不可配置修复的内核级硬破**：`Interval.Trans` 的内核 `decide` 深求值在 4.36
kernel 下**任何可达参数组合都不能编译**（≤1M 递归深度报错、≥2M SIGABRT 进程崩溃；
4.32 下 11 秒通过），且其下游锥在全树内包含整个 Interval 证书农场。切不切由用户裁，
但本试点证据面全部指向留 4.32、零悔。

## 0. 环境与协议（全部留证）

- 工具链: Lean **4.36.0** (arm64-apple-darwin24.6.0, commit 611c117bfaf7…, Release)，
  elan 装于 `~/.elan/toolchains/leanprover--lean4---v4.36.0/`（3.0 GB），**未动 4.32.2 默认**。
  证据: `toolchain-version.txt` + `toolchain-install.log`。
- 沙箱: `/tmp/lean436-pilot-w1/repo`（rsync 复制式 299 MB，`find -type l` = 0，PR-36/49 合规）。
  `lean-toolchain=v4.36.0`、lakefile mathlib rev=v4.36.0；`lake update` 解析出
  **mathlib fc4f59e577fe** + batteries/aesop/Qq/plausible/importGraph/LeanSearchClient/
  proofwidgets/Cli 全套 4.36 兼容 rev（`lake-update.log`）。
- **Mathlib 4.36 零本地编译**：lake update 的 post-update hook 自动 cache get，
  mathlib 8,731 olean + 8 个依赖包全部预构建落地（9,117 files）。
- 主仓**零改动**：`.lake` 只读、4.32 olean 未动、lean-toolchain/lakefile 未碰、未跑
  auto_gate/地图仪器。4.32 对照走**岛池** `/tmp/lean436-pilot-w1/pool432`
  （139 个闭包 olean 复制式拷贝 1.3 GB、0 symlink、只读、不带 -o），
  规避池恢复并发写。
- 编译协议: 与 `orch_compile.sh` 同款（3 槽信号量 + `orch_guard` + PPID 自杀 + EXIT trap），
  4.36 二进制 + 沙箱 LEAN_PATH；本车道全程 ≤1 lean、nice -n 19。
  池恢复车道（land-batch-w1 的 K-shards / IysL23LeavesN00 9.3 GB 级）全程共享槽位，
  等位属预期。时速表一律用 `/usr/bin/time` 的 pure-lean real（不含槽等待）。

## 1. 代表样本逐件表（4.36，分轮；细节见 final_census.txt）

闭包 139 模块四轮战役：**A=默认参数 → B=hb800k+rd1M(+3 处补丁) → C′=WedgeVolume 补丁 →
C2=hb4M**。停止点=ConicCapVolume（第 8 个 primary，止损纪律）。

| 样本（任务指定） | 4.36 状态 | 说明 |
|---|---|---|
| Text.ZTGPruneGlue0011（funext 桥） | **BLOCKED** | 链经 Gamma4Sharp→PackingAuto*→ConicCapVolume（Mathlib API 破） |
| Text.ZTGDgrad0011（972 系数） | **BLOCKED** | 同上（ConicCapVolume 锥） |
| Interval/Cases/CFWGKMBZ/CertD（729 系数） | **BLOCKED** | 链经 SphereKit→PackingAuto5→…→ConicCapVolume |
| Interval/Cases/CFWGKMBZ/Base（桥） | **BLOCKED** | 链经 CertBool→Expr→**Trans（硬破）** |
| Graphs/CertShards/Pent/K009 | **OK**（B 轮，69.4 s / 1.87 GB） | native_decide 求值路径**无恙**；axiom 面与 4.32 逐条一致 |
| NliBanks21 | **BLOCKED** | 链经 Gamma4ValCornerKit→Gamma4Val→Expr→**Trans** |
| GoodListShardPentS00（shard-range 形状） | **OK**（A 轮 out-of-box，26.6 s） | axiom 面: 4.32=[propext, Quot.sound] → 4.36=+[Classical.choice]（漂移，见 §5） |
| GoodListShardTriS00（tri-single-seed 形状） | **OK**（A 轮 out-of-box，4.2 s） | 同上漂移 |
| 基础闭包件 Interval/Geom/CertBool ~21 件 | 混合 | Azim/SolidAngle/LuneVolume 等需 hb 提升或补丁；CertBool/Cert 随 Trans 硬破 |

最终 census：**OK 59 / BLOCKED 80**（`final_census.txt`，逐模块带轮次与 pure-lean 墙钟）。

## 2. 4.32 / 4.36 时速对照（pure-lean real；4.32 岛池实测）

| 模块 | 4.32 | 4.36 | 倍率/备注 |
|---|---|---|---|
| Interval.Trans | **11 s** | **不可编译** | ≤1M rd 报错；≥2M SIGABRT（§3.1） |
| Geom.LuneVolume | 18 s | **443 s** | **25×**（hb4M，补丁后） |
| Geom.SolidAngle | 9 s | **100 s** | **11×**（hb4M；800k 仍不够） |
| Interval.Basic | 4 s | 23.8 s | **6×**（elaboration 面） |
| Geom.Azim | 4 s | 12.8 s | 3.2×（hb800k；默认 200k 失败） |
| Assembly.GoodListShardPentS00 | 21 s | 26.6 s | +26% |
| Statement | 5 s | 5.9 s | ≈平 |
| Text.ZTGDgrad0011 | 116 s | BLOCKED | （今晨库实测 166 s，机器负载差异） |
| Text.ZTGPruneGlue0011 | 7 s | BLOCKED | 与今晨 7 s 一致 |
| Cases/CFWGKMBZ/CertD | 68 s | BLOCKED | （今晨 92 s） |
| Graphs K009 shard | 71 s | 69.4 s | ≈平（今晨 74 s）；native 路径无回归 |
| Graphs ArchiveData.Pent | 1364 s | 1294.6 s | ≈平；**18.4 GB** RSS（4.36）值得记账 |
| Graphs CertData.PentTop | 1007 s | 973.2 s | ≈平 |
| SphereKit / BernsteinLeaf0011 / SimplexVolume / NliBanks11/21 | 4/16/7/8/9 s | BLOCKED | 4.32 全绿 |

另: Mathlib 伞形 import 本身 4.32≈2–4 s vs 4.36≈7.1 s（probe_mathlib 实测 5.77 GB 峰值）
——每个 import Mathlib 的模块在 4.36 下都多付 ~3–4 s，全树 12,140 模块的聚合税显著。
**规律**：数据件（ArchiveData/CertData/K009）与 native_decide 件**无回归**；
证明/elaboration 件（Geom/Interval 层）**系统性变慢 3–25×**。

## 3. 破例清单（primary，逐条：模块 / 错误原文 / changelog 归因 / 修法估计）

1. **Kepler.Interval.Trans（硬破，不可配置修复）**
   `sinRed … := by decide`（:1569）等 5 处内核 decide。
   ≤`maxRecDepth=1048576`: "maximum recursion depth has been reached"（5 处中 4 处在 1M 才过）；
   ≥`2097152`: **SIGABRT（Abort trap 6, RC=134, ~9.2 GB）**——提高上限直接把进程打崩。
   归因: 4.33 #13956「kernel type checking 由 maxRecDepth 而非物理栈限界」+ 4.34 内核
   重写（#14806/#14807/#14838）后的求值栈行为；4.32 靠物理栈 11 s 通过。
   修法估计: **本地无解**。源侧需重构 sinRed 浅递归或拆 decide（工程量大、改 = 改证明
   载体），换 native_decide 被 AGENTS §2 明禁。**上游问题应上报 leanprover**。
   **锥面**: 全树 Interval/CertBool→Cert→Expr→Trans + CertTM/CertTMDiv2 + 全部
   Interval/Cases 生成件——`rg "by decide" Kepler/Interval/` 实测 **1,072 文件 / 94,431 处**
   decide 位点全部在此锥内（本闭包内锥 = 13 模块，含 NliBanks11/19/20/21、Gamma4Val 系、
   Base 桥、CertBool/Cert/Expr）。**这是判据的决定性一条**。
2. **Kepler.Text.ConicCapVolume（停止点）**
   :689 "Invalid argument name `A` for function `lintegral_add_compl`"
   （Mathlib v4.36 改了显式参数名）+ :1045/:1369 两处 type mismatch。
   归因: Mathlib v4.32.2→v4.36 API 面（伴随 `Set.mem_setOf_eq` 弃用重命名为
   `Set.mem_ofPred_eq`）。修法估计: 3 处手工改，但**下游锥 65 模块**（Fan→Planarity*16→
   PackingAuto*17→SphereKit→CertD/BernsteinLeaf0011→ZTG 双件→EulerSimplexGeom→IneqClosureDefs
   →NliBanks12/13…）要等它过了才能继续剥洋葱——未测完，止损。
3. **Kepler.Geom.Azim**: :799 isDefEq 超时 + :728 whnf 超时（默认 200k）。
   归因: 4.33 #13895 透明度默认翻转 / #13637 reducibility 拆分。
   修法: `maxHeartbeats 800000`（**已验证**: 12.8 s RC=0，零源码改动）。
4. **Kepler.Geom.SolidAngle**: :870 whnf 超时，**800k 仍超、4M 才过（100 s，已验证）**。
   同上归因。修法: hb=4M（代价 11× 墙钟）。
5. **Kepler.Geom.SectorArea**: :35:6 Type mismatch（`measurableSet_Ioi.preimage` 留下
   `?m.145` 无法归一）。归因: 4.33 #13895 + 4.35 #14583/#14624 unifier 启发式变更。
   修法: **1 行**改用 `measurableSet_lt` 直接给 setOf 形（**已验证 RC=0**）。
6. **Kepler.Geom.WedgeVolume**: :272/:553 同类（内联组合留下未绑定 ?m，
   SectorArea 的 have-绑定形式则通过）。修法: **2 处**改 have-绑定（**已验证 RC=0**）。
7. **Kepler.Graphs.LowerBound**: :293:8 "No goals to be solved"——`congr 1` 在 4.36
   Bool-rec defeq（4.34 #14788）下把目标全闭了，下一行 `exact` 撞空。
   修法: **1 行** `try exact`（**已验证 RC=0**）。
8. **Kepler.Text.PackingJGXZYGW**: :365:31 Application type mismatch（`Metric.mem_ball.mp hv`
   的 defeq 冗余在 4.35 透明度下不再被容忍）。归因: 4.35 #14624。
   修法: **1 token**（删冗余 `.mem_ball.mp`，**已验证 RC=0**）。同类位点全树
   `rg "mem_ball.mp h"` = **37 处 / 12 文件**（潜在同类账）。

弃用（警告级、非破）: `if_pos/if_neg→ite_eq_*`（4.34 #14501，Azim:942 实测警告）、
`Set.mem_setOf_eq→Set.mem_ofPred_eq`（Mathlib 侧）。
`Lean.ofReduceBool/trustCompiler` 移除（4.35 #14953）: **全树零使用，未命中**。
`rwa` 重设计（4.35 #14937）: 闭包内 rwa 使用全部未触发新失败（破例清单里无 rwa 类）。

## 4. 切换成本账（假想 4.36 量产口径）

- 立即可得: Mathlib+全部依赖零本地编译（cache 全覆盖）——这一半是好消息。
- 但: ① 589 根面全部重验（K009 axiom 面实测一致 ✓，GoodListShard 双件
  +Classical.choice 漂移 ✗——e2e `#print axioms` 输出形状会变，585 计数需全数复刻）；
  ② 139 模块抽样给出 ≥8 个 primary 破类（6% 首层 primary 率，剥洋葱四轮未到底），
  外推到全树 ~2,900 Kepler 模块 = 数百处位点级修复战役；
  ③ Geom/Interval elaboration 面 3–25× 系统性变慢（含 4.36 的 Mathlib import 税），
  池恢复的墙钟预算直接乘数；④ **Trans 类内核 decide 硬破无本地修法**，
  阻断 Interval 证书农场 1,072 文件——在证书农场重建上的多天投资会被 4.36 作废。
- 对照（4.32 提速观察）: 无任何模块在 4.36 下显著快于 4.32（最好的是数据件 ±5%）。
  没有值得为它付出上述账单的收益项。

## 5. 诚实账 / 勘误

- **样本量诚实**: 4.36 全量 139 模块四轮；4.32 对照是**定靶 23 件**（非 139 全），
  覆盖全部指定样本 + 各破例类 + 各重量级；未做 4.32 全闭包对照。
- **修复战役未跑完**: 停止在第 8 个 primary（ConicCapVolume，§3.2）；
  59/139 是"截至止损点"的下界，不是 4.36 可达上限。
- **坑**: 首轮 runner 的 `${rel//./\/}` 在 bash 下留了字面反斜杠（模块路径
  `Geom\/Azim.lean`），导致第一遍 pass 假报 SRC_MISSING——已改 `tr` 重建，
  TSV 的 ERRS 列在 rc=0 行有双行污染（`grep -c || echo 0` 语义错），
  统计一律以编译日志原文重算为准（analyze.py/census.py 均从 log 取数）。
- **机器负载**: 4.32 岛池实测与今晨库实测（ZTG 166/348/7、CertD 92、K009 74）存在
  槽位竞争级差异（我的: 116/7/68/71）——同数量级，方向一致。
- **未做**: K005 型巨件未碰（按单）；`#print axioms` 全根面未跑（Final.lean 链在
  4.36 下多级 BLOCKED，根面复刻当前不可能完整）。
- 岛池快照 /tmp/lean436-pilot-w1/pool432 与全部脚本/日志已同步到
  `~/c17_backup/lane_snapshots/lean436-pilot-w1/`。

## 6. 明确不做（已遵守）

未改主仓 lean-toolchain / lakefile / manifest / 任何 tracked 文件；未编译全库；
未跑 auto_gate / e2e_reach_map / global_reach_map / orphan_histogram；
未动 certtm（全程 hold）；未动 585 信任基座；未跑 Assembly 级 lake build。
