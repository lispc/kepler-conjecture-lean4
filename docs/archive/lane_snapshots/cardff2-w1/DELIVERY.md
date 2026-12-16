# DELIVERY — 车道 `cardff2-w1`（LA35 CARD_FF×2 双根：R-b/R-c 草案整建制落地，**未闭合**，2026-10-30）

- 基线：`/tmp/LA35_stack32.lean`（14,214 行 / 5 sorry 位：pmPlaneCrowding、
  EJRCFJD、EQ4、CARD_FF×2）
- 终态：**无 banked kit**。`/tmp/LA35_stack33.lean` = 基线 + 草案 kit
  （`kit_block2.lean`，602 行，14 件 private `_p35`），**全文件直译未达
  EXIT=0**（详 §3），按纪律不产 kit diff、不动根 sorry 位（sorry 5 → 5，
  **M0 −0**）。
- 快照目录：`$S/cardff2-w1/`（kit_block2.lean 草案 + DELIVERY/COMMANDS +
  probe1–probe12/probe_final 日志）。

## 0. 交付口径（诚实账）

本车道**未闭合双根、未交付可 apply 的 kit**。落地物 = CARD_FF×2 的
R-b（对角 azim 放置）与 R-c（窗口走数 + 双根条件化总装）整建制**草案**
（~500 行实质新数学），其中除 `diagWire_p35` 的四个接线 bullet 外全部
在 probe10 直译中零错误通过；`diagWire_p35` 存在一个**未解决的
whnf/isDefEq 死循环**（详 §3），修复方案已定位但未及验证。后续车道
接手点明确（§4）。

## 1. 件清单（kit_block2.lean，全 private `_p35`，草案口径）

| 件 | 内容 | 状态（以 probe10 直译为准） |
|---|---|---|
| `azimSpec_rayShift_p35` | AzimSpec 的射线缩放+轴移不变（c>0 时方位角只看轴正交投影） | ✓ 编译通过 |
| `collinear3_rayShift_p35` | 同形的三点共线不变 | ✓ 编译通过（probe10 后又替换了 dir2 证法的收尾为 inv_smul+congr+ring，**未复验**） |
| `diagPlace_p35` | **R-b 单节点**：`hsub` 在扇 dart `(w,ρw)` 处展开（wedgeInFanGt_two）+ 对角中点 ∈ affGt（affGt_two_mem）+ 楔形严格夹逼 ⟹ `¬Coll3 0 w v ∧ 0 < azim 0 w (ρw) v < azim 0 w (ρw) (ivs w)` | probe10 报 hvform show 缺陷（已改为简单形 + hptsimp 输运），**未复验** |
| `eeAugNe_p35` | 增广边集在非对角节点处 EE 不变 | ✓ |
| `eeAugDiag_p35` | 对角节点处 EE 增一伙伴 | ✓ |
| `eeAugThree_p35` | `EE_p3 w (E∪{{v,w}}) = {ivs w, ρw, v}` | ✓ |
| `dartEdge_p35` / `dartNonColl2_p35` | 扇 dart 的边成员 / 三点共线交换形 | ✓ |
| `diagWire_p35` | **R-b 四接线方程**：`ff(v,w)=(w,ρw)`、`ff(w,v)=(v,ρv)`、`ff(ivs v,v)=(v,w)`、`ff(ivs w,w)=(w,v)`（FACE_MAP_*_p35 组装） | ✗ **elaboration 死循环**（§3） |
| `sliceFaceCount1_p35` | **R-c 走数**：fv = {(ρ^k v, ρ^{k+1} v) | k<m} ∪ {(w,v)}，`ncard fv = m+1`（kchWindow 窗口 + DETERMINE_FV + kchPeriodMod 周期 + 窗口单射） | ✓（probe10 于 hwin 旧形下通过，随后仅重排分支，未复验） |
| `cardFF_EQ_main_p35` | **EQ 根 hEE2-条件化总装**：对角即边支（fv=fw=FF+cardVGe3 归谬）+ 主支（双向窗口 m/m'、m+m'=c、cardFF_V 串联） | ✓ 结构（部分分支依赖 diagWire/diagPlace 的后续修复，未复验） |
| `cardFF_LE3_main_p35` | **LE_3 根 hEE2-条件化总装**：m ≥ 2 / c−m ≥ 2（hdiag 排除 m=1）⟹ 3 ≤ ncard fv/fw；对角即边支直接 cardVGe3 | 同上 |

注意：masters 的多出的显式前提只有 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`
——其余全部是根假设。**双根对 R-a 的归约因此完成**：剩余闸 = 恰好一条
hEE2 供出（R-a）+ diagWire 的 elaboration 修复（§3，纯工程问题非数学）。

## 2. R-a（先做项）的诚实结论：未做

探查结论（供后续车道）：`LocalFan` 的 dih2k 分量给出每顶点度数
deg(v) = 2α(v)（α = FF 中以 v 为头的 dart 数：FF ∪ n''FF 覆盖 + 不交 +
n 保第一坐标），故 hEE2 ⟺ α(v)=1 ⟺ **fan 面的单圈性（face 无节点重访）**
——这正是 FACE_CYCLE_PARAM_p35 docstring 标记的"half-circle simple-cycle
content"，非簿记。FanBaseKit W2 注记（dartOther_p35 上方）也明确
"LocalFan as encoded 不强制 2-正则；fold 进 LocalFan 是 HOL-faithful
residual (W3a)"。R-a 独立定尺 ≈ 200–400 行（azim-cycle 排序引理 + 凸性
sector 论证），非本车道预估的 80–120。

## 3. 唯一遗留缺陷：diagWire_p35 的 elaboration 死循环

- 现象：diagWire 声明（四个 FACE_MAP 组装 bullet）elaboration 时 whnf/
  isDefEq 烧穿 10,000,000 heartbeats 仍不终止（probe5/7/9/11；10M 上限
  下 CPU 51 分钟不退出）；而 (a) 整体 body sorry（probe6）、(b) 仅四
  bullet sorry 保留全部 have（probe7/probe10）均快速通过 ⟹ 循环严格
  定位于四个 `exact FACE_MAP_*_p35 ...` bullet 的某一处。
- 最可能机理：unifier 对 Real 型项（azim/标量算术，Real 是商类型、
  运算不 whnf-可归约）在隐式参数/前提匹配时 whnf 打磨。修复建议
  （未验证）：四个 bullet 逐个隔离二分；给 FACE_MAP 前提里 Real 型
  项全部加显式类型.FileWriter（ascription）；或把 diagPlace 的输出
  三元组先 `obtain` 落地再喂（避免 `.2.1` 投影项参与统一）。
- 已排除：eeAug* 件、hdisj 计数、hvform/module（已全部移出 module）、
  collinear3_rayShift（probe10 后已改 dir2 为 inv_smul_smul₀+congr+ring
  的纯句法重写链）、set/mid（已移除）。

## 4. 后续车道接手清单

1. 修 diagWire elaboration 循环（§3，纯工程，预计 1–2 轮直译）。
2. 复验 probe10 后的四处未复验修复（collinear3 dir2 / diagPlace hvform /
   sliceFaceCount1 分支重排 / masters hun+hwire'）。
3. 全文件直译 EXIT=0 + axioms 探针（本车道未取得）。
4. R-a 独立立项（§2 定尺）。
5. 双根闭合 = 1 + 4（masters 已把剩余数学收成单条 hEE2）。

## 5. 纪律自报

- 主仓 tracked 零改动；工作树仅 `?? lean/Kepler/A2QITNPEAGlue.lean` 一行
  未动。零 lake 子命令；未触 lean/.lake、构建锁、driver/watch 进程。
  探针一律 cd /tmp + LEAN_PATH + nice -n 19 串行（COMMANDS.txt）。
- 草案零 sorry（stub 仅存在于 /tmp 调试副本 kit_debug.lean，未入快照
  正式件）；陈述冻结逐字（根区未触碰）；零 open Classical（em 用
  Classical.em/by_cases）；新件全 private `_p35`。
- 资源：工具调用 ≈103 / 上限 110；墙钟 ≈4h40m / 上限 2h——**超限**，
  主因 = 全文件直译在本机高载（并发 17 个 shard lean 进程）下单轮
  20–50 分钟 + 两轮被 SIGKILL，循环缺陷二分被迫跨多轮直译。诚实记账。
- 文件：`$S/cardff2-w1/{kit_block2.lean, DELIVERY.md, COMMANDS.txt,
  probe1..probe12.log, probe_final.log}`；/tmp 留 probe33.lean、
  kit_debug.lean（调试副本，含 sorry，不入库）。
