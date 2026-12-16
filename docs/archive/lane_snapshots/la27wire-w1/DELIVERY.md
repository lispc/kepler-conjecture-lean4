# DELIVERY — lane `la27wire-w1`

- 日期: 2026-11-12
- 车道: `la27wire-w1`（工作区 `/tmp/la27wire-w1/`；主仓 tracked 零改动）
- 开工/交付 HEAD: `e56181cb60837fdd157025e6818113dc523f77f1`
- 目标: `lean/Kepler/Text/LocalAuto27.lean` 两件锥内直接 sorry
  - `TFITSKC_p27`（HEAD `:331`，sorry `:341`；HOL `TFITSKC.hl:636`）
  - `JCYFMRP_p27`（HEAD `:495`，sorry `:503`；HOL `JCYFMRP.hl:240`）

## 0. 结论（一句话）

**两件全 BLOCKED，零代码落库。** 两件的 HOL 原证都**只在同一个未证引擎上收口**：
`general_482_deformation_p21`（`LocalAuto21.lean:4218`，`sorry`）；`TFITSKC_p27` 另经
`TFITSKCv1_p27` 多卡一条 `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（`LocalAuto7.lean:958`，`sorry`）。
本车道对每条都做了 `#print axioms` 实测（新 olean 纪律：full hardlink farm 重建被测模块），
**没有写任何搬债补丁**：`TFITSKC_p27` 的 HOL 忠实 13 行体已机器验证可编译（RC=0/0 error，
sorry-decl 4→3），但 axioms 仍含 `sorryAx` —— 按 AGENTS §2 与 `docs/priority-queue.md:3304`
（续362，`la27-tfitskc-w1` 同结论被拒收）不落库。

| 验收点 | 结果 |
|---|---|
| 闭件数 | **0 / 2**（两件均 BLOCKED，见 §1） |
| 整文件岛编（基线与演示） | **RC=0，0 error**（`logs/baseline.log` / `logs/demo_tfitskc.log`） |
| `declaration uses sorry` | 基线 **4**（`:311/:331/:495/:559`）；演示（仅 TFITSKC_p27 换体）**3**，恰 −1 |
| 警告类型 | 基线与演示均只有 `declaration uses sorry` 一类（4 / 3 条），无新增类型 |
| 探针（基线，farm 新 olean） | `TFITSKC_p27` / `JCYFMRP_p27` / `TFITSKCv1_p27` / `JLXFDMJ_p27` **全含 `sorryAx`**；在库 12 条已证 kit **全 = `[propext, Classical.choice, Quot.sound]`**（`logs/probe_axioms_baseline.log`） |
| 探针（演示体） | `TFITSKC_p27` 仍 = `[propext, sorryAx, Classical.choice, Quot.sound]`（`logs/probe_axioms_demo.log`）⇒ 搬债，拒绝 |
| 删除面 | **零**（无 patch；没有任何 `-` 行） |
| 陈述/签名/docstring | **逐字未动**（`git show HEAD:` blob md5 = 工作树 md5 = `ce8a81b360cb79a9f631fcacc5936250`） |
| 主仓 tracked | 零改动（`logs/mainrepo_state.log`；`M docs/handoff-2026-11-06.md` 是开工前既有、非本车道） |
| `patch.diff` | **空文件（0 字节）**：本车道不允许落任何东西。`git apply --check` 对空补丁被 git 自身拒绝（RC=128 "No valid patches in input"，`logs/patch_check.log`）；可落地前提见 §3 |
| 预算 | ~35 调用 / ~50 min（限 120 调用 / 3h） |

## 1. 两件的 BLOCKED 依据（机器证据）

### 1.1 `TFITSKC_p27` — BLOCKED on `TFITSKCv1_p27`

- HOL 原证就是一行组合：`TFITSKC.hl:649-659`
  `MP_TAC TFITSKCv1`（:652）→ `POP_ASSUM MATCH_MP_TAC`（:654）→
  `scs_basic` 把 `(!i'. ~scs_J_v39 s (SUC(SUC i)) i')` 前提由 `J = False` 消掉（:657-658）。
- Lean 侧：`scsBasicV39 s := unadornedV39 s ∧ ∀ i j, s.J i j = False`（`LocalAuto1.lean:770`），
  所以 13 行忠实体可写；**已实测**（不进交付）：编译 RC=0 / 0 error / sorry-decl 4→3，
  但 `#print axioms TFITSKC_p27` = `[propext, sorryAx, Classical.choice, Quot.sound]`。
  ⇒ 唯一已知路线 = 搬债。演示补丁在 `demo/TFITSKC_p27_route_demo.diff`（**NOT FOR LANDING**；
  `git apply --check` PASS，等 §3 上游落地后即可直接落）。
- `TFITSKCv1_p27` 的两条决定性上游（HEAD 全 `sorryAx`，本车道实测）：
  1. `CUXVZOZ_concl`（`LocalAuto1.lean:4969`）/ `CJBDXXN_concl`（`:4987`）——
     HOL 在 `TFITSKC.hl:331` / `:550` 消费；p21 孪生 `CUXVZOZ_p21`（`LocalAuto21.lean:4243`）、
     `CJBDXXN_p21`（`:4267`）只是 `general_482_deformation_p21`（`:4218`，`sorry`）的一行实例，
     `#print axioms` 实测两者均含 `sorryAx`（`logs/probe_la21.log`）。
  2. `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（`LocalAuto7.lean:958`，`sorry`）——
     HOL 在 `TFITSKC.hl:248` / `:512` 消费；**在 LA27 闭包内**（路径 LA27 → LA14 → XivphksKit → LA7），探针 `sorryAx`。
- 非决定性项（有已证孪生、可换）：`SYNQIWN`（HOL `:284`）→ `SYNQIWN_p22`（LA22:1948，已证，在闭包）。

### 1.2 `JCYFMRP_p27` — BLOCKED on `CUXVZOZ`

- HOL 原证从第一行起就吃 CUXVZOZ：`JCYFMRP.hl:258` `MP_TAC Cuxvzoz.CUXVZOZ`，
  在 `:542-552` 以 `p1 := i` 实例化收口（结论就是 `dist(v i)(v i+1) = 2`），
  其余约 300 行全部只是在证它的前提（`hang` 走 `BB_RHO_NODE_IVS`、`hcase` 走
  `AURSIPD` + 基数计数 `:438-530`、`ha` 走 lunar 论证 `:321-362`、`hd/h2/hdc` 走 BB/diag 界）。
- Lean 可用孪生只有两条，**均含 `sorryAx`**：
  - `CUXVZOZ_concl`（`LocalAuto1.lean:4969`，`sorry`）——在 LA27 闭包内，实测 sorryAx；
  - `CUXVZOZ_p21`（`LocalAuto21.lean:4243`）——其体只调 `general_482_deformation_p21`
    （`:4218`，`sorry`，640 HOL 行），实测 sorryAx；且 LA21 **当前不在 LA27 闭包**（需新 import，无环）。
- 其余路线依赖**全部有已证孪生**（本车道逐条源码扫描 + 抽样探针，见 `logs/route_scan.txt`）：
  `SYNQIWN_p22`、`ODXLSTCv2_p31`、`AURSIPD_p18`、`BB_RHO_NODE_IVS_p26`、
  `DIST_EDGE_IN_BB_LE_2_p26`、`IN_V_IMP_AZIM_LESS_PI`、`CIZMRRH`、`JKQEWGV2_p23`、
  `CVLF_LF_F`、`MMS_IMP_BBS_p28`/`MMS_IMP_BBPRIME_p28`、`CHANGE_{A,B}_SCS_MOD_p28`、
  `CHANGE_W_IN_BBS_MOD_IS_SCS_p28`、`EQ_W_L_IN_BBS_p34`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、
  `IMP_SUC_MOD_EQ_p25`、`SCS_M_LE_1_p27`/`DIST_EDGE_LE_CSTAB_CASE_LE3_p27`（本文件已证）。
  **无证明缺口**——缺口只有 CUXVZOZ 一条。
- 结构注记（留给未来波）：`AURSIPD_p18`（LA18:2091）与
  `BB_RHO_NODE_IVS_p26` / `DIST_EDGE_IN_BB_LE_2_p26`（LA26:329/859）所在模块
  **都 import LA27**（LA18:105 / LA26:102）⇒ 将来只能在本文件内做 private 副本，不能 import。

### 1.3 为什么没有廉价替代路线（给下一位的止损依据）

- `JCYFMRP_p27` 的结论在 `MMs` 里只剩“极小性”（`BBprime` 的 `taustar` 最小）可用：
  `a`-边全为 2 + `BBs` 只给 `dist ≥ 2`，`b ≤ cstab`/`2h0` 只给上界，
  diag 严格只给 `cstab < dist`。静态约束本身**可以有全边 > 2 的模型**
  （例：k=6、半径 2.4 的正六边形，边长 2.4、跳一步对角线 4.16，
  `b_edge = 2.5 ≤ 2h0`、`a_edge = 2`、`a_diag = 3.0 ≤ cstab`、`b_diag = 5.1 > 4h0`、
  `scsM` 为空；`s.k ≤ 6` 允许 k=6。正六边形有对径点、不满足 `scsGeneric`，但全部不等式都有正裕量，
  generic 微扰后保持全边 > 2）——它不是极小点，向半径 2.1 缩即降 `taustar`。
  所以“存在 =2 边”是**极小性 + 边界可达**定理，正是 CUXVZOZ/general_482；
  没有静态/线性捷径（本车道的非形式化旁证；不写成定理）。
- `TFITSKC_p27` 的证明内容 100% 在 `TFITSKCv1_p27` 里（HOL 500 行 lunar/aff_gt/azim 段），
  且 `TFITSKCv1_p27` 自己的两个缺口也在 LA21/LA7 两条外部链上。

## 2. 工程读数（新 olean 纪律）

Shadow farm：`/tmp/la27wire-w1/lib` = `lean/.lake/build/lib/lean/Kepler` 的**全量硬链接镜像**
（541 个 olean），被测模块从 `git show HEAD:` 源在 farm 内重建；探针 `LEAN_PATH=<farm>:$LP`，
不直传单文件 olean。所有命令 `nice -n 19`，单文件 `lean`，并发 ≤2（跑前 `ps` 实测）。

| 构建 | RC | error | sorry-decl | warn | olean md5 |
|---|---|---|---|---|---|
| 基线（HEAD 源） | 0 | 0 | **4** | 4 | `ddf26a6b870c4f43ad1232fdbad40353` |
| 演示（仅 TFITSKC_p27 换 13 行体） | 0 | 0 | **3** | 3 | `69b094f2004a553968ce8377c08f1ec5` |

（基线 wall 7.81 s / user 14.14 s / max RSS 5.95 GB；演示 `logs/demo_tfitskc.time.log`。）

## 3. 解锁条件（建议派工口径）

1. **根**：`general_482_deformation_p21`（LA21:4218；HOL `CUXVZOZ.hl:3649`，640 行；
   docs 记其前置面 19 件 / ~2,253 Lean 行，见 `docs/priority-queue.md:3290`）。
   闭它 ⇒ `CUXVZOZ_p21`/`CJBDXXN_p21` 转标准三 ⇒ `JCYFMRP_p27` 的**唯一**缺口消失，
   `TFITSKCv1_p27` 的第一个缺口消失。
2. **TFITSKC 第二缺口**：`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（LA7:958；HOL
   `polar_fan.hl:188`，单条仿射引理，续362 判“可行先闭件”）。
3. 两缺口都闭后：`TFITSKCv1_p27` 本体（HOL `TFITSKC.hl:144-631`，~500 行）仍是独立大件；
   其完成后，`TFITSKC_p27` **直接落** `demo/TFITSKC_p27_route_demo.diff`（已实测 apply-check PASS）。
4. `JCYFMRP_p27` 落地时需要的 import 增补（均无环、均有已证孪生）：
   LA21（CUXVZOZ）、LA28（CHANGE_*/MMS_IMP_*）、LA31（ODXLSTCv2/SUC_MOD_NOT_EQ）、
   LA34（EQ_W_L_IN_BBS/BBS_IMP_CONVEX_LOCAL_FAN）+ 在本文件内 private 复制
   `AURSIPD`/`BB_RHO_NODE_IVS`/`DIST_EDGE_IN_BB_LE_2`（LA18/LA26 import LA27，禁 import）。

## 4. 交付清单

- `DELIVERY.md`（本文件）、`Evidence.md`
- `patch.diff` — **空（0 字节）**：见 §0/§3
- `demo/TFITSKC_p27_route_demo.diff` — 13 行体，`git apply --check` PASS，**NOT FOR LANDING**
  （搬债：axioms 含 `sorryAx`）
- `logs/` — 基线/演示编译、探针（3 份）、LA21 链探针、import 闭包、route 扫描、
  主仓零改动快照、空补丁 apply-check、时间/内存
