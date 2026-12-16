# DELIVERY — `ox-mtaylor-mono-glue-pilot-w1`

> 车道 2026-12-04（编排者按用户「好」派发）。对象：**只打 `nliOx3q1h_n1_i30` 单盒**，
> 把 HOL `M_verifier` 的证书树语义（`Result_pass` / `Result_pass_mono` /
> `Result_mono` / `Result_glue` / `Result_ref`）最小化移植到 Lean，并用
> `m_taylor_interval`（仿射 + Hessian 界）+ mono/glue 树证 `F > 0`。
> 工作目录 `/tmp/ox-mtaylor-mono-glue-pilot-w1/`；base HEAD 车道起 `ddaba196b`、
> 交付时 `8fe3332f8`（纯新增 diff，两者都适用）。
> 陈述**逐字节未改**；主仓 **tracked 零改动**（`git status` 只剩车道前既有的 3 个 ` M docs/...`）。

## §0 判词：**CONDITIONAL**

1. **树层移植完成、真证、标准三**：`MTree.checkTree_sound`
   （`pass`/`mono`/`glue`/`ref` 四类节点全部实现并接到已落地的叶子引理），
   `#print axioms` = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。
2. **单盒实例的"小盒端"闭合**：`n1i30TinyBox_pos`
   = `∀ x ∈ Btiny, 0 < Fn1 x`，`Btiny` 是全局最小角点
   `(2.52, 2, 2, 2.6508, 2, 2)` 邻域、宽 `2h = 2^-13` 的盒；
   树 = `1 ref + 1 glue + 6 mono + 1 pass`（10 节点、1 叶盒），
   全树数据检查 `tinyTreeCheck : treeN1.checkTree b0Box = true` 一条内核判定；
   端到端定理**标准三**（7 个 `ValidA` 是可信数据通道假设，见 §5）。
3. **陈述宽度的"大盒端"是负结果（内核级）**：k=4 深角点盒上
   `dSlackOk = false` 且 **六个** `checkCollapse = false`（7 条内核判定），
   与 pit 的 exact-kit 实测（slack `-2.861`、`max|e| = 97.1`、`dPB ≈ [-23.4,+23.3]`）一致。
4. **卡点已钉死并量化**：不是叶数、不是树逻辑，而是
   `m_taylor_interval` 的**一阶/二阶通道宽度**——mono `y2` 在陈述盒上
   完美通道的余量是 `+0.0616`（仅 1.6×），kit 通道给 `≈ -22`（**≈170×** 膨胀）；
   外加 `Δ`/`sqrt` 守卫在全盒上直接构造失败。
   最小补件 = **二阶 centered/affine 通道**（数据层）；补上后 `y2,y3,y5,y6`
   四个 mono 可在**陈述全宽**通过，`y1`,`y4` 各需 2–8 段 glue，**叶数 ≤ 16**。

## §1 交付物（2 个新文件，681 行，零删除）

| # | path | 行 | 内容 |
|---|---|---:|---|
| 1 | `lean/Kepler/Text/TaylorCert/MTree.lean` | 339 | `MTree`（`pass`/`mono`/`glue`/`ref`）+ `checkTree` + `dataList` + `monoCheck`/`midOk` + `toHOL2`/`jetEqN_toJet`/`width_le` + **`checkTree_sound`** |
| 2 | `lean/Kepler/Text/TaylorCert/MTreeN1i30.lean` | 342 | `Fn1` + 8 个盒/`AffineData`（exact-kit 根 jet）+ 实例树 + 11 条内核数据检查 + **`n1i30TinyBox_pos`** + 7 条内核负控 + axioms |

`patch.diff`（`a/lean/... b/lean/...`，2 个 new-file diff）在 base HEAD 上
`git apply --check` **PASS**（`logs/patch_check.log`）。

## §2 `#print axioms`（原文；编排者请亲跑复核）

```
'Kepler.Text.TaylorCert.n1i30TinyBox_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorCert.tinyTreeCheck' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyPassCheck' depends on axioms: [propext]
'Kepler.Text.TaylorCert.tinyMono0' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono1' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono2' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono3' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono4' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono5' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.tinyMono0WrongSide' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4ValueFail' depends on axioms: [propext]
'Kepler.Text.TaylorCert.kk4Mono0' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4Mono1' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4Mono2' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4Mono3' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4Mono4' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4Mono5' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorCert.kk4ChainFails' depends on axioms: [propext, Quot.sound]
```

**零 `sorryAx`、零 `native_decide`、零新增 `axiom`**（`logs/MTreeN1i30.out`）。

## §3 树节点统计（实例）

| 节点 | 数 | 说明 |
|---|---:|---|
| `ref` | 1 | `Result_pass_ref` 子盒复用（`Box.le`） |
| `glue` | 1 | `Result_glue`（`convex_flag=false`）；实例里用**退化分割**（`mid = lo = hi`，两半都等于点盒，同一子树共享）——真实走 glue 规则、不增数据 |
| `mono` | 6 | `y1↓ y2↓ y3↓ y5↓ y6↓ y4↑`（`Result_mono`，`decr_flag` 语义见 CARD §2） |
| `pass` | 2（同一项，1 个叶盒） | `Result_pass` = `tmCheckA`（`m_taylor_interval` 点盒 + `f_lo>0`） |
| **合计** | **10 节点 / 1 叶盒** | 远低于 `≤128 节点 / ≤64 叶` 预算 |
| `dataList` | 8 项 | `ValidA` 义务数（`b6` 重复 2 次） |

非退化 glue（两半各自 6-mono 链）需要再 7 个盒的 kit 数据；**未做**，因为
k=4 实测已证明两半的 mono 数据都不成立（做了也是负结果）。

## §4 编译（Lean 4.32.2，`.lake` 池，单文件岛）

| 文件 | wall | peak RSS | rc |
|---|---:|---:|---:|
| `MTree.lean` | 4.49 s | 5.60 GB | 0 |
| `MTreeN1i30.lean` | 5.31 s | 5.69 GB | 0 |

护兰实测：`pgrep -x lean` = 2（LP 两条车道，未动）、`pressure` = 1、
本叶 RSS 5.7 GB ⇒ 总 ≈ 17 GB ≤ 24 GB。`lake build` / `auto_gate.sh` / 地图仪器**未跑**。
`MTree.olean` 曾**临时**装入池（`lean -o` 生成后 cp 入 `.lake/.../MTree.olean`，
编译完立即 `rm`），已核对删除（Evidence §4）。

## §5 缺口（精确，按可执行性排序）

1. **二阶 centered/affine 通道**（数据层，无库改动）：kit 的 `dMul` 交叉项把
   `H` 行撑到 `~10^2×`；mono `y2` 需要 `Σ_k w_k|H_2k| < 0.1928`，真值 `0.131`、
   kit（k=4）`22.2`。补件后 `y2,y3,y5,y6` 在陈述全宽可过（余量 `+0.0616`）。
2. **`Δ`/`sqrt` 守卫**：全盒 `Δ` 的盒包络跨 0（本车道实测 guard fail）⇒
   宽盒上 DAG 连构造都不成。补件：`Δ` 的正性证书（affine 形或 centered 形）。
3. **`y1`,`y4` 的分段**：两者真梯度变号（`g1∈[-0.118,0.224]`、`g4∈[-0.117,0.115]`）；
   完美通道下也须各 2–8 段 glue + 二段 mono（叶数 ≤ 16）。
4. **`ValidA` 桥（`F` 的恒等）**：数据来自 π/4 移位的 tight DAG；`= 陈述 F` 还差
   9 处 `atan t = -π/4 + atan((t+1)/(1-t))` + `atn2`/`sqrt`/`lmfun` 展开桥
   （`ox-xspace-bridge-pilot-w1` 的 `xOxF_sq` 覆盖其中一半）。本车道的 7 个
   `ValidA` 是**真命题假设**（恒等式成立），但未在 Lean 内接线。
5. **convex glue（`convex_flag=true`）**未实现：镜像形式（`F` 凹 + 两面正）可由
   HOL `M_CELL_CONVEX_PASS_LEMMA` 施于 `-F` 得到；`n1_i30` 的 `H44 > 0`（凸）用不上。

## §6 与任务判据对照

| 判据 | 状态 |
|---|---|
| **GO**（`n1_i30` 单盒闭合、≤64 叶、标准三零 sorry） | **未达**：陈述宽盒的数据通道不可证（内核负控 7 条） |
| **CONDITIONAL**（树能闭合但某节点类型部分实现 / 给缺口与最小补件） | **本判词**：树全部实现且真证；实例在小盒闭合、宽盒被通道宽度挡住；补件 = §5.1+§5.2+§5.3 |
| NO-GO | 不适用：不是数学、也不是树逻辑，是**当前表示**的通道宽度（限定适用域） |
| BLOCKED | 不适用：HOL 节点语义在 Lean 无缺关键引理（缺的是数据层紧化） |

## §7 复现

```
cd lean
# (1) 展板 olean（岛）
nice -n 19 lake env lean -o /tmp/isle/Kepler/Text/TaylorCert/MTree.olean Kepler/Text/TaylorCert/MTree.lean
# (2) 实例（需要 MTree.olean 可解析；本车道临时装池后已删除）
nice -n 19 lake env lean Kepler/Text/TaylorCert/MTreeN1i30.lean
# 数据/测量
python3 probe/emit_mtree.py       # 8 个盒的根 jet + dPB 表
python3 probe/width_sweep.py      # mono 的宽度阈值
python3 probe/perfect_lanes.py    # 完美通道可行性 + 全盒 guard
python3 probe/adprobe.py hess     # 真值 g/H 范围
```

## §8 纪律核对

- 新文件只在 `/tmp/ox-mtaylor-mono-glue-pilot-w1/`；主仓 tracked 零改动；`git status` 已核。
- 零新 `axiom`/`sorry`/`admit`/`native_decide`；陈述/定义零改动。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；单文件岛 + 3 槽信号量口径（本车道只用 1 个 lean）。
- 未设 agent 超时；未动 certtm / D 层 / 585 基座 / 任何已落地 checker。
- 池临时写入仅 1 个新 olean，编译完已删（§4）。
