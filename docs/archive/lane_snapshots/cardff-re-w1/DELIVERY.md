# DELIVERY — 车道 `cardff-re-w1`（LA35 CARD_FF R-e 供出件：`hdiag` 从 `hsub` 供出，2026-10-31）

- 基线：`/tmp/LA35_stack33.lean`（14,862 行 / 5 根 sorry 原位）只读，本体字节未动
  （mtime/字节数复核一致）。
- 终态：`/tmp/LA35_stack33_re.lean`（**15,057 行** = 基线 + 195 行文末纯追加）。
- kit：`kit-stack33-cardff-re.diff`（10,246 字节，**单 hunk 文末追加
  `@@ -14860,3 +14860,198 @@`**）。镜像仓 apply 校验：
  `patch` 后 `cmp` 终态字节 **APPLY-ROUNDTRIP=IDENTICAL** ✓。
- 快照目录：`$S/cardff-re-w1/`（kit diff、`LA35_stack33_re_final.lean`、
  `probe_final.log`、`re_block.lean`、本 DELIVERY）。

## 0. 证明路线（一句话）

假设 `{v, w} ∈ E`，则对角 dart `(v, w)` 属于真 dart 层，`Dih2k` 的并集
恒等式（`∀ d ∈ darts, face 轨道 ∪ nodeMap '' face 轨道 = darts`）给出
二分：`(v, w) ∈ FF` **或** `(v, w) = nodeMap (v, u)`（`u = σ_v u` 前像）；
`hsub` 在见证 dart 处把对角中点 `mid = ½v + ½w` 置入开扇楔
`wedge 0 v b q`，而中点绕轴 `(0, v)` 的方位角恒等于端点 `w` 的方位角
（`azimMidShift_p35`：rayShift `c := 2, t := (-1)`，`2·mid − v = w`）：
A 支经 `azim_self` 得 `0 < azim 0 v w w = 0`，B 支经
`AZIM_CYCLE_EQ_SIGMA_FAN` 识别 `q = σ_v u = w` 得
`azim 0 v u w < azim 0 v u w`，两支严格夹逼自撞。双邻供出
`1 < ncard (EE_p3 v E)` 不取 `hEE2`，而来自 `ConvexLocalFan` 合取支
`azimInFan x E ≤ π`（`1 < ncard` 失败分支使 `azimInFan = 2π > π`）。

## 1. 件清单（6 件全 `private`，零 sorry/admit/native_decide，零 `open Classical`）

| # | 件 | 内容 |
|---|---|---|
| 1 | `nodeOfFan_apply_p35` | `hypermapOfFan` 的 `nodeMap` 在 dart 层 = `nFanPair`（`@` 显式钉 `fun a b => instDecidableEqProd a b`——AzimBridge 注记：hypermapOfFan 项禁止裸点投影/实例重合成） |
| 2 | `twoNbrOfDart_p35` | `ConvexLocalFan` 合取支 `azimInFan x E ≤ π` ⟹ dart 尾双邻（`rw [azimInFan, if_neg …]` + `2π ≤ π` linarith） |
| 3 | `wedgeUnpack_p35` | 一般 dart 的 `wedge_in_fan_gt` 开楔展开（`rw [wedgeInFanGt_p3, if_pos hc2]`） |
| 4 | `wedgeUnpackPair_p35` | pair-dart 无投影形式（两支主流程全部无投影、无 `show`-ascription） |
| 5 | `azimMidShift_p35` | 中点方位角 = 端点方位角：`azimSpec_exists` + `azim_eq_of_spec` + `azimSpec_rayShift_p35 (c := 2) (t := (-1:ℝ))` 显式钉定 |
| 6 | `diagNotEdge_p35` | **主件**：结论逐字 `({v, w} : Set V3) ∉ E`；前提 `{hfan : ConvexLocalFan V E FF, hv, hw, hwv, hsub}` ⊆ 冻结根 `CARD_FF_EQ_CARD_SLICE_FF_p35` 签名（`hedge/hHS/hfv/hfw` 未用）——直接可喂 EQ master 的 `hdiag` 槽 |

**EQ master 前提收缩达成**：`cardFF_EQ_main_p35` 的非根前提
`[hdiag, hEE2]` → `[hEE2]`（`diagNotEdge_p35 hfan hv hw hwv hsub` 供出）。
根陈述与两 master 一字未改（单 hunk 文末追加为证）。

## 2. 编译证据（`probe_final.log` = 终态字节 15,057 行直译）

- **EXIT=0 / 0 error**（grep `error` = 0）。
- warning 全部为 unused-variable / simp-arg / `<;>`-style lint 且**全部位于
  基线区域**（追加块 14863–15057 零 lint，grep 定位为零）。
- **5 处 `declaration uses 'sorry'` 位于 3082 / 6004 / 7847 / 7880 / 7905**，
  与基线逐位对应（根 sorry 零位移、零新增）。
- 追加块零 `set_option maxHeartbeats`（文件默认 5M 内完成）——无 profile 需求。
- `#print axioms`（同文件内 6 条，全名解析私有件成功）：

```
'_private.LA35_stack33_re.0.Kepler.Text.nodeOfFan_apply_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack33_re.0.Kepler.Text.twoNbrOfDart_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack33_re.0.Kepler.Text.wedgeUnpack_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack33_re.0.Kepler.Text.wedgeUnpackPair_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack33_re.0.Kepler.Text.azimMidShift_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack33_re.0.Kepler.Text.diagNotEdge_p35' depends on axioms: [propext, choice, Quot.sound]
```

  6/6 **标准三**，零 `sorryAx`。

- **sorry 计数：5（= 基线）**；kit 文本零 sorry。

## 3. 迭代史（4 轮探针修正 + 终态轮，5 轮全文件串行）

1. **P1**：FAN 字段路径错（`0 ∉ V` 是 `fan2 = .2.2.2.1`，`fan6 = .2.2.2.2.1`；
   首写各偏一位）；`nodeMap` 点投影触发 LA3 全局 `dartDecEq3`（Classical）与
   `instDecidableEqProd` 实例冲突 ⟹ `hmemU` 改 `@`-显式钉；`twoNbrOfDart`
   的 `{d}` 隐参被误按显式喂；`obtain` 消耗 `hLF`/`hdih` ⟹ `hLFre := ⟨…⟩` 重组。
2. **P2**：`nodeOfFan` 的收尾 `rfl` 多余（rw 自闭）删除；case A 首版
   （`(d := …)` 具名隐参 + `rw at h` 链）静默中止 ⟹ 重构为
   `wedgeUnpackPair_p35`（无投影等式）+ have-内 `rw` + 直接 obtain，
   消除整条 ascription/show 链。
3. **P3**：`hncu` 内 `rw [hpair.1] at hc` 方向反（目标已是 v 形 ⟹ `←`）；
   `hσ` 的 `.symm` 多余（`injEq` 已给出正确指向）。
4. **P4**：全绿（0 error / 5 sorry 位不变 / 6×标准三）。
5. **终态轮**：P4 同字节复跑显式捕获 **EXIT=0**（= `probe_final.log`）。

## 4. 纪律复核

- 主仓 `git status --short` 干净，**零写入**（本车道全部工作在 /tmp 与 $S）。
- 零 `lake` 子命令；未触 `lean/.lake/`、构建锁；LEAN_PATH 只读引用。
- 未触 `/tmp/la35split/`、`/tmp/LA35_stack33.lean` 本体（复验字节/时间戳）、
  `/tmp/LA35_stack34_w.lean`（并行车道 R-a 工作副本，未读写）。
- 探针串行单进程（`nice -n 19`，`lean -M 20000`，每轮 ~50–60s，共 5 轮
  全文件，无并行、无外部 kill）。
- 陈述冻结：两根（:7880 / :7905）、两 master（:14703 / :14779）一字未改。

## 5. 资源自报（系统口径 ×2）

- 工具调用 ≈32 / 110；**×2 自报 ≈64 / 110** — 限内。
- 墙钟 ≈0.9h / 2h；**×2 自报 ≈1.8h / 2h** — 限内（提前收尾）。
- 主因耗时 = 5 轮全文件探针（~5 min）+ 基件/仓库面研读与工具面定位。

## 6. 闸命令草案（车道未跑闸，按纪律）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_FF_EQ_CARD_SLICE_FF_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_SLICE_FF_LE_3_p35
```

## 7. 下一车道接手点

1. **R-a**（hEE2 供出，cardff5-w1 并行中）：双根闭合 = R-a + 本件
   （EQ：`diagNotEdge_p35` 供 `hdiag` 槽后 master 组装仅剩 `hEE2`；
   LE3：master 组装仅剩 `hEE2`）。
2. `twoNbrOfDart_p35` 展示了「ConvexLocalFan 合取支 `azimInFan ≤ π` ⟹
   dart 尾双邻」的无 hEE2 路线——若 R-a 完成后想给 LF 增补 2-正则性，
   该件可作逐 dart 引理复用。
3. `nodeOfFan_apply_p35` 与 `hypermapOfFan_edge_apply_p35` 构成 e/n 两映射
   的 dart 层作用对；`fFanPair`（faceMap）版本仍未banked，如后续需要
   face-orbit 逐点作用可按同法补。
