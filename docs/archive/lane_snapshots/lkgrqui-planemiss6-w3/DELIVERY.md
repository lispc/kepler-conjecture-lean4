# lkgrqui-planemiss6-w3 DELIVERY（LA35 (A) 缠绕提升 · pmPlaneCrowding_p35）

日期：2026-10-28。车道：lkgrqui-planemiss6-w3。结论：**未闭**（M0 未减，
sorry 账维持 5），按硬上限（工具调用 ~55 / 墙钟 2h10m，达 2h 铁律即停）交付现状。

## 1. 已交付（本目录 + /tmp/pm6w3/）
- `kit-planemiss6-kit.lean`：planemiss6 kit（插入点：基线 /tmp/LA35_stack17_pm5.lean
  行 3369 之后、`pmTwoFaceCone_p35` 之前；全部 private `_p35` 新名、零 sorry、
  无 open Classical / native_decide）。
  **7 个已闭件（第 7/9 轮探针逐一编译通过）**：
  1. `pmSuccMod_p35`：`(a+1)%k = (a%k+1)%k`。
  2. `pmModSuccPred_p35`：`(m+1+(k-1))%k = m%k`。
  3. `pmDetCyc_p35`：混合积循环不变式（`triple_product_permutation`）。
  4. `pmConeMem_p35`：非负平面坐标 ⟹ `affGe {0} {b,c}` 锥成员（`Affsign.of_triple`）。
  5. `pmSelfCone_p35`：自身镖锥成员。
  6. `pmAlphaGe_p35`：**α-条件**——镖(j+1) 半空间 + `0 < (b×c)⬝ᵥe` ⟹ 平面点
     `y = α•b + β•c` 的 b-系数 `0 ≤ α`。
  7. `pmBetaGe_p35`：**β-条件**——镖(j+k−1) 半空间 + `0 < (b×c)⬝ᵥd` ⟹ c-系数 `0 ≤ β`。
- `probe1-last-compile.out`：最后一次探针编译输出（13 个错误，全部集中在
  `pmFork2Kill_p35` 的残差簿记尾部，见 §3）。
- `PLAN.md`：定尺更新 + 残支精确卡点。
- `gate-draft.sh`：闸命令草案（**未跑**，遵守闸纪律）。

## 2. 主路线判定（pm6 重推，含 pm5 缺失的 PLAN.md 结论）
- **不分支**：`θ_j < π` 与 `θ_j = π` 统一。关键引理链（全部新证/已闭）：
  平面点方位 ∈ {0, π}（`azimPlanePlace_p35`+A1/A2）；三明治 `ψ(y) ≤ θ_j`；
  若 `d ∉ P`（θ<π）则 **β-条件**、若 `e := vv(j+2) ∉ P` 则 **α-条件**
  （镖(j+1)/镖(j+k−1) 半空间 + 严格 sin 桥 `cross_dot_fully_surrounded_fan`）。
  α∧β ⟹ `u, w ∈ affGe {0} {b,c}`；`fan7` 锥不交（非相邻镖锥交仅 {0}）⟹
  u、w 各自落在自身镖锥 ⟹ 残差只余 {b,c,d} 的_share-vertex 情形，
  由 `scsDiag` 非相邻 + d∉P + w=d 系数迁移逐一致死 = **Fork-2 死**。
- Fork-2 死 ⟹ 下行只剩：e ∈ P 的前向链（→ 全共面或链断）与 θ=π 分叉；
  全共面时 θ_j = π 强制，进入平面终局（squeeze @ 公共邻点，k=4 用
  m/m′ 二选一、k=5 用 ncard≤1、k=6 用计数直接给边弦 ≤ 2h0）。
- **定量核心已闭**：`pmDiag2Squeeze_p35`（高度 ≥ 38/25、反侧 ⟹ dist ≥ 3.04 > cstab）
  即喂即赢；公共邻点 m 处 u、w 反侧由 fan7 锥射线交 + 非 DL（fan6）给出。

## 3. 残支精确卡点（下一车道输入）
全部位于 `pmFork2Kill_p35`（fork2 尾段残差簿记，**约 30 行可清**）：
1. `hf7` 的并集成员写法：`Set.mem_union_left` 的 t 是**位置参数**，
   改 `Set.mem_union_left {s | ∃ v ∈ Set.range vv, s = {v}} hEj`（去掉 `(t := …)`）。
2. `hsuccpred`（若保留）中 hres 的 omega 链过深且编译慢（>20 分钟挂起即在此段）：
   建议改为 `Nat.add_sub_assoc (show (1:ℕ) ≤ s.k by omega) m` 先把
   `(m + s.k - 1)` 归一为 `m + (s.k - 1)` 再 `Nat.add_mod`；或整段弃用
   （hw3/hu3 分支已改为内联 `heq/heq2/hwd(hup)` 传输，见 kit.lean 尾段）。
3. hw3/hu3 内联传输块：`vvModPred_p35 hk0 heq` 输出 `q % s.k % s.k = …` 后
   需补一行 `rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hk0)] at heq` 归一，再
   `rw [Nat.add_sub_assoc (show (1:ℕ) ≤ s.k by omega) j] at heq` 得
   `q % s.k = (j + s.k - 1) % s.k`。
4. `hdisj` 调用点的锥成员需换元成 `vv (q % s.k)`-形（`by rw [hq]; exact hwCone`，
   已写入 kit，待编译确认）。
清完 1–4 后 Fork-2 即闭；随后把 `pmPlaneCrowding_p35` 本体（陈述冻结逐字）
按 rcases `e ∉ P ⟹ exact pmFork2Kill …` + `sorry`（余根）重组——**重组需把
pmPlaneCrowding/sectorTriPlaneMiss 两块后移至 A2 之后**（kit 依赖 azimPlanePlace），
sorry 数维持 5（本根 1 + 其余 4 不动）。

## 4. 尚未做的交付项（因硬上限）
- `kit-planemiss6-incremental.diff`：**未生成**（全文件未合成、未 exit 0）。
  下一车道在 Fork-2 清零后按 v5 流程合成（规范化
  `--- a/lean/Kepler/Text/LocalAuto35.lean`，apply-check/roundtrip/reverse-check）。
- `#print axioms` 实测、TECOXBMv2_p35 升标准三：**未测**（依赖闭合）。

## 5. 纪律账
主仓 tracked 零改动（git status 仅 A2 的 untracked A2QITNPEAGlue.lean ✓）；
无 lake 子命令；未触 lean/.lake 与构建锁；探针走 LEAN_PATH 单进程串行
（/tmp/pm6w3/probe1.lean 共 11 轮）；草案零 sorry。
