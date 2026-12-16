# W22d-ii DELIVERY — `LocalAuto7W22dJ.lean`

- 车道：`w22d-ii`；工作区 `/tmp/w22d-ii/`；产物 `~/c17_backup/lane_snapshots/w22d-ii/`。
- 基线：工单 `e093f822`；交单时主仓 HEAD 已因**他车道**提交前移到 `e49d8c55`
  （`git apply --check` 在该 HEAD 上复验 PASS）。
- **主仓 tracked 零改动**（本文件为新增未跟踪件；他车道的 `TameLp.lean` 1 行可见性
  改动与 `docs/priority-queue.md`、`TameSpine/*` 改动**非本车道**，未触碰）。

## 1. 交付件

| 件 | 行 | 公开 | 内容 |
|---|---|---|---|
| `p22dJ_wedgeSubsetWedgeGe` | 44–47 | private | `WEDGE_SUBSET_WEDGE_GE` 本地内联（PA18:8172 证明体逐字，禁 import） |
| `p22dJ_vPrime_subset_wedgeInFanGe` | 55–159 | 是 | 六步 4–6 闭包链：`vPrime_p3 V FF ⊆ wedgeInFanGe x (ePrime_p3 E FF)` |
| `p22dJ_convexLocalFan` | 167–199 | 是 | **目标**：`ConvexLocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF` |
| `p22dJ_convexLocalFan_p2` | 203–210 | 是 | W21 `hL` 槽的 p2 词面别名 |

文件 **220 行**（≤220 上限）；无 `axiom`/`sorry`/`admit`/`native_decide`（全文仅注释里出现这些词）。

## 2. 机器证据

```
RC=0   ERRORS=0   WARNINGS=0
#print axioms p22dJ_vPrime_subset_wedgeInFanGe = [propext, choice, Quot.sound]
#print axioms p22dJ_convexLocalFan             = [propext, choice, Quot.sound]
#print axioms p22dJ_convexLocalFan_p2          = [propext, choice, Quot.sound]
```

- 编译命令（工单原样，`-o` 到 /tmp；从主仓 `lean/` 跑，源文件是新增未跟踪件）：
  `cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" && nice -n 19 lake env lean -o /tmp/w22d-ii/Kepler/Text/LocalAuto7W22dJ.olean Kepler/Text/LocalAuto7W22dJ.lean`
- 补记：`lean` 拒绝 root 外源文件（`input file ... must be contained in root directory`），
  故必须把源放在主仓树内（新增未跟踪）编译；`--root=/tmp/w22d-ii` 可绕过但要显式加。
- 日志：`logs/compile_final.log`（终验）；`logs/compile_repo.log`（同 RC）。
- `git apply --check patch.diff`：**PASS**（在 `e093f822` 工作树与 `e49d8c55` 各验一次）。
- patch：`patch.diff`，`new file mode 100644`，`a/lean/Kepler/Text/LocalAuto7W22dJ.lean`，220 insertions。

## 3. 路线（与侦察报告的差异，均有机器根据）

1. **合取 1**：`p22c2_f_surr_localization_cond_noHcard` 第一合取直投；`hno` 由
   `p22c2_noSlot_slice` 就地供给（不需外部槽）。
2. **合取 2a**：`azimInFan`（LA1）`= azimInFan_p3`（`azimInFan_eq_azimInFan_p3`，吃
   `hfan'` + `{y.1,y.2} ∈ ePrime`）`= azimDart`（`p22c_azimDart_eq_azimInFan` 反向）
   `= azimDart V E y`（noHcard 第 3 合取）`≤ π`（`hfs`）。**未用** `p22d_slice_azimDart_lt_pi`
   （带 `hcard` 槽）。
3. **合取 2b（与 aq4-fin 侦察 §2 的路线不同，更短）**：E 侧闭包链给
   `z ∈ wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2)`，再用
   `azimInFan x E = azimInFan x (ePrime)`（noHcard 第 3 合取 + 双重 `_p3` 桥）把
   `azim … (σ_E)` 换成 `azim … (σ_{ePrime})`，最后 `by_cases` 按 `wedgeInFanGe` 的
   `1 < (ee x.1 ePrime).ncard` 分支：正支换名，负支 `univ`。
   ⇒ **noHcard 第 4/5 合取（wedgeGt/wedgeGe_p2 等式）与 `_p2` 层完全不用**；
   也不需要 `1 < (ee x.1 ePrime).ncard` 的独立证明件（分支内取假设）。
   侦察报告设想的 3 行 `ext` `_p2` 桥因此不存在。
4. 闭扇步：`p22dJ_wedgeSubsetWedgeGe` + `hclosed` + `closure_minimal`
   （HOL `CLOSURE_MINIMAL_EQ` 的消费形，`p22d_closureMinimalEq` 不需要）。

## 4. 槽与接线

- `hclosed : ∀ u0 u1 u2 u3, ¬Collinear3 u0 u1 u2 → ¬Collinear3 u0 u1 u3 → IsClosed (wedgeGe u0 u1 u2 u3)`
  —— 唯一消费点是 `p22dJ_convexLocalFan` 的 `p22dJ_vPrime_subset_wedgeInFanGe` 调用。
  W22d-i 落地后**下游调用者直接传该件即可，本文件不需要改一行**（不是留 `sorry` 的洞，
  是显式参数）。路线实况（`docs/priority-queue.md` 续709 ②）：W22d-i 走
  `IsClosed (affGe {u0,u1} {u2,u3})`（`yk10_isClosed_affGe22`，现工作树已 `private`→`theorem`）
  + `wedge ⊆ affGe22` + `affGe22 ⊆ wedgeGe` 收 `IsClosed wedgeGe`，与本槽形一致。
  **备选**（若 W22d-i 只交 affGe 形）：把 `hcl`（本文件 114–117 行）换成
  `yk10_closure_wedge_subset_wedgeGe 0 x.1 x.2 (σ) hnc2 hncσ (hπ)`——需要 TameLp §9l.1
  的 `yk10_affGt_subset_affGe` / `yk10_affGe22_subset_wedgeGe` / `wedge_eq_affGt`
  一并转公开（当前 private），并额外需要 `hπ : azim … < π`（`hfs` 可得）。
- `hsimple : H2.Simple` —— 只进 `p22c2_f_surr_localization_cond_noHcard`（合取 1）。
- 其他前件与 noHcard 逐字同形：`hfan h1 hx hFF h2 hfs`（`H1 : IsHypOn_p10 0 V E H1`）。

## 5. 两个技术坑（机器实测，供后续车道复用）

1. **实例标签不是 defeq**：`Hypermap (V3 × V3)` 的点投影在本文件合成到 `dartDecEq3`（LA3
   全局实例），而 `hypermapOfFan` 烤定 `instDecidableEqProd`；两者**不可互换**（报错
   "synthesized type class instance is not definitionally equal ..."）。⇒ `darts`/`face`/
   `faceSet` 全部 `@`-显式钉 `instDecidableEqProd`，`hypermapOfFanTl` 侧钉 `dartDecEq2`，
   两标签间的 `faceSet` 桥用 `unfold Hypermap.faceSet; rw [dartsTl_eq, faceMapTl_eq]`
   （`rfl` 级字段相等）。
2. **`h1.1.symm ▸ hx` 的目标型**：`↑H1.darts` 作为 Set 与 `H1.darts`（Finset）在
   `▸` 里不互通——必须先 `have hxH1 : x ∈ (↑H1.darts : Set _) := h1.1.symm ▸ hx` 再传，
   直接内联进 `p22c2_face_subset_darts H1 (h1.1.symm ▸ hx)` 会报
   "invalid ▸ notation, expected result type of cast is x ∈ H1.darts"。

## 6. UNRESOLVED / 交班

- `hclosed` 的供给时点取决于 W22d-i（本车道只交槽，未证 `IsClosed wedgeGe`）。
- 未落 `p22dJ_convexLocalFan` 的 `hsimple` 供给（loc-simple 车道）；本文件不证 `H2.Simple`。
- 他车道工作树改动（`TameLp.lean` 可见性翻转、`docs/priority-queue.md`、`TameSpine/*`）
  在交单时未提交，`patch.diff` 只含本车道 1 个新文件，编排者可独立应用。
