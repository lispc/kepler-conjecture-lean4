# DELIVERY — quad4t3-w1（`empty_4T3` 4T3 支 — **PARTIAL + BLOCKED 判词**，LA22；OCBICBY_p22 的 4T3 支）

车道：`quad4t3-w1`（lean 车道）。基线 HEAD：`03f862ea`（2026-11-14 接手时；
LA22 未动）。

## 0. 判词

**PARTIAL（已证引理照常交付）+ BLOCKED**：4T3 支**无法在本车道纪律内闭环**——
HOL 原版的终杀件 `quad_4680581274_derived` 与 enclosed 恒等式 `vv_enclosed4`
在当前树中全部是 `sorry`（LP 债集群 + external-anchor 桩集群，逐条清单见 §3），
消费它们会让探针出现 `sorryAx`，违反车道硬纪律（探针恰 `[propext,
Classical.choice, Quot.sound]`）。按 AGENTS §7「止损比硬凑好」与 §2「上游是
假桩时判 BLOCKED 并报告，不许绕着假桩凑证」交付本判词 + 两块**已真证、探针
干净**的半成品（`emptykit_apos_4T3` / `emptykit_azim_4T3_pre`），把 4T3 支
的全部几何工作量（周期坍缩、槽位归约、hinj/hsep、两条对角线 `< 4` 的
delta 杀、短对角 split）落地并验证，留给收口方的只剩纯数值不等式一环。

**对账本的勘误（重要）**：`emptykit-3` wave2 DELIVERY §3.1 与 t4crux-w1
情报称「quad 其余件 ineq 侧已无阻塞，4T2/4T3 = `9563139965 d/e/f` +
`ineq_5691615370_asym` 同款」。**该结论对 4T3 不成立**。HOL 原文逐行核对：
`empty_4T3`（terminal.hl:3943-4128）的终杀是 `:4111
MP_TAC (UNDISCH quad_4680581274_derived)`，其输入由 `:4037 vv_enclosed4`
enclosed 恒等式（relabel `:4051-4095`）供给——**不是** 9563139965 家族。
9563139965 家族覆盖的是「对角钉死在 3」的 quad（4T2），而 scs_4T3 的两条
对角线只在 `[cstab, 6]`，自由对角必须靠 4680581274 专用 quad 不等式 +
enclosed 几何约束耦合，单三角不等式无法诚实覆盖（对角自由至 4 且两三角
共享对角）。

## 1. 本次交付的两件（均 `#print axioms` = 恰标准三，零 sorryAx）

1. `emptykit_apos_4T3`（private）— `terminal_quad_lemma` 第一合取支
   （`a`-正性）：16 格 off-diagonal 下 funlist 取值 `2` 或 `cstab`。
   HOL 出处：`empty_4T3` digression（terminal.hl:3957-3961）。
2. `emptykit_azim_4T3_pre`（private）— azim-sum **完整归约件**：除
   `hnum` 外与 `terminal_quad_lemma` 的 `h2` 同签名（**不取**
   `main_nonlinear_terminal_v11`——数值不等式外部化后内部不消费任何
   注册表不等式，收口件 `emptykit_azim_4T3` 自带 `h` 供 quad 银行）。
   假设 `hnum : ∀ i < 2, 0.513 ≤ tau3 (vv i) (vv (i+1)) (vv (i+2)) +
   tau3 (vv (i+2)) (vv (i+3)) (vv i)`，结论是 `h2` 的 azim 下界
   `0.513 ≤ azimsum - (π + sol0) * (4 - 2)`。内部完成（HOL
   terminal.hl:3965-4035 对应的全部已证步骤）：
   - 周期坍缩 `vv 4/5/6 = vv 0/1/2`（`hper`）；
   - 六对 `funlistV39` 槽界 `norm_num [funlistV39, psort, assocdV39]`：
     **钉死** `d01 = cstab`、`d03 = d12 = d23 = 2`（两侧界重合，
     `le_antisymm`），对角 `cstab ≤ d02` / `cstab ≤ d13`；
   - `emptykit_hinj4` / `emptykit_hsep4`（ocbicby-w3 套件，LA22:3032/:3043）
     + mod-reduce 16 格 `interval_cases`；
   - 四边 `< 4`（直接由钉死值）；**两条对角线 `< 4`**：反设 `4 ≤ d` 后用
     `delta_4680581274`（LA38:3020，已证）+ `DELTA_Y_POS_4POINTS`
     （LA38:1358，已证）实例 `(vv 3)(vv 1)(vv 0)(vv 2)` /
     `(vv 2)(vv 0)(vv 1)(vv 3)` 打出 `deltaY … < 0` 矛盾（HOL
     `PROOF_BY_CONTR_TAC` + `DELTA_Y_POS_4POINTS`，terminal.hl:4001-4029；
     实例序与 HOL `:4010`/`:4025` 的逐槽等式逐字对应，y5/y6 槽无需对称引理）；
   - `vv_quad_split_short`（LA38:2967，已证）取 `⟨i, hi2, hdiag, hspl⟩`，
     `rw` 坍缩后 `exact hnum i hi2` 收口。

**留给收口方的一环**（HOL terminal.hl:4036-4127）：对 split 的 `i` 分枝
（`i = 0`：relabel `(v1,v2,v3,v4) = (vv 3,vv 0,vv 2,vv 1)`；`i = 1`：
`(vv 2,vv 1,vv 3,vv 0)`），`tau3_taum_40` 换 taum、`tau3_sym` 对齐、
`vv_enclosed4` 供 `enclosed y.. = dist (vv (i+1)) (vv (i+3))` 与
`y4 ≤ y0`（后者来自 split 的对角比较 `hdiag`）、`DELTA_Y_POS_4POINTS` 供
三个 delta 事实，最后 `quad_4680581274_derived` 得
`0.513 < tauqP38 y..`（桩体换成真身后即 `taum` 二元组）。

## 2. 4T3 支装配骨架（BLOCKED 解除后照此收口，约 60-90 行）

```lean
private theorem emptykit_azim_4T3 (h : main_nonlinear_terminal_v11) :
    ∀ vv : ℕ → V3, Set.range vv ⊆ ballAnnulus → Periodic vv 4 →
      (∀ i j : ℕ,
        funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j
            ≤ dist (vv i) (vv j) ∧
          dist (vv i) (vv j) ≤
            funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4 i j) →
      ConvexLocalFan (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
        (Set.range fun i => (vv i, vv (i + 1))) →
      0.513 ≤ (azimsum…) - (Real.pi + sol0) * (4 - 2) := by
  intro vv hsub hper hdij hcf
  -- 复用本交付件：pre 的证明体已把目标归约到 hnum；本件 = pre + hnum 的
  -- 两根（pre 不取 h，本件的 h 仅供 quad 银行）：
  apply emptykit_azim_4T3_pre _ _ _ _
  rcases hsplit with ⟨i, hi2, hdiag, hspl⟩  -- hsplit 由 pre 内部重做，或外提
  rcases hi2 with hi2 | hi2  -- i < 2 ⇒ i = 0 ∨ i = 1
  · -- i = 0：relabel (vv 3, vv 0, vv 2, vv 1)，quad_4680581274_derived
    ...
  · -- i = 1：relabel (vv 2, vv 1, vv 3, vv 0)
    ...

theorem empty_4T3 (h : main_nonlinear_terminal_v11) (vv : ℕ → V3)
    (hB : BBsV39 scs4T3 vv) : 0 ≤ taustarV39 scs4T3 vv := by
  unfold scs4T3 at hB ⊢
  exact terminal_quad_lemma 0.513 _ _ emptykit_apos_4T3 (emptykit_azim_4T3 h) vv hB

theorem OCBICBY_4T3_p22 (h : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs4T3} ∅ := by
  rw [scs_arrow_sing_empty_p22]
  ext vv
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨⟨⟨hbb, _, hneg⟩, _⟩, _, _, _, _, _⟩ := hv
  exact (not_le.mpr hneg) (empty_4T3 h _ hbb)
```

（`OCBICBY_4T3_p22` 放在 `scs_arrow_sing_empty_p22`（LA22:5701 区）之后、
`OCBICBY_p22` 之前；`empty_4T3` 放本块 `emptykit_azim_4T3` 之后。）

## 3. BLOCKED 依赖清单（逐条核对于 HEAD 03f862ea，全部 `sorry` 或桩体）

| 件 | 位置 | 状态 | 类别 |
|---|---|---|---|
| `quad_4680581274_derived` | LA38:3708-3719 | `sorry` | LP 债（54 nli* 同列） |
| `quad_4680581274_y` | LA38:3680-3689 | `sorry` | LP 债；陈述过 `tauqP38` 桩 |
| `quad_4680581274_a` | LA38:3662-3676 | `sorry` | LP 债；过 `taumXP38` 桩 |
| `quad_4680581274_delta_issue` | LA38:3645-3658 | `sorry` | LP 债 |
| `taum_x_sym` | LA38:3693-3695 | `sorry` | `taum_x` 体未移植 |
| `taud_x_taum_x` | LA38:3698-3704 | `sorry` | LP 债 |
| `vv_enclosed4` | LA38:2709-2725 | `sorry` | enclosed 集群 |
| `enclosed_sym` / `enclosed_sym2` | LA38:2729-2733 / :2736-2741 | `sorry` | enclosed 集群 |
| `enclosed4_lemma` | LA38:2689-2696 | `sorry` | `vv_enclosed4` 上游 |
| `IN_V_IMP_AZIM_LESS_PI_ALT` | LA38:2701-2706 | `sorry` | `vv_enclosed4` 上游 |
| `enclosedP38` / `taumXP38` 桩 | LA38:167 / :182 | `:= sorry` 桩 | EXTERNAL-ANCHOR |
| `tauqP38` 桩 | IneqClosureDefs:208 | `:= sorry` 桩 | EXTERNAL-ANCHOR |

旁证：`mainEstimate_4680581274_delta_top_issue` 与
`mainEstimate_4680581274_delta_issue_cayleytr0` 已有 Interval shard
（`Kepler/Interval/Cases/C4680581274*.lean`，即注册表不等式本身有 native_decide
分片背书）；但 **wrapper 银行（上表前 6 行）与 enclosed 集群（后 5 行）无人
施工**。HOL wrapper 证明走 `Optimize.X_OF_Y/STYLIZE/WRAPUP` 自动化管线
（terminal.hl:3673-3708、:3828-3851、:3871-3882），手搬等于重放 LP，属 AGENTS
§4 挂起项；registry 侧六个 ID（"4680581274 delta top issue"、"delta
issue-cayleyR/cayleytr/cayleytr0"、"2x"、"1x"）均可经 `h : main_nonlinear_terminal_v11`
干净消费（本车道已核实 ID 全在 `mainNonlinearTerminalV11Ids_t11`，LA1:1903-2016）。

## 4. 验证（logs/ 均本车道亲跑；error 计数与 axioms 双检）

- 直编：`LEAN_PATH=<全绝对池> nice -n 19 lean LocalAuto22.lean`（/tmp 中性直编，
  岛协议，单进程；guard_wait 前置）→ **RC=0、error 0**
  （`logs/build1.log`/`build2.log` 两轮同结果；本块行域 **零 warning**）。
- 探针：`logs/probe.lean` = 工作文件尾追加两行 `#print axioms` → RC=0、error 0，
  原文（`logs/probe.log` 尾两行）：
  ```
  '_private.logs.probe.0.Kepler.Text.emptykit_apos_4T3' depends on axioms: [propext, Classical.choice, Quot.sound]
  '_private.logs.probe.0.Kepler.Text.emptykit_azim_4T3_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- patch：`git apply --check` @ HEAD `03f862ea` → **PASS**（本车道实测，
  `git apply` 后与被交付文件逐字节同）。
- 主仓 tracked 零改动；未向 `.lake` 写任何 olean。
- 纯新增、零删除 ⇒ LA22 既有 sorry 集合不变，根面 589 保形。

## 5. 行数预算

两件 + 车道注记块 = **+156/−0**，LA22 单文件纯新增（预算 ≤450 净增行）。

## 6. 机械雷区备忘（本车道实烧/实防）

1. delta 实例的 **y5/y6 槽序**：`delta_4680581274` 的结论形是
   `deltaY y1 2 2 y4 2 cstab`（y5=2、y6=cstab）。`DELTA_Y_POS_4POINTS`
   实例必须取 `(vv 3)(vv 1)(vv 0)(vv 2)`（第一条对角线）/
   `(vv 2)(vv 0)(vv 1)(vv 3)`（第二条），使 d12 落 y5 槽、d01 落 y6 槽，
   与 HOL `:4010`/`:4025` 的逐槽等式一致；若点数序取错（如
   `(vv 3)(vv 1)(vv 2)(vv 0)`），y5/y6 对调成 `(cstab, 2)`，
   `linarith` 视为不同 atom 不收口（本车道 v1 实烧后按 HOL 等式改对）。
2. `interval_cases i % 4` 的 `hz1/hz2` 必须先 `have` 在场（4T4 同款）。
3. 钉死等式用 `le_antisymm`（上界 `h2` 在前、下界 `h1` 在后：
   `dist ≤ cstab` 与 `cstab ≤ dist` 的方向别反）。
4. `norm_num [funlistV39, psort, assocdV39]` 归约 funlist 后 `cstab`
   仍以 atom 残留——目标形里写 `cstab`（不用数值）即可与注册表/假设逐字合；
   只有正性/数值比较才补 `cstab_eq_p22`。
5. `rw [h40, h50, h62]` 必须先于 `rw [hspl]`：split 引理结论的 azim 槽
   是已坍缩形（`azim 0 (vv 1) (vv 2) (vv 0)` 等），与 `terminal_quad_lemma`
   h2 的 `vv 4/5/6` 形差一轮周期重写（4T2 同款次序）。

## 7. 产物清单

- `patch.diff`（+210/−0 左右，LA22 单文件，纯新增）
- `b/LocalAuto22.final`（工作文件可编译态）、`b/LocalAuto22.lean.start`（起点）
- `logs/build1.log` + `build1.rc`（直编 RC=0/error 0）、`logs/probe.lean` +
  `logs/probe.log`（探针原文）
- 本 DELIVERY.md
