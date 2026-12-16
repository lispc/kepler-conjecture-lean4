# TSKAJXY_034 W3 交付书（`i ≥ 4` 解析核：`tsk_derived4`）

日期：2026-10-23。工作区 /tmp/p4pC（APFS clone）。车道文件唯一：
`lean/Kepler/Text/PackingAuto21.lean`。

## 0. 开波核对

- 开波 md5 `c2005eacbe3ea76038107156f9bb4989`（10,403 行，W1+W2 态）——与
  编排者给定一致，未停波。
- 收波 md5 `77eca27dd41fa4a23c60b9ba155ab1ee`（10,697 行，**+294 行纯追加，
  0 删改**；`diff 开波副本 新文件` 删行计数 = 0）。
- W1/W2 区块（9218-10401 行）逐字未动；:4168 的 sorry（W4 收官位）原样未动。
- 新增区块内 `sorry`/`admit`/`native_decide` 子串计数 = 0（含注释）。
- 未做任何 git 操作；编译一律
  `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build …`
  （终验见 §5；注意 lock 脚本调用的 lake 必须与 `cd /tmp/p4pC/lean` 同命令行
  ——本波首次锁内构建因此空转一次，已重跑）。

## 1. 填证清单（本波新件，全在 `namespace TSKAJXY034W3`，10404-10695 行）

| 行 | 件名 | 可见性 | 内容 |
|---|---|---|---|
| 10452 | **`cell4_from_ineq`** | **public def** | **解析叶**：HOL `TSKAJXY-DERIVED`（Ineq.hl:94）的 4 胞面，`cell3_from_ineq`（PA21:154）的姊妹件：`∀ y1..y6, 2≤y_k≤√8 ×6 → ¬criticalEdgeY ×6 → 0 < deltaY → rad2X (y_k²)… < 2 → 0 ≤ gamma4fgcy … lmfun`。rad2 槽 = canonical rad2X 在平方长度处（照 W1 bundle 形）。def 零证明债，axiom 面标准三 |
| 10473 | **`p21i_derived4`** | **public 收官件** | W3 使命件：`cell4_from_ineq` 前束形陈述 = `p21g_cell4_antecedents` 的结论束（14 槽合取）+ 解析槽 `h4 : cell4_from_ineq` → `0 ≤ gamma4fgcy y1..y6 lmfun` |
| 10489 | `p21i_not_critEdgeY_dichotomy` | private | merge_ineq.hl:1620 核：`[2,√8]` 内出临界带 ⇒ 落两侧外盒之一（`criticalEdgeY y := 2*hminus ≤ y ≤ 2*hplus`，PA2:496） |
| 10500 | `p21i_critEdge_glue` | private | merge_ineq.hl:1620 全强：外盒两条已知 ⇒ 全盒成立（未来 `cell4_from_ineq_thm` 区间 bash 的胶合引擎，谓词泛型） |
| 10516-10546 | `p21i_deltaX_sym12/23/03`、`p21i_deltaX_sym26`、`p21i_deltaX4_sym23`、`p21i_deltaX4_sym26` | private | 环级核：`deltaX` 三 WLOG 置换恒等 + PA25 hD1/hD3 的 (26)(35) 核；`deltaX4` 仅保 x4 槽的两枚（见 §4.3） |
| 10548-10576 | `p21i_rhoX_sym12/23/03`、`p21i_rad2X_sym12/23/03`、`p21i_deltaY_sym12/23/03` | private | `rad2X = rhoX/(deltaX*4)` 与 `deltaY = deltaX(·²)` 随链恒等（bundle 的 delta/rad2 槽在 WLOG 置换下的不变性） |
| 10578-10594 | `p21i_dihY_symA/symB/symC` | private | `dihY` 面互换 `(2 3)(5 6)`（PA25 hdy23）/ 双面反转 `(2 6)(3 5)`（hdy26）/ 复合 `(2 5)(3 6)` 三核（dihXf 体 = deltaX+deltaX4 置换） |
| 10596-10658 | **`p21i_gamma4fgcy_sym12`** | private | merge_ineq.hl:1247 重装：`(1 2)(4 5)` 重标下 `gamma4fgcy` 不变——volY 走 deltaX 恒等；solY 四项和 = 12 原子逐对匹配（9×symA + 3×symB）+ ring；dihY 六项按 f(y_k/2) 系数配对（3×symA + 3×symB）+ ring |
| 10620-10640 | **`p21i_gamma4fgcy_sym23`** | private | merge_ineq.hl:1268 重装：顶点重标 `(2 3)`；六 dihY 项 4×symA + 1×symB + 1 恒等 |
| 10642-10658 | **`p21i_gamma4fgcy_sym03`** | private | merge_ineq.hl:1290 重装：顶点重标 `(1 3)`（`(1 5)(2 4)` 槽映射）；2×symC + 1×symB + 1×symA + 2 恒等 |
| 10685-10693 | 9 条 `#print axioms` | 审计探针 | 仓内惯例；把收官件 + 解析叶 + 全部关键私件的 axiom 面钉进构建日志 |

### 收官件陈述（public，供 W4 收编波直接消费）

```lean
theorem p21i_derived4 (y1 y2 y3 y4 y5 y6 : ℝ) (h4 : cell4_from_ineq)
    (Hant : (2 ≤ y1 ∧ y1 ≤ Real.sqrt 8) ∧ … (2 ≤ y6 ∧ y6 ≤ Real.sqrt 8) ∧
      ¬criticalEdgeY y1 ∧ … ∧ ¬criticalEdgeY y6 ∧
      0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      rad2X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun
```

Hant 的 14 槽 = W1 `p21g_cell4_antecedents` 结论的逐字换名（dist → y）。
`h4` 即使命准许的**解析槽前提**（W2 `hc3 : cell3_from_ineq` 的 4 胞镜像）。

## 2. 三分类统计

| 类 | 件数 | 明细 |
|---|---|---|
| 真闭（axiom 面标准三） | 18 | 收官件（纯一阶装配）+ cell4_from_ineq（def）+ 15 枚私件（二分/胶合/环核/三对称）+ rad2X/deltaY 探针件 |
| 外部锚（显式前提，非 sorry） | 1 | `p21i_derived4` 的 `h4 : cell4_from_ineq` 槽。放电面 = `cell4_from_ineq_thm : tsk_bank → cell4_from_ineq`（**树内尚无** = 本波如实记录的解析债；其 HOL 正本 = merge_ineq.hl:1674 `TSKAJXY_DERIVED4 : tsk_hyp → TSKAJXY-DERIVED.ineq`，体量 = `gamma4fgcy_div_sqrtdelta`(:1160-1234) + `tsk_lemma1`(:1383-1660) + REAL_WLOG_SIMPLEX(:1470-1560) + CRIT 区间 bash(:1656-1807)，即全计划最大解析链）。bank 侧的在树接口已齐：`tsk_bank`（PA21:393 def）= `tsk_hyp`（:967）= `tsk_hyp_new.2.2` 槽，具名投影 `proj_tsk_bank : pack_nonlinear_non_ox3q1h → tsk_bank`（PA21:975） |
| 上游债（继承 taint） | 0 | 本波 9 枚 axiom 探针全部 `[propext, choice, Quot.sound]`，**零 sorryAx**——解析缺口走假设槽，不产生任何公理面污染（对照 W2：W2 的 sorryAx 来自其消费的 PA20 `gammaX_gamma3f`，W3 收官件不触几何巨型，无此带） |

本波新增 0 个 sorry/admit/native_decide；未为任何缺口立 sorry。
树内 sorry 总数不变（仍 :4168 一枚，W4 收编位）。

## 3. 陈述问题清单（只记录，不修——SF 通道）

1. **`TSKAJXY_DERIVED4` 在 PA21 无 def 对位**（W1 注记 ：9940 是全树唯一提及）。
   本波按 W2 先例把叶立为 `TSKAJXY034W3.cell4_from_ineq`（def，零债）。建议
   收编波（或 SF）在 PA21 def 层 hoist 成与 `cell3_from_ineq` 同层的公开 def，
   届时 W3 件一行改名即可（陈述已逐字对齐 Ineq.hl:94 的盒/临界/delta/rad2 面）。
2. **PA25 解析面确认为桩区**：`gamma4fgcy_POS`（:7530）、`beta_bumpA_y_sym23`
   （:7423）、`real_model_gamma8/8b/9/10/11`、`leaf_CIHTIUM`、`CC_3_SUM_SET`、
   `CC_3_SUM_fn`、`EDGE_IMP_K23`、`CC_2_PROPS`、`MCELL2_CRITICAL_WEIGHT1`、
   `MCELL3_CRITICAL_WEIGHT` 全部 `:= by` 空桩（PA25 在库、不可 import 且不可
   借用——PA25 imports PA21 成环）。本波只有 `gamma4fgcy_sym26`（:7480，真证）
   可作模板，已按其体裁重装出 sym12/23/03。
3. **`bank_TSKAJXYGXSA`（tsk_bank 第一条）的陈述形态**是
   `ldih*/solEuler*DivSqrtdelta` 线性组合 ≥ 0 ∨ deltaX < 0（PA21:267-281），
   与其余九条的"盒上 gamma4fgcy 不等式"不同层——未来 `cell4_from_ineq_thm`
   的作者注意：GXSA 是 `tsk_lemma1` 的内部分量（经 `gamma4fgcy_div_sqrtdelta`
   消费），不直接进区间 bash。
4. **`deltaX4` 偏导守恒**：`deltaX4` 是 deltaX 对 x4 的偏导，只对保 x4 槽的
   置换恒等：`(2 3)(5 6)`（sym23）与 `(2 6)(3 5)`（sym26）成立；(1 2)(4 5)
   / (1 5)(2 4) 下分别变 `deltaX5 (x1..x6)`（SphereKit:88 有真体）与一个
   无名 x2-偏导。本波两枚失败的 deltaX4 核件已删（无消费者）。未来 WLOG bash
   若需 deltaY4-型槽，走 deltaX5 配对。

## 4. 施工雷区（本波新雷，供 §5.3/§6 采纳）

1. **错误格式第三形态**：`error(lean.unknownIdentifier): Unknown constant …`
   ——本波初版 grep 用双格式 `(^|[ :])error:` 漏报了 namespace 未包裹的
   9 枚探针错误（假绿一次）。自查 grep 必须用
   `grep -E '(^|[ :])error'`（裸 error 前缀，覆盖 `error:`/`error(code):`/
   `error(code)` 三形态）。
2. **`rcases lt_or_le a b with h | h` 在 ℝ 目标上**报
   "x✝ : ?m is not an inductive datatype"（metavariable 异常，根因未深究，
   两击内放弃）——改 `by_cases` + `not_le.mp` + `le_of_lt` 稳过。
3. **锁内构建的 cwd**：`source /tmp/kepler_build_lock.sh && lock_build …`
   必须与 `cd /tmp/p4pC/lean` 同一命令行——Bash 会话间 cwd 重置，脚本会在
   主仓根找 lakefile（报 no configuration file 且退出码仍 0，假绿）。
4. **12 原子 solY 匹配**：`unfold solY` 后每侧 12 个 dihY 原子，逐对手工
   rw 清单易错（本波一度把 T4.3 槽序抄错）；稳妥流程 = 先在纸上把两侧
   12 原子列全、对每原子找一个核（symA/symB/symC/恒等）构成**双射**再写
   rw 串，ring 收 π。dihY 核群 = {id, symA, symB, symC}（a、d 槽不动）。
5. `rw` 对具名引理的实例化（`rw [p21i_dihY_symA y1 y2 y3 y4 y5 y6]`）在
   `unfold` 后的重写方向 = 左型 → 右型，重写全部出现；同型原子无碰撞时
   才可安全连发。

## 5. 终验记录

- `lake env lean Kepler/Text/PackingAuto21.lean`：exit 0，
  `grep -E '(^|[ :])error'`（宽格式）= 0。
- 锁内 `lake build Kepler.Text.PackingAuto21`：见文末终验行。
- axiom 审计（锁内构建日志 PA21:10685-10693 内联；env-lean 日志
  /tmp/w3_envlean.log:554-576 同录）：
  - `p21i_derived4` / `cell4_from_ineq` / `p21i_not_critEdgeY_dichotomy` /
    `p21i_critEdge_glue` / `p21i_gamma4fgcy_sym12` / `p21i_gamma4fgcy_sym23` /
    `p21i_gamma4fgcy_sym03` / `p21i_rad2X_sym23` / `p21i_deltaY_sym03`
    = **[propext, choice, Quot.sound] 标准三，全部 9 枚**，无 sorryAx。

## 6. 给 W4 收编波的接线配方（i ≥ 4 臂）

```lean
-- 已有：hs hp (hm : mcellSet V X) (h12 : ¬∃ i ul, …) (hcrit : criticalEdgeX V X = ∅)
--       (hyp : tsk_hyp_new)
rcases hm with ⟨i, ul, hb, hX⟩          -- mcellSet 展开（W4 已有同款）
by_cases hi4 : i ≥ 4
· -- —— i ≥ 4 臂 ——
  by_cases hn : nullSet X
  · exact p21g_null_branch hn
  · obtain ⟨u0, u1, u2, u3, hul⟩ := <BARV_3_EXPLICIT / W1 同款拆四元>
    obtain ⟨Hvol, hgamma⟩ := p21g_cell4_split V X ul u0 u1 u2 u3 i
      (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
      (dist u1 u2) hs hp hb hi4 hX hn hul rfl rfl rfl rfl rfl rfl
    have Hant := p21g_cell4_antecedents hs hp hb hi4 hX hn hcrit hul
    have h4 : TSKAJXY034W3.cell4_from_ineq :=
      <cell4_from_ineq_thm (proj_tsk_bank hnl)>      -- 解析槽：已知上游债
      -- 或消费 hyp.2.2 : tsk_bank 的放电件
    rw [← hgamma.2]
    exact TSKAJXY034W3.p21i_derived4 _ _ _ _ _ _ h4 Hant
· -- i = 0 臂：p21g_cell0_branch hs hp hb (show i = 0 …) hX
  -- i = 3 臂：TSKAJXY034W2.p21h_cell3_branch hs hp <hyp.2.1> hb (show i = 3 …) hX
  -- i = 1/2：h12 直接排除
```

要点：(a) `p21i_derived4` 的 y 槽是显式的，`Hant` 直接来自 W1 收官件，
零换算；(b) `hgamma.2` 即 `gammaX = gamma4fgcy …`，`rw [← …]` 后目标恰为
收官件结论；(c) 解析槽 `h4` 是 W4 唯一的外喂点——若收编时解析债未清，
则 W4 收官件同样把 `cell4_from_ineq` 作为显式前提一层层上提（W2 模式，
逐层显式前提、零 axiom 污染），`TSKAJXY_034` 的陈述加一槽
`cell4_from_ineq` 与 `tsk_hyp_new` 无冲突（后者已含 `tsk_bank`，是它的
放电侧原料）。
