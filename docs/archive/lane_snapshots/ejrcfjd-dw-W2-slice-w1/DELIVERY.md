# DELIVERY — 车道 `ejrcfjd-dw-W2-slice-w1`（W3/W4 收尾：四切片窗口槽 + 四 hnw 实例化）

日期：2026-10-28　基底：合并基底 **M1h**（`/tmp/la35split/LA35Sfx31u.M1h.lean`，12,319 行）
交付文件：`LA35Sfx31u.final.lean`（13,312 行 = M1h + **纯文末追加 993 行**）
`head -12319 final | cmp - M1h` ✓ 纯追加；主仓 tracked 文件零改动（git porcelain 空）；
未用任何 `lake` 子命令、未触 `lean/.lake/`。

## 0. 总状态

**任务书全部目标闭出**：W3 双切片窗口槽（`w3SliceBase_p35`/`w3SliceDiag_p35`，
即 W 车道前沿草稿 652 行的闭出）+ W4 四装配前提件（`w4SlotUU/WU/UW/WW_p35`）
+ 次交付四 hnw 实例化（`w2NwUU/WU/UW/WW_p35`）+ 两枚配套供给件
（NL 件 `w2NegNotAffGt_p35`、F2→hcore 桥 `w2CoreOfF2_p35`），共 **14 件**。

- 终态探针：`$S/probe.final.log` —— `lean -M 14000`（单进程串行、nice 19、pty）
  **EXIT=0、0 error、新增块区间（12320–13312）0 warning**
  （基底既有 warning 未动；仅有的 2 处 `push_neg` 弃用 warning 已改写为
  `Nat.le_of_not_gt` 消除）。
- 公理检查：`$S/probe.axioms.log` —— 检查副本（final + 14 行 `#print axioms`）
  **EXIT=0**，14 件全部仅依赖标准三：`[propext, choice, Quot.sound]` ✓。
- 禁词：追加块 0 命中 `sorry`/`admit`/`native_decide`/`open Classical`/
  `maxHeartbeats` ✓（文件级 5000000 行未动，cmp 证明）。
- diff：`$S/kit-dw-W2.diff`（对 M1h）patch **正向 = final IDENTICAL、
  反向 = M1h IDENTICAL** ✓。
- 命名：无草稿名冲突——M1h 内无 `w3Slice*`/`w4Slot*`，沿用原名；新供给件
  按纪律取 `w2` 前缀（`w2NegNotAffGt_p35`/`w2CoreOfF2_p35`/`w2NwBase_p35`/
  `w2NwDiag_p35`/`w2NwUU/WU/UW/WW_p35`）。**无重命名映射需要记录**。

## 1. 件清单（14 件，全部 `_p35`，块标 `车道 W2 (ejrcfjd-dw-W2-slice-w1)`）

| # | 件 | 签名要点 |
|---|---|---|
| 1 | **`w3SliceBase_p35`** | `{V E FF HS a b N}` 隐式 + `(hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hsub : ∀ x ∈ FF, affGt {0} {a,b} ⊆ wedgeInFanGt_p3 x E) (hEE2) (hnc : ∀ z ∈ {a,b}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t) (hcore : HS.face (a, ρa) = insert (b, a) {d \| ∃ n < N, d = (ρ^[n]a, ρ^[n+1]a)} ∧ ρ^[N]a = b ∧ ∀ n < N, ρ^[n]a ≠ b) : W4AsmWindowSlot_p35 V (E ∪ {{a,b}}) (HS.face (a, ρa)) (a, ρa)`（基 dart 切片窗：c = b、k = N+1、ρ = 原轨道前缀） |
| 2 | **`w3SliceDiag_p35`** | 同上前提 + `(hnotcirc : ¬ Circular V E)`：`W4AsmWindowSlot_p35 V (E ∪ {{a,b}}) (HS.face (a, ρa)) (b, a)`（对角 dart：c = ιb = ρ^[N−1]a 前像唯一、walk = b ↦ a ↦ ρa ↦ … ↦ ιb；方位界 = `w2OrigMono_p35` 在 b 处单调 + `azimAddTriple_p35` 减法） |
| 3 | **`w4SlotUU_p35`** | `(V E FF v w NU HS)` 显式 + 根五 + hEE2 + hnc + `hcoreU`（hcore 合取形）` : (v, ρv) ∈ HS.face (v, ρv) ∧ W4AsmWindowSlot_p35 V (E ∪ {{v,w}}) (HS.face (v, ρv)) (v, ρv)`（装配 `hdUU` 槽逐字，dU := (v, ρv)） |
| 4 | **`w4SlotWU_p35`** | 同 3 + `hnotcirc`：`(w, v) ∈ HS.face (v, ρv) ∧ W4AsmWindowSlot_p35 … (w, v)`（装配 `hdWU` 槽，dW := (w, v)） |
| 5 | **`w4SlotUW_p35`** | `(NW)` + `hcoreW`（W 面 hcore 形：insert (v, w) ρw-轨道截段）：`(w, ρw) ∈ HS.face (w, ρw) ∧ W4AsmWindowSlot_p35 V (E ∪ {{w,v}}) … (w, ρw)`（装配 `hdUW` 槽，换序实例化） |
| 6 | **`w4SlotWW_p35`** | 同 5 + `hnotcirc`：`(v, w) ∈ HS.face (w, ρw) ∧ W4AsmWindowSlot_p35 … (v, w)`（装配 `hdWW` 槽） |
| 7 | `w2NegNotAffGt_p35`（NL 件） | `{s t}` + `(hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : s ≠ t) (hnc : ¬ Collinear3 0 s t) : (-s) ∉ affGt {0} {s, t}`（对角闭合边 hanti：`triMemAffGt_p35` 严格正系数渲染 + `collinear3_iff_smul` 反向） |
| 8 | `w2CoreOfF2_p35`（桥） | `(hfanL : LocalFan V E FF) (hEE2) (hv) (hw) (hwv) (hsub) (hdiag : {v,w} ∉ E) (HS) (hHS : IsHypE_p35 V (E ∪ {{v,w}}) HS) : ∃ NU, HS.face (v, ρv) = insert (w, v) {d \| ∃ n < NU, …} ∧ ρ^[NU]v = w ∧ ∀ n < NU, ρ^[n]v ≠ w`（= `f2FaceCore_p35` 结论重排；编排者一行 `obtain ⟨NU, hcoreU⟩ := w2CoreOfF2_p35 hfan.1 hEE2 hv hw hwv hsub hdiag HS hHS`） |
| 9 | `w2NwBase_p35`（hnw 核·基 dart） | 同 1 前提 + `hnotcirc`：`∀ c k ρ, nwWindowBody_p35 V (E ∪ {{a,b}}) (HS.face (a, ρa)) (a, ρa) c k ρ → ∀ i, i + 1 < k → ¬(azim 0 a (ρa) (ρ i) = π ∧ azim 0 a (ρa) (ρ (i+1)) = 0)` |
| 10 | `w2NwDiag_p35`（hnw 核·对角 dart） | 同 9：dart 换 `(b, a)`（`nwWindowBody_p35 … (b, a) c k ρ → …`） |
| 11 | **`w2NwUU_p35`** | `(V E FF v w NU HS)` + 根五 + hEE2 + hnc + hnotcirc + hcoreU：装配 `hnwUU` 槽逐字（`∀ c k ρ, nwWindowBody_p35 V (E ∪ {{v,w}}) (HS.face (v, ρv)) (v, ρv) c k ρ → ∀ i, i + 1 < k → ¬(azim 0 (v, ρv).1 (v, ρv).2 (ρ i) = π ∧ … (ρ (i+1)) = 0)`） |
| 12 | **`w2NwWU_p35`** | 同 11：对角 dart `(w, v)`（装配 `hnwWU` 槽） |
| 13 | **`w2NwUW_p35`** | `(NW)` + hcoreW：装配 `hnwUW` 槽（W 面，E′ = E ∪ {{w,v}}，dart (w, ρw)） |
| 14 | **`w2NwWW_p35`** | 同 13：对角 dart `(v, w)`（装配 `hnwWW` 槽） |

（`ρ` = `rhoNode1 FF`；件 3–6、11–14 的显式参数与 `EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`
(M1h:8707) 的槽形逐字对齐，`hdUU/hdWU/hdUW/hdWW/hnwUU/hnwWU/hnwUW/hnwWW` 由
编排者直接 `exact w4SlotUU_p35 hfan hv hw hwv hsub hEE2 hnc ⟨hcoreU…⟩` 等填入；
`{dU dW dU' dW'}` 隐参由窗口槽面成员类型定位。）

## 2. 前沿草稿（W 车道 `frontier_w3w4.lean` 652 行）错误修复清单（全部闭出）

w3SliceBase_p35（4 处）：
1. hzab z = a 分支：原 `rw [← hzab] at hmem` 方向/集合形错（{b,a} vs {a,a}）——
   改为 `rw [h'] at hzab; have hmem : b ∈ {a, a} := by rw [hzab]; simp`；
2. z = b 分支结论 `Or.inl h'` → **`Or.inr h'`**（{ρa, b} = insert ρa {b}）；
3. hmem3：`← hxy0` 前先 `Function.iterate_one`——hxy0 的 RHS 是 ρ^[1]a 而目标集
   含 ρa（并将 `iterate_one` 提升到 hxy0 的外层改写链，内层 have 块的改写不外泄）；
4. hmem6 分支 hq3 方向 `hρa hq3.symm` → `hρa hq3`（hq3 : ρa = a）。

w3SliceDiag_p35（8 处）：
5. hIbfv：`rw [show (N-1)+1 = N, ← hpre]` 补 **`hNhit`** 第三步（第二分量 ρ^[N]a → b）；
6. hmemB 首分支 `hNmin mm hmm hqB` → `hqB.symm`（hqB : b = ρ^[mm]a）；
7. (b,a)-闭合 dart 排除：`hρba hq / hρbb hq` 两分支**互换**（hq : ρb = b 应配 hρbb）；
8. hmemR 改写链：`rw [show mm = N-1, ← hpre, show (N-1)+1 = N, hNhit] at hmemR`
   （原稿 `← hNhit` 会把 ρb/ιb 里的 b 也改写掉；且需先 ← hpre 再 hNhit）；
9. z = ιb 落面：hxy0 槽 `rfl` → `by rw [h, Set.pair_comm b (ιb)]`（z 未先代入）；
10. hzab z = b 分支：hmem 改为 `a ∈ {a, b}` 再 `rw [← hzab]`，且两分支结论均
    `hab hq`（原第二处 `hab hq.symm` 方向错）；
11. hmO（a 在 b 轨道中的表示）：原 `(fun n => ρ^[n]b) '' Set.Iio pB` 形 +
    `rw [← himgB]`（方向错、映像-记号不匹配）——改为 `wRhoPreimEq` 同款
    `{x_1 | ∃ n < pB, ρ^[n] b = x_1}` 形 + `rw [himgB]; exact ha` +
    `simpa` 抽取，顺带把 hm1 变为 `m < pB`（救活 hlt 的 omega，原稿
    `m ∈ Set.Iio pB` 对 omega 不透明）；
12. kchOrbitKey 桥：`(by rw [h1]; rfl)` → `(by rw [hpBx, h1])`——hge : pB ≤ N+m
    把 i 钉成 pB，hij 目标是 ρ^[pB]b = ρ^[N+m]b（原稿此形正确、我第一轮误改，
    第二轮改错后第三轮复位）。

w4Slot 四件（2 处）：
13. w4SlotUU `hNU1` / w4SlotUW `hNW1`：`intro hc`（0 < N 非引入形）改为
    `rcases Nat.eq_zero_or_pos`，矛盾从 **hNUhit/hNWhit**（ρ^[0]v = w 与 hwv）取，
    不从空量词 hNUmin 取。

## 3. 新增块自身的坑与应对（本轮实测）

两坑按 W DELIVERY 预警全部规避/复验：
(i) `Function.iterate_succ_apply'` 本版方向 `f^[n.succ] x = f (f^[n] x)`——
`(Function.iterate_succ_apply' (ρ) i).symm` 对未应用形式取 symm 会得到
`Function.symm` 无效域（错误 12533）——一律写
`Eq.symm (Function.iterate_succ_apply' f i a)`（先应用成 Eq 再取反）✓。
(ii) 自由下标的 `i + 1` 不 whnf-归约——全部经 omega-桥（`show … = Nat.succ …
from by omega` 或 `have hNN1 : N + 1 - 1 = N := by omega`）；
另发现并规避的坑：(iii) 括号内多行 `by` 块与 `show … from by …` 的续行缩进
（ tactic 续行必须缩进 ≥ by 后首 tactic 的列）——凡嵌入 term 的证明一律提为
前置 `have`；(iv) 命名参数 `(x := e : T)` 不合法，须 `(x := (e : T))`；
(v) `hsub x hx y hy` 多传一参——`Set.Subset` 展开含 strict-implicit，正确调用
`hsub x hx hy`（对齐 M1h 既有用法 7875/10639 行）；(vi) `rw` 的
`?x - 0` 模式只代换首个实例（需两次 `sub_zero`）；(vii) `1/γ` 在 smul 前需
括号（`/` 与 `•` 的优先级使 `a / b • c` 解析为 `a / (b • c)`）。

## 4. 显式前提使用点（逐条）

1. **根五**（hfan/hv/hw/hwv/hsub）：全部 14 件入口；hfan.1 供 lfVertKit/
   kchDartInE/kchDartNonColl/kchIterInV/kchOrbitCycle/kchPeriodMod；
   hsub 供 `diagNotEdge_p35` 与 `crFanAug_p35`（hnw 件的
   `FAN 0 V (E ∪ {{v,w}})` 由 `crFanAug_p35` 从根五 + hEE2 供出，
   **不新增 hfanAug 前提**）。
2. **hEE2**：lfVertKit 两邻、kchOrbitMapV/kchOrbitCycle（周期 p、两两相异、
   `V.ncard = p`）、kchRhoDet/kchIterInV、`wSectorAt_p35`/`wDartSector_p35`。
3. **hnc**：`hncA`/`hncB`（z = a/b 支：注意方向 `hnc a … b hb (Ne.symm hab)`）；
   NL 件的 `¬ Collinear3 0 a b`/`¬ Collinear3 0 b a`。
4. **hnotcirc**：W 对角方位界（`w2OrigMono_p35` 在 b 处单调）、`w4SlotWU/WW`、
   hnw 件的 hanti（原边 ← `ncHantiOfNotCircular_p35 hnotcirc`，对角边 ←
   `w2NegNotAffGt_p35`——非共线排除，NL/NC2 面同判）。
5. **hcoreU/hcoreW**：槽体 14 支的数据源（面刻画 → EE 支两支排除、覆盖、
   成员、步 dart）；hnw 件用于 `hsub' : fv ⊆ dartsOfHyp_p3 E' V`（面 dart 两支
   均为 ordPairs：轨道边 ∈ E、对角边 ∈ {{a,b}}）与 hp（n = 0 轨道 dart，
   需 N > 0 ← hNhit + hab）。`f2FaceCore_p35` 的 ∃N 形经 `w2CoreOfF2_p35`
   桥出（1 < N 一支由 w3/w4 件无需、被 obtain 丢弃）。
6. **hHS**：仅 `w2CoreOfF2_p35` 透传给 `f2FaceCore_p35`（编排者在装配点有
   `hHS`，一行即得 hcoreU/hcoreW）。

## 5. 预算自报（2× 口径）

- 工具调用：约 **45 次** → 2× ≈ **90 次**（上限 110 内）。
- 墙钟：约 **75 分钟** → 2× ≈ **2.5 小时**。
- 探针轮次：**10 轮**（7 轮修错 + 1 轮终态 + 1 轮公理 + 1 轮在飞互斥检查后
  终态复跑），全部单进程串行、nice 19、`-M 14000`、pty 日志；发探针前
  `ps aux | grep 'bin/lean '` 查互斥（本窗口内 lane_HK 未在飞）。

## 6. 文件

- `$S/LA35Sfx31u.final.lean`（终态全文，13,312 行）
- `$S/append_block.source.lean`（追加块源，993 行）
- `$S/kit-dw-W2.diff`（对 M1h；patch 正反向 round-trip cmp IDENTICAL）
- `$S/probe.final.log`（EXIT=0，0 error，新块 0 warning）
- `$S/probe.axioms.log`（EXIT=0，14 件 axioms 清单 = 标准三）
