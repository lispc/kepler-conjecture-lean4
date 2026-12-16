# DELIVERY — jlxfdmj-w1：`JLXFDMJ_p27`（LA27，K4b）证明波

车道：jlxfdmj-w1 ｜ 日期：2026-11-13 ｜ 基线：HEAD `5bc51d2b`（车道施工期间 HEAD
由 `9f345486` 前进一格 docs-only，`git diff 9f345486 5bc51d2b -- lean/` 为空，
LA27 逐字节未变；patch 以 `5bc51d2b` 为基准）

## 判词：**PARTIAL UNBLOCK（三线消费者全部解锁；孪生形 k=3 残面留档）**

`patch.diff`（+989/−0，纯新增；`git apply --check` RC=0）— 主仓 tracked 零改动
（`git status` 空）。单文件 `lean/Kepler/Text/LocalAuto27.lean`。

### 交付物 1（核心）：`JLXFDMJ_ge4_p27`（新定理，完整真证，标准三）

```text
theorem JLXFDMJ_ge4_p27 :
    main_nonlinear_terminal_v11 →
      ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ),
        3 < s.k → isScsV39 s → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
          dist (v i) (v (i + 1)) = 2 →
            (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
              (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
                (∀ i, s.a i (i + 1) < s.b i (i + 1)) →
                  s.a i (i + 1) = 2 → s.b i (i + 1) ≤ 2 * h0 →
                    ∀ j, j % s.k ∉ scsM s → dist (v j) (v (j + 1)) = 2
```

= 渲染形 `JLXFDMJ_p27` **+ HOL 正本前提 `3 < s.k`**（JLXFDMJ.hl:217；骨架渲染时
丢失、从未走 SF）。**`#print axioms` 探针 = `[propext, Classical.choice, Quot.sound]`
（零 sorryAx，Probe.lean 全量输出，olean 新鲜序列化）**。

**为什么这件就够解锁三线**：三件下游消费者全部 k ∈ {4,5,6}——
- 6I1 链（消费者 sc6i1prove-w1 案 A）：`SCS_6M1_IMP_SCS_6T1` 对 `scs6M1`（k=6）：
  `JLXFDMJ_ge4_p27 hmn scs6M1 v i₀ (by norm_num) hs hMMs hgen hbasic hd hdiagB hM hdiagA' hab hai hbi j (by ...)`；
  其接线注释「scsM 6M1 = ∅ 故 j%6 ∉ ∅ 自动」直接可用（hdiagA' = 两条 diag 前提的合取包装）。
- LA33 rows 9/10：`scs4I1/scs4I2`（k=4）。
- 5M2（HIJQAHA K4b 组件）：`scs5M2`（k=5）。
**该 patch 单独不改变锥内 SORRIED 计数**（`JLXFDMJ_p27` 的 sorry 原样保留、删除面为零），
解锁动作 = 消费者改引 ge4 形（消费者文件改动属后续编排/车道）。

### 判词依据（孪生形 `JLXFDMJ_p27` 的 k=3 残面为什么不动）

1. **传播步唯一在树工具 `TFITSKC_p27` 硬需 `3 < s.k`**（TFITSKCv1 几何依赖，前提在
   陈述第 4 槽；CQAOQLR 同为 sorry 且 LA27 不可 import LA16）。k=3 时 `scsDiag 3 i j`
   恒假（三个 %3 两两不同的条件排满全部剩余类）⇒ 两条 diag 前提空洞，只剩
   BBs/taustar/minimality；结论内容 ⟺「BBprime 最小性 ⇒ 钉边 attaining」，即
   **tau3 边长单调性**（余弦定理平面角单调 + rho/dihV 分析）——正是用户 hold 的
   **Mono\*** 批次（pq §2/§6 hold 清单）。
2. **mnt11 银行兜不住**：109 条不等式不含自由量词 d（scs 记录参数），k=3 情形
   d 任意 <0.9，无法产生矛盾。
3. 结论在 k=3 为真但证明深（变形论证一族），远超本车道；按 AGENTS §7 止损，
   不做假、不改陈述（§2），留档 NEEDS 注释（已写入该 sorry 的注记，含两条解径）。

**SF 提案草稿（供编排者/用户裁决，提案号待编）**：`JLXFDMJ_p27` 补前提 `3 < s.k`
（位置：∀ 绑定 `i : ℕ` 之后、isScsV39 之前；HOL JLXFDMJ.hl:217 正本；与 SF-97
`SCS_M_EQ_1_p27` 同型——骨架渲染丢失源前提）。批准后本件即刻由 ge4 形一步导出
（`fun h => JLXFDMJ_ge4_p27 h.1 s v i h.2.1 ...`），孪生形翻净、锥内 −1。
备选：Mono\* 落地后直接闭 k=3。

### 数学路线（ge4，HOL JLXFDMJ.hl:227-818 同构）

`by_cases (scsM s).ncard = 0 / 1`（hcard : ≤ 1 ⇒ omega 拆）。
- **钉边供应**：ncard=0 → `scsM = ∅`（`FINITE_SCS_M_p27` + `Set.ncard_eq_zero`）+
  `SCS_A_2_p27` + `push_neg` + `CHANGE_A/B_SCS_MOD_p28` 传递；ncard=1 → 已证
  `SCS_M_EQ_1_p27`。
- **种子换位**：`periodic_mod_p27`（方向 `f i = f (i % n)`）+ `hmod1`（自证
  `(n+1)%k = (n%k+1)%k`）。
- **前向步**：`TFITSKC_p27`（本文件，已证；11 前提全部可供：hab 给 a23、SCS_A_2+hab
  给 2<b、两条 diag 前提合取）。
- **反向步（HOL CQAOQLR 的 OPP 手法）**：`MM_SCS_OPP_fb`（FanBaseKit，公开已证）送
  `-(peropp v k) ∈ MMsV39 (scsOppV39 s)`；对 (scsOppV39 s, v') 用 TFITSKC 于
  `i' := 3k - (m%k) - 3`，得分支无关的 `opp_step`（边 m+1 紧 + 边 m 钉 ⇒ 边 m 紧）。
  需自备（FanBaseKit 对应件全 private，逐字/精简抄录为 private `jlxfdmj_*_p27`，
  ~300 行）：`isScsV39 (scsOppV39 s)`（FanBaseKit `isScsOppFb` 同款，含
  dsvReidx 全族）、`affGe/affLt` 取负传输（`affGeNegPtFb` 体，两个符号各一份）、
  Generic/基本件/diag 对 opp 的传输（DIAG_OPP 向，h2↔h3 分量按 mod 反演对应）。
- **链与总装**：fwd 链（带链条件）、bwd 链（条件 `(i%k+k-q)%k ≠ x`，t ≤ i%k+k 绕 wrap）；
  对 {x, j%k, i%k} 六序分派 fwd/bwd，`Nat.add_mod_right` + `mod_eq_of_lt` 化 mod，
  `close` 周期收口到 j%k。

### 施工勘误增补（本轮实测，补 dispatch 清单）

- **Lean4 `Nat.add` 递归在第二参数**：`0 + k`、`(k-1)+1` **不** defeq `k`（需
  `Nat.zero_add`/显式 `rw [show ... from by omega]`）；凡此前提的 `exact`/`show from`
  全灭。`x+1+1 ≡ x+2` 则 defeq 可用。
- **`rw [← Nat.zero_add k]` 会污染整个 by-goal**（所有 k 变 0+k）——periodic2 槽
  传输改 term 级 `have h := (hpa2 …).2; rw [Nat.zero_add] at h`。
- **变量模数下 omega 视 `%k` 为不透明原子**：show-omega 的最终目标必须是纯原子线性
  （各 `%k` 先经 `mod_eq_of_lt`/`add_mod_right` 消掉）。
- **`rw [show A = B]` 会把 RHS 里嵌套的 A 也重写**（`i%k+r-k` 内的 `i%k+r`），
  留下 `x = x+k-k` 残式需尾 omega。
- `Nat.add_mod_right : (a+b)%b = a%b` 取代 `k*1+add_mul_mod_self_left` 全家
  （`k*1` 在 omega/rw 双脆）。
- `rcases rfl` 消元方向不可控（会把外层 `a` 消掉而非 `v1`）——用 `subst v1` 显式。
- `set … with h` 后 `rw [h]` 方向是「折叠值→记号」，要「记号→值」用 `rw [← h] at`。
- 分支 `rcases … with h0 | h1` 的 h0/h1 会**遮蔽常量名**（`2 * h0` 撞乘法）。
- 探针编译：`lake env lean` 拒绝 /tmp 外源文件（「must be contained in root directory」）；
  岛协议变体 = `LEAN_PATH=$(lake env printenv LEAN_PATH) lean --root=/tmp/<lane> -o …`。

### 环境与方法（新规全守）

同时 ≤1 lean/本车道（每轮编译前 `pgrep -x lean` 核实）；`lean --root` 单文件直编
（产物 olean 落 /tmp，零 `lake build`、零 auto_gate、零地图仪器）；~12 轮编译迭代
（单轮 ~2.5–3 min，pressure 全程 1）。产物：`patch.diff`（+989/−0）、`PLAN.md`、
`DELIVERY.md`、`b/LocalAuto27.lean`（最终态）、`logs/`（err.log 末轮零错误、
Probe 输出见上）。

### 验收路径建议（编排者）

1. `git apply --check patch.diff`（已验 RC=0）→ 应用 → `git add -N`。
2. 闸：`bash scripts/auto_gate.sh Kepler/Text/LocalAuto27.lean JLXFDMJ_ge4_p27`
   （roots 全量步按 §4 禁用口径）。
3. 编排者亲跑 `#print axioms Kepler.Text.JLXFDMJ_ge4_p27` = 标准三（本车道探针
   已同输出，勿转述为准）。
4. 重发/接续 sc6i1prove-w1（案 A 换 ge4 形）、LA33 rows 9/10、5M2 消费者波。
5. 孪生形走 SF 裁决（草稿见上）或 Mono\* 落地后闭 k=3。
