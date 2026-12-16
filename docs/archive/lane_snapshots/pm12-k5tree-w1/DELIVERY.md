# DELIVERY — pm12-k5tree-w1（pm12 收官：`hG6k5` 槽退役——k = 5 两条装配树 + 树签名收空）

日期：2026-10-28。基座 = `$S/pm12-assembly-w1/pm12_stack6.lean`（39,756 行文本行；
唯一 bare sorry = 根残差合取体）。主仓只读零改动；零 lake；`.lake/` 未触；
工作副本 `/tmp/pm12k5t/`；交付本目录。

## 0. 一句话结论

**`hG6k5` 槽已从 `pm12HrootTree_p35` 签名删除**：k = 5 的两条装配树建成
（gap-2 / gap-3 各一，均同时消费两个 witness 析取支），树的两个 k5 消费位
一对一换名退役，**根残差合取从 `(FeedType ∧ G6k5Type)` 收缩为单 `FeedType`**
（根仍 1 个 bare sorry = FeedType——按 assembly-w1 §5.2 决策点「hG6k5 车道
做完后残差收缩为单 FeedType」执行）。工具全部复用既有栈件，零新数值：
本波唯一的新数学件是 `pm12k5tCaseA_p35`（k6 CaseA 三层 cascade 在**五元环**
上的重标移植——第六点就是 u 本身，第四链步消失，链杀从 `4α > β` 减为
`3α > β`，恰好吃满栈常数 `pm12w3cBetaLt3Alpha_p35`）；case-B witness 直接
实例化 k6d2-rest 的 `pm12k6rCaseBFull_p35` / `pm12w3c2CornerY1_p35` /
`pm12k6rCaseBHigh_p35`（三件对环长度不敏感，k5 环面逐字可用）。

## 1. 新件清单（3 件 private `_p35`；插入点 = k6d2-rest 块末
`pm12k6rCloseD4_p35` 之后、W4a docstring 之前；纯插入，全部在树块之前）

| # | 件名 | 行 | 内容 |
|---|---|---|---|
| 1 | `pm12k5tCaseA_p35` | ~190 | **k = 5 CASE-A witness 叶**（witness = u 后邻点严格离面）。五元环 `u, y1, w, x3, v4`。三层：t4 > 0——镖 `(v4, u)`（尾抬升）在 w 读出 `azim u w ≤ π`，补角翻成 `π ≤ azim w u` 顶死 `≤ π` 帽，反义对角线走 W3a 射线距离反证；t4 = 0 ∧ t3 > 0——镖 `(w, x3)`（头抬升）在 u 钉 `π ≤ azim w u`；t3 = t4 = 0——**三步无序加性方位链** `w → x3 → v4 → u`（每步 ≤ π 由抬升 witness 的镖读 + 两处 `pmDetCyc` 迁移供出），`3·α₀ ≤ azim w u ≤ β₀ < 3·α₀` 矛盾。前提面 = 叶形：轴/非零×6/⊥×2、投影分解×3、环带×8、对角窗 `[2, cstab]`、四条 ≥2 窗（w–x3、x3–v4、v4–u、w–v4 跳弦）、7 条 fan 镖读。 |
| 2 | `pm12k5tCloseD2_p35` | ~230 | **d = 2 槽形退役**。固定前提 `hscs hdiag hdist hp hq hBB hE hFF` + `hk5 : s.k = 5` + `hgap2 : q % 5 = (p % 5 + 2) % 5` + 槽面（`∀ j'` 两 span 前提 + fan 半空间 + **双析取支 witness 存在**）**逐字同形**。`Or.inl`（`vv (p%5+1)`）→ CaseA 叶在五元环 `vv a5…vv (a5+4)` 的 vv-form 实例化；`Or.inr`（`vv (q%5+1) = vv (a5+3)`）→ `pm12k6rCaseBFull_p35` 直接实例化（witness 作 x3，`vv (a5+1)` 高度自由）。 |
| 3 | `pm12k5tCloseD3_p35` | ~230 | **d = 3 槽形退役**，在重标框架 `j' := q % 5` 下消费（模板 = `pm12k6rCloseD4_p35` 做法）。固定前提同上但 `hgap3 : q % 5 = (p % 5 + 3) % 5`。重标对角线 `(vv (q%5), vv (q%5+2))` **就是**封顶对 `(w, u)`（`(q%5+2)%5 = p%5`）；重标五元环 = `(w, vv (q%5+1), u, vv (q%5+3), vv (q%5+4))`。`Or.inr`（`vv (q%5+1)`）→ CaseA 叶（重标 y1；自由点 = `vv (q%5+3) ≡ vv (p%5+1)`、`vv (q%5+4) ≡ vv (a5+2)`）；`Or.inl`（`vv (p%5+1) = vv (q%5+3)`，经 `hx1q` 迁移）→ CaseB 全支（`pm12w3c2CornerY1_p35` / `pm12k6rCaseBHigh_p35` 按 `vv (q%5+1)` 高度 by_cases 分流）。 |

合计：kit 纯插入 **+683** 行（对基座；含区块 docstring），全文件 40,439 行。

## 2. 退役件陈述与槽逐字对照

槽（被删的树签名参数，基座 :12680–12690）：

```lean
(hG6k5 : ∀ j' : ℕ,
    (∃ c d : ℝ, u - 0 = c • (vv j' - 0) + d • (vv (j' + 1) - 0)) →
    (∃ c d : ℝ, w - 0 = c • (vv j' - 0) + d • (vv (j' + 1) - 0)) →
    (∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j' : V3) : Fin 3 → ℝ)
          ((vv (j' + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ)) →
    (∃ xm : V3, (xm = vv (p % 5 + 1) ∨ xm = vv (q % 5 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j' : V3) : Fin 3 → ℝ)
          ((vv (j' + 1) : V3) : Fin 3 → ℝ)) = 0)) →
    False)
```

`pm12k5tCloseD2_p35` / `pm12k5tCloseD3_p35` 的参数尾**逐字含此合取支**
（`(j : ℕ) (hu …) (hw …) (hupR …) (hwit : ∃ xm, …)` 同文，含 5 字面量），
结论 `False`；固定面前 8 项与树调用点共享（同 `pm12k6rCloseD2/D4_p35` 先例）。
**双析取支都消费**：slot 的 witness 存在式允许任一支，供体内部 `rcases` 闭合。
所以树的两处调用点各传一个 `Or.inl` / `Or.inr` 具体 witness（见 §3）。

## 3. 总装接线行（本波已在本 diff 内执行；供复验）

**(a) 树签名**：`(hG6k5 : ∀ j' : …) : False := by` 参数块整体删除，签名以
`azim 0 ax z1' w ≤ Real.pi) : False := by` 收尾（`hFeed` 为唯一剩余槽参数）。

**(b) k5 分支头**（基座 `have hk5v : s.k = 5 := by omega` 与
`rw [hk5v] at hdiag hgap` 之间）插桥：

```lean
        -- keep the s.k-form diagonal for the slot-form retirement (the rw
        -- below rewrites hdiag into `scsDiag 5 p q`, which the donors do not
        -- take: their own `hk5` premise re-derives the k = 5 face)
        have hdiag0 : scsDiag s.k p q := hdiag
```

（同 k6 分支 `hdiag0` 桥——assembly Evidence 陷阱 2 的 k5 版。）

**(c) gap-2 位**（基座 :12905–12906，`hx1P` 反支）：

```lean
          · exact pm12k5tCloseD2_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk5v
              hgap2 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (a5 + 1), Or.inl (by rw [ha5d]), hx1P⟩
```

（= 原 `hG6k5 j … ⟨vv (a5 + 1), Or.inl (by rw [ha5d]), hx1P⟩` 的头换名，
witness 项逐字。）

**(d) gap-3 位**（基座 :12941–12947，`hx4P` 反支）：

```lean
          · refine pm12k5tCloseD3_p35 hscs hdiag0 hdist hp hq hBB hE hFF hk5v
              hgap3 j ⟨cu, du, hcu⟩ ⟨cw, dw, hcw⟩ hupR
              ⟨vv (q % 5 + 1), Or.inr rfl, ?_⟩
            rw [(hdance5 (q % 5 + 1)).symm, hx45, hx4]
            exact hx4P
```

（原两 `?_` 中第一支 `vv (q%5+1) = vv (q%5+1)` 归一为 `rfl`，第二支的归一化
proof 逐字保留——`pm12k6rCloseD4` 接线同款。）

**(e) 树 docstring / 根注记**：更新为「`hG6k5` 槽已删；树唯一剩余槽 = hFeed」口径。

**(f) 根体**：`have hres : (FeedType ∧ G6k5Type) := by sorry` 收缩为
`have hres : FeedType := by sorry`（**全文件唯一 bare sorry**），消费行
`exact pm12HrootTree_p35 … hres.1 hres.2` → `… hres`。

## 4. 叶状态总表（对照 assembly-w1 DELIVERY §5.1 的四行记账）

| 装配-w1 §5.1 分支 | 本波处置 | 闭法 |
|---|---|---|
| k5 gap-2，witness `vv (a5+1)` 高（v4 高 / v3 高 / 双面内 三支） | **Closed**（`pm12k5tCaseA_p35` 单件三分层） | 执行期再定尺：W3c 草图的 SlotKill/AzGe+弦窗/PairRefine 三叶被 k6d2-rest 的三层 cascade（镖读 + 反证 + 三步链）在五元环上的移植整体取代——零新数值，叶内 `by_cases t4 = 0` → `by_cases t3 = 0` 两层深度 |
| k5 gap-3，q-wit `vv (a5+4) 高`（= 槽 `Or.inr` = `vv (q%5+1)`） | **Closed**（CloseD3 重标框架下的 CaseA） | 同一件 `pm12k5tCaseA_p35` 在偏移 `q % 5` 的实例化 |
| k5 gap-3，p-wit `vv (a5+1)` 高（= 槽 `Or.inl`） | **Closed**（CloseD3 的 `Or.inl` 支） | 恒等式 `vv (p%5+1) = vv (q%5+3)`（`hx1q`）把它变成重标 x3 → `pm12w3c2CornerY1_p35`（面内）/ `pm12k6rCaseBHigh_p35`（抬升）——W3c2/b2 预言的 TriChordFull 装配（~150–250 行）被重标 + 既有件镜像实例化取代（W4a 先例第五次重演） |
| 打包（换名脚手架 + 槽形收口件） | **Closed**（两件 CloseD2/D3） | 纯接线 |

（assembly 估算 ~400–650 行 = 实际交付 +683 行含 docstring ✓；assembly §5.1
风险注记「TriChordFull 23 钉装配面机械错」**未触发**——该角落被重标避免。）

## 5. `#print axioms` 原文（整文件轮，full_k5t.log；全套 30 条见 Evidence.md §3）

```
'_private.work.0.Kepler.Text.pmPlaneCrowding_p35' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.pm12HrootTree_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.work.0.Kepler.Text.pm12k5tCaseA_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.work.0.Kepler.Text.pm12k5tCloseD2_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.work.0.Kepler.Text.pm12k5tCloseD3_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
```

树全净（零 sorryAx）——`hG6k5` 退役在传递闭包意义下零 sorry；根含 `sorryAx`
= 唯一 FeedType 残差（全文件唯一 bare sorry :13877）。旁证：被实例化三次的
既有件 `pm12k6rCaseBFull_p35` standard-three（probe_r2 同款）。

## 6. diff 与 round-trip 校验

- `kit-pm12k5t.diff`：对 `pm12_stack6.lean` 的 unified diff，双头
  `--- a/pm12_stack6.lean` / `+++ b/pm12_stack6.lean`，9 hunks
  （kit 纯插入 + 签名删块 + 桥 + 两换名位 + docstring/注记 + 根体收缩 +
  文末 #print），821 行；沙箱 `patch -p1 --dry-run` OK；实 apply 后
  `cmp` 对 `patched.lean` **IDENTICAL**（见 Evidence.md §4）。
- 禁词扫描：本波**新增行**零 `sorry` / `admit` / `native_decide` /
  `open Classical`（唯一 `sorry` 项 = 根 FeedType 残差体，即基座根残差合取
  体的收编，census 1 → 1）；`set_option maxHeartbeats 20000000 in` 三处均在
  各件 docstring 之前。
- 主仓 tracked 零改动（本车道全程只读）；零 lake；`.lake/` 未触；禁写目录
  未写（LEAN_PATH 只读）。

## 7. 预算自报（终态）

- 工具调用 ≈ **72**（读档/快照 18、写件 6、splice/校验/diff 12、探针 2 截断轮
  + 1 整文件轮（各 1 发 + 轮询 ~12 发）、文档 6、杂 12）——120 限内。
- 墙钟 ≈ **100 min**（r1 19 min + r2 23 min + 整文件 31 min ≈ 73 min 编译
  墙钟；返工 1 轮 = r1 三组装配面机械错：FarCos 的 dist_comm 桥漏、CloseD3
  分支序倒置（槽析取首支是 `vv (p%5+1)`）、hduwv/hdguwv 支作用域）。
- 整文件轮终态：**RC=0 / 0 error / 0 sorry 新增**（唯一
  `declaration uses 'sorry'` = 根 FeedType 残差 :13877）；30 条 `#print axioms`
  全 standard-three 除根（含 sorryAx）与既有 sorryAx 载体外——原文见
  Evidence.md §3 与交付目录 `full_k5t.log`。

## 8. 合并信息（给编排者 3way 合并；与 feedfree lane 的属区交叠面）

### 8.0 基文件澄清（行数出入说明）

基 = `$S/pm12-assembly-w1/pm12_stack6.lean` **逐字节原样**（本车道零改动）。
`wc -l` = **39,756**；编排者口径 39,751 = 该文件减去 assembly-w1 文末追加的
5 行 axcheck/print 尾（4 条 `#print axioms` + 1 行 census 注释）后的正文行数
——正文与工单「pm12_stack6.lean」逐字相同，差值全在文末探针尾。
`patched.lean` = **40,439** 行 = 39,756 + 683 净增（`git apply --stat`：
1 file changed, **720 insertions(+), 37 deletions(-)**，唯一路径
`pm12_stack6.lean`）。

### 8.1 `pm12HrootTree_p35` 最终签名（work.lean :13339 起，逐字）

```lean
theorem pm12HrootTree_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hFeed : ∀ ax y1' y2' z1' z2' : V3,
        ((y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((z1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((z2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        azim 0 ax u y1' ≤ azim 0 ax u y2' ∧
        azim 0 ax u y2' ≤ azim 0 ax u w ∧
        azim 0 ax u y1' ≤ Real.pi ∧
        azim 0 ax y1' y2' ≤ Real.pi ∧
        azim 0 ax y2' w ≤ Real.pi ∧
        azim 0 ax w z1' ≤ azim 0 ax w z2' ∧
        azim 0 ax w z2' ≤ azim 0 ax w u ∧
        azim 0 ax w z1' ≤ Real.pi ∧
        azim 0 ax z1' z2' ≤ Real.pi ∧
        azim 0 ax z2' u ≤ Real.pi ∧
        azim 0 ax w y2' ≤ azim 0 ax w y1' ∧
        azim 0 ax w y1' ≤ azim 0 ax w u ∧
        azim 0 ax w y2' ≤ Real.pi ∧
        azim 0 ax y2' y1' ≤ Real.pi ∧
        azim 0 ax y1' u ≤ Real.pi ∧
        azim 0 ax u z2' ≤ azim 0 ax u z1' ∧
        azim 0 ax u z1' ≤ azim 0 ax u w ∧
        azim 0 ax u z2' ≤ Real.pi ∧
        azim 0 ax z2' z1' ≤ Real.pi ∧
        azim 0 ax z1' w ≤ Real.pi) : False := by
```

（= 固定面 8 项逐字 + `j` + `hu` + `hw` + `hFeed` 唯一槽参数，收尾
`Real.pi) : False := by`。feedfree 删 `hFeed` 时：整块 `(hFeed : ∀ ax …
Real.pi)` 参数删除、收尾改 `Real.pi) : False := by` 不变；本波改动不触该块。）

### 8.2 根残差终态（work.lean :13959–13986，逐字含缩进）

```lean
  have hroot : False := by
    have hres : (∀ ax y1' y2' z1' z2' : V3,
        ((y1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((y2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((z1' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        ((z2' : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0) →
        azim 0 ax u y1' ≤ azim 0 ax u y2' ∧
        azim 0 ax u y2' ≤ azim 0 ax u w ∧
        azim 0 ax u y1' ≤ Real.pi ∧
        azim 0 ax y1' y2' ≤ Real.pi ∧
        azim 0 ax y2' w ≤ Real.pi ∧
        azim 0 ax w z1' ≤ azim 0 ax w z2' ∧
        azim 0 ax w z2' ≤ azim 0 ax w u ∧
        azim 0 ax w z1' ≤ Real.pi ∧
        azim 0 ax z1' z2' ≤ Real.pi ∧
        azim 0 ax z2' u ≤ Real.pi ∧
        azim 0 ax w y2' ≤ azim 0 ax w y1' ∧
        azim 0 ax w y1' ≤ azim 0 ax w u ∧
        azim 0 ax w y2' ≤ Real.pi ∧
        azim 0 ax y2' y1' ≤ Real.pi ∧
        azim 0 ax y1' u ≤ Real.pi ∧
        azim 0 ax u z2' ≤ azim 0 ax u z1' ∧
        azim 0 ax u z1' ≤ azim 0 ax u w ∧
        azim 0 ax u z2' ≤ Real.pi ∧
        azim 0 ax z2' z1' ≤ Real.pi ∧
        azim 0 ax z1' w ≤ Real.pi) := by
      sorry
    exact pm12HrootTree_p35 hscs hdiag hdist hp hq hBB hE hFF j hu hw hres
```

（`hres` 类型 = 基座 `hFeed` 槽陈述逐字——即 8.1 的 `hFeed` 块去掉参数壳；
消费行尾是单个 `hres`。feedfree 合并后此处整块消失：`hroot : False := by
exact pm12HrootTree_p35 hscs hdiag hdist hp hq hBB hE hFF j hu hw`（若其
d = 3 分支无喂料可闭）或按其交付的接线行替换。唯一 bare sorry 位 = 上述
`sorry`，终态账：本波后 census 1（FeedType），feedfree 后预期 0。）

### 8.3 三件新件完整 private 陈述（work.lean :12353 / :12510 / :12744，逐字）

**(1) `pm12k5tCaseA_p35`**（叶；全前提面）：

```lean
private theorem pm12k5tCaseA_p35 {ax u y1 y1' w x3 x3' v4 v4' : V3}
    {t1 t3 t4 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hx30 : x3 ≠ (0:V3)) (hv40 : v4 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : ((y1' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht1 : (0:ℝ) < t1)
    (hx3 : x3 = x3' + t3 • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht3 : (0:ℝ) ≤ t3)
    (hv4 : v4 = v4' + t4 • ax)
    (hv4o : ((v4' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht4 : (0:ℝ) ≤ t4)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hx32 : (2:ℝ) ≤ ‖x3‖) (hx3a : ‖x3‖ ≤ 2 * h0)
    (hv42 : (2:ℝ) ≤ ‖v4‖) (hv4a : ‖v4‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hdwx : (2:ℝ) ≤ dist w x3)
    (hdxv : (2:ℝ) ≤ dist x3 v4)
    (hdvu : (2:ℝ) ≤ dist v4 u)
    (hdwv4 : (2:ℝ) ≤ dist w v4)
    (r01v4 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ))
    (r12u : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r12x3 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((x3 : V3) : Fin 3 → ℝ))
    (r12v4 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ))
    (r34w : (0:ℝ) ≤ (crossProduct ((v4 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r34y : (0:ℝ) ≤ (crossProduct ((x3 : V3) : Fin 3 → ℝ)
        ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ)) :
    False := by
```

（体 = 三层 `by_cases t4 = 0` → `by_cases t3 = 0`；~150 行，见 kitblock。）

**(2) `pm12k5tCloseD2_p35`**（d = 2 槽形退役；槽面逐字）：

```lean
private theorem pm12k5tCloseD2_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk5 : s.k = 5) (hgap2 : q % 5 = (p % 5 + 2) % 5)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hwit : ∃ xm : V3, (xm = vv (p % 5 + 1) ∨ xm = vv (q % 5 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) = 0)) :
    False := by
```

**(3) `pm12k5tCloseD3_p35`**（d = 3 槽形退役）：与 (2) **逐字同形**，唯一
差异 = gap 前提行：

```lean
    (hk5 : s.k = 5) (hgap3 : q % 5 = (p % 5 + 3) % 5)
```

（两件体：固定面 boilerplate + `obtain ⟨xm, hxm, hxoff⟩ := hwit` +
`rcases hxm with hxm | hxm` 双支；~225 行/件，见 kitblock / work.lean
:12510–12743 / :12744–12980。）

### 8.4 属区交叠的精确边界（给合并）

| 属区 | 本波触碰面 | feedfree 合并动作 |
|---|---|---|
| 树签名 `hFeed` 参数块 | **未触**（本波只删其后的 `hG6k5` 块，见 8.1） | 直接删 `hFeed` 块 |
| k5 分支（`hdiag0` 桥 + 两换名位，work.lean :13460/:13590/:13627） | 本波独有 | 零交互，保留 |
| k6 d = 3 分支（feed 反证收口 :13642 起） | **未触**（逐字 = 基座） | feedfree 重写区 |
| 根 `have hres` 块 + 消费行（8.2） | 本波收缩为单 FeedType | feedfree 终态整块替换 |
| 注记两处（树 docstring 尾、根注记 :13937–13960） | 本波更新为「唯一残差 = hFeed」 | feedfree 落地后再更新 |
| kit 区（:12296–13309） | 本波纯插入（三件 pm12k5t*） | 零交互，保留 |
