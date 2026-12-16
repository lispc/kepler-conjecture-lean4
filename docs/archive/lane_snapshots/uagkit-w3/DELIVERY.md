# DELIVERY — uagkit-w3：修复 uagkit-w2 破损 LA30 patch

- 车道：uagkit-w3（修复车道；修 w2 中断留下的未验证 patch）
- 基线：`d7a07a11`（**当前 HEAD `9f345486` 的 LA30 与基线逐字节相同**——
  `git show <rev>:LocalAuto30.lean | sha1sum` 两边均 `b674e9ad…`；期间仅 LA29 变动，
  LA30 不 import LA29，patch 目标稳定）
- 交付物：`patch.diff`（+378/−8，单文件 `lean/Kepler/Text/LocalAuto30.lean`；
  `patch -p1 --dry-run` 对基线验证通过，应用结果与工作文件逐字节相同）
- 性质：**只动证明战术层，零陈述改动、零新增 axiom/sorry/native_decide**。
  段内 21 个 `isScsV39` conjunct 的 refine 对位、所有 `show` 的 defeq 均沿用 w2 原设计，
  逐条核对无误（见下「核验范围」）。

## 修错记录（相对 w2 patch）

### 编排者清单内的 4 类（全部战术级）

1. **`:1221` rw 模式消失**（`override_symm_p30` 正支）：
   内层 `by rw [psort_symm_p30 k x y]; exact h` 的目标已变为
   `psort k u = psort k (y, x)`，其中不存在 `psort k (x, y)` 模式（第一步
   `rw [if_pos h]` 已改写目标）。改为项级 transport：
   `if_pos (h.trans (psort_symm_p30 k x y))`。
   负支 `:1222` 的 `rw [← psort_symm_p30 …]; exact h` 方向正确，未动。

2. **`:1317` / `:1321` / `:1450` / `:1454` 重复 rw**（cs1 的 bm 对称支、
   cs2 的 am 对称支，各正负两半）：目标两侧是**同一个** if 项（
   `… x y = … y x` 只是参数不同），`rw [if_pos hlt]` 一次即同时消费两处，
   第二个 `rw` 无模式可寻。删去每处的第二个 rw（4 处）。

3. **`hs` Unknown ×14**（`:1334`–`:1549`）：根因是 `obtain ⟨…⟩ := hs`
   把原假设消耗掉，下游 14 处 `am/bm/a/b/J_psort_p30 s hs hp`、
   `C_LE_2_IS_SCS_p30 s i j c hs …` 全部失名。修法：两处 `obtain` 前各加
   `have hs' := hs`，destructuring 改取 `hs'`，原 `hs` 留在上下文
   （cs1 `:1299`、cs2 `:1432` 附近）。

4. **`:1351` / `:1362` Invalid projection**：`hch : ∀ i j, a≤am ∧ am≤bm ∧ bm≤b`
   只有 3 个 conjunct，`.2.2` 已是 `bm x y ≤ b x y`，原作者多写了一层 `.1`。
   删 trailing `.1`（2 处）。

### 被 `hs` 失名掩盖、修完第 3 条后浮出的 3 处方向错（同属战术级）

w2 的清单没列这 3 条——此前 `hs` 先报错，elaboration 在 `hs` 实参处就失败，
`hp` 方向问题被遮住：

5. cs1 `:1335` calc 步 `s.am x y = s.am i j` 需要 `(am_psort_p30 s hs hp).symm`；
   cs1 `:1360` calc 步 `s.bm x y = s.bm i j` 需要 `(bm_psort_p30 s hs hp).symm`。
6. cs2 `:1502` calc 步 `_ = s.bm x y` 需要 `bm_psort_p30 s hs hp`（原来多写了
   `.symm`，与上两步恰好相反）。

### 结论

w2 的「5+ 真实证明错误」实计 **4 类 22 个错误点**（rw ×5、hs ×14、projection ×2
+ 掩盖的方向错 ×3——按 error 计 21 条 + 修复后新浮现 3 条，最终修复 24 处编辑），
**全部是战术层，无路线级 blocker**。w2 的数学设计（21 conjunct refine 对位、
psort kit 复用、override 对称/周期闭包、`Set.ncard_le_ncard` 收口）经逐行核验成立。

## 核验范围（除错误点外逐行复查）

- `isScsV39` 21 conjunct 顺序（LocalAuto1.lean:361）与两个 `refine` 逐位对位；
- `restrictionCs1V39/Cs2V39`（LocalAuto1.lean:916-925）字段替换与每个
  `show` 的 defeq；
- `hch` 3 分量 / `hsym` 5 分量的全部投影下标（`.1`、`.2.1`、`.2.2.1`、
  `.2.2.2.1`、`.2.2.2.2` 等）逐一核对；
- `a/b/am/bm_psort_p30`、`J_eq_of_psort_p30`、`C_LE_2_IS_SCS_p30` 的结论方向
  与每个调用点的 calc/rw 方向逐一核对；
- 文件未引入对 LA29/新落库内容的依赖（import 面 = LocalAuto1 + Mathlib，不变）。

## 验证（产物 logs/ 目录）

1. `build_fix2.log`：全量直编修复版 LA30 —— **RC=0，error 0**；唯一 warning 是
   基线在案的 `UAGHHBM_p30` `sorry`（`:1574`，本 patch 未触碰）。
2. `final_gate.log`：对**交付 patch.diff 应用后的文件**（与工作文件逐字节相同）
   直编 + 双 `#print axioms` —— RC=0、error 0：
   - `isScs_restrictionCs1V39_p30`：`[propext, choice, Quot.sound]`（标准三）
   - `isScs_restrictionCs2V39_p30`：`[propext, choice, Quot.sound]`（标准三）
   零 `sorryAx`。
3. `patch -p1 --dry-run` 对基线 LA30 应用检查通过（见上）。

## 主仓零改动

全程只在 /tmp/uagkit-w3/ 工作；主仓 tracked 文件零写入（工作期间编排者正常落库
5 笔 docs/LA29 提交，与本车道无关）。
