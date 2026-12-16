# DELIVERY.md — sqrt-crosszero-w1（2026-11-30 收线）

车道：`sqrt-crosszero-w1`（用户 2026-11-30 明批「发」；WKGUESB route B 进证书族排产前的
最后一个前置：sqrt 通道跨零 = mv2 移交缺口 2）。工具链 **Lean 4.32.2**（Mathlib =
`.lake-432` 池冻结版）；工作区 `/tmp/sqrt-crosszero-w1/`；**主仓 tracked 零改动**
（收工 `git status --porcelain` = 空）；产物交 `patch.diff`。

---

## 0. §7.2 口径（开工即钉）

| 项 | 内容 |
|---|---|
| 原命题（工程件） | B4（`48bb13b5`）之后 WKGUESB case-140 的唯一残留：f_gamma 构建在含负下端的 sqrt 实参区间上失败（`sqrtUnaryBox`/镜像 `sqrt_box` 的 `0 < I.lo` 前提）。目标 = 修成 sound 且可行 ⇒ E2E 闸：case-140 f_gamma 全 cell 构建通过 + 忠实搜索（帽 64）0 未闭。 |
| 当前方法 | 诊断先行 ⇒ **守卫 + 分裂**（工单方案 (a)）：镜像 `j_sqrt`/`j_inv` 加跨零守卫（`SqrtCrossZero`/`InvCrossZero`，`AssertionError` 子类，既有 harness 行为兼容），搜索叶规则改为「任一析取构建失败 ⇒ 强制分裂」，即叶上全析取构建通过。**Lean kit 零改动**——诊断证明这是唯一 sound 且成本最低的组合（见 §1.3）：`hComp6` 强制 `Ib ⊇ VBq6 Ja`，跨零 VB 下任何 UnaryBox 不可存在（sqrt 一阶通道在 0 处无界）；而 DELTA 自身认证盒严格正 ⇒ 无真奇异 ⇒ 分裂 2 层即 discharge。工单预案 (b) 换形、(c) 分支证书均不需要。 |
| HOL 原版证明对象 | azure `check_cell`/`m_taylor` 对 sqrt 输入区间同样要求正下端（跨零时其搜索以更深二分 discharge）；本件 = 我方表示层对同一语义的守卫化，无独立数学对象。 |
| 证书单位/信任类别 | 无新证书构造：`sqrtUnaryBox`/`invUnaryBox`（`InvSqrt.lean`）逐字节不动，其前提（两通道 `0 < I.lo`；inv 的 `0 < I.lo ∨ I.hi < 0`）由守卫保证只在可满足时构建。 |
| 终止参数 | 同 mv2/B4：帽 64、最宽轴中点二分（实测 181 s）。 |

## 1. 诊断（交付验收项 1；判：完成，带两项对 B4 的勘误）

### 1.1 精确位点（`logs/diag_sqrt.log`、`logs/guard_firing_cells.json`）

真实失败 cell = **2 个**（root + 1 个 depth-1 子盒），非 B4 快照所称「3 个最深对角
cell」：

| cell | 深度 | box lo | 首个失败（构建序） |
|---|---|---|---|
| root | 0 | [7.513370, 4.0401, 5.1752, 7.513370, 4.0, 4.0] | DIH2 内 `sqrt(4·x2·DELTA)` |
| root·x5 左半 | 1 | [7.513370, 4.0401, 5.1752, 7.513370, 4.0, 4.0]–x5∈[4,5.1752] | 同上，Ic=[4376.079]，Ib=[−41.09, 8793.25] |

- 位点表达式：`DIH_i = π/2 + atn(−d4_i·inv(sqrt(4·x_i·DELTA)))`（`expr.py:218`），
  f_gamma 构建序第一个 raise = DIH2 的 sqrt 子节点：**值通道 Ic = [5020.17219724,
  5020.17219724] 严格正，VB（膨胀盒）= [−546.274185096, 10586.6185796] 跨零** ⇒
  `sqrt_box` 的 `isqrt_floor` 断言失败（守卫前提 `0 < I.lo` 不可满足）。
- **为何跨零 = 纯膨胀 slop，非奇异**：同 cell 的 DELTA 自身认证盒 VB = [38.81,
  504.77]（中心精确值 271.7911…），即 DELTA 在整盒有严格正认证下界；跨零发生在
  **mul 子节点 `4·x2·DELTA` 的通道算术**：值 5020.17 vs slop（Σw|g| + errq/2）=
  5566.4（逐轴 w|g|：x2 1327.7、x5 1229.3 为宽轴主导）。**B4 DELIVERY §8.1 的
  「需 sqrt 域推理或复数步」猜测被证否**——不需要任何 sqrt 域推理：分裂即 discharge
  （root 需 2 层、子盒 1 层；ε 有理可达）。
- **新发现（mv2 姊妹雷实锤 LIVE）**：同 root cell 的 DIH1 参数 `inv(sqrt(4·x1·DELTA))`
  处，sqrt 子节点本身构建成功（子 VB.lo = 997.5 > 0），但 **sqrt 复合 jet 自己的
  VB = [−285.82, 469.48] 跨零**；pre-guard 镜像的 `IV.inv` 在此**静默产出符号翻转的
  垃圾区间**（无任何断言；真值域 [0.0079, 0.0316] 不被垃圾区间 [−0.0035, 0.00213]
  包含 ⇒ 非过近似）。守卫前该垃圾参与构建后流入后续节点。

### 1.2 勘误（B4 快照，机器证据为准）

1. **「3 个最深对角 cell（root + 2 子盒）」不成立**：真实失败 cell = 2 个（root +
   1 个 depth-1 子盒）；「3」来自 B4 的 instr 脚本把 root 评估两次（循环外 1 次 +
   栈内 1 次）。且失败 cell 在**搜索树顶部**（深 0/1），与 x2≈x3 对角区的深叶无关。
2. **B4 快照 `work/jet6_v2.py` 已被宽版覆盖**：unlock 重放若按其脚本 `import jet6_v2`
   作「冻结核」会得到 0 个 blocked（宽 atn 不再 assert）——冻结核必须取 git
   `48bb13b5^` 的 pre-wide 镜像（本车道以 `work/jet6_v2_frozen_b4.py` 固定）。
   用冻结核重放：13/13 路径与 slack 逐位复现（§3）。

### 1.3 为什么 kit 零改动是完备修复（本件核心定性）

- `hComp6`（kit:1172）前提 `hbincl : ∀ x, VBq6 Ja.mem x → Ib.mem x` 强制
  `Ib ⊇ VBq6 Ja`：VB.lo < 0 ⇒ 任何可用 Ib 跨零 ⇒ sqrt UnaryBox **原理上不可存在**
  （`first_mem` 要求覆盖 `deriv sqrt t = 1/(2√t)`，t→0⁺ 无界）。**在同一 cell 上
  不可能通过加宽变体修复**——唯一 sound 路线 = 让子 jet 的认证 VB.lo > 0 =
  调用侧守卫 + 分裂（工单方案 (a) 的 sound 读法：区间不能「切到 [ε,·]」，只能
  要求其形状并强制分裂）。
- 分裂终止性：DELTA 的 mul 通道 slop 随盒宽线性收缩、值通道收敛到真值（严格正）
  ⇒ 有限深度 discharge。实测：root 2 层、子盒 1 层，全树仅 +2 叶。

## 2. 变体落地（判：PASS）

- `lean/scripts/qitnpeaemit/jet6_v2.py`：**+32 / −0 纯新增**，3 个 `@@` hunk，
  双侧 `a/lean/… b/lean/…`；`git apply --check` PASS 于 `8a713f79`。
  - `class SqrtCrossZero(AssertionError)` / `class InvCrossZero(AssertionError)`
    （子类化 AssertionError ⇒ 既有 harness 的 build-fail 语义不变）；
  - `j_sqrt` 两通道守卫：`Ic.lo·DEC² ≥ 1 ∧ Ib.lo·DEC² ≥ 1`（即严格正且在 2⁻²⁵⁶
    网格上能给出正外盒——与 kit `sqrtUnaryBox` 两处 `0 < I.lo` 前提逐条对齐）；
  - `j_inv` 两通道守卫：`Ic.lo > 0 ∨ Ic.hi < 0`（及 VB 同款）——与 kit
    `invUnaryBox` 前提逐条对齐；封堵 §1.1 的静默垃圾雷。
- **Lean kit 零改动**（`QitnpeaKit6.lean` / `InvSqrt.lean` 均不动）：4.32 岛重编
  rc=0 / 0 error（9.54 s，3.40 GB），10 条声明 `#print axioms` 全 =
  `[propext, Classical.choice, Quot.sound]`（`logs/kit_audit.out`）。
  发射面不受影响：守卫保证最终叶全部区间严格正，既有 `sqrtUnaryBox`/`invUnaryBox`
  发射前提全部可满足；`emit_leaf_v2.py` import 的正是本镜像 ⇒ 发射侧同步受保护。
- 发射器宽探针 `WideAtnProbe.lean` 重编 rc=0（见 §5）⇒ 镜像改动不破坏发射面。

## 3. E2E GO 闸（WKGUESB case-140；判：**GO**）

`work/search_wkguesb_guard.py`（B4 忠实镜像 + 守卫叶规则）：

| 指标 | B4 基线 | 本件守卫搜索 |
|---|---|---|
| 叶数 | 288 | **290**（+2 = 两个 build-fail 子树强制分裂的净增） |
| 最大深度 | 17 | **17**（不变） |
| 未闭 | 0 | **0** |
| 墙钟 | 154 s | 181 s（含逐叶 JSON 记录） |
| f_gamma 闭叶 | 199 | 199（逐 cell 一致） |
| sqrt_x2−sqrt_x3 闭叶 | 86 | 88（+2 = 被强制分裂的 cell 改由该析取闭合） |
| sqrt_x2−sqrt_x5 闭叶 | 3 | 3 |

- **全叶全析取构建通过**：叶规则 = 「任一析取构建失败 ⇒ 强制分裂」；
  终叶统计 `guard_splits=10`（全部在 root 子树 2 层内），无任何叶触帽
  （`logs/wkguesb_guard.log`、逐叶记录 `logs/wkguesb_guard_leaves.json`，
  含精确分数上界，供后续发射直用）。
- 守卫触发位点（`logs/guard_firing_cells.json`）：root 与 x5-左子盒首触均为
  `InvCrossZero`（DIH1 参数：Ib=[−285.82, 469.48] / [−48.88, 220.35]），
  其后 DIH2 的 `SqrtCrossZero`（diag 日志）。分裂后全部 discharge。
- **GO 依据**：f_gamma 在全部 290 终叶构建通过、帽 64 内 0 未闭、无真奇异
  （DELTA 认证下界 38.81 > 0）。**未外推**：不说 WKGUESB 全 case 族已闭；
  不改 B4 的 288 叶口径本身（其正确性见 §4 审计）。

## 4. B4 口径污染审计（新增强制项；判：B4 288 叶闭包**未被垃圾污染**）

- B4-replica（`work/audit_b4_inv_garbage.py`：逐字节 B4 语义 + 跨零记录探针）
  复现 **288 叶 / 155 s**，全树跨零事件 = **inv 27 次、sqrt 2 次**——即 pre-guard
  镜像在 case-140 搜索中确有 29 处跨零（inv 的 27 处全部静默构建垃圾区间）。
- 带事件的叶仅 1 个（tag `RLR`，depth 2）：定点重放显示该叶 f_gamma 构建含
  4 次 inv-VB 跨零，垃圾通道产出 upper = **+5.94e8（正值）**——垃圾只能把
  f_gamma 推成「垃圾正值」，不可能伪造负上界假 PASS；该叶最终由 disjunct 1
  （sqrt_x2−sqrt_x3，其构建期 0 次触发，sqrt 只作用于坐标盒 [4, 6.35] 结构性无跨零）
  闭合 ⇒ 判定 sound。
- 按 closing-disjunct 归因全量复验（`work/audit_b4_per_disjunct.py`，
  `logs/b4_per_disjunct_audit.log`）：**closing disjunct 消费跨零 = 0**。
  ⇒ B4 的 288 叶判定值全部 sound；本件守卫把「运气好」变成「有守卫」。
  （审计脚本首版旗标条件 `str(None)` 真值 bug 已修，重跑版为准。）

## 5. 逐位 parity + 回归（判：全 PASS）

- **守卫零值漂移**：`work/parity_guard_compare.py` —— 守卫搜索 290 叶的闭合析取
  上界用 pre-guard 基线镜像逐叶重算，精确分数字符串比对：**290/290 diff = 0**
  （`logs/parity_guard_compare.log`）。合成单元测试：守卫区间上新/旧镜像通道
  逐位一致、跨零区间按预期类型 raise（`logs/guard_unit.log`）。
- **B4 17 行 Lean/Python parity 复跑**：`parity_mirror_guard.py` vs
  `parity_probe.lean`（4.32 岛，池内 kit）—— **diff = 0**（`logs/parity_*.txt`）。
- **QITNPEA 13 件 unlock 复跑**（frozen = `48bb13b5^`，wide = 本件守卫镜像）：
  **13/13 UNLOCKED**，路径与 slack 与 B4 基线逐位一致
  （`logs/qitnpea_unlock_guard.log`）——守卫在这些子树零触发，行为保持。
- **回归**：`C549CornerLeaf.lean`（36,893 行既有叶证书）对池内 kit 重编
  **rc=0 / 0 error / `c549_corner_leaf_pass` = [propext, Classical.choice,
  Quot.sound]**（90.4 s / 8.05 GB）；`WideAtnProbe.lean` 重编 rc=0 /
  `smoke_slack` 标准三（5.4 s / 3.34 GB）。
- certtm 全程 hold（纯区间镜像 + 搜索，未触碰 TM/bb_arb）。

## 6. 交付物（`patch.diff`，`git apply --check` PASS 于 `8a713f79`）

| 文件 | 变更 | 内容 |
|---|---|---|
| `lean/scripts/qitnpeaemit/jet6_v2.py` | **+32 / −0（纯新增，3 hunks）** | `SqrtCrossZero`/`InvCrossZero` 守卫类 + `j_sqrt`/`j_inv` 四条通道守卫（AssertionError 子类，harness 兼容） |

无 Lean 文件改动；无发射器改动。快照另含：守卫搜索与逐叶记录、两份 B4 口径审计、
诊断脚本、冻结核 `jet6_v2_frozen_b4.py`（git 48bb13b5^）、
`parity_guard_compare.py`、env432.sh。

## 7. 数字出处与复现（本快照 `work/`）

- 岛环境：`source work/env432.sh`（LEAN_PATH = 本车道池 → `.lake-432` → 4.32 包；
  池复制式自 B4 池，0 symlink）。
- Kit 重编：`lean -R pool432 -o pool432/Kepler/Text/TaylorSecond/QitnpeaKit6.olean
  pool432/Kepler/Text/TaylorSecond/QitnpeaKit6.lean`（guard_wait 全程）。
- 诊断：`python3 -I work/diag_sqrt.py`（→ logs/diag_sqrt.log）；
  `python3 -I work/probe_slop.py`（slop 结构；注意其 x3–x6 行有 id 复用假象，
  引用以 diag 日志为准）。
- E2E：`python3 -I work/search_wkguesb_guard.py`（→ logs/wkguesb_guard.log +
  wkguesb_guard_leaves.json）。
- 审计：`python3 -I work/audit_b4_inv_garbage.py`；
  `python3 -I work/audit_b4_per_disjunct.py`。
- parity：`python3 -I work/parity_mirror_guard.py`；`lean -R pool432
  work/parity_probe.lean`；`diff`；`python3 -I work/parity_guard_compare.py`。
- unlock：`python3 -I work/qitnpea_unlock_guard.py`。
- 回归：重编 pool 内 `C549CornerLeaf.lean` / `WideAtnProbe.lean`。

## 8. UNRESOLVED / 移交项

1. WKGUESB 其余 case 族与完整 prep-cell 覆盖（逐 case 重跑；本件只证 case-140）。
2. WKGUESB f_gamma 叶 DAG 的发射与 4.32 叶编译（发射器 + 镜像守卫已就绪；
   逐叶记录 `logs/wkguesb_guard_leaves.json` 即发射输入）。
3. `docs/priority-queue.md` 回写（编排者动作）：mv2 移交缺口 2 结案指向本快照；
   B4 快照两条勘误（§1.2）随日志入档；本 DELIVERY §3/§4 数字只引用不抄。
4. 镜像今后新增一元算子一律沿用本件守卫形态（AssertionError 子类 + 与 kit 前提
   逐条对齐）；`IV.inv` 的静默垃圾是本次抓到的实例，非孤立风格问题。
