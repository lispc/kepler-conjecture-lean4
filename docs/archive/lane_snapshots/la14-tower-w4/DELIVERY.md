# DELIVERY — lane la14-tower-w4（LA14 ZLZTHIC 塔 波 4 = 连续性 kit 桥助件优先架构）

基线 HEAD `82cf7083`；主仓 tracked 零改动；cwd `/tmp/la14w4/`。

## 0. 一句话结论

**本波 0 件闭合（own-sorry 33 → 33 持平）。桥助件优先架构（B6-unify simp 层）经
19 轮编译验证有效但不足——错误从 50 降至 25 后停在 V3-coe 双形态根因。
判定：该墙需要新 tactic 层。**

## 1. 判定：该墙需要新 tactic 层

V3 (WithLp 2 (Fin 3 → ℝ)) 的 Lean 4 elaborator 创建**上下文依赖的 coe 表示**：
同一数学项 `(x + y : V3)` 在不同上下文分别落地为 `(x + y).ofLp`（投影形）和
`(WithLp.toLp 2 (x.ofLp + y.ofLp)).ofLp`（toLp-再注入形）。`rw`/`simp` 的
语法匹配跨形态失败（即使项是 DEFEQ 的）。

**simp-only 桥层**（B6-unify: `WithLp.ofLp_add/ofLp_smul + dotProduct_add/
dotProduct_smul + smul_eq_mul`）已验证：
- 有效减错 50 → 25（hE12/hE21/hcomb/hpn/hqn 均因之闭合）
- 但余 25 个错误仍在 cos_sin h1↔GOAL、0_or_pi coplanar_triple、
  a0 hv3n/hv4n simpa、master hident exact-hs 等处的 coe-形态不匹配

**建议波 5 新 tactic 层**（三选一）：
1. `V3Coe.canonicalize`：递归展开 toLp-ofLp 对，统一到 Pi-level 规范形
2. `V3Coe.canonicalGoal`：目标+假设双侧同时 canonicalize 后再 rw/linarith
3. 定义 `V3.dot`/`V3.cross`/`V3.norm` 为**新原语**（绕开 WithLp-coe 争用），
   并为之建立完整的线性/交叉/范数代数（脱离 WithLp 层）

## 2. 验证底线

| 项 | 值 |
|---|---|
| Work.lean = HEAD | RC=0 / 0 error / 33 sorry ✓ |
| B6 probe (probe_b6.lean) | RC=0 / 0 error ✓ |
| 调试态代码 | Kit-draft-w5cA4.lean（595 行，波 5 完整起点） |
| 调试轮次 | c1-c3 + p0（~20 轮整文件编译 + 1 轮探针） |

## 3. 波 3→4 进展对比

| 轮次 | 方法 | 错误数 |
|---|---|---|
| w2 交付 | 无 cos_sin/0_or_pi（sorry 兜底） | 0（33 sorry 持平） |
| w3 初 | 全部写入 + 逐卡点磨 | 50 |
| w3 末 | 14 轮修复 | 33 |
| w4 初 | 桥助件优先（B6-unify 内置） | 50→33 |
| w4 末 | + coplanar_triple coe-fix + nesting fix + comm-form fix | **25** |

## 4. 预算自报

工具调用 ~100/120；wall ~2h40m/3h。诚实交 0 闭合 + 判定（需新 tactic 层）
+ Kit-draft 595 行。
