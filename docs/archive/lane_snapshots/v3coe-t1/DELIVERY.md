# DELIVERY — lane `v3coe-t1`（V3-WithLp-coe 形态规范化工具层）

- 基线 HEAD：`2fc3cf91`；主仓 **tracked 零改动**（`git status --porcelain` 空，
  仅向 `.lake/build/lib/lean/Kepler/Text/` 放了 2 个**未跟踪构建产物** `V3Coe*.olean`
  供探针 import —— 等价于验收后 lake 的自然产物位置，可随时删除）。
- cwd `/tmp/v3coe/`；kit 落 `~/c17_backup/lane_snapshots/v3coe-t1/`。
- 全程 standalone `lean`（禁 lake build / auto_gate / 官方地图）；`nice -n 19`；
  自有 lean 并发 ≤2。

## 0. 一句话结论

**工具层建成并达硬指标**：`V3Coe`（`v3coe` simp-set + `canonicalize` +
`canonicalGoal`）自证 RC=0 / 0 error / 0 sorry / 新增引理 axiom = 标准三；
la14 重建 25 错态套用后 **32 → 5 错（达标）**，且 **coe-形错误残留 = 0**
（余 5 全是 la14-w4 原有的草稿算术/三角收尾债，非本工具病根）；la34 抽样
50 → 43，代表性 3 站点 **2 清 1 不适用**（逐站点判定见下）。

## 1. 交付物

`$S=~/c17_backup/lane_snapshots/v3coe-t1/`

| 件 | 说明 |
|---|---|
| `V3Coe.lean` | **工具层正本**：`v3coe` set 注册（15 条 Mathlib coe/垃圾形引理）+ 2 条自证 bridge（`inner_eq_dotProduct` / `norm_sq_eq_dotProduct`）+ `canonicalize` + `canonicalGoal` |
| `V3CoeAttr.lean` | 配套：仅 `register_simp_attr v3coe`（**必须独立模块**，见 §2.1）。两文件均只 import Mathlib |
| `Evidence.md` | 三案试错、逐轮错误数、la34 逐站点对照、API/陷阱档 |
| `Work/` | `ProbeDebug.lean`（la14 25 错态重建基线）、`ProbeLa14V3.lean`（套工具终态）、`ProbeLa34V3.lean`（la34 抽样探针）、`SmokeV3Coe.lean`（10 例冒烟+axioms 探针）、`MicroInner.lean`、`AttrTest*.lean`、`build.sh`（一键复跑） |
| `logs/` | 每轮编译日志（la14 `p14_r1..r5/r6/final`、la34 `p34_r1`、工具层 `v3_r1..r9`、基线 `r1_debug_baseline`） |

## 2. 工具层（案 1+2 组合；案 3 判定不需要）

### 2.1 文件结构（两文件是硬约束，不是风格）

`register_simp_attr` 的注册 initialize 仅在模块被 import 时生效；**声明属性的
文件内不能使用该属性**（Mathlib `Tactic/Attr/Register.lean` 头注原话：
"in Lean 4, one cannot use an attribute in the same file where it was declared"；
本波 `AttrTest2/3/4` 四连探针实证）。故 `V3CoeAttr.lean`（注册）+ `V3Coe.lean`
（消费）双文件。`V3Coe.lean` import 的 `V3CoeAttr` 只 import Mathlib ⇒
**对 Kepler 零依赖、零环、零 trace 风险**（验收落库时两文件同 put 到
`lean/Kepler/Text/` 即可）。

### 2.2 规范形契约（`v3coe` set）

- 结构层运算被投影 → Pi 层运算：`WithLp.ofLp_add/sub/neg/zero/smul`；
- 再注入形消灭：`WithLp.ofLp_toLp`（`(toLp f).ofLp → f`）与
  `WithLp.toLp_ofLp`（`toLp (ofLp x) → x`）——**双向无环**（四条 kill + 五条 push，
  各自严格降 coe 嵌套；B6 层缺的正是前者的完整版）；
- toLp 包 Pi 层运算 → 表面 WithLp 运算：`WithLp.toLp_add/sub/neg/zero/smul`；
- 两级垃圾形：`sub_zero / add_zero / zero_add`；
- 桥：`inner ℝ x y → x.ofLp ⬝ᵥ y.ofLp`、`‖x‖² → x.ofLp ⬝ᵥ x.ofLp`
  （与 Kepler `inner_eq_dot`/`norm_sq_eq_dot` 同向；Mathlib-only 版）。

### 2.3 Tactic API

```lean
import Kepler.Text.V3Coe
open Kepler.Text.V3Coe

canonicalize        -- 目标侧归一（= try simp only [v3coe]，no-op 安全，适合 rw 热点前撒）
canonicalGoal       -- 目标 + 全部非依赖 Prop 假设逐位归一（每位置 try/catch，永不失败；
                    --   顺带 beta-归约、rfl 收尾）
```

Tower 侧把自己的桥挂进集合（**推荐模式**）：

```lean
attribute [local v3coe] dot3_eq_p14 coe_add_p14 coe_smul_p14 coe_zero_p14
-- 需要 Pi 层点积代数时再考虑 inner_eq_dot / norm_sq_eq_dot（注意：与 V3 点积引理互斥，见 Evidence §5）
```

内部实现：`canonicalGoal` 为 elab 级——`Simp.getSimpExtension? `v3coe` 取集合，
对 `getNondepPropHyps` 逐一 `simpGoal … (simplifyTarget := false)`（catch 保护），
最后 `simpGoal (simplifyTarget := true)` + `MVarId.refl` 尝试；`failIfUnchanged := false`。

## 3. 验收量化（硬指标）

### 3.1 工具层自证

| 项 | 值 |
|---|---|
| `V3CoeAttr.lean` + `V3Coe.lean` standalone | RC=0 / 0 error / **0 sorry**（`logs/v3_r9.log`） |
| `SmokeV3Coe.lean`（10 例） | 全绿（唯一 warning 是预期 no-op 例的 linter） |
| axioms（`#print axioms` 原文） | `[propext, Classical.choice, Quot.sound]` ✓ |

### 3.2 la14（Kit-draft-w5cA4 25 错态）

重建口径：`ProbeDebug.lean` = la14-w4 `Work.lean` HEAD + `Kit-draft-w5cA4.lean`
完整拼接（修好草稿头部未闭合块注释、四目标体按依赖序接线）。基线 **32 错**，
其错误类型/列号与 la14-w4 `logs/c3.log`（25 错态）逐一吻合。

| 轮 | 关键措施 | 错数 |
|---|---|---:|
| base | 重建 | 32 |
| r1 | `simpa only [v3coe]` 修 coplanar_triple 断言 ×3；`mul_ne_zero` 结合律修 ×2 | 20 |
| r2-r4 | dot 名方向审计；`canonicalGoal` 置于 refine 双枪前解锁 `rw [hp,hq]` 双形；cast 方向；**hAB 补 v3coe**（inner→Pi-dot 展开）；hnorm/hge0 重构 | 21 |
| r5 | 上述合流 + hTneg comm + hp0 显式逆消 | **10** |
| r6 | 分支 `linarith [Real.pi_pos]`；hmpos 解构；hge0←hCS | **5** |
| final | （r7 三角实验回退） | **5 ✓** |

**余 5 错根因（全部非 coe-形，la14-w4 25 错态里同型存在）**：
`1633` hcos 终式缺 sin²+cos² 收尾装配；`1676` refine_1 一处 `⬝ᵥ` 双实例路径残形；
`1836/1933` n<0 分支 `↑n*π` 乘法原子的 linarith；`1991` hid 除法收尾。
**coe-形（本工具靶面）残留 = 0。**

### 3.3 la34 抽样（≥3 站点）

整探针 50 → **43**。逐站点：

| 站点 | 结果 | 判定 |
|---|---|---|
| `e1Fan_eq_p34`（WithLp-eta，r14:778） | 清除 | ✅ `canonicalize` 适用 |
| `mem_affSpan3_iff_p34` hdir（lambda-app 阻塞 vsub，r14:952/955/958） | 清除 | ✅ `canonicalGoal` 适用（含 beta-归约副作用） |
| `IN_AFF_GT` hcross/hcombo 链（r14:1419-1466 共 8 条） | 不变 | ❌ 不适用：`ext`-误用 + linarith 点值，非 coe-形；需局部证明修复 |

## 4. 接入说明

- **la14 波 5**：把 `V3Coe.lean`+`V3CoeAttr.lean` 放入 `lean/Kepler/Text/`，四目标
  体内：①`hp/hq` 双步枪前加 `canonicalGoal`（关键解锁）；②凡 `have … := (w5cA2_coplanar_triple).mp hcop` 换 `by simpa only [v3coe] using …`；
  ③B6-unify 的 `simp only [WithLp.ofLp_add, …]` 均替换为 `simp only [v3coe, …]`；
  ④余 5 条按 Evidence §5 的陷阱档逐条修（三角收尾/乘法原子/除法收尾），可当波闭合。
- **la34 残余**：e1Fan_eq/mem_affSpan3 两站点直接套；IN_AFF_GT 链需按 la34-w1 §5-6
  的局部修法（`show`-beta、hcombo Pi-statement），V3Coe 只清其外围 coe-形。
- **LA28 `_MK` 塔**：同 la14 模式；`attribute [local v3coe]` 注册该塔私有桥后即可用。

## 5. 诚实边界 / option-3 量化评估（备而不用）

- 本波套具后的 5 条残余**不是工具病根**，但为保证"逐条可复跑"，已定位到行并给出
  修法方向（Evidence §3、§5）；不在本波越界改证明（工单边界：工具层）。
- option 3（V3.dot/cross/norm 脱离 WithLp 的新原语）评估：需新增 dot/cross/norm
  三原语 + 线性/交叉/范数代数约 **60-80 条引理**，且要迁移全部既有 `dot3_*_p14`/
  `cross3` 消费点（la14 塔内 40+ 处、la34 30+ 处、LA28 未数）——本波 1+2 组合已把
  coe-形错误清零，**不建议**走 3。
- la14 基线 32 vs w4 的 25：多出 ~7 条系拼接重建导出的重复中间态；本报告的
  "32→5" 与 "25→5" 在错误类型上覆盖同一集合，逐轮日志可复跑（`Work/build.sh`）。
- la34 工具层适用性判定以"站点是否清除"为准，不把整体 43 错当成工具效果
  （其中 35 条为 la34 自有草稿债）。

## 6. 预算自报

- 本段（配额恢复后）工具调用 ~45 次；编译批次 4（la14 r4-r7+final、la34 r1、
  工具层复验）；自有 lean 并发 ≤2。总池（含被杀前段）仍在 ≤120 内。
- 零 lake、零 auto_gate、零地图；主仓 tracked 零改动（唯一写入是 `.lake/build`
  下 2 个未跟踪 olean 构建产物，`git status` 空可证）。
