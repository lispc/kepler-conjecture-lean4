# DELIVERY — terminal11-census-w1

日期：2026-11-16。零 lean、零 lake、零主仓 tracked 改动（全程只读）；产物在本目录。
基线：主仓 HEAD（只读）；对照资产 = map52 / recost / rest-math-audit / terminal11-scout 四车道快照。

## 三行结论

1. **109 支全普查零 UNRESOLVED**（`TERMINAL11_CENSUS.tsv`，109 行 × 18 列）：route_tag
   = **ENGINE-LEAF 21**（20 支 T11Glue 已粘 + `8405387449` 证书在库未粘 498 分片）/
   **FARM-EMIT 85**（5 case JSON 在库 + 35 hex 模板 + 40 直发 atan + 2 高维 prep +
   3 多项式分割）/ **MATH-REDUCE 3**；HOL 侧 74 显式 add + 35 循环族逐条对上，
   `get_main_nonlinear` 109↔109 双射复核通过、`|_ => True` 回落零命中。
2. **闭合算术一句话**：关掉 `nliMainNonlinearTerminalV11` 还差 **88 支证明** =
   85 农场（scout 口径 500-700 mh，TM 层视 Gate-0）+ 3 MATH（本车道已给精确余量：
   num1 +52.512319 / +11.734635 顶点枚举 exact、645 slab −0.46104538 exact；另 574/183
   已被 iv 分割**全闭** uncovered=0，717 由 disj1 支配 99.1% 网格、剩余条带归机器分割）+ 1 补粘（8405387449）；
   20 支已粘合但 T11Glue 未 import 进锥——语句级展开 T0 已落库（map52「未估」已 STALE），
   剩的是接线与证明，不是语句缺口。
3. **wt0/wt1/wt2A 主盒补测**（map52 空白点③解除，`WT_CELL3_MARGINS.md`）：三 prog 对
   hminus 偏导恒 0；wt0 farm 盒全局最小 **+1.783e-4**（无反例，三轴导数变号——corner 模板
   不能照搬）；wt1/wt2A 在 Lean 盒 **y5/y6 严格单调增** ⇒ 「单调归约 + y4 一维证书」
   MATH 路线可行（极小 +4.514e-5 / +3.011e-3，iv 包围）；FARM-BLOCKED 判词维持
   （阻塞在 log/matan 规则层，非负值障碍）。

## 闭合算术速览（详见 TERMINAL11_AUDIT.md §1-§2）

| 路线 | 支数 | 还差 |
|---|---:|---|
| ENGINE-LEAF | 21 | 锥内接线波（import T11Glue + 1 粘合 + 显式子清单合取定理，~150 行，零机器） |
| MATH-REDUCE | 3 | 手证各 ≤1 天：顶点枚举引理（multiaffine+单变量凹 ⇒ 64 角点 norm_num）×2 + 两区域 ×1 |
| FARM-EMIT | 85 | 发射+段建+粘合（hex 35 支共享单桥；574/183 已有现成分割证据；atan 支个别或触 matan 规则） |
| 合计 | 109 | **88 支证明 + 接线**；部分证明不减 SORRIED（合取债），但把债面从「1 条黑盒」变为「109 支可分派」 |

## ERRATA 清单（详见 AUDIT §3）

1. **map52**：104 NO-CASE → 实为 83（漏 cases_prep/ 18 + 库内证书 21）；「5 γ4」→
   109 支无 γ4（5 支 = taum×4 + deltaY-disj×1）；「4717061266 补粘合」→ STALE（已粘）；
   「语句级先行步行数未估」→ STALE（T0 已落库）；「68 MATH 候选」shape 口径 CONFIRM、
   route 口径 6→3（574/183 已转机器分割，本车道测量后改判）。
2. **recost row 33/§5.2**：case 匹配 5/109 → 全层口径 26/109；「γ4/dih 5 条」→ 同上 ERRATA；
   「引用型 36」→ 35。
3. **scout**：20 在库 → 现 21（增量非 ERRATA）；「89 vs 87」内部不一致 → 现行口径
   FARM-EMIT 85；「需手写 0 / 陈述修正 0」CONFIRM；接口级 3 项中 ① 已完成、②③ 仍开放。

## 覆盖率

- 109/109 逐支 route_tag + 证据（TSV）；4 个测量脚本 + 3 个结果 json 在本目录。
- 余量口径：3 支精确有理（顶点枚举，前提逐项核验）；2 支 iv 分割全闭（40dps sound 外扩）；
  1 支（717 disj2）分割运行中——route 判词不依赖它；wt 三盒 = 网格+抛光导航级 + 极小点
  iv 包围（全局严格化需 iv 分割，超出本车道预算，已如实标注）。
- CPU 用量 ≈ 1.3 CPU·h（限 6）；并发 ≤1 worker；零 lean/lake。

## 最大风险

1. **atan 直发 40 支的规则层未知数**：个别支或触 matan 负支（cell3 同款 log 规则缺口），
   emit 时才暴露；建议 farm 批前先跑 1 支探针。
2. **wt0/wt1 余量小**（+1.78e-4 / +4.5e-5）：证书路线无碍；若走 MATH 分割，叶数会大。
3. **hex 模板族的 y2x 桥首例**是 35 支共享单点（scout 已标）；桥挂则 35 支连锁延迟。
