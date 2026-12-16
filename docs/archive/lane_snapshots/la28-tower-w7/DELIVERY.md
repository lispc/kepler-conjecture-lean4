# la28-tower-w7 — LA28 非 TW AZIM 族五支 + EQ_IN_FF 非 TW 五支 + 下游四支

lane: `la28-tower-w7`
base HEAD: `2b9331e7`（开工时 `git rev-parse HEAD` = `2b9331e7`；施工期间主仓推进到 `4a8f8914`，`lean/Kepler/Text/LocalAuto28.lean` 未被他人改动 — 收工 `git apply --check -p1` 在 `4a8f8914` 上通过）
目标文件: `lean/Kepler/Text/LocalAuto28.lean`（施工副本 `/tmp/la28-tower-w7/Work.lean`）

## 一句话结论

A 全绿（AZIM 非 TW 五支），B 推进 5/5（EQ_IN_FF 非 TW 五支；被冻结的 `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` 未碰），C 推进 4 支（`INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK` / `..._LE_PI_AT_ALL_MK` 及其 TW 双生）；own-sorry **33 → 19**，14 个闭件 `#print axioms` 全部恰为 `[propext, Classical.choice, Quot.sound]`，kit 删除面恰为 14 行 `sorry`（无 statement、无注释删改），`kit.diff` 单文件 `git apply -p1` 可用且逐字节重放一致。

## 闭件表（14 件）

| # | 件名（`..._p28`） | 证明一句 | axioms |
|---|---|---|---|
| A1 | `DEFORMATION_AZIM_V3_DEFOR_V1_MK` | `d` 拆成 `A_t•v1+B_t•v2`，用 `affGt` 把 `v2` 写成 `r0•w(l+1)+s0•v1`，得 `d=(cA+cB·s0)•v1+(cB·r0)•w(l+1)`；W6(a) 给 LHS=`π`，RHS=haz=`π` | 标准三 |
| A2 | `DEFORMATION_AZIM_V3_DEFOR_SUB_MK` | 被看点 `v1=w(l+k−1)` 不动，`rhoNode1 deFF v1=d`；`d=cB•v2+cA•v1`，W6(b)-fst 沿轴 `v1` 平移 ⇒ 两侧相等（无需 haz） | 标准三 |
| A3 | `DEFORMATION_AZIM_V3_DEFOR_SUC_MK` | 被看点 `w(l+1)` 不动，`epPair deFF=d`；先用 W6(c)+独立性证 `d≠w(l+1)`，再两次 W6(b)-snd（轴 `w(l+1)`，锥分解 `v2=r0•w(l+1)+s0•v1`）把两侧归约到同一 `azim` | 标准三 |
| A4 | `DEFORMATION_AZIM_V3_DEFOR_NOT_MK` | `v≠v1,v2,w(l+1)` ⇒ `deFF` 与 `FF` 在 `v` 的出/入星一致（`hmem1/hmem2`），`epsilon` 函子化后两侧同式；`t=0` 走 `deforId` 单独处理 | 标准三 |
| A5 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK` | 纯组装：按 `j0%k` 分派到 A1/A3/A2/A4，取四件 ε 的 `min` | 标准三 |
| B1 | `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM` | `v1` 不动且 `v1≠v2`、`v1≠w(l+1)`；套新增私有助件 `w5cD6_eqInFF_in_p28`（入星保持） | 标准三 |
| B2 | `V3_DEFOR_EQ_IN_FF_SUC_MK` | `w(l+1)` 不动（例外 `w(l+1)≠v2`、`w(l+1)≠w(l+k−1)`）；套 `w5cD6_eqInFF_out_p28` | 标准三 |
| B3 | `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM` | `epPair deFF (w(l+1)) = d`：唯一性用 `hni t (l+1)` 排除“源=v2 ⇒ 像=d=被看点”，其余分支由周期/准单射归到 `i≡l` | 标准三 |
| B4 | `V3_DEFOR_EQ_IN_FF_NOT_MK` | `v≠v2` ⇒ 只需 `w5cD6_eqInFF_out_p28`（排除位 `v≠w(l+k−1)` 由 `hl1` 翻译成 `v≠v1`） | 标准三 |
| B5 | `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM` | 同上，用 `w5cD6_eqInFF_in_p28`（排除位 `v≠w(l+1)` 与 statement 的 `hvs` 直接对应） | 标准三 |
| C1 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK` | `interiorAngle1 0 FF v = azim 0 v (rhoNode1 FF v) (epPair_p28 FF v)` 定义等价（`ivsRhoNode1` 与 `epPair_p28` 同体）；直接取 A5 | 标准三 |
| C2 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK` | 取 C1 后 `rw [.., hπ]`，`π ≤ π` | 标准三 |
| C3 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES` | 同 C1，取已闭的 `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES` | 标准三 |
| C4 | `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_TWO_CASES` | 同 C2，套 C3 | 标准三 |

公理面原文见 `Evidence.md` §4（14 行全为 `[propext, Classical.choice, Quot.sound]`）。

## 私有助件（kit 增量，2 条）

为在 B1/B2/B4/B5 复用 `V3_DEFOR_EQ_IN_FF_NOT_MK(_SYM)` 的 `huniq/hmem2` 大块论证，新增两条 `private theorem`（位置紧跟既有 `deFFmem_p28` 之后）：

- `w5cD6_eqInFF_out_p28`：`u≠v2 → u≠w(l+k−1) → u∈V → ((u,y)∈deFF ↔ (u,y)∈FF)`（出星保持）。
- `w5cD6_eqInFF_in_p28`：`u≠v2 → u≠w(l+1) → u∈V → ((y,u)∈deFF ↔ (y,u)∈FF)`（入星保持）。

两条均只消费已闭件/既有私有助件，axioms 标准三（随 B 件一并被锁定）。**这是本轮唯一的 kit 增量**，请评审确认可否接受（若要求零增量，可把两段按需内联回 B1/B2/B4/B5，正文不变）。

## own-sorry base → work（逐条点名）

`grep -c '^  sorry'`：base **33** → work **19**（减少 14，恰为 14 个闭件）。已闭（点名）：见上表 14 行。

剩余 19 条（逐条点名，均未动）：

1. `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` — **KNOWN MIS-PORT，冻结未碰**
2. `DEFORMATION_LUNAR_AFFINE_HULL_MK_p28`
3. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28`
4. `CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28`
5. `DSV_V3_DEFOR_EQ_MK_p28`
6. `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28`
7. `TAUSTAR_V3_DEFOR_MK_p28`
8. `V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28` — **KNOWN MIS-PORT，冻结未碰**
9. `V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28`
10. `V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28`
11. `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28` — **KNOWN MIS-PORT，冻结未碰**
12. `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28`
13. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28`
14. `INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28`
15. `TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28`
16. `NUXCOEA_p28`
17. `NUXCOEAv2_p28`
18. `IMJXPHRv2_p28`
19. `ODXLSTCv2_p28`

## kit 删除面逐行核对

`grep '^-' kit.diff`（去掉 `---` 文件头）**15 行**，其中 **14 行全部是 `-  sorry`**，另 1 行为 `--- a/lean/Kepler/Text/LocalAuto28.lean` 头。逐行核对：

```
14 × "  sorry"   （恰为 14 个闭件的占位行，行尾无附着注释）
```

- 无 statement 行改动（14 个闭件的签名/hyp 逐字保留；三个 KNOWN MIS-PORT 的 statement 与 NEEDS 注释原样保留）。
- 无其他行删除：新增 1253 行 = 14 段证明 + 2 条私有助件（含文档注释）。等价校验：把 `kit.diff` `git apply -p1` 到 base 副本后与 `Work.lean` **逐字节相同**（见 Evidence §2）。

## 剩余面与新工单

按依赖序可直接续接：

1. **W8-a**（易）`DEFORMATION_LUNAR_AFFINE_HULL_MK(_TWO_CASES)`：只需 `d ∈ affineSpan {0,v,w1,v2}`；用 `d=cA•v1+cB•v2`、`v1∈affineSpan{0,v2,w1}`（Lunar 给出 `w1∈V`+平面性），估计 60–90 行/件。
2. **W8-b**（中）`CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK`：两侧都等于 `k`；用 `W_IN_BB_FUN_EQ` 在 residue 上单射 + `Nat.card`/`Set.ncard` 周期像基数（建议先补一条 `range` 基数私有助件）。
3. **W8-c**（中）`DSV_V3_DEFOR_EQ_MK`：`dsvV39` 只依赖 `J`-边上 `dist(vv i)(vv(i+1))`；`hJ`+`J` 对称性把受影响两条边 `(l−1,l),(l,l+1)` 置空 ⇒ setSum 不变。
4. **W8-d**（中）`INTERIOR_ANGLE_SAME_V3_DEFOR1_MK` / `TAUSTAR_V3_DEFOR_MK`：由 2+3 的 `card`/`dsv`/`taustar` 与 C1 组合。
5. **W8-e**（大）`V3_DEFOR_CONVEX_LOCAL_FAN_MK`：需 `ConvexLocalFan` 结构逐字段搬运。
6. **W8-f**（TW 侧 mis-port 复核）`V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES` 疑为**第三条 mis-port**（见「风险」§3），建议评审先裁决再施工。
7. **W9**（registry）`NUXCOEA/NUXCOEAv2/IMJXPHRv2/ODXLSTCv2`：仍需 LA29–33 的 `IMJXPHR_concl`/`ODXLSTC_concl`，非本塔可达。

## 预算自报

- 调用 ~100 次（含编译/检查），墙钟 ~2h45m；自有并发 ≤2（多数为单进程 `nice -n 19 lake env lean`）。
- 仅 standalone lean：`nice -n 19 lake env lean [--root=/tmp/la28-tower-w7] Work.lean`；未跑 `lake build`、未跑 `auto_gate.sh`、未用官方地图仪器。
- 单次全文件编译 ~15–20s（`maxHeartbeats 5000000` 既有设置未改）；无新 sorry、无 sorry 搬移。

## 风险

1. **kit 增量 2 条私有助件**（见上）。已尽量最小化（只此两条，且不参与公理面）；若评审要求零增量，两段可内联回 4 个 B 件，正文与会话证据不变。
2. **`V3_DEFOR_EQ_IN_FF_SUB_MK_p28` 的不可证性本轮被“反向证实”**：已闭的 `..._SUB_MK_SYM_p28` 给出 `(a',v1)∈deFF ↔ (a',v1)∈FF`，故 `epPair deFF (deform v1 t) = epPair FF v1 = w(l+k−2)`（`t≠0` 时 `d∉V` 而 `w(l+k−2)∈V`），与被冻结 statement 断言的 `= d` 冲突。建议评审把该件改为 OUTGOING/`w(l+k−2)` 版本或在 NEEDS 里补上这条反证。
3. **TW 侧第三条疑似 mis-port**：`V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28` 的被看点是 `w(l+k−1)`（`v2` 的前驱），其出边 `(w(l+k−1), v2)` 恰是变形移动的边，statement 断言的 `↔` 在 `a'=d` 处失效；本轮 B2 的 MK 版本看点是 `w(l+1)`（后继）故为真。表头目前只记两条 mis-port，建议复核并补记。
4. **依赖面**：A/B 只消费 `HYPER_MM_COLLINEAR_p34` 系（经私有 `w5cD_hyperMM_collinear_TWO_CASES_p28`）与 `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28`，二者 axiom 面已核为标准三；未触碰 LA34 任何 sorried twin。C1–C4 只消费本轮 A5 / 既有 TW AT_ALL。
5. **主仓飞行**：base HEAD `2b9331e7` → 收工 `4a8f8914`；`LocalAuto28.lean` sha256 未变（`56168407…90bb0`），patch 在收工 HEAD 上 `git apply --check -p1` RC=0。
