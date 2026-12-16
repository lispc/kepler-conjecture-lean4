# DELIVERY — 车道 `la34-tower-w3`（LA34 塔波 3）

- 日期：2026-11-04 · 工作区：`/tmp/la34-tower-w3/` · 产物：`~/c17_backup/lane_snapshots/la34-tower-w3/`
- 基线：开工 HEAD `c98f4f33`（LocalAuto34 内容自 `4ffbb13a` 未变）；收工 HEAD 已前移
  （他车道落库），`git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 与开工 base 逐字节一致，
  apply-check 在收工 HEAD 复跑 PASS（观测到 HEAD 多次前移：`d0e72096` → `2eddf62c`，两次均 PASS，LocalAuto34 内容与 base `cmp` 静默）。
- 纪律：零 `lake build` / 零 `auto_gate` / 零官方地图；全程 standalone `nice -n 19 lean`；
  自有 lean 并发 1；主仓本车道零 tracked 改动。

## 0. 一句话结论

W2 余件闭 **2 件**（`DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34`、
`DEFORMATION_DIST_LE_2_p34`，均 `#print axioms` 恰标准三），own-sorry **44 → 42**；
两件 L 级（`EDGE` / `BLL_COM`）按 2-strike 止损挂 HOLD——EDGE 已把证法推进到
「锥系数证书 α+β>1（纯代数，Scratch 实测全绿）+ 变形平方距离界」两层，剩余为
Lean 表示层机械收尾与心跳预算问题，W4 可按蓝图续；W3 azim 族未取（前置 ivs 恒等层
经勘验仍在本塔之外）。`kit-w3.diff` apply-check PASS @`d0e72096`，+66/−2
（删除面 = 2 条 `sorry`），应用到干净 base 与 `Work.lean` 逐字节一致，终态编译 RC=0。

## 1. W2 余件：闭 2 件

| # | 件 | 状态 | 公理面 | 本轮闭法 |
|---:|---|---|---|---|
| 1 | `DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34` | **闭** | 恰标准三 | `HYPER_MM_COLLINEAR_p34` 取 `0<x1,0<x2,0<x6,¬Collinear` → `EXISTS_SMALL_LT_CONST_p34`（c = `s.b l i`）；球壳上界：`BBs.range ⊆ ballAnnulus` ⇒ `dist v2 (w i) ≤ 4*h0`（三角不等式），`hdiag` 给 `4*h0 < s.b l i` |
| 2 | `DEFORMATION_DIST_LE_2_p34` | **闭** | 恰标准三 | 同上 `HYPER_MM_COLLINEAR_p34` → `EXISTS_SMALL_LE_CONST_p34`（c = 2）；核心是 `2 ≤ s.a l i`：`hmod` + `mod_ne_succ` 得残类互异 → `isScs` 的 a-下界（16th 合取）→ `Periodic2 a` 双重 modFold 折回 |

公理面原文（`logs/ax_b_suc_dist_le2.log`）：

```
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_2_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 1.1 新增私助件（前缀合规）

两件所需的前置在文件后部（前向引用失败，W1 的 r2 同型），故按铁律加早拷贝：

- `w5cC3_mms_bbs_p34`（`MMsV39 → BBsV39`，`mms_bbs_p34`@2234 的早拷贝）；
- `w5cC3_mod_ne_succ_p34`（`mod_ne_succ_p34`@2192 的早拷贝）。

零新增公开声明；原 helper 原址零变（未移动、未删除）。

## 2. W2 余 2 件：HOLD 定位（诚实交付）

### 2.1 `DEFORMATION_V3_DEFOR_EDGE_p34`（2-strike，Route D 蓝图已成型）

HOL 原证是角度/xrr 大件（角加法 + COS_MONO + IMP_NORM_FAN）。本车道改走**纯代数
Route D**，并已把最关键的两层在 Scratch 中跑绿（`logs/Scratch.lean`、`logs/Scratch2.lean`）：

1. **锥系数证书** `1 < α + β`：由 `haff` 取 `v2 = α•v1 + β•W`（`affGt_zero_pair_char_p34`），
   令 `P=‖v1‖², Q=‖W‖², X=‖v2‖², D1=‖v2-v1‖², D2=‖v2-W‖²`。恒等式
   `α*D1 + β*D2 = α*P + β*Q - (2-(α+β))*X`（纯点积展开）。若 `α+β ≤ 1`：
   `LHS > 4α+4β+(2-s)X ≥ 8`，而 `RHS ≤ (α+β)*(2h0)² ≤ (2h0)² = 6.3504 < 8`，矛盾。
   所需输入全部现成：`X ≥ 4`（球壳下界）、`D1 ≥ 4`（`s.a l (l+1) ≥ 2` + BBs）、
   `D2 > 4`（`ha_lt` + `s.a l i ≥ 2`，`hmod` 保证残类互异）、`P,Q ≤ (2h0)²`（球壳上界）。
   证书本身已用 `nlinarith` 在 Scratch 实测通过。
2. **平方距离界** `‖v2-v3(t)‖² < t(α+β-1)`：由 `v2-v3(t) = (t/(2x1))•v1 - ((1-r)/x1)•C`
   （`C = (v1·v2)•v1 - x1•v2`，`v1⊥C`），得
   `‖v2-v3‖² = t²/(4x1) + (1-r)²U0/(4x1)`，`r=√(U/U0)`；再用
   `(1-r)²U0 ≤ (U0-U)²/U0`、`U0-U = 4(x1-m)t+t²`（`upsX` 恒等式已在 Scratch 验证），
   得 `‖v2-v3‖² ≤ t²·K`，取 `e ≤ (α+β-1)/(2K)` 即得所需严格界。
3. 收尾恒等式：`β*(‖v3-W‖²-‖v2-W‖²) = t(1-α-β) + ‖v2-v3‖²`（由
   `(v2-v3)·v1 = t/2`、`(v2-v3)·v2 = (t+‖v2-v3‖²)/2` 点积簿记），故
   `d² < t(α+β-1)` ⇒ `dist(v3,W) < dist(v2,W)`。

**止损记录**：3 轮整文件编译（`logs/e1.log` / `e2.log` / `e3.log`），错误 19 → 8，
剩余均为 Lean 表示层问题（`V3 = WithLp` 的 ofLp 展开 vs 点积 helper 模式、`set` 缩写
与 `rw` 的匹配），最后一轮出现 `linarith` 心跳超时（5,000,000），按「>3 轮不绿」停下。
W4 续做建议：(a) 统一用 `inner` API（`inner_add_left/right`、`inner_smul_*`）替代
`ofLp` 上的 dot helper；(b) 把 `hd2eq/hd2le` 拆成独立私助件降低单点心跳；
(c) 避免 `set` 缩写参与 `rw`（改为局部 `have` 显式展开）。

### 2.2 `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34`（依赖 EDGE，未动）

HOL 证法分三支：`l%k = (i+1)%k` 用 EDGE（⇒ `< dist` 再经 `dist ≤ 4h0 < s.b`）；
`i%k = (l+1)%k` 用 `EYYPQDW_NORM_V3_V1`（`‖v3-v1‖ = √x6 = ‖v2-v1‖`）+ `b ≥ a ≥ 2`
（Periodic2 b）；其余支用 `DIST_LE_V3_DEFOR_B_SUC`。**EDGE 是唯一硬前置**，
故本波不开工。

## 3. W3 azim 族：勘验结论（未取）

scout W3 的 8 件 azim 基座（V1/V1_V1/AT_V1/…）在 Lean 侧的前置除已闭的
`V3_DEFOR_IN_AFF_GT` 对 + `V3_DEFOR_EQ_IN_FF` 22 件 + `V3_DEFOR_RHO_NODE` +
`NOT_IN_V_COM_EQ` 外，还必需 **ivs 恒等薄层**：
`rhoNode1 FF v2 = w(l+1)` 与 `epPair FF v2 = w(l+k-1)`（HOL：`CARD_V_EQ_SCS_K1` /
`CVLF_LF_F` / `ITER_CARD_MINUS1_EQ_IVS_RN1` / `VV_SUC_EQ_RHO_NODE_PRIME`）。
Lean 侧 LA5 有 `ITER_CARD_MINUS1_EQ_IVS_RN1` 但条件面是 `localFan_p2`（需
`kcs_clf2` 桥或小 port），与 scout 标注的 W3 唯一未知工时位一致。本波不烧预算，
留给 W4 先做该薄层（2-strike 候补位）。

## 4. own-sorry 账

| 文件 | bare sorry |
|---|---:|
| base（= 开工 HEAD 的 LocalAuto34，内容自 `4ffbb13a` 未变） | **44** |
| `Work.lean`（本 kit 应用后） | **42** |
| 删除面 | 2 条 `sorry`（无过时注释被删） |
| 新增行含 sorry | 0 |

## 5. 验收清单（全部实测）

| 项 | 结果 |
|---|---|
| `git apply --check kit-w3.diff` @ 收工 HEAD（`d0e72096`→`2eddf62c` 两次复跑） | **PASS** |
| apply 到干净 base 后 vs `Work.lean` | **逐字节一致**（`cmp` 静默） |
| 陈述冻结 | 全部 `theorem`/`private theorem`/`noncomputable def` 签名行逐行同（脚本比对，除新增 2 条私助件） |
| import 面 | 3 行不变（LocalAuto1 / LocalAuto17 / Mathlib） |
| 新增公开声明 | **0**；新增 2 条 private 助件（`w5cC3_*`） |
| diff 规模 | +66 / −2（删除面恰 2 条 sorry） |
| `Work.lean` 编译 | RC=0 / 0 error（`logs/w_final.log`） |
| `WorkProbe.lean`（+2 条 axioms probe）编译 | RC=0，2/2 恰标准三，零 sorryAx（`logs/ax_b_suc_dist_le2.log`） |
| sha256 `kit-w3.diff` | `6ea3ee2a4b9e9d1d986a30aa126883bc3281d56b8be1cee88cd703ff69f97b89` |
| sha256 `Work.lean` | `37ac3f81f5e0a8c4de9df1a953872c2624a8963a5a95e45bf74fb1d706129aa2` |
| 主仓 tracked（本车道） | **零改动**；`git diff -- lean/Kepler/Text/LocalAuto34.lean` 空；收工 `git status --porcelain` 仅他车道在写的文件（观测到 `M lean/Kepler/Text/LocalAuto28.lean` / `M lean/Kepler/Text/LocalAuto17.lean` / `M docs/priority-queue.md`），LocalAuto34 零 diff |
| HEAD 漂移 | 开工 `c98f4f33` → 收工 `d0e72096`（他车道落库；LocalAuto34 内容未变已实测） |

## 6. 预算自报

- 工具调用 ~95 / 上限 120；墙钟 ~1 h / 上限 3 h。
- standalone lean 编译 ~15 次（前两件 40–60 s；EDGE 尝试单次 2–4 min，故提前止损）；
  自有并发 1，全部 `nice -n 19`。
- 零 `lake build`、零 `auto_gate`、零官方地图；主仓 `.lake` 未写。

## 7. 风险 / 诚实边界

1. **W2 只闭 2/4**：EDGE/BLL_COM 按 2-strike 挂 HOLD；EDGE 的 Route D 蓝图与
   Scratch 验证件已随交付（`logs/Scratch.lean`、`logs/Scratch2.lean`），W4 可续。
2. W3 azim 未取：前置 ivs 恒等层未落地，取件会直接撞 scout 标注的未知工时位。
3. EDGE 的最后一轮出现 `linarith` 心跳超时（5,000,000）：即便表示层修完，W4 仍需
   拆件降心跳，不能按「一次编译」估算工时。
4. 本车道不对 e2e/K_REACH/ORPHANS 做任何数值承诺；公理面口径为 standalone
   `#print axioms`（内核口径），非 `lake build`。
5. 收工 HEAD 漂移期间 LocalAuto34 未被触碰（`git show HEAD:…` 与 base `cmp` 静默），
   kit 的 apply-check 已在新 HEAD 复跑 PASS。
