# la3-identify-w1 DELIVERY

## 一句话结论

LA3 的三件指定上游封锁全部真证 —— `IDENTIFY_AZIM_CYCLE`（:751/:758）、`IMP_FAN_V_PRIME_E_PRIME`（:1763/:1771）、`ELMS_OF_HYPERMAP_HYP`（:1306/:1310）；三件 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`，LA3 的裸 `sorry` 由 **8 → 5**，且 statement 逐字冻结、无新 sorry、无 sorry 搬移。LA10 localization 链的 **LA3 侧上游依赖已清零**（LA10 自身余 12 件 sorry，仍 open）；LA6 `HAFL` 的 5 件上游封锁由 **1 闭 → 3 闭**，余 2 件均为 LA10 自身（`LOCALIZE_PRESERVE_FACE`、`LVDUCXU`）。

## 开工/收工基准

- 开工 HEAD：`3403d723`（`git rev-parse HEAD` 实测；`git status` 仅 `docs/priority-queue.md`、`lean/Kepler/Text/LocalConcl.lean` 有车外改动）。
- 收工 HEAD：`f86aaac7`（飞行中由其他车道推进；`git log` 显示 `3403d723` 的提交信息本身含 “la10-sweep-w1 合并落库 … LA10 五件闭”）。
- `git diff 3403d723..HEAD -- lean/Kepler/Text/LocalAuto3.lean` **为空**：目标文件自开工未被飞行车道触碰。
- kit base = 开工 HEAD `3403d723`；收工 `git apply --check` 于 `f86aaac7` 通过（`logs/apply_check.log`：`APPLY_CHECK_OK at HEAD=f86aaac7…`）。

## 闭件表（3 件，statement 逐字冻结）

| # | 件 | 原行（decl/sorry） | HOL 锚 | `#print axioms` | 证明要点 |
|---|---|---|---|---|---|
| 1 | `IDENTIFY_AZIM_CYCLE` | LA3:751 / :758 | `WRGCVDR.hl:832` | `[propext, Classical.choice, Quot.sound]` | 两条 minimality 假设 lex 反对称夹出 `azim u = azim cyc` 且两侧 `‖proj‖` 互 ≤；`azim` 相等（`Geom.AzimLemmas.azim_eq_azim_iff`）给出 `cyc ∈ affGt {v,w} {u}`，即 `cyc - v = c•(u-v) + h•(w-v)`，`c > 0`；projection 线性 ⇒ `‖proj cyc‖ = c‖proj u‖`，与互 ≤ 夹出 `c = 1`；最后用 `cyclicSet_p3` 的“同 `(v-w)` 方向差非零 ⇒ 同点”得 `cyc = u`。骨架对标 LocalAuto2 已证 `IDENTIFY_AZIM_CYCLE_p2`（inline，未 import LocalAuto2）。 |
| 2 | `IMP_FAN_V_PRIME_E_PRIME` | LA3:1763 / :1771 | `WRGCVDR.hl:2780` | `[propext, Classical.choice, Quot.sound]` | `FAN` 六项逐项转移：`⋃₀ ePrime ⊆ vPrime` 的“第二端闭合”由 `FF = H.face x` 的 faceMap 轨道闭包给出（`H.faceMap d ∈ H.face d = FF`），再用 `hface` 展开为 `ffOfHyp` 得 `(d.2, ivs…) ∈ FF`；`Graph`/`fan6` 由 `ePrime ⊆ E` 直传；`fan1` 有限性由 `vPrime ⊆ V`、非空由 `x.1 ∈ V` 且 `x ∈ FF`；`fan2` 由 `x ∉ V`；`fan7` 经 `ePrime ∪ singletons(vPrime) ⊆ E ∪ singletons(V)` 转移。 |
| 3 | `ELMS_OF_HYPERMAP_HYP` | LA3:1306 / :1310 | `WRGCVDR.hl:1986` | `[propext, Classical.choice, Quot.sound]` | 直接构造 `Hypermap (V3 × V3)`：`darts := (FAN_IMP_FIMITE_DARTS hfan).toFinset`；`e/n/f := extendPerm (res ⋅ darts)`，`BijOn` 由 `EE/NN/FF_OF_HYP_PERMUTES_DARTS` + `permutesF_p3 → Set.BijOn`（ncard 基数补满射）；`comp_eq_one` 由 pointwise `e∘n∘f = id`（dart1 段 `condition_hypermap_fan`，self-pairs 与 off-darts 两段恒等）；最后 `Prod.ext` 拼出 `HYP_p3` 四元组等式。等价于在 LA3 内内联 AzimBridge §5 的 HYP 载体构造（AzimBridge 在 LA3 下游，不可 import）。 |

## LA3 余 8 状态表（本 lane 后 8 → 5）

状态说明：**CLOSED** = 本 lane 真证且 axioms 恰三条；**OPEN** = 仍 `sorry`。行号：原名声明行 / 原 sorry 行；括号内为 kit 中的声明行。

| # | 件 | 原行 (decl/sorry) | 状态 | 依赖/说明 |
|---|---|---|---|---|
| 1 | `IDENTIFY_AZIM_CYCLE` | :751 / :758 | **CLOSED** | 本 lane #1；解锁 LA10 `IN_FF_FACE_MAP_IDE`/`LOCALIZE_PRESERVE_FACE` 链的 LA3 侧。 |
| 2 | `FIRST_AAUHTVE` | :1287 / :1293 | OPEN（kit decl :1384 / sorry :1390） | HYP 载体 + `e² = I`；本 lane 的 ELMS 构造可作 H，剩余是 `eeOfHyp` 对合（工作量小，未取）。 |
| 3 | `HYP_LEMMA` | :1297 / :1302 | OPEN（kit decl :1394 / sorry :1399） | HYP 载体存在性；本 lane 的 ELMS 构造已给出同一 H（由四元组等式可 3–5 行反推陈述），工作量小，未取（按“1–3 件”纪律）。 |
| 4 | `ELMS_OF_HYPERMAP_HYP` | :1306 / :1310 | **CLOSED** | 本 lane #3。 |
| 5 | `FAN_IMP_BIJ_V_NODE_OF_HYP` | :1576 / :1586 | OPEN（kit decl :1766 / sorry :1776） | 真 giant（node 映射到 V 的双射）。 |
| 6 | `LOCAL_FAN_IMP_BIJ_FF_NODES` | :1615 / :1623 | OPEN（kit decl :1805 / sorry :1813） | 真 giant。 |
| 7 | `WRGCVDR` | :1755 / :1760 | OPEN（kit decl :1945 / sorry :1950） | 真 giant（文件名义定理）。 |
| 8 | `IMP_FAN_V_PRIME_E_PRIME` | :1763 / :1771 | **CLOSED** | 本 lane #2。 |

## LA10 与 LA6 `HAFL` 的缺口更新

### LA10（`lean/Kepler/Text/LocalAuto10.lean`）

- 现状：**12 件**裸 `sorry`（`  sorry` 行：483、491、501、510、575、584、593、603、757、838、847、865；la10-sweep 的 5 件已随 `3403d723` 落库）。
- 导入关系：LA10 **import Kepler.Text.LocalAuto3**（:55），故 LA3 闭件对它**直接可消费**；但 **无任何文件 import LA10**（`grep` 零命中），它不在下游消费图内。注：`.lake/build/lib/lean/Kepler/Text/LocalAuto10.olean` 现已存在（02:45 由合并后的构建产生），与 la10-sweep 交付时“无 olean”的记载不同，但仍无 importer。
- `LOCALIZE_PRESERVE_FACE`（LA10:486，sorry :491）链的 **LA3 侧阻塞已清零**：其 HOL 证明路径所需的三件 LA3 上游（`IDENTIFY_AZIM_CYCLE`、`IMP_FAN_V_PRIME_E_PRIME`、`ELMS_OF_HYPERMAP_HYP`）现全部 CLOSED。**但该链本身仍 OPEN**，剩余阻塞全部在 LA10 内部：`IN_FF_FACE_MAP_IDE`（:478，sorry :483）→ `LOCALIZE_PRESERVE_FACE`（:486）→ `INVERSE_FACE_EQ_INV_FACE_LOCALLIZED`（:495）→ `IN_FF_IMP_AZIM_CYCLE_EQ`（:504）→ … → `LVDUCXU`（:854，sorry :865）。这些 LA10 件的 Lean 陈述以 `IsHypOn_p10` 显式携带载体，故 LA3 闭件不自动产出 LA10 的证明体。
- 结论：LA3 侧“共同骨头”已去；LA10 章仍余 12 件，需 LA10 车道重写 HOL 证明体（现在无 LA3-side 前置缺口）。

### LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN`（`lean/Kepler/Text/LocalAuto6.lean:2795`，sorry :2803）

5 件上游封锁现况：

| 上游件 | 状态 |
|---|---|
| LA10 `LVDUCXU`（:854） | OPEN |
| LA10 `LOCALIZE_PRESERVE_FACE`（:486） | OPEN（LA3 侧前置已清零，见上） |
| LA10 `DARTS_E_PRIME_GT1_SWITCH`（:682） | **CLOSED**（la10-sweep，已落库；其体为 `DARTS_E_PRIME_EQ_FF_UNION_SWITCH` 直调） |
| LA3 `IMP_FAN_V_PRIME_E_PRIME`（:1763） | **CLOSED（本 lane）** |
| LA3 `ELMS_OF_HYPERMAP_HYP`（:1306） | **CLOSED（本 lane）** |

结论：**5 件中已闭 3 件，余 2 件（均 LA10）**。必须记录的两个限定：

1. **`_p2` / `_p3` 编码差**：LA6 的 `HAFL_CIRCLE_FORM_LOCAL_FAN` 陈述在 `_p2` kit 上（`localFan_p2`、`IsHyp_p2`、`vPrime_p2`/`ePrime_p2`、`rhoNode1_p2`），而本 lane 两件闭件是 `_p3`。LA6 虽 import LA3（:39）与 LA2（:38），但 LocalAuto2 **没有** `IMP_FAN_V_PRIME_E_PRIME_p2` / `ELMS_OF_HYPERMAP_HYP_p2` 的对应闭件（grep 零命中；LocalAuto2 自身仍有 31 处 sorry）。因此 `_p3` 闭件**不能直接**喂给 LA6 陈述，需 `_p2`↔`_p3` 桥（AzimBridge 只桥 `_p3`/`_p4`）或在 LA2 车道补双子。LocalAuto2 已有**已证**的 `IDENTIFY_AZIM_CYCLE_p2`（与本 lane #1 同骨架），这是 p2 侧的好消息。
2. **LA6 自身的章内残差**：按 LocalAuto35 的 W3b 记档，HAFL 还需 (a) 切面 face 的半圆轨道参数化（chapter 2，深水）与 (b) `dih2k` 转移（chapter 3）；本 lane 的三件只覆盖其 chapter-1 `FAN` 与载体供给，不改变这两个残差。

## kit 删除面核对

- kit：`LA3/LocalAuto3.lean`（= `Work.lean`，`diff -q` 一致）。
- patch：`kit.diff`（`diff -u --label a/lean/Kepler/Text/LocalAuto3.lean --label b/…` 生成，`git apply --check` 通过）。
- 删除面：**3 个 hunk，删除行恰 3 行**，全部是被闭件的 `:= sorry` 行：
  - `-    azimCycle_p3 W v w p = u := sorry`
  - `-          ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3)))) := sorry`
  - `-    FAN v (vPrime_p3 V FF) (ePrime_p3 V FF) := sorry`
  新增 268 行全部是证明体；**无注释删除、无 statement 改动、无新 sorry**。
- statement 冻结校验：`verify.py` 对三件做“decl 到首个 `:=` 的词法规范化比较” → `statement_identical=True` ×3，`ALL_STATEMENTS_FROZEN`。
- sorry 计账：原文件 `:= sorry` = 8；kit = 5；`\bsorry\b` token 数 8→5（无 sorry 搬移）。
- 编译：`cd lean && nice -n 19 lake env lean /tmp/la3-identify-w1/LA3/LocalAuto3.lean` → **exit 0**；仅 5 条 `declaration uses 'sorry'` warning（余 5 件）+ 既存 linter warning；日志 `logs/build_3_final.log`（0 error）。
- axioms：`logs/axioms.log` 三行均 `depends on axioms: [propext, Classical.choice, Quot.sound]`（用 `set_option pp.fullNames true in #print axioms` 编译完整 kit 得到，0 error）。
- 补丁复现：把 `kit.diff` 加到原文件副本得逐字节相同的 kit（`PATCH_REPRODUCES_KIT_EXACTLY`）。

## 预算自报

- 工具调用约 **65** 次；墙钟约 **25–30 分钟**（02:48 开工 → 03:03 收工）；自有 lean 并发 **1**（峰值 ≤2，远低于 ≤3）。
- 未使用 `lake build`、未使用 `auto_gate.sh`、未使用官方地图仪器；全程 standalone `nice -n 19 lake env lean`。
- 2-strike 纪律：单件无连续两次失败后硬攻（`IDENTIFY_AZIM_CYCLE` / `IMP_FAN_V_PRIME_E_PRIME` 一次成型；`ELMS` 在 scratch 遇到 3 类小错后一次修正通过，属同一轮内的类型/命名修复，非三次独立失败）。

## 风险

1. **LA10 消费侧**：LA10 仍无 importer，且自身 12 件 sorry；LA3 闭件不会自动传播到 LA6/`Assembly`。若要把 LA10 接入 lake 图，需评估其 12 件 `sorryAx` 的传播面。
2. **`_p2` 桥**：LA6 的 HAFL 用 `_p2` kit；本 lane 的 `_p3` 两件闭件无法直接消费（LocalAuto2 缺 `IMP_FAN_V_PRIME_E_PRIME_p2`/`ELMS_p2`）。这是 LA6 侧下一步最便宜的一件（把本 lane 证明逐字改 `_p3`→`_p2`）。
3. **ELMS 与 AzimBridge §5 重复**：`Kepler.Text.AzimBridge.exists_hypHyp_of_fan` 已证明同一构造（且它 import LA3）。本次为保持 LA3 自含（不新增 import）在 LA3 内内联了一份；merge 时应决定保留哪份（建议保留 LA3 侧、把 AzimBridge §5 改为引用，避免双份证明漂移）。
4. **`HYP_LEMMA`/`FIRST_AAUHTVE` 已在可及范围**：本 lane 的 ELMS 构造给出的 H 可几乎直接反推 `HYP_LEMMA`（四元组等式拆件），`FIRST_AAUHTVE` 再加 `eeOfHyp` 对合即可；本 lane 按“1–3 件”未取，属 LA3 余件的低垂果实。
5. **HEAD 飞行**：开工 `3403d723` → 收工 `f86aaac7`；`LocalAuto3` 未被触碰，`apply-check` 在收工 HEAD 通过。合并前建议再跑一次 apply-check（LA3 被 LA6/LA10/LA14/LA37/AzimBridge 等广泛 import，落库会触发全树重建）。
6. **Mathlib 名称依赖**：证明用到 `WithLp.ofLp_injective`、`Set.InjOn.ncard_image`、`Set.eq_of_subset_of_ncard_le`、`AffineMap.lineMap_apply`、`mem_affineSpan_pair_iff_exists_lineMap_eq`；Mathlib 升级需重验（与 LA2/AB 同族）。
7. **无 statement 弱化/加强**：三件 statement 逐字冻结；`IDENTIFY_AZIM_CYCLE` 的 `h2` 与 LA2 `_p2` 版的 `¬ Collinear ℝ {p,v,w}` 只差集合书写顺序（同一 `Collinear3`），无 fidelity 漂移。

## 产物清单

```
~/c17_backup/lane_snapshots/la3-identify-w1/
├── DELIVERY.md
├── Evidence.md
├── kit.diff                      # a/lean/Kepler/Text/LocalAuto3.lean → b/…
├── Work.lean                     # 完整 patched LocalAuto3（= LA3/LocalAuto3.lean）
├── LocalAuto3.orig.lean          # kit base（开工 HEAD 版本）
├── verify.py                     # statement 冻结 + sorry 计账校验
├── head_at_close.txt
├── LA3/LocalAuto3.lean           # per-file kit
└── logs/
    ├── build_1_two_closed.log    # 前两件闭后 kit 编译（exit 0）
    ├── build_2_fail_elms_arg.log # ELMS 参数名一轮失败（留档）
    ├── build_3_final.log         # 三件闭后 kit 编译（exit 0，仅 5 sorry warning）
    ├── axioms.log                # 三件 #print axioms（恰三条）
    ├── AxiomsCheck.lean          # 生成 axioms.log 的完整源（kit + prints）
    └── apply_check.log           # git apply --check @ f86aaac7
```
