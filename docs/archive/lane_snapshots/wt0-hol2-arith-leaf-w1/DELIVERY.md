# DELIVERY — `wt0-hol2-arith-leaf-w1`（2026-11-27，PARTIAL + STRUCTURAL-STOP + OVER-BAND）

## 判词

按 TASK 执行 wt0 建议（只换同一 CSE 叶的 ℚ 算术侧条件证明表示）：
**机制探针全过、发射器 v2 十轮迭代错误收敛至个位数，但生成叶 52.8 MB（D3
~168× OVER-BAND 未获明批）+ 用户收线裁决 ⇒ STRUCTURAL-STOP**。
停止性质 = 工程表示失败（AGENTS §7），**非数学 NO-GO、非预算、非平台超时**。
Lean 单叶 **0/1**；候选树其余 **0/80 pass、0/79 glue** 未覆盖（授权外）；
**无合格叶级公理**。

## 已覆盖 / 未覆盖（逐项）

| 项 | 状态 | 证据 |
|---|---|---|
| 盒/DAG/CSE/kit 逐字节不动 | ✅ | kit sha256 `c7a448cf3842c7ab`×16 与旧快照一致；生成器复用旧 build_dag/eval，未改参数 |
| ℚ 算术侧条件表示替换（decide/rfl → norm_num/展开/字面量证书） | ✅ 已发射 | `src/gen_emit2.py`；叶内 Rat `by decide` 0 处、`by rfl` 仅 hc_def（ℝ 函数） |
| 机制小探针（岛编译环境） | ✅ | `probes/ArithProbe4.lean`、`probes/HwidProbe.lean` RC=0（本会话实测）；`RatProbe.lean` 为负探针（rfl/decide-on-ℚ 失败实测定格） |
| hseg/hwid 侧条件（同一叶盒 ℝ 侧） | ✅ 新证明发射 | hseg 纯代数 nlinarith；hwid change+linarith（探针验证） |
| 全叶真实编译 | ⛔ 0/1 | `logs/leaf_compile1–10.log` 全 RC=1；最好成绩 compile9 = 15 错误 |
| 叶 olean / 逐条 #print axioms（合格） | ⛔ 无 | 无 olean 产出；compile9 的两条 #print axioms 含 sorryAx = 错误污染，不算定理 |
| sibling / nocse 第二件 / glue / Assembly / 落库 | ⛔ 未覆盖 | 授权范围外 |

## 六维口径（回填卡用；详表见 PARITY_CARD.md）

- D1：义务 80/79 沿用前车道；本轮 Lean 0/80、0/79；机制样例 0/1。
- D2：表示未动（同镜像语义 + 同 kit）；唯数值修正为 kit 真实值（见 ERRATA）。
- D3：emitter diff（gen_emit2 34.2 KB）；新叶 52,838,847 B ≈ 168× HOL 314,875 B，
  **OVER-BAND**（>2× 无用户明批 ⇒ 按卡即停）。
- D4：叶 olean 无（未编译成功）；UNRESOLVED。
- D5：十轮全量成本见 Evidence E5；最好轮 compile9 911.98 real / 9.17 GB。
- D6：无合格叶级公理；compile9 公理输出含 sorryAx（污染证据，单列）。

## ERRATA（本轮必须记录，区分数学未测与工程暂停）

1. **旧 manifest 数值不可证**：v1 镜像 `matan_endpoint_bracket` 用 gP_direct（lo/hi =
   3/2 项）与 gP_u（3/3 项），与冻结 kit 的 `P9`（5/4 项）、`PU9`（5/6 项）截断形状
   不符。旧 e1/e2/e3 字面量对 kit 项是假等式（即使内核可算 Rat 也 rfl 不过）。
   本轮把镜像修正为 kit-真值（`src/hol2_sem.py` 内 P9_val/PU9_val/gE/gDp/gMD/gMDD），
   slack 5.765e-3 → 6.304814e-3（仍正）。**盒、模型结构、DAG、CSE、kit 全未动**；
   变的是「镜像声称值」对齐「kit 实际值」。
2. **compile10 含已知回归**：收线前最后一次 gen_emit2 编辑（hv 块重构）漏发
   非叶节点 lemma 头，compile10 的 62 错误含此回归；修正已写盘但未再发射
   （按裁决）。盘上 52.8 MB 叶 = compile10 代。
3. compile9 的 `#print axioms` 含 sorryAx = 错误污染输出，**不作定理引用**。

## 停止声明

不重发、不调参、不提 limits、不改 kit、不启新 agent；后续由编排者验收并交用户裁决。
工程失败限定于当前发射器/证明表示；wt0 原命题与 HOL 二阶路线的数学可行性
本轮未判否。
