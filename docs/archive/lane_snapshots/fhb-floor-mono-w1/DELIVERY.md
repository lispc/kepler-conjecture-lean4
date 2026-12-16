# DELIVERY.md — fhb-floor-mono-w1（2026-11-18）

起点 HEAD `4f9e12cd` · 工作区 `/tmp/fhb-floor-mono-w1/` · 快照 `~/c17_backup/lane_snapshots/fhb-floor-mono-w1/`
· patch：`patch.diff`（纯新增单文件 `lean/Kepler/Text/FhbFloorMono.lean`，`git apply --check` PASS，双侧 a/ b/lean 合规）

## Verdict: **UNRESOLVED**（按工单判停规则执行：一阶导路线被否证、凹性证书属农场级，先交归约 + 精确义务）

## 1. 三轴证明状态

| 轴 | 语句 γ4(floor) ≤ γ4(full) 于 B0 | 一阶导数 ∂γ4/∂yi ≥ 0 于 B0 | 本车道交付 |
|---|---|---|---|
| m3/y3 | **真**（1500 点 0 违例；端点余量 +0.018） | **假**（min −0.058，盒顶） | 归约定理 + 消费探针 |
| m4/y4 | **真**（同上；端点余量 +0.018） | **假**（min −0.093，盒顶） | 归约定理 + 消费探针 |
| m5/y5 | **真**（同上；端点余量 +0.018） | **假**（min −0.058，盒顶） | 归约定理 + 消费探针 |

**无一轴得证。** 三条 m_i 均未证明；交付的是把每条 m_i 机器归约到两条显式义务的定理。

## 2. 落地产物（`src/FhbFloorMono.lean`，全部 RC=0 / 0 error / #print axioms 恰标准三）

- `fhb_mem_segment_Icc`：ℝ 上 `Icc a b = [a -[ℝ] b]`（segment_eq_Icc 包装）。
- `fhb_two_le_two_hminus`：`2 ≤ 2*hminus`。
- `fhb_m3_of_concaveOn_and_endpoint`、`fhb_m4_of_concaveOn_and_endpoint`、
  `fhb_m5_of_concaveOn_and_endpoint`：
  消费 `(H1) ConcaveOn ℝ (Icc 2 (2*hminus)) (槽纤维)` + `(H2) γ4(…,2,…) ≤ γ4(…,2*hminus,…)`，
  产出与 `fhb_hba_of_floor3` 假设**逐字一致**的 m3/m4/m5 结论形
  （凹函数段上被端点 min 下界，`ConcaveOn.ge_on_segment`）。
- `work/probe_consume.lean`：内嵌 `fhb_hba_of_floor3` 副本 + `fhb_probe_consume_hba` ——
  三归约直接喂入 `fhb_hba_of_floor3` 的 m3/m4/m5 槽，**逐字匹配验证通过**（type 级消费探针）。

编译：3.74 s / 5.58 GB（logs/compile-final.log）；探针 3.86 s / 5.58 GB（logs/probe.log）。

## 3. 为何停（结构性判词，三重证据见 Evidence.md）

1. **一阶导路线被否证**：∂γ4/∂y3、∂y4、∂y5 在 B0 盒顶区域均取负值
   （三法互证：闭式端口=FD、FD、mpmath.diff）。γ4 对三轴**非单调**
   （纤维先升后降、全程高于地板）。`monotoneOn_of_deriv_nonneg` 型证明**不可能**。
2. **凹性归约成立但证书是农场级**：γ4 对三轴在 243 点网格全凹（二阶 ≈ −0.5），
   归约已机器化；但 (H1) 需 dihY'' 在 B0 的紧致包络、(H2) 是 5 维超越不等式——
   皆需「6 维农场」式证书，工单明禁，且 g4-hessian-w1 已独立判定盒级二阶导认证在库内不可行。
3. **分量抵消真实**：∂/∂y4 在地板点 +0.151 = (+0.408) + (−0.257) 合成；
   现有宽盒包络（`Gamma4WideD`，D1∈[−701,701]）差 3 个量级，文件自承不能恢复符号（WBL-1）。
   无免抵消符号分组可拼接。

## 4. 最小剩余精确义务（交后续证书车道）

每轴 i∈{3,4,5} 两条（陈述以 `fhb_m{i}_of_concaveOn_and_endpoint` 的假设形为准）：
- **(H1)** `∀ y ∈ B0, ConcaveOn ℝ (Icc 2 (2*hminus)) (fun t => γ4(…, t@槽i, …) lmfun)`。
  建设路径：树内 `volY_hasDerivAt2_y{i}` + 由 g4-hessian-w1 快照 `dihXf_hasDerivAt2_*`（未入库）
  链式补建 vol4f''，再做 ∂²γ4≤0 的紧致符号证书（需 B0 上 dihY'' 新包络）。
- **(H2)** `∀ y ∈ B0, γ4(…,2,…) ≤ γ4(…,2*hminus,…)`（数值余量 +0.018）。
完成即得 m_i（标准三），与 g3pos 合流 `fhb_hba_of_floor3`。

**替代路线**（若凹性证书不可得）：沿 ∂²γ4/∂y_i²=0 超曲面做盒剖分（CAD-lite，超工单范围）、
或改吃分段凹性假设（消费者侧改动，须走 SF 通道）。

## 5. 对上游的勘误（须入 pq 日志）

seam 车道 `Evidence.md` §3/§5「∂γ4/∂yi ≥ +0.019/+0.034/+0.029 于 B0 全盒」**不成立**
（guard 区采样的结论误推到全盒；本车道给出盒内反例点）。floor3 归约仍可行
（语句为真），但 m3/m4/m5 的义务是凹性+端点证书，**不是**一阶导数符号。
本车道未改 priority queue（工单禁止），请编排者据本节登记。

## 6. 边界确认

- 主仓 tracked 零改动（patch 未应用，仅供编排者裁决）；未 commit；未派子 agent；
  未动 Assembly/Final；无新 axiom/sorry/admit/native_decide。
- 数值结论一律标注「非证明」；验收式数字以 pq/地图为准，本件只报三轴状态与义务。
