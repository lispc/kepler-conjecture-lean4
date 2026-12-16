# DELIVERY — perimb1-w1（Phase 0 侦察 + Phase 1 三段全绿）

> 基线 `3eaf70c9`；主 HEAD 校验 `a301d2e8`（Assembly 与四件既有文件两两无漂移）。
> 车道未 commit / 未 push；主仓零改动（patch 仅在本快照与 /tmp 工作区）。
> **数学侧已全绿**：`TameLp.fully_surrounded_perimeter_bound'` 与 `TameLp.MQMSMAB'`
> 均 = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）。

---

## 0. 一句话

B1（v4 w 侧槽）按原形废弃（SCOUT：它强制整条轨道共面于 0）；SF 批的
`hslot_wEG` 落地为 **W44 的 run 内 1_2**（HOL `:2346-2583` 逐段移植），
v5 链把 w 侧槽**整体删除**（消费点单实例由 W44 放电），父件条件形变成**零槽形**；
方案 F 的 copy-rename 层（TameLpPerimeter）+ Assembly 2 行接线已出 patch。

---

## 1. 交付物

| 文件 | 行 | rc/error | 探针 axioms |
|---|---|---|---|
| `lean/Kepler/Text/LocalFanStepW44.lean` | **301** | rc=0 / err=0 | `pW44_back1_2`、`pW44_backUnion` → 标准三 |
| `lean/Kepler/Text/LocalFanStepW42V5.lean` | **412** | rc=0 / err=0 | 7 件 → 标准三（含 2 个消费 example） |
| `lean/Kepler/Text/LocalFanPerimeterFinalV5.lean` | **51** | rc=0 / err=0 | 2 件 → 标准三 |
| `lean/Kepler/Text/TameLpPerimeter.lean` | **59** | rc=0 / err=0 | 2 件 → 标准三（含 Assembly 调用点 #check） |
| `lean/Kepler/Assembly.lean` | +2/−1 | **未编**（闸做岛协议） | — |
| `patch.diff` | 868 行 | `git apply --check` 主仓 **PASS** | 无 `b/tmp` 坏头 |
| `logs/src/*.lean`、`logs/{w44,w42v5,finalv5,tamelp_perimeter}.log` | — | 全部 RC=0 | 全部标准三 |
| `SCOUT.md` / `MOVE_PLAN.md` / `SF-NEEDED.md` / `STATUS.md` | — | Phase 0 交付 | — |
| `b/` | — | 开场基线备份（TameLp / W42A / Final / PerimeterGeneric） | — |

净新增 = **823 行**（4 个新文件）+ Assembly 2 行改动；**既有声明零改动**（v4 链、
W28/W42A/W42B/Final/TameLp 全部未动）。

## 2. 数学内容（逐件）

### 2.1 `LocalFanStepW44`（HOL `NKEZBFC.hl:2346-2583` 的 Lean 移植）

* `pW44_back1_2`：EGHNAVX 第 5 合取语境（`bta (i+1) = bta (k-1)`、`i < k-1`）下，
  `∀ n, i+2 ≤ n → n ≤ k-1 → vv n ∈ affGt{0}{p, vv(n-1)}`。
  证明 = HOL 的 AZIM_EQ 链（base `vv 1`，tip `ιp`）+ `decomposition_planar_by_angle_fan`
  + 退化支用 union 恒等式 + `FAN_IN_AFF_GE_IMP_EQ` 排除。
* `pW44_backUnion`：`∀ j < V.ncard-i-1`，
  `affGe{0}{p, vv(k-j-1)} = ⋃_{j1≤j} affGe{0}{vv(k-j1-1), vv(k-j1)}`
  （= `pW5w_telescope` 同形，但 `hprev` 由 §1 内部供给）。
* 结构：单条归纳（`pW44_backUnion_aux`）同时产出 union 恒等式与单步 1_2
  （HOL 的 step 内 h4 用 IH 排除退化支），对外拆成两件。

### 2.2 `LocalFanStepW42V5`（v5 纯追加链）

* `pW6k7_stepB_sol_nonneg_v5` = W42A:75-235 **逐字** − `hslot_w`；唯一内部改动 =
  hS4 的 `hslot_w v₀ hv₀ i hpos (by omega)` → `pW44_wslot_radial …`（新增私有件：
  `pW44_back1_2` @ `n := i+2` + `pW6k6_azim_zero_of_affGe` 换序）。
* `pW6k8_v5` / `pW19_v5` / `pW24_v5` / `pW42_prep_v5`：v4 五孪生的 w 槽删除版；
  prep 现在只剩 `EJRCFJD_concl_p9` 一个前提（hstep 由 `pW30_hstepEG` 内部供给）。
* `pW42_hNKE_hia_v5` / `pW42_perimeter_hia_v5`：W42B 孪生，hB1 参数删除。
* `pW42V5_slot_u_at` = W42A 私有 u 侧件逐字转写（新文件需自带，仅改名）。

### 2.3 `LocalFanPerimeterFinalV5`

* `pW43_parent_perimeterBound_v5 (hL 显式)` /
  `pW43_parent_perimeterBound_of_fullySurrounded_v5`（**零槽**）——
  与 Final 的装配逐字同，唯一替换 = `pW42_perimeter_hia_v5`。

### 2.4 `TameLpPerimeter`（方案 F）

* `TameLp.fully_surrounded_perimeter_bound'`：陈述与 TameLp:925-927 **逐字节同**
  （仅名字 + `'`）；body = `pW43_…_of_fullySurrounded_v5`。
* `TameLp.MQMSMAB'`：陈述与 TameLp:10895-10897 **逐字节同**；body 逐字，唯一替换 =
  父件名。
* 两件 axioms = `[propext, Classical.choice, Quot.sound]`。

### 2.5 Assembly（2 行，未编）

```
+import Kepler.Text.TameLpPerimeter          （:61，TameLp 之后）
-  have htl := TameLp.MQMSMAB V hc hfan hmain hkcblrqc
+  have htl := TameLp.MQMSMAB' V hc hfan hmain hkcblrqc   （:2457）
```

## 3. DIFFERS 记档（SF 条件 ③）

| 项 | v4 | v5 |
|---|---|---|
| w 侧槽 | `hslot_w`/`hprev`：无语境全范围 backward 1_2 | **槽删除**；消费点单实例由 W44 放电 |
| `pW6k7` 签名 | + `hslot_w` | 无（其余逐字） |
| `pW42_prep` 前提 | `EJRCFJD_concl_p9` + `hslots`（hstep ∧ hprev） | 仅 `EJRCFJD_concl_p9` |
| `pW42_perimeter_hia` 前提 | + `hB1` | 无 |
| Final 条件形前提 | + `hB1` | 无（零槽） |
| 影响面 | — | 仅 v5 新名；v4/W28/W42A/W42B/Final/TameLp **一行未改**；旧 hB1 条件形作为 legacy 保留 |

## 4. 闸（编排者）

1. `git apply --check`（已 PASS）→ 应用 patch。
2. 岛协议直编（顺序）：`LocalFanStepW44` → `LocalFanStepW42V5` →
   `LocalFanPerimeterFinalV5` → `TameLpPerimeter`；每件装池后再下一步
   （W42V5 import W44、FinalV5 import W42V5、TameLpPerimeter import FinalV5）。
3. Assembly 岛协议编译（+ root 面 `#print axioms Kepler.the_kepler_conjecture_e2e`）。
4. 注意：池内 `LocalAuto16.olean`（15:26 重建）引用 `LocalAuto22Close`
   （OCBICBY D1 产物；`LocalAuto22Close.olean` 已由编排者 15:26 装入池，
   源码尚未在主树）⇒ 重编批次须保持该 olean 在位。
5. TameLp 原父件 sorry 变**孤儿**（pq 记账；不删不改，按裁决 ③/④）。

## 5. 遗留（非本单阻塞）

* `SCOUT.md` §2.3 的坐标轴反例未机器化（UNRESOLVED；估 250-400 行）。
  本单判定已由 `b1probe_orbit_in_span`（机器）+ HOL 形差独立支撑，不依赖该模型。
* `logs/ProbeB1Planar.lean` 等探针文件不在 patch 内（证据件，编排者已亲跑复现）。
