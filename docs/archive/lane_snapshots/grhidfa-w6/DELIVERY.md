# Lane GRHIDFA-W6 — DELIVERY（桥波）

基线 `209b1bbd`，APFS 克隆 `/tmp/grhidfa-w6/repo/lean`。唯一施工文件
`Kepler/Text/PackingAuto4.lean`；PA3 与 PackingConcl **零编辑**（git status 仅
PackingAuto4.lean 一行 M）。零 git 操作；全部构建走
`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build …`。

## 1. 两处 build EXIT

| 目标 | 结果 |
|---|---|
| `lake build Kepler.Text.PackingAuto4` | **EXIT=0**，0 error，"Build completed successfully (8695 jobs)"，PA4 自身 29 条 sorry 警告 |
| `lake build Kepler.Text.PackingConcl`（零编辑复核，touch 触发重编） | **EXIT=0**，0 error |

## 2. PackingConcl 九行探针前后对照（零编辑，实测输出）

修复波只用 touch PackingConcl.lean 触发单文件重编（基线 PA4 olean 在位），AFTER
用新 PA4 olean 重编。`#print axioms *_concl_discharged`（PackingConcl:783-791）：

| 探针 | BEFORE（基线 PA4） | AFTER（本波 PA4） |
|---|---|---|
| CHQSQEY_concl_discharged | `[propext, sorryAx, choice, Quot.sound]` | `[propext, choice, Quot.sound]` |
| MTMLSRF_concl_discharged | 同上含 sorryAx | `[propext, choice, Quot.sound]` |
| LXDEYBO_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| UNPNFVW_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| IPVICGW_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| RSIWAMP_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| UTEOITF_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| LUIKGMH_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |
| GRHIDFA_concl_discharged | 同上 | `[propext, choice, Quot.sound]` |

九行 taint 流全部清净（`sorryAx` → 标准三）。日志：`/tmp/w6_concl_before.log`、
`/tmp/w6_concl_after.log`。

## 3. 全部新证件 #print axioms 实测

### PA4 公开新证件（外部探针文件 import Kepler.Text.PackingAuto4）
九枚 `*_v11` 孪生 + `CARD_MOD_NUMSEG` + 锚 `GRHIDFA_concl`（PA3）：
**全部 `[propext, Classical.choice, Quot.sound]`**（11/11）：
CHQSQEY_v11 / MTMLSRF_v11 / LXDEYBO_v11 / UNPNFVW_v11 / IPVICGW_v11 /
RSIWAMP_v11 / UTEOITF_v11 / LUIKGMH_v11 / GRHIDFA_v11 / CARD_MOD_NUMSEG /
GRHIDFA_concl。

### PA4 新增桥件（private，规则⑤外部不可见；经同字节 scratch 探针实测）
`toV11`、`p4_card_v11`、`p4_azim_v11`、`p4_gg_v11`、`p4_subcrit_v11`、
`p4_4cell_v11`、`p4_cc_size_nat`、`p4_cc_size_cast`、`p4_bool_model_iff`、
`p4_bool_prep_iff`、`p4_real_model_of_sumfix`、`p4_model4_of_sumfix`：全部
`[propext, choice, Quot.sound]`；`p4_periodic_prop_eq_iff`：`[propext]`。
**零 sorryAx。**

## 4. PA4 文件级 sorry 变化（刻度一）

**39 → 29（−10）**：
- 删除 10 行我新证真化的 sorry 桩行：九枚 `_v11` 孪生（`:= PA3 同名 _concl cc
  _hb _hp _hr _hsum` 一行式）+ `CARD_MOD_NUMSEG`（`:= p3g_CARD_MOD_NUMSEG n m i _hm`）。
- 陈述行逐字冻结未动（仅 `:= by sorry` 尾段替换为项式证明体，陈述前缀逐字重现）。
- 剩余 29 = 20 枚误植阻塞 CC4P4 桩 + 9 枚 cellParams 族（本波范围外，未触碰）。
- 新增 139 行桥件（§2c）零 sorry、零禁词（含注释）。

## 5. e2e 锥直源预期变化（刻度二）

**= 0**。PA4 / PackingConcl 不在锥内，属邻近层资产（口径见 priority-queue
`625309a4`）。PackingConcl 九行探针由含 sorryAx 转标准三属「taint 流清净 /
可达债务面收缩」，不计锥直源分。PA25 taint 源账不变（PA3.GRHIDFA_concl 已于
W5 出列）。

## 6. diff 统计

`git diff --stat`：`1 file changed, 172 insertions(+), 10 deletions(-)`
（2177 → 2339 行）。删除的 10 行 = 10 行我证真化的 sorry 桩行；新增 = 162 行
§2c 桥 + 10 行证明体替换行。

## 7. 三分类清单

### 机械可填（已填 10/10）
1-9. `CHQSQEY_v11 / MTMLSRF_v11 / LXDEYBO_v11 / UNPNFVW_v11 / IPVICGW_v11 /
   RSIWAMP_v11 / UTEOITF_v11 / LUIKGMH_v11 / GRHIDFA_v11` —— PA3 `_concl`
   同名件逐字同构，一行式转发。
10. `CARD_MOD_NUMSEG` —— 与 PA3:797 `p3g_CARD_MOD_NUMSEG` 陈述逐字同
    （纯 mod-计数件，无 cc 依赖），一行 `exact`。

### 卡具名桥（20 枚，单一根因，未填）
`LXDEYBO / MTMLSRF / WKR_COMPTED / CHQSQEY / THREE_LE_CC_CARD / UNPNFVW /
IPVICGW_C33 / UNIQUE_QY / UNIQUE_QY2 / IPVICGW_C43_C44 / EXISTS_QY_CARD5 /
CARD5_1074_LE_QYI / PRE_IPVICGW / CC_CARD_LESS_THAN_5 / IPVICGW / RSIWAMP /
UTEOITF / GRHIDFA_ALT / LUIKGMH / GRHIDFA`。

**根因（STATEMENT-FIX 候选，两处冻结行误植）**：`ccRealModelP4` 的 azim-sum
合取与 `CARD5_1074_LE_QYI` 的 `_hsum` 对 azim 求和范围为
`Finset.Icc 0 (ccCardP4 cc)` = {0..card}（card+1 项）；HOL 正本
（OXLZLEZ1.hl `cc_real_model_v11` = `sum (0..(cc_card_v11 cc - 1))
(cc_azim_v11 cc)`；OXLZLEZ2.hl:2527 前提）与已证 PA3（PA3:163 / PA3:2468）
均为 `0..card-1`（card 项）。周期性下 `∑_{0..card} = ∑_{0..card-1} + azim 0`
且模型含 `0.606 ≤ azim i`，两编码互不蕴含（双向显式反例 cell 均可构造：
card=1 时 azim₀=azim₁=π 满足 PA4 侧不满足 PA3 侧；azim₀=azim₁=2π 反之）。
故 `cc_real_model_v11 (toV11 cc) ↔ ccRealModelP4 cc` 为假 → 20 桩全部无法经
PA3 阶梯 discharge。侦察 `grhidfa-scout.md` §2.1「逐前提对照零误植」在这两行
失察（侦察对 CARD5_1074_LE_QYI 判「零误植」，实为该行 `_hsum` 与实模型合取两处
均差一）。

**降级处理（playbook「显式 Prop 前提槽」，未放任何新 sorry）**：桥件 §2c 的
`p4_real_model_of_sumfix` / `p4_model4_of_sumfix` 把 HOL 忠实合取
`Finset.sum (Finset.Icc 0 (ccCardP4 cc - 1)) (ccAzimP4 cc) = 2 * Real.pi`
作为显式前提槽；其余 32 合取 + bool 模型 + accessor 全部真证入桥。修复波
（STATEMENT-FIX 纠正两行后）每桩一行闭合。

### 疑似假陈述（记录，未改）
即上述两处冻结行——定性为**移植错误（off-by-one）而非假陈述**：误植编码下的
陈述仍可真，但与 HOL 不同义，使「经 PA3 桥 discharge」结构性不可能。入
STATEMENT-FIX 提案清单（W6 项）。

## 8. 给修复波的上下文笔记

1. 桥件全部就位（PA4 §2c，private）。误植修复后的逐桩接线形态：
   - 四前提 `and4` 形（IPVICGW_C33 / IPVICGW_C43_C44 / EXISTS_QY_CARD5 /
     CARD5_1074_LE_QYI）：
     `exact 对应 p3i_* (toV11 cc) (p4_model4_of_sumfix cc h hr.1.1.1.1.1.1.1) …`；
   - 分离前提形：`p3h_*/p3j_*/p3k_* (toV11 cc) ((p4_bool_model_iff cc).mpr h1)
     h2 (p4_real_model_of_sumfix cc h3 hr.1.1.1.1.1.1.1) h4`；
   - cc_size 消费形（CHQSQEY/LXDEYBO/UNPNFVW）：结论先
     `rw [← p4_cc_size_cast cc _ hb.1]` 再 `exact Nat.cast_le.2 (p3h_…)`。
2. `WKR_COMPTED` 额外形状差：PA4 结论成员谓词是 `i ∈ (Finset.Icc … : Set ℕ)`
   而 PA3 `p3h_WKR_COMPTED` 是 `i ∈ Finset.Icc …`（Finset 成员）——修复波需
   `Finset.mem_coe` 重整 1-2 行。
3. **`(3 : ℝ)` 与 `3.0` 非 defeq**（Real 的 OfNat vs OfScientific 两种字面量
   编码，本 toolchain 实测 rfl 失败、norm_num 可证）——PA3 txq 合取用 `(3:ℝ)`
   而 PA4 用 `3.0`，引擎内已用 norm_num 桥。跨 PA3/PA4 搬运一律留意字面量形态。
4. `Nat.card {i | i < n ∧ p i}` 与 `filter p (Icc 0 (n-1))` 在 n=0 时不等
   （Icc 0 (0-1) = {0}）——`p4_cc_size_nat` 带 `card ≠ 0` 守卫（bool 模型
   首合取自带）。
5. 修复波施工时以内容定位两处误植（`ccRealModelP4` 内 azim-sum 合取、
   `CARD5_1074_LE_QYI` 的 `_hsum`），勿信行号。
6. 环境备忘：本克隆首跑 `lake build` 会重编大半链条（trace 陈旧），8695 jobs
   ~10 分钟级，属正常；退出码必须不经管道取。
