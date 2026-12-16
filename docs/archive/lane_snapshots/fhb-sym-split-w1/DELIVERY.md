# DELIVERY — lane `fhb-sym-split-w1`

- **日期**：2026-12-01
- **工具链**：Lean 4.32.2（`leanprover/lean4:v4.32.2`，独立复制式池 `/tmp/fhb-sym-split-w1/`；主仓 tracked 零改动）
- **基线 commit**：派单 HEAD `ccb4d69cc0846bfaf2389707f71e50bc41da3eba`（当前 HEAD `9f5e3096b2adcfb42da9dd278bc141ef5fb33603`，期间 `lean/Kepler/Nli/Assembly/Nli.lean` 0 改动）
- **状态**：**COMPLETE — READY FOR LANDING**

## 1. 交付摘要

落地 `fhb-hol-arch-w1`（`ARCHAEOLOGY.md` §0 & §4.1）考古四件套中的全部**纯代数零证书件**，并完成 `nliRestFHBVYXZa` 接线：

1. **新建 `lean/Kepler/Nli/Banks/Rest/FhbHybridBridge.lean`（471 行，16 条定理 + 3 个接口 `Prop`，全标准三零 `sorryAx`）**：
   - **`sym23` / `sym26` 不变性引理（复用 PA25 公开标准三件，零重证）**：
     - `fhb_gamma4fgcy_sym23` / `fhb_gamma4fgcy_sym26`（复用 `gamma4fgcy_sym23P25` / `gamma4fgcy_sym26`，`gamma4fgcyP25 = gamma4fgcy` 为 `rfl`）；
     - `fhb_rad2X_sym23` / `fhb_rad2X_sym26`（复用 `rad2YP25_sym23P25` / `rad2YP25_sym26P25`，`rad2YP25 = yOfX rad2X` 为 `rfl`）；
     - `fhb_upsX_26` / `fhb_eta_y_swap23`（`eta_y` 末两槽对称）。
   - **`v2a → a` 严格蕴含**：`fhb_a_of_v2a : bank_FHBVYXZv2a → bank_FHBVYXZa`（在 `sym23` 点实例化 `v2a`，`0.0057 > 0` 收口，`eta_y y1 y3 y5` 逐字映为 `eta_y y1 y2 y6`）。
   - **`sym26` WLOG 减半**：`fhb_v2a_of_sym26_half`（缩域至 `y3 ≤ y5` 半盒）。
   - **精确二进切口 `y_cut = 17/8 = 2.125` + `y1 ≤ 129/50 = 2.58` 纯代数闭合**：
     - `fhb_eta2x_mono1` / `fhb_eta2x_mono2`（`x·y·z / upsX` 沿三轴单增的 2 行 `ring` 恒等式）；
     - `fhb_eta2_lt_on_Beta` / `fhb_v2a_on_Beta`：在 `B_eta = [2hmin, 2.58] × [2, 17/8]⁵` 上以纯有理算术闭合 `eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2`（角点 `(16641/2500, 289/64, 289/64)` 处 `< 4489/2500` 由 `norm_num [upsX]` 核验，0 证书、0 叶）。
   - **`fhb-hybrid-pilot-w1` 输入接口（纯折叠，不证板证书）**：
     - `fhbSeamTinyProp`（`B_seam_tiny = [129/50, 2hplus] × [2, 17/8]⁵ ∧ y3 ≤ y5` 上的三支析取，Gate-A 输入）；
     - `fhbSlabY2Prop` / `fhbSlabY4Prop` + `fhbSlabY2_of_split01` / `fhbSlabY4_of_split01`（`S_y2` / `S_y4` 两板单支 `γ4 > 0.0057` 及 `y1 = 2 * h0` 消折点拆片，Gate-B 输入）；
     - `fhb_v2a_of_seam_and_two_slabs` / `fhb_both_of_seam_and_two_slabs`（$D_2 = \langle\text{sym23},\text{sym26}\rangle$ 折叠补集 5 板至 `S_y2`/`S_y4`，联合 `B_eta` 与 `B_seam_tiny` 闭 `bank_FHBVYXZv2a` 及 `bank_FHBVYXZa`）。

2. **接线 `lean/Kepler/Nli/Assembly/Nli.lean`（+16/−5 行，陈述逐字冻结）**：
   - 新增 `import Kepler.Nli.Banks.Rest.FhbHybridBridge`；
   - `nliRestFHBVYXZv2a : bank_FHBVYXZv2a := sorry` **原位不动**（留待 `fhb-hybrid-pilot-w1`）；
   - `nliRestFHBVYXZa : bank_FHBVYXZa` 移至 `nliRestFHBVYXZv2a` 正下方并替换为真证 `Kepler.Text.fhb_a_of_v2a nliRestFHBVYXZv2a`（陈述行冻结，`nliPackNonlinearRest` 22→23 合取位次不变；`Nli.lean` 声明级 `sorry` 数 **430 → 429，−1**，无新增 `sorry` / `axiom` / `native_decide`）。

## 2. 验收实测摘要（详情见 `Evidence.md` 与 `logs/`）

| 检查项 | 结果 | 耗时 / 峰值 RSS | 日志 |
|---|---|---|---|
| `FhbHybridBridge.lean` 岛编译 (`-o`) | **RC=0**，0 error，0 warning | `9.16 s` / `5.43 GiB` | `logs/bridge_compile.log` |
| 全部 16 条新定理 `#print axioms` | 全部 **`[propext, Classical.choice, Quot.sound]`**（0 `sorryAx`，0 `native_decide`） | — | `logs/bridge_compile.log`, `logs/axiom_probe.log` |
| 接线后 `Nli.lean` 岛编译 (`-o`) | **RC=0**，0 error；`nliRestFHBVYXZa` 无本地 `sorry` warning（全文件 `sorry` 430→429） | `125.79 s` / `10.91 GiB` | `logs/nli_compile.log` |
| 独立探针 `axiom_probe.lean` | **RC=0**；确认 16 新件标准三 + `nliRestFHBVYXZa : bank_FHBVYXZa`（仅传递继承 `nliRestFHBVYXZv2a` 的 `sorryAx`） | `8.62 s` / `9.13 GiB` | `logs/axiom_probe.log` |
| `Assembly.lean` + `Final.lean` 岛回归 | **RC=0**；`Kepler.the_kepler_conjecture_e2e` 根面 **589 = 585 native + 标准三 + `sorryAx`**（不变） | `10.51 s` + `9.17 s` | `logs/assembly_compile.log`, `logs/final_compile.log` |
| `git apply --check patch.diff` | **PASS**（双侧 `a/lean/` `b/lean/` 头，2 files +482/−5） | — | `logs/patch_check.log` |

## 3. 编排者落库指令参考

1. `git apply --check ~/c17_backup/lane_snapshots/fhb-sym-split-w1/patch.diff && git apply ~/c17_backup/lane_snapshots/fhb-sym-split-w1/patch.diff`
2. `git add -N lean/Kepler/Nli/Banks/Rest/FhbHybridBridge.lean`
3. 按 AGENTS §4/§5 岛协议编译 `FhbHybridBridge.lean` → `Nli.lean` → `Assembly.lean` → `Final.lean` 并亲跑 `#print axioms`（`FhbHybridBridge` 16 件标准三 + `Kepler.the_kepler_conjecture_e2e` 589 根面核对）；
4. 单笔 commit 落库，更新 `docs/priority-queue.md`（`nliRestFHBVYXZa` 记为 `sym23` 派生闭合，声明级 `sorry` −1；`fhb-hybrid-pilot-w1` 可直接 import `Kepler.Nli.Banks.Rest.FhbHybridBridge` 消费 `fhbSeamTinyProp` / `fhbSlabY2Prop` / `fhbSlabY4Prop`）。

## 4. 快照清单（0 symlink）

- `DELIVERY.md`（本文件）
- `Evidence.md`（逐条机器证据、声明表与公理审计原样摘录）
- `patch.diff`（相对 `HEAD` 的标准 unified diff，双侧 `a/lean/` `b/lean/`）
- `logs/`：`bridge_compile.log`、`nli_compile.log`、`axiom_probe.log`、`assembly_compile.log`、`final_compile.log`、`patch_check.log`
- `SHA256SUMS`（全部快照产物校验和）
