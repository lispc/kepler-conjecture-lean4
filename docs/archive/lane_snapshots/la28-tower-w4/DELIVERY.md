# DELIVERY — 车道 `la28-tower-w4`（LA28 `_MK` 塔波 4：`Finset.inf` 四支 + NOT_IN_V TW 三支）

## 0. 一句话结论

W4 主目标 **`Finset.inf` 四支全闭**（`A_COM_MK` / `A_COM_MK_TW` / `B_COM_MK` / `B_COM_MK_TW`），
并用同一「有限半径族 min」模板顺势收割 `NOT_IN_V` TW 三支（`MK_TW` / `COM_MK_TW` / `COM_EQ_MK_TW`）：
**own-sorry 49 → 42（共 7 件闭）**，7/7 `#print axioms` **恰标准三**；
kit +223（删除面恰 7 条裸 `sorry`，零搬移），`git apply --check` **PASS @ `4dd01ecb`**，主仓 tracked 零改动。

## 1. 基线

| 项 | 值 |
|---|---|
| 开工/收工 HEAD | `4dd01ecb`（W3 落库后；`lean/Kepler/Text/LocalAuto28.lean` 与 W3 `Work.lean` 逐字节相同） |
| 文件 | `lean/Kepler/Text/LocalAuto28.lean`，3102 行，49 条裸 `sorry` |
| 模板来源 | W3 `DELIVERY.md §2.1 / §5`、`Evidence.md §5.2`（`hi` + 下界连续 + `Finset.exists_min_image`；`choose` 证明参数用 `let f := if h : r ∈ S then e r h else 1` 消去） |
| 消费件 | `DEFORMATION_DIST_LE_MK_A_p28` / `_MK_A_TWO_CASES_p28`（`la34-hm2` 净化后标准三）、`DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28` / `_B_COM_MK1_TWO_CASES_p28`（本文件已证） |

## 2. W4 闭件表（7/7）

| # | 件（Lean） | HOL 锚 | 证明行数 | 依赖（关键） | 公理面 |
|---|---|---|---:|---|---|
| 1 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28` | NUXCOEA.hl:440 | 44 | `MK_A` + 有限族 min（双侧 ε） | 标准三 |
| 2 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28` | NUXCOEA.hl:3703 | 46 | `MK_A_TWO_CASES` + 有限族 min + `(i%k+1)%k=(i+1)%k` | 标准三 |
| 3 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28` | NUXCOEA.hl:1066 | 37 | `B_COM_MK1` + 有限族 min（单侧 ε） | 标准三 |
| 4 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28` | NUXCOEA.hl:4109 | 37 | `B_COM_MK1_TWO_CASES` + 有限族 min | 标准三 |
| 5 | `DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28` | NUXCOEA.hl:4224 | 3 | 现有私助件 `notInVAuxTC_p28` | 标准三 |
| 6 | `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28` | NUXCOEA.hl:4265 | 30 | 非 TW COM 证明的 TW 版（`notInVAuxTC_p28`） | 标准三 |
| 7 | `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28` | NUXCOEA.hl:4366 | 33 | 非 TW COM_EQ 证明的 TW 版（`notInVAuxTC_p28`） | 标准三 |

### 2.1 inf 四支的统一配方（W3 模板的最终落地）

以 A_COM_MK（双侧）为代表：

```
set S : Finset ℕ := Finset.range k                 -- 超集技巧：不剔除禁区，免去非空计数
hstep : ∀ r ∈ S, ∃ e>0, (admissible r → ∀ t ∈ (-e,e), 目标 r)
  admissible r  → MK_A ... r hcond                  -- 每残基 ε_r（双侧）
  ¬admissible r → ⟨1, one_pos, absurdo⟩             -- 占位 ε=1，min 仍 ≤ 每个合法 ε
choose e he hprop using hstep
let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
Finset.exists_min_image S f ⟨0, range 0⟩            -- 对 range k 取 min（k>3 非空）
-- 对任意 i：i%k ∈ range k，min ≤ e (i%k)；t 界经 min 传递；
-- 周期回折 CHANGE_W_IN_BBS_MOD_IS_SCS + CHANGE_A/B_SCS_MODR（Nat.mod_mod）
```

与 W3 的 AA 两支相比，本波把「剔除禁区的 filter 集」换成 `range k` 超集：被排除残基的占位 ε=1
不影响结论（min ≤ 合法 ε 即可），因此**不需要**任何「剔除两个残基后仍非空」的基数论证。
B 两支只需单侧 `0 < t`；A 两支保留双侧 `-ε < t < ε`。

**TWO_CASES 的索引衔接**：条件对 `¬(l%k = (i+1)%k)`，对残基 `r=i%k` 需
`(i%k+1)%k = (i+1)%k`，用 `conv_rhs => rw [Nat.add_mod]` + `Nat.mod_eq_of_lt`（显式 `(1:ℕ)%k`）三行内联，
未新增私助件。

### 2.2 额外三支（机械收割）

`notInVAuxTC_p28`（W2 已备好的 TW 私助件）此前只缺三处接线；本波：
`MK_TW` 一行式；`COM_MK_TW` / `COM_EQ_MK_TW` 直接把已证的非 TW COM 证明体复制，
唯一改动是 aux 调用 `notInV_aux_p28` → `notInVAuxTC_p28`（及 `hlk`→`hl1` 参数位），
证明结构逐字同源，零新数学。

## 3. 公理面原文（`logs/axioms_r2.log`）

```
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
```

7/7 恰标准三（零 `sorryAx`）。

## 4. own-sorry 与剩余面

- `lean/Kepler/Text/LocalAuto28.lean`：49 → **42**（删除面恰 7 条 `  sorry`，零搬移；新增证明体零 `sorry`）。
- 剩余 42 条分类（`logs/own_sorry_after_w4.tsv`）：
  - **MK 侧 17 条**：`AZIM` / `EQ_IN_FF` / `AT_ALL` / `INTERIOR_ANGLE1` / `LUNAR` / `CONVEX_LOCAL_FAN` / `CARD` / `DSV` / `TAUSTAR`（含 1 支 MIS-PORT `V3_DEFOR_EQ_IN_FF_SUB_MK_p28`）；
  - **TWO_CASES 侧 21 条**：同名 twin（含 1 支 MIS-PORT `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`）；
  - **注册表 4 条**：`NUXCOEA` / `NUXCOEAv2` / `IMJXPHRv2` / `ODXLSTCv2`。
- 2 支 KNOWN MIS-PORT 继续冻结，未碰。

## 5. 波 5 工单（按可机械性）

1. **`V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28` → `_SYM_TWO_CASES`**：本波已交付其 `hni`
   前提（`DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28`），证明可复制已证的非 TW
   `V3_DEFOR_EQ_IN_FF_MK(_SYM)_p28`，索引侧把 `l+k-1` 换 `l+1`（用 `succModNe_p28` / `Nat.add_mod`）。
2. **AZIM TW 族**（`DEFORMATION_AZIM_V3_DEFOR_*_MK_TWO_CASES`）：依赖 #1 的 EQ_IN_FF 结果；
   非 TW 版仍在 42 条内，建议先 MK 侧后 TW 侧。
3. **AT_ALL / INTERIOR_ANGLE1 / LUNAR / CONVEX / CARD / DSV / TAUSTAR**：在 AZIM 面展开后逐级上推。
4. 2 支 MIS-PORT 维持冻结待上游裁；4 条注册表件等整条塔闭合后再动。

## 6. kit 与 apply-check

| 项 | 值 |
|---|---|
| `kit-w4.diff` | 单文件 `lean/Kepler/Text/LocalAuto28.lean`；**+231 / −8**（含 1 行 `---` 头 ⇒ 删除面 = **7 条 `  sorry`**） |
| 净行数 | base 3102 → Work 3325（净 +223） |
| 陈述冻结 | 7 支签名段 base vs Work 逐字 `SIGNATURE_IDENTICAL`（`ALL_FROZEN(7)`） |
| `git apply --check` | **PASS @ `4dd01ecb`**（`logs/applycheck.log`，RC=0） |
| 应用复验 | 干净 HEAD 文件 `patch -p1` 后与 `Work.lean` **逐字节相同**（`cmp` OK） |
| 新增 `sorry` | `grep '^+' kit-w4.diff \| grep -c sorry` = **0** |
| sha256 | `kit-w4.diff` = `8bf0360a6cb1fe79100a03955dd1e909c0205710529d9cb277413e808b463158`<br>`Work.lean` = `761828abaa087da266c7bf895effc3ce5dfc273b7acdd3be0559a38040cd44c5`<br>`AxiomsProbe.lean` = `4930d5d64714fec48359fd50ac69a45e14ee9a10e1ac8187059fe90cc1328e01` |
| import 面 | **零变更**（LA1 / LA17 / LA34 / Mathlib） |
| 私助件 | **零新增**（inf 四支只用公开件；三支 TW 用既有 private `notInVAuxTC_p28`） |
| 主仓 status | 收工 `git status --porcelain` **空**（`logs/git_status.log` 0 行） |

## 7. 预算

| 项 | 用量 |
|---|---|
| 墙钟 | ≈ 40 min（预算 3h） |
| 工具调用 | ≈ 38 / 120 |
| standalone `lean` | 8 轮（scratch s1–s4 + 全量 r1–r2 + 公理探针 axioms_r1–r2），**并发 1**，全程 `nice -n 19` |
| 禁用项 | 零 `lake build`、零 `auto_gate`、零官方地图 |

## 8. 风险与注记

1. **超集 min 技巧**：`range k` 中包含被排除残基，以占位 ε=1 参与 min；正确性依赖
   `min ≤ 合法 ε`（不是 `min = 合法 ε`），对双侧/单侧结论均成立。后续复制本模板时不要改成
   「filter 后取 min」而忘了非空证明。
2. **A 侧消费 `MK_A`（公开件）**：其证明经 LA34 `HYPER_MM_COLLINEAR_TWO_CASES_p34`（`c98f4f33` 已净）。
   若上游再动该件，本 kit 的 apply 不受影响（只改 LA28），公理面复验可重跑 `AxiomsProbe.lean`。
3. **TWO_CASES 的模衔接**依赖 `(i%k+1)%k=(i+1)%k`；在 `3 < k` 下由 `Nat.add_mod` + `1%k=1` 得到，
   未用 `omega` 处理 mod。
4. **三支额外件**是 `notInVAuxTC_p28` 的接线；该私助件本身依赖 `HYPER_MM_COLLINEAR_p34`（已证、标准三），
   非 TW 同名证明同源，因此无新数学风险。
