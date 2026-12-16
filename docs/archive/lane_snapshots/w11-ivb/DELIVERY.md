# DELIVERY — w11-ivb 批 W11b2-iv-b（2026-11-09）：convexity **wedge 半**闭 + `ConvexLocalFan V' E' FF'` 收口（+254/−0）

- 基线: HEAD `a9a11fa0`（LocalAuto7 **6691** 行 = iv-a 后的 6691）。
- 唯一改动: `lean/Kepler/Text/LocalAuto7.lean`（6691 → **6945** 行，**+254/−0 纯新增**，
  在 `end W11b2Kit5` 与 `WSEWPCH` 桩之间插入 `section W11b2Kit6`）。
- 验收（本机实测）:
  - island 编译 **RC=0**（compile6；0 error；仅既有 linter 警告 + 1 条新增 unused-hypothesis 警告）。
  - **5 件公开件 `#print axioms` 全 = `[propext, Classical.choice, Quot.sound]`**
    （logs/audit.log）：`p11w2_polar_wedge`、`p11w2_polar_convex`、
    `p11w2_polar_convex_of_eq`、`p11w2_polar_LocalFan`、`p11w2_polar_azim_le_pi`。
  - LA7 显式 sorry 仍 **4**（963/980/3769/6943，**无新增**）；禁词 0；
    `git apply --check` PASS；主仓 tracked 零写入。
- **范围**：BGMIFTE **结论 1（`convex_local_fan(V',E',FF')`，HOL polar_fan.hl:1978-2070）
  全闭**——azim 半（iv-a `a9a11fa0`）+ **wedge 半（本批）** + `LocalFan`（iii-b）。
  楔形半路线与机器证据见 §2/§3。

## 1. 件表（HOL 锚 polar_fan.hl:1978-2070）

| 件 | 行 | 内容 | 状态 |
|---|---|---|---|
| `p11w2_dotV_sub`（私） | 6700 | `(a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c`（**V3 层**，`p7w_dot_coe`+`coe_subP`+`sub_dotProduct`） | ✅ |
| `p11w2_polarV_eq_image`（私） | 6704 | `polarV V FF = image (fun v => cross3 v (ρv)) V`（rfl） | ✅ |
| `p11w2_polar_sin_x`（私） | 6708 | `0 < sin(azim 0 (Pv)(Pρv)(Pw))`；符号 = `(Pρv·v)·(ρv·Pw)`（两正，`GENERIC_LOCAL_FAN_AZIM_POS` ×2 + `p11w2_cross_dart`） | ✅ |
| `p11w2_cross_dart_pair`（私） | 6745 | `p v × p w = (v·p w) • ρv − (ρv·p w) • v`（**V3 层叉积展开**，`p7w_v3_eq` + `cross_cross_eq_smul_sub_smul`） | ✅ |
| `p11w2_dot_ivs_dart`（私） | 6757 | `v ⬝ᵥ p(ιv) = 0`（`p(ιv)=ιv×v`，`p11w2_cross3_dot_right`） | ✅ |
| `p11w2_polar_sin_y`（私） | 6766 | `0 < sin(azim 0 (Pv)(Pw)(Pιv))`；符号 = `(v·Pw)(ρv·Pιv) − (ρv·Pw)·0`（末项归零） | ✅ |
| **`p11w2_polar_wedge`** | 6815 | **`∀ x ∈ FF', polarV ⊆ wedgeInFanGe x E'`**（HOL 2034-2070：退化 `azim_self`/`p7w_col_122`/`le_refl` + 一般 `sum3_azim_fan`） | ✅ 标准三 |
| **`p11w2_polar_convex`** | 6914 | **`ConvexLocalFan (polarV)(polarE)(polarFF)`** = `p11w2_polar_LocalFan` ∧ (`azim≤π`, `wedge`) | ✅ 标准三 |
| `p11w2_polar_convex_of_eq` | 6925 | BGMIFTE 结论 1 的 **HOL 签名形**：`hp : polarFan V E FF = (V',E',FF') ⟹ ConvexLocalFan V' E' FF'`（沿 hp 逐字搬运） | ✅ 标准三 |

私有 kit 复用（既有）：`p11w2_dot_smul_left`（= 交班草案的 `p11w2_dotV_smul`，**树内早已存在**，
无需新加）、`p11w2_cross_dart`、`p11w2_azim_bounds_of_sin_pos`、`p11w2_rho_ivs`、
`p11w2_ee_dart`、`p11w2_sigmaFan_dart`、`p11w2_cross3_dot_right`、`GENERIC_LOCAL_FAN_AZIM_POS`、
`SIN_AZIM_MUTUAL_CROSS`、`P11W_PRIME_NE_ZERO/NCOL/INJ`、`sum3_azim_fan`。

## 2. 根因修复：**V3 视野 vs `.ofLp`（`Fin 3 → ℝ`）视野**

上一轮 3 轮不收敛的根因（交班 §3）：`cross3` 展开落在 Pi 层（`Fin 3 → ℝ` 点积/`•`），
目标在 V3 层（`WithLp 2` 点积），两侧交替失配。本批的收口方式：

1. **先**在 V3 层一次成型两条点积代数：`(a-b)·c`（新增 `p11w2_dotV_sub`）与
   `(t•a)·b`（既有 `p11w2_dot_smul_left`）；
2. **叉积展开写成 V3 层恒等式** `p11w2_cross_dart_pair`（唯一一次 Pi 层计算，
   收在 `p7w_v3_eq` 里：`coe_cross3P` ×2 + `cross_cross_eq_smul_sub_smul` +
   `← p7w_dot_coe` ×3 + `← coe_smulP`/`← coe_subP`）；
3. 主链**全程只在 V3 层** rw：`SIN_AZIM_MUTUAL_CROSS.2.1` → `cross_dart_pair` →
   `dotV_sub` → `dot_smul_left` ×2 → `dot_ivs_dart` → `linarith [mul_pos …]`。

即：Pi 层只出现在第 2 步的**一个**引理体内，主目标不再跨视野。这条就是上一轮卡点的正面解法。

## 3. 路线差异（与交班草案 `wedge_draft.txt`）

数学与 case 结构**逐字沿用**草案（HOL 1978-2070 的 `sum3_azim_fan` 路线）；
差异仅为**改写层修正 + 一件替换**：

1. 草案 `p11w2_dotV_smul` **未新增**——其陈述与树内 `p11w2_dot_smul_left`（LA7:5497）
   逐字相同（草案自注"只差 `smul_eq_mul`"即此），直接复用。
   ⇒ **V3 层只缺 `dotV_sub` 一件**（1 行：`p7w_dot_coe`×3 + `coe_subP` + `sub_dotProduct`）。
2. 草案 4 处改写 bug（本批修正，均为机械层，不动数学/陈述）：
   - `p11w2_polar_sin_y` 的 `GENERIC_LOCAL_FAN_AZIM_POS … w v hw hv **hvw.symm**`：
     位次形要求 `v ≠ w`，应传 **`hvw`**（对照 `p11w2_polar_sin_dart` 同款位置）；
   - `hwiv` 退化支 `rw [hwiv]; exact le_refl _`：`rw` 后目标已 rfl 闭合，
     `exact le_refl _` 触发 "No goals to be solved"（删）；
   - `hncu` 的 `v ≠ ρv` 证明草案写 `rw [h]; rfl`（h : v = ρv）——应沿用 HEAD
     `p11w2_polar_sin_dart` 的 `rw [← h]; exact h.symm`；
   - `hnc2` 的 `v ≠ ιv`：`w6a_rho_ivs` 产出 **p2 词形**（`rhoNode1_p2`），
     `rw [← h] at hw'` 不匹配 plain 词形 ⇒ 改 `p11w2_rho_ivs`（plain）；
     随后 `LOCAL_FAN_IMP_NOT_SEMI_IDE` 的 goal 是 p2 形，须先 `show` plain 形再 `rw [h1]`。
3. 新增（非草案）：`p11w2_polar_convex_of_eq`——BGMIFTE 结论 1 的 HOL 签名形
   （`hp : polarFan V E FF = (V',E',FF')`），让 W13 可以直接一行消费结论 1；
   这是"收口"在 HOL 陈述层的补齐，不含新数学。

## 4. 机械雷区（本批实测，供后续批复用）

1. **p2/plain 词形在 `rw` 的 keyed matching 不合一**：`w6a_rho_ivs`/`LOCAL_FAN_IMP_NOT_SEMI_IDE`
   等 p2-kit 引理的陈述里出现 `rhoNode1_p2`（def 同体但名字不同），与 plain 目标里的
   `rhoNode1` **不能**互相 rw。修法：能换 plain 包装（`p11w2_rho_ivs`/`p11w2_ivs_rho`）
   就换；不能换的先 `show <plain 形>` 再 rw。
2. **`GENERIC_LOCAL_FAN_AZIM_POS` 的位置参数**：签名 `(v w) (hv : v∈V) (hw : w∈V)
   (hwv : w ≠ v) (hwr : w ≠ ρv)`。把点对换到 `(w, v)` 时，`hwv` 要的是 **`v ≠ w`**
   （即原假设 `hvw` 本体），**不是** `hvw.symm`；`hwr` 要的是 `v ≠ ρw`（新证）。
   上一轮注释"`Ne.symm` 会二次翻转"的准确表述：两处不等号**按位对位**，不是统一取反。
3. **`rw` 关闭目标后 `exact` 报 "No goals to be solved"**：`rw [hwiv]` 使目标两边
   语法同一即自动闭合；退化支不再跟 `exact le_refl _`。
4. **`rw [← h]` 对嵌套 `ρ(ρv)`**：`h : v = ρv` 时 `rw [← h]` 只匹配**内层** `ρv`
   （外层实参是 `ρv` 不是 `v`），goal `ρ(ρv) = v` → `ρv = v` 正好收口；
   反之 `rw [h]` 会把内层改写成 `ρ(ρv)`（错方向）。与交班雷区同源，本批 2 处按此写。
5. **岛审计的 import 解析**：把新 olean 直接加进 `LEAN_PATH` 前缀会报
   `object file '…/Kepler/Geom/Aff.olean' … does not exist`（Lean 只在找到
   `LocalAuto7.olean` 的那个 root 下找其 import 闭包）。必须走**全树 symlink farm**
   （`tools/mkfarm.py` + 覆盖 `Kepler/Text/LocalAuto7.olean`，见 §6），与 iv-a 记载一致。

## 5. W11c / 结论 5 评估（**未交，非一行装配**）

- **结论 2（W11c：`Generic (polarV V FF) (polarE V FF)`）**：`Generic`（LocalAuto1:121）
  = `∀ v w u, {v,w} ∈ E → u ∈ V → affGe {0}{v,w} ∩ affLt {0}{u} = ∅`；
  极扇世界要经 `CIZMRRH` 三分 + `KCHMAMG` 排除 circular/lunar（两者已真证），
  再把 `affGe/affLt` 沿 `p` 搬运——是 150–250 行的机械装配，**不是一行**。
- **结论 5（第二弧半）**：需要 `arcV 0 v (ρv) = π − interiorAngle1 0 FF' (p v)`，
  右端要**在 FF′ 世界求值** `ρ'(p v)`/`ι'(p v)`，并需要 HOL 1300-1360 的
  **arc 关系**（`arcV 0 v (ρv) = π − azim 0 (Pv)(Pρv)(Pιv)`）——iv-a 已实测
  **全树零命中**（DELIVERY iv-a §2）。⇒ 不是一行装配，需按语义新证，未做。
- 因此本批只交"结论 1 全闭"，W11c/结论 5 仍挂原计划（W11c 150–250；结论 5 待 arc 关系）。

## 6. 复跑命令（全量）

```bash
REPO=~/repos/kepler-conjecture-lean4
cd $REPO/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"

# 1) island 编译（在 /tmp/w11-ivb 作为 root；单并发；先看 vm_stat）
cd /tmp/w11-ivb
vm_stat | head -3
nice -n 19 lean -o /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean \
  Kepler/Text/LocalAuto7.lean            # 期望 RC=0, 0 error（~11.7 s）

# 2) symlink farm（审计用）+ 覆盖新 olean
python3 -I /tmp/w11-ivb/tools/mkfarm.py "$(cd $REPO/lean && lake env printenv LEAN_PATH)" /tmp/w11-ivb/farm
rm -f /tmp/w11-ivb/farm/Kepler/Text/LocalAuto7.olean
cp /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean /tmp/w11-ivb/farm/Kepler/Text/LocalAuto7.olean

# 3) 探针
cd /tmp/w11-ivb && LEAN_PATH=/tmp/w11-ivb/farm nice -n 19 lean audit.lean   # 5/5 标准三

# 4) 落库闸（编排者跑）
cd $REPO && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch.diff
cd $REPO/lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7.lean p11w2_polar_convex
```

## 7. 构建与验收记录

- 编译轮次: compile1（lake root 检查失败，记档）/ compile2（同上）/ compile3（1 error：
  p2-plain `rw`）/ compile4（3 error：`Ne.symm` 方向 + 冗余 `le_refl` + p2 goal）/
  compile5（**RC=0**，楔形半闭）/ compile6（**RC=0**，+ `convex_of_eq` 后终版）。
  全部留档 `logs/`。
- 审计: `logs/audit.log` 5 行 `depends on axioms: [propext, Classical.choice, Quot.sound]`。
- olean: `build/Kepler/Text/LocalAuto7.olean`（MD5 见 `MD5SUMS`，6945 行源）。
- 主仓零写入；LA7 sorry 4 不变；`patch.diff` 为 **+254/−0**，零删除。

## 8. 下一步

1. W11c（BGMIFTE 结论 2 `Generic V' E'`，150–250）：`CIZMRRH`/`KCHMAMG` 已真，纯装配。
2. 结论 5：需 arc 关系（HOL 1300-1360）按语义新证（预估 100–200）；或先做 W13 装配
   （结论 1 已可由 `p11w2_polar_convex_of_eq` 一行消费）再回头。
3. W13：`BGMIFTE` 本体装配 → WSEWPCH。

---

# 续：W11b-结论 2（BGMIFTE `generic V' E'`）—— 2026-11-09，+162/−0

- 基线: HEAD `9cd6c154`（LocalAuto7 **6945** 行，md5 `0c38beb1240df8a5381e22f69ca90856`；
  交付时仓库 HEAD 已前移但 LA7 逐字节未变，`apply --check` 已复验）。
- 改动: 同一文件 `lean/Kepler/Text/LocalAuto7.lean`，6945 → **7107** 行，
  **+162/−0 纯新增**（`section W11b2Kit7`，插在 `end W11b2Kit6` 与 `WSEWPCH` 桩之间）。
- patch: `patch_conc2.diff`（仓库根相对 `lean/` 前缀）。

## 9.1 件表（HOL 锚 polar_fan.hl:2073-2107）

| 件 | 内容 | 状态 |
|---|---|---|
| `p11w2_polar_hedge`（私） | 极世界 hedge：`∀ z ∈ V', ∃ w, {z,w} ∈ E'`（`polarE` 图像直取） | ✅ |
| `p11w2_polar_rho_dart`（私） | `ρ'(p v) = p(ρv)`（`w6a_epsilon_fixed` + `polarDart` 图像 + `P11W_PRIME_INJ` 唯一性） | ✅ |
| `p11w2_polar_ivs_dart`（私） | `ι'(p v) = p(ιv)`（同法；`p11w2_rho_ivs` + `p11w2_ivs_rho`） | ✅ |
| **`p11w2_polar_interiorAngle1_dart`** | **`interiorAngle1 0 FF' (p v) = azim 0 (Pv)(Pρv)(Pιv)`**（HOL 2076-2091） | ✅ 标准三 |
| **`p11w2_polar_generic`** | **`Generic (polarV)(polarE)`**：`CIZMRRH` 三分（HOL 2092-2107）——generic 即所得；circular 由 `KCHMAMG` 全 π vs `azim ∈ (0,π)`；lunar 由 `Collinear 0 (p a)(p b)` vs `P11W_PRIME_NCOL` | ✅ 标准三 |
| `p11w2_polar_generic_of_eq` | 结论 2 的 HOL 签名形（`hp : polarFan = (V',E',FF')`） | ✅ 标准三 |
| `p11w2_polar_card_of_eq` | 结论 3 的 HOL 签名形（`hp ⟹ V'.ncard = V.ncard`，沿 `P11W_CARD`） | ✅ 标准三 |

## 9.2 普查实测（survey_con2.log）

- `CIZMRRH`（LA3:2734）`#print axioms` = 标准三，无缺件；`KCHMAMG`（LA5:5833）标准三，无缺件。
- `p11w2_polar_localFan_p3` / `p11w2_polar_LocalFan` 标准三（既有）。
- 结论 2 单合取 `Generic V' E'` 与 `generic_p3`/`generic_p2` **同体**（defeq）⇒ 三分第一支 `generic_p3`
  直接 `exact` 成 `Generic`，无需桥。
- 唯一新 kit = polar hedge（8 行）。

## 9.3 路线差异（与 HOL）

- HOL 用 `Local_lemmas.rho_node1` 的 `SELECT_UNIQUE` 在 darts 上求值 `ρ'(p v)`/`ι'(p v)`；
  Lean 侧等价实现 = `w6a_epsilon_fixed`（`p a` + 唯一性 ⇒ `ε p = a`），唯一性走
  `polarFF` 图像 + `P11W_PRIME_INJ`（`p` 在 `V` 上单射）；`ι'` 支再用 `ρ(ιv)=v`、`ι(ρu)=u`。
- circular 排除：HOL 用 `KCHMAMG` 的 `interiorAngle1 = π` + 第一弧半的 `π−arcV` 与 `0<arcV<π`；
  Lean 侧不需要弧半，直接用 `azim ∈ (0,π)`（`p11w2_polar_sin_dart` + `p11w2_azim_bounds_of_sin_pos`），
  少一层依赖。
- p3/p2 词形：`circular_p3 → circular_p2`、`interiorAngle1_p2 → interiorAngle1` 均 defeq，`exact` 直过（实测）。

## 9.4 机械雷区（本批 3 条）

1. `polarFF` 图像成员经 `p11w2_polarFF_eq_image` 得到的是 **`polarDart FF u` 的应用**，
   不是展开对；`congrArg Prod.fst/snd` 后须 `simpa [polarDart, rhoNode1]`，且
   `Prod.snd` 方向是 `(polarDart u).2 = y`（要 `.symm`）。
2. **`unfold rhoNode1` / `unfold ivsRhoNode1` 会同时展开目标里其它位置的 `ρv`/`ιv`**
   （`p(ρv)` 变 `cross3 (ε …) (ε …)`），唯一性/改写随即失配。正解：不 unfold，
   直接 `exact w6a_epsilon_fixed hmem huniq`（`rhoNode1` 是 def，`exact` 按 defeq 收）。
3. `interiorAngle1_p2` 与 `interiorAngle1` 的 `simpa only [...]` 组合会因一侧先展开而失配；
   def 同体 ⇒ 直接 `exact hpi2`（`have hpi : … := hpi2`）即可。

## 9.5 验收（实测）

- island 编译 **RC=0**，0 error（compile9.log，11.96 s）。
- `#print axioms` **5/5 = `[propext, Classical.choice, Quot.sound]`**（audit_conc2.log）：
  `p11w2_polar_interiorAngle1_dart`、`p11w2_polar_generic`、`p11w2_polar_generic_of_eq`、
  `p11w2_polar_card_of_eq`、`p11w2_polar_convex`（回归）。
- LA7 显式 sorry 仍 **4**（963/980/3769/7105）；禁词 0；`apply --check` PASS；
  `git apply -p1` 从 HEAD 复现交付源逐字节相同。

---

## 10. WSEWPCH 前提清单 vs 已落件（W13 对账）

`WSEWPCH`（LA7:7105 桩）前提 = `hcl : ConvexLocalFan V E FF` + `hedge`（SF-54 形，全为假设）。
证明体 = 对 `V.ncard` 良基归纳的五分支（HOL 2213-3362）：

| # | 分支/结论 | 已落件 | 状态 |
|---|---|---|---|
| 1 | CARD V ≤ 2 | `FAN_PERIMETER_LE_2PI_OF_CARD_LE`（LA7:4050，W8） | ✅ |
| 2 | lunar | `FAN_PERIMETER_LE_2PI_OF_LUNAR`（LA7:4874，W10c） | ✅ |
| 3 | circular | `FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT`（LA7:4226）已落，但需两输入 | ⚠️ 见下 |
| 3a | └ `hplane`（V 落平面） | `LOFA_V_SUBSET_AFF_HULL`（LA5:5445）四前提可凑（~15-30 行装配未做） | 🟡 免费未装 |
| 3b | └ `hint : ∀ v∈V, interiorAngle1 0 FF v = π` | **无**（OZQVSFF 链 ~150 行未移植） | ❌ |
| 4 | generic = BGMIFTE + straight | 见 4a-4e | ❌ 部分 |
| 4a | 结论 1 `ConvexLocalFan V' E' FF'` | `p11w2_polar_convex_of_eq`（9cd6c154） | ✅ |
| 4b | 结论 2 `Generic V' E'` | `p11w2_polar_generic_of_eq`（本批） | ✅ |
| 4c | 结论 3 `V'.ncard = V.ncard` | `p11w2_polar_card_of_eq`（本批；`P11W_CARD`） | ✅ |
| 4d | 结论 4 第一弧半 | `P11W_ARC_HALF`（LA7:4960，W11a） | ✅ |
| 4e | 结论 5 第二弧半 | **缺 arc 关系** `arcV 0 v (ρv) = π − azim 0 (Pv)(Pρv)(Pιv)`（HOL 1300-1360，全树 0 命中）；本批已供其右端 `interiorAngle1 0 FF' (p v)` 求值 | ❌ 100-200 |
| 4f | straight 支（V′ 坍缩） | **无**（W12 未做，~600） | ❌ |
| 5 | `BGMIFTE` 本体装配 | LA7:3739 桩（模型 6 合取全在） | ❌ ~15-30（待 4e 后） |
| 6 | `WSEWPCH` 五分支归纳 | LA7:7105 桩 | ❌ 待 3b/4f |

**结论**：W13 前还缺 4 件真缺口 —— (i) 结论 5 的 arc 关系；(ii) circular 的 `hint`（OZQVSFF）；
(iii) straight 支 W12；(iv) BGMIFTE/WSEWPCH 两次装配。已备的 HOL 形接口：
`p11w2_polar_convex_of_eq` / `p11w2_polar_generic_of_eq` / `p11w2_polar_card_of_eq` /
`P11W_ARC_HALF`；收尾一行仍是 `WSEWPCH_CORE WSEWPCH`（LA7:4003）。

## 11. 复跑命令（本批增量）

```bash
REPO=~/repos/kepler-conjecture-lean4
cd $REPO/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"; export PATH="$(lake env printenv PATH)"
cd /tmp/w11-ivb && nice -n 19 lean -o /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean \
  Kepler/Text/LocalAuto7.lean      # RC=0（~12.0 s）；覆盖 farm 后
LEAN_PATH=/tmp/w11-ivb/farm nice -n 19 lean audit_conc2.lean   # 5/5 标准三
cd $REPO && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch_conc2.diff
```

---

# 续：W11b 结论 3（circular 支，+79）+ 结论 4（第二弧半，+144）—— 2026-11-09

- 基线: HEAD `00452d80`（LocalAuto7 **7107** 行，md5 `6042f951…`）。
- 两个**顺序**patch（同一文件，增量）：
  | patch | 基线 | 增量 | 结果 |
  |---|---|---|---|
  | `patch_circular.diff` | `00452d80`（7107） | **+79/−0** | 7186，md5 `840146da…` |
  | `patch_conc5.diff` | `00452d80`+circular（7186） | **+144/−0** | 7330，md5 `a3f66e71…` |
- 顺序应用已验：HEAD 起 `git apply` 两 patch ⇒ 与 `LocalAuto7_conc5.lean` 逐字节相同。

## 12. 结论 3：WSEWPCH circular 支（HOL polar_fan.hl:2272-2335）

| 件 | 内容 | 状态 |
|---|---|---|
| `p11w3_circular_hplane`（私） | circular 见证 ⇒ `∃ P, 平面(非共线三点张成) ∧ 0∈P ∧ V⊆P` | ✅ |
| `p11w3_circular_hint`（私） | `∀ v∈V, interiorAngle1 0 FF v = π`（`KCHMAMG.1` 一行） | ✅ |
| **`FAN_PERIMETER_LE_2PI_OF_CIRCULAR`** | **`Circular V E ⟹ fanPerimeter V E FF ≤ 2π`**（W9 `..._CIRCULAR_STRUCT` 两槽补齐） | ✅ 标准三 |

- **关键侦察（lambda 掉 ~150 旧估）**：`OZQVSFF` 虽标准三但**不需要**——`KCHMAMG`
  （LA5:5833，标准三）在 `convexLocalFan_p2 + circular_p2` 下直接给
  `∀ v∈V, interiorAngle1_p2 0 FF v = π`（与 `hint` 的 plain 形 defeq，`exact` 直过）。
  `hplane` 走 `LOFA_V_SUBSET_AFF_HULL`（LA5:5445）+ `LOFA_IN_E_IMP_IN_FF`（LA5:3374）：
  circular 的 `{v,w}∈E` 先定向成 `(v,w)∈FF`（两向都行，`Set.pair_comm` 归一）。
- 机械点：`affineSpan {b,a,0}` 与 `{a,b,0}` 归一用 `ext x; simp [...]; tauto`；
  `0 ∈ affineSpan {a,b,0}` 用 `subset_affineSpan ℝ _ (by simp)`。
- 验收：RC=0（compile10，11.15 s）；`FAN_PERIMETER_LE_2PI_OF_CIRCULAR` 与
  `..._CIRCULAR_STRUCT` 均标准三（logs/audit_circular.log）；sorry 仍 4。

## 13. 结论 4（第二弧半）：`P11W_ARC_HALF2`（HOL polar_fan.hl:1309-1360）

- 陈述（HOL 逐字）：`∀ v ∈ V, arcV 0 v (ρv) = π − interiorAngle1 0 FF' (p v) ∧
  0 < arcV 0 v (ρv) ∧ arcV 0 v (ρv) < π`。
- 件：`p11w4_arcV_smul_pos`（私，`arcV 0 (t•a)(s•b)=arcV 0 a b`，t,s>0）+
  **`P11W_ARC_HALF2`（公开，标准三）**。
- 路线（= HOL 的 `AZIM_DIHV_SAME`+`HVIHVEC` 链，逐件树内）：
  `azim 0 (Pv)(Pρv)(Pιv) = dihV 0 …`（`azim_dihv_same`，两面非共线 = `P11W_PRIME_NCOL`，
  `<π` = `p11w2_polar_sin_dart` 界）→ `dihV = arcV 0 (Pv×Pρv) (Pv×Pιv)`
  （`p7w2_hvihvec`）→ `Pv×Pρv = t • ρv`（`p11w2_cross_dart`，t=`Pρv·v`>0）、
  `Pv×Pιv = −s • v`（`p11w2_cross_dart_pair` + `p11w2_dot_ivs_dart`，s=`ρv·Pιv`>0）→
  正伸缩不变（`p11w4_arcV_smul_pos`）→ `arcV 0 ρv (−v) = π − arcV 0 ρv v`
  （`p7w2_arcV_neg`）→ 对称（`p7w2_arcV_comm`）⇒ `arcV 0 v ρv = π − azim`；
  左端 `interiorAngle1 0 FF' (p v)` 由上一批 `p11w2_polar_interiorAngle1_dart` 换成该 azim；
  界由 `azim ∈ (0,π)` linarith。
- **机械雷区（新）**：V3 `•` 在 `WithLp.ofLp` 视角下会分裂成 Pi `•`
  （`t • b.ofLp`），`unfold arcV` 后的 V3 点积/`norm_smul` 组合不稳；
  正解 = `arcV_eq`（LA6:76，`inner ℝ` 形）+ `real_inner_smul_left/right` + `norm_smul`，
  退化支 `a=0`/`b=0` 先 `simp [arcV]` 分流；`congr 1` 后 `field_simp` 直接闭合（无需 ring）。
- 验收：RC=0（compile13，11.61 s，0 error）；`P11W_ARC_HALF2`、`P11W_ARC_HALF`（回归）、
  `FAN_PERIMETER_LE_2PI_OF_CIRCULAR` 均标准三（logs/audit_conc5.log）；sorry 仍 4。

## 14. WSEWPCH 对账更新（DELIVERY §10 表的现行版）

| 项 | 状态 |
|---|---|
| 结论 1 `ConvexLocalFan V' E' FF'` | ✅ `p11w2_polar_convex_of_eq`（9cd6c154） |
| 结论 2 `Generic V' E'` | ✅ `p11w2_polar_generic_of_eq`（00452d80） |
| 结论 3 `V'.ncard = V.ncard` | ✅ `p11w2_polar_card_of_eq`（00452d80） |
| 结论 4 第一弧半 | ✅ `P11W_ARC_HALF`（W11a） |
| **结论 5 第二弧半** | ✅ **`P11W_ARC_HALF2`（本批）** |
| CARD≤2 支 | ✅ `FAN_PERIMETER_LE_2PI_OF_CARD_LE` |
| lunar 支 | ✅ `FAN_PERIMETER_LE_2PI_OF_LUNAR` |
| **circular 支** | ✅ **`FAN_PERIMETER_LE_2PI_OF_CIRCULAR`（本批）** |
| straight 支（V′ 坍缩） | ❌ W12 未做（拆批见下） |
| `BGMIFTE` 本体装配 | ❌ 六合取件全备后可装配（~15-30 行） |
| `WSEWPCH` 五分支归纳 | ❌ 待 straight 支 + 装配 |

**W12 拆批计划（已获批，不占本批预算）**：
1. **W12a**（~150-200）：`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`（HOL 188-226）移植
   （`aff_ge` 系数形 + `AFF_GE_1_2`/`AFF_LT_2_1` 类引理；树内 `AFF_GE_1_1_0_p17`/
   `AFF_GE_1_2_0_p17` LA17:1267/1305、`AFF_GE_TO_AFF_GT2_GE1` LA3:2556 可复用）。
2. **W12b**（~200-250）：straight 点 `v`（`interiorAngle1 0 FF v = π`）的
   V′ = V \ {v} 结构：`ρ'|V'`、`FF'` darts、`ρ' w = ρ w`、`ρ' w ≠ w`、`CARD V' + 1 = CARD V`。
3. **W12c**（~150-200）：perimeter 拆分 `fan_perimeter = sum V' arcV 0 w (ρ' w)`
   + 归纳（`CARD V' < CARD V`）装配。
合计 ~500-650 ⇒ 按 a/b/c 三 patch 逐批派。

## 15. 复跑命令（本批增量）

```bash
REPO=~/repos/kepler-conjecture-lean4
cd $REPO/lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"; export PATH="$(lake env printenv PATH)"
cd /tmp/w11-ivb && nice -n 19 lean -o /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean \
  Kepler/Text/LocalAuto7.lean      # RC=0（~11.6 s）；覆盖 farm 后
LEAN_PATH=/tmp/w11-ivb/farm nice -n 19 lean audit_conc5.lean   # 3/3 标准三
cd $REPO && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch_circular.diff \
  && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch_conc5.diff
```

---

# 续：BGMIFTE 本体装配（+49/−40，含临位搬迁）—— 2026-11-09

- 基线: HEAD `441c30f1`（LocalAuto7 7330 行，md5 `a3f66e71…`）；结果 7339 行，md5 `83d0eb59…`。
- `patch_bgmifte.diff`：**+49/−40**，`apply --check` PASS，从 HEAD 复现交付源逐字节相同。

## 16. BGMIFTE 装配（HOL polar_fan.hl:1065-1072）

- 装配体 = 5 行匿名构造：
  `⟨p11w2_polar_convex_of_eq … hp, p11w2_polar_generic_of_eq … hp,
    p11w2_polar_card_of_eq … hp, P11W_ARC_HALF hcl hedge hia,
    by rw [hFF']; exact P11W_ARC_HALF2 hcl hedge hg hia⟩`
  （第 5 合取需 `FF' = polarFF V FF`，由 `congrArg (·.2.2) hp` + rfl 给出）。
- **搬迁说明（关键）**：五件结论定义在文件后半段（5277+），Lean 无前向引用，
  BGMIFTE 原位置（3739）不可能装配。处理 = 声明整体搬到文末（`end W11b4Kit`
  之后、`WSEWPCH` 之前），原位置留 6 行注释指针。
  - **陈述逐字不变**（HOL 1065-1072）；全域 grep 确认无其它 Lean 消费者
    （TameLp/LA7 头注只是 docstring 提及）。
  - **闸门相容性**：删除的 40 行 = docstring 3 行（∈ `$cmt`）+ 陈述/NEEDS/`sorry` 37 行
    （∈ `$sorbody`，即 HEAD 中该 sorried 声明的全文）；规则 2 逐行豁免。
    新增 49 行无禁词、注释 `-/` 均在行尾。
- 验收：RC=0（compile16/18，11.9 s，0 error）；`#print axioms BGMIFTE` = **标准三**
  （audit_bgmifte.log）；**LA7 显式 sorry 4 → 3**（963/980/WSEWPCH）——删除面恰为
  BGMIFTE 自身 `sorry`，符合 AGENTS §5 与闸门"至少消费一条 sorry"。

## 17. WSEWPCH 五分支缺口表（现行）

HOL WSEWPCH（polar_fan.hl:2213-3362）= 对 `CARD V` 的良基归纳，分支如下：

| # | 分支（HOL 行） | 所需件 | 状态 |
|---|---|---|---|
| 1 | circular（2272-2335） | `FAN_PERIMETER_LE_2PI_OF_CIRCULAR` | ✅ f3b56bed |
| 2 | lunar（2336-2547） | `FAN_PERIMETER_LE_2PI_OF_LUNAR`（W10c） | ✅ |
| 3 | CARD V ≤ 2（2633-2648） | `FAN_PERIMETER_LE_2PI_OF_CARD_LE`（W8） | ✅ |
| 4 | generic + **全内角 < π**（2548-2632） | ① BGMIFTE ✅（本批）<br>② **`NKEZBFC`（LA2:1606 是 `sorry`！）**：对极扇 `(V',E',FF')` 要 `0 ≤ solLocal E' FF'`<br>③ `SOL_LOFA_EQ_SUM_INANGLE_p9`（LA9:1417 ✅）<br>④ 周长对偶装配（`sum V arcV 0 v (ρv) = sum V' (π − interiorAngle1 0 FF' (p v))`，由结论 5 + `V' = image p V` 重指标；~150-250）<br>⑤ 归纳假设调用 | ❌ **外部阻塞 = NKEZBFC** |
| 5 | straight（某内角 = π，CARD ≥ 3；2648-2760+） | W12(a) `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` + W12(b) V\{v} 结构 + W12(c) 周长拆分与归纳 | ❌ |
| 6 | 归纳骨架 + 分支派发 + 前提桥 | `w6a9_clf2`（✅）/ `CIZMRRH`（✅）/ `CONVEX_LOFA_IMP_INANGLE_LE_PI`（LA5:8753 ✅）/ 良基归纳体 | ❌ ~100-150 |

**高价值发现**：`NKEZBFC`（LA2:1606，`0 ≤ solLocal_p2 E FF`）**仍是 sorry 桩**。
它不在 LA7 而在 LocalAuto2，是 generic 分支（HOL 2556 行 `MP_TAC NKEZBFC`）的硬依赖；
LA9 只有 `SOL_LOCAL_FAN_POS_CASE3_p9`（CARD=3 基例）与 `NKEZBFC_PREP_p9`
（前提 `EJRCFJD_concl_p9` 作为 Prop 挂账，即 EJRCFJD 未证）⇒ **WSEWPCH 不能只靠 LA7 收口**，
需要给 `NKEZBFC`/`EJRCFJD` 单独立项（LA9 已有 induction skeleton，缺 chord-case 的
`EJRCFJD_concl` 供给）。

## 18. W12(a) 普查（规模修正：~200-260，非 150-200）

- 目标（HOL 188-226 逐字）：`¬Collinear{0,v,u} → ¬Collinear{0,v,w} →
  azim 0 v w u = π → affGe{0}{v,w} ∩ affLt{0}{u} = ∅ → v ∈ affGe{0}{u,w}`。
- 树内已备（实测）：
  - `AFF_GE_1_2_0_p17`（LA17:1305，经 LA37 可达）：`affGe {0}{v,w} = {y | ∃ a b, 0≤a ∧ 0≤b ∧ y = a•v+b•w}`；
  - `mem_affGe_singleton_pair`（TopologyFan:2019）：三系数形；
  - `SOL_LOCAL_FAN_POS_CASE3_p9` 等，与本题无关。
- **缺件**：`azim = π ↔ affLt` 的刻画（HOL `AZIM_EQ_PI_ALT`）。树内只有：
  `AZIM_EQ_PI_ALT` 在 **LocalAuto14:6390（public）**；LA2:1812 / LA6:4399 均为 **private**。
- **import LA14 路线已实测不可行**：`import Kepler.Text.LocalAuto14` 触发 private 名冲突
  （`coe_cross3P` / `dotV` / `coe_smulP` / `coe_subP` / `coe_zeroV` 与 LA7 同名 private
  重复声明，compile17.log 5+ 条 error）⇒ 除非 LA7 私件全改名（大 diff），否则不能 import。
- **可行路线**：把 `AZIM_EQ_PI_ALT`（LA2:1812-1912 的 private 证明体，逐字）搬进 LA7 作
  private（~90-110 行；依赖 `exists_on3_eq_smul`/`azim_master`/`zOf*` 均在 LuneVolume public）
  + `affLt {0,v}{w}` 三系数抽取（~40）+ 主代数（HOL 的 s>0 / s≤0 两支，~60-80）
  ⇒ **合计 ~200-260 行**（单批 ≤450 仍可）。
- **建议**：W12(a) 单独一批；第一小件 = `p12a_azim_pi_alt`（AZIM_EQ_PI_ALT 私有移植），
  随后 affLt 系数 + 主件。W12(b)/W12(c) 按原计划在后批。

## 19. 复跑命令（本批）

```bash
REPO=~/repos/kepler-conjecture-lean4
cd $REPO/lean; export LEAN_PATH="$(lake env printenv LEAN_PATH)"; export PATH="$(lake env printenv PATH)"
cd /tmp/w11-ivb && nice -n 19 lean -o /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean \
  Kepler/Text/LocalAuto7.lean          # RC=0（~11.9 s）
cp /tmp/w11-ivb/build/Kepler/Text/LocalAuto7.olean /tmp/w11-ivb/farm/Kepler/Text/LocalAuto7.olean
LEAN_PATH=/tmp/w11-ivb/farm nice -n 19 lean audit_bgmifte.lean   # BGMIFTE 标准三
cd $REPO && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch_bgmifte.diff
```

---

# 续：W12(a) 前置件（新文件，292 行，三件全交）—— 2026-11-09

- 基线: HEAD `54e312a0`；**新文件** `lean/Kepler/Text/LocalAuto7W12A.lean`（292 行，
  import `Kepler.Text.LocalAuto7`；**LA7 本体零改动**）。patch `patch_w12a.diff`
  （`new file mode`），`apply --check` PASS，应用后逐字节相同（md5 `dac2f23e…`）。

## 20. 件表（含行数；检查点）

| # | 件 | 行数 | 内容 | HOL 锚 | 状态 |
|---|---|---|---|---|---|
| 2a | `p12a_affsign_single`（私） | 20 | Affsign 两点表示（`x` 系数自由） | `affsign` 定义 | ✅ |
| 2b | `p12a_smul_mem_affLt` | 6 | `t<0 ⟹ t•u ∈ affLt {0}{u}` | `AFF_LT_1_1` | ✅ |
| 2c | `p12a_affLt_coeffs` | 19 | `affLt {0,u}{v}` 三系数提取 | `AFF_LT_2_1` | ✅ |
| 2d | `p12a_affLt_of_coeffs` | 29 | 三系数形 ⇒ `affLt` | `AFF_LT_2_1` | ✅ |
| **1** | **`p12a_azim_pi_alt`** | **108** | **`azim 0 u v w = π ↔ w ∈ affLt {0,u}{v}`**（LocalAuto14:6390 逐字移植） | `AZIM_EQ_PI_ALT` | ✅ 标准三 |
| 3 | `p12a_straight_aff_ge` | 79 | `azim 0 v w u = π → affGe{0}{v,w}∩affLt{0}{u}=∅ → v ∈ affGe{0}{u,w}` | `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` (polar_fan.hl:188-226) | ✅ 标准三 |

- 文件结构：header 19 行 + 件 2（19-98）+ 件 1（100-210）+ 件 3（212-292）。
- **检查点答复**：件 1 本体 **108 行（≤120）**；但它**必须**带件 2 的 4 条系数引理
  （74 行，件 1 正反两向都用），故可编译单件合计 212 行。件 1 本体未超 120，
  按批内预算（≤450）一并交了件 3（79 行），总计 292 行。
- 件 2 实测 74 行（估 ~40）——多出的是**反向**（系数⇒affLt）与 `Affsign` 两点表示
  基座；件 1 的两向都要，故不可省。

## 21. 技术要点（本批新雷区 3 条）

1. **`Collinear3` 是 def 不是集合字面**：`rw [hset]`（hset : `{0,x,y} = {0,x}`）在目标
   `Collinear3 0 x y` 上**不匹配**；必须先 `show Collinear ℝ ({0,x,y} : Set V3)` 再 rw。
   `collinear3_of_eq` 只覆盖 1st=2nd 的退化，2nd=3rd / 1st=3rd 要走集合塌缩
   （`{0,x,y} = {0,x}` + `collinear_pair`）。
2. **`← add_smul` 在左结合加法下不匹配**：目标 `(A + B) + C` 里子项 `B + C` 不是子词项；
   先 `rw [add_assoc]` 再 `← add_smul`（本批好支的系数合并即此）。
3. **`AFF_GE_1_2_0_p17` 可直接用**（LA17:1305，经 `LocalAuto7 → LocalAuto37 → LocalAuto17`
   可达，**无需** import LA14）：`affGe {0}{v,w} = {y | ∃ a b, 0≤a ∧ 0≤b ∧ y = a•v+b•w}`；
   本批两处（好支构造、坏支反证）都用它，省掉自建 affGe 系数 kit。

## 22. 验收（实测）

- 岛编译 **RC=0**，0 error（compile_w12a3.log，5.5 s）；3 轮（w12a1 件1+2 一次过；
  w12a2 件3 三处机械错；w12a3 全绿）。
- `#print axioms` **5/5 标准三**（audit_w12a.log）：`p12a_azim_pi_alt`、
  `p12a_affLt_coeffs`、`p12a_affLt_of_coeffs`、`p12a_smul_mem_affLt`、`p12a_straight_aff_ge`。
- 禁词 0；comment-depth **11/11**；主仓 tracked 零改动（新文件走 patch 新增）。

## 23. 下一步

- W12(b)：straight 点 `v`（`interiorAngle1 0 FF v = π`）的 V′ = V\{v} 结构
  （ρ′/ivs/FF′、`ρ' w = r w`、`ρ' w ≠ w`、`CARD V' + 1 = CARD V`，~200-250）。
  首个消费点 = `p12a_straight_aff_ge`（对 `(u,v,w) = (ιv, v, ρv)` 实例化）。
- W12(c)：perimeter 拆分 `fan_perimeter = sum V' arcV 0 w (ρ' w)` + 归纳装配（~150-200）。

---

# 续：W12(b1) straight 结构层（新文件 192 行）—— 2026-11-09

- 基线: HEAD `96f67663`；新文件 `lean/Kepler/Text/LocalAuto7W12B.lean`（192 行，
  import `LocalAuto7W12A`；LA7 零改动）。`patch_w12b.diff`（new file），
  `apply --check` PASS，应用后逐字节相同（md5 `444a5c6b…`）。

## 24. 件表（W12(b1)）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12b_V` / `p12b_R` / `p12b_E` / `p12b_FF` | HOL 2649-2653 四定义（`V\{v}`、`r u = if ρu=v then ρv else ρu`、`E'`、`FF'`） | ✅ |
| `p12b_R_mem` | `w ∈ V' ⟹ r w ∈ V'`（HOL 2654-2660） | ✅ 标准三 |
| `p12b_R_inj` | `r` 在 `V'` 上单射（HOL 2661-2670；`RHO_NODE1_INJECTIVE` + 四支 case） | ✅ 标准三 |
| `p12b_R_ne` | `r w ≠ w`（HOL 2671-2681；`LOCAL_FAN_IMP_NOT_SEMI_IDE` 两支） | ✅ 标准三 |
| `p12b_rho_FF` | `ρ_{FF'} w = r w`（HOL 2682-2688；epsilon 唯一性本地副本） | ✅ 标准三 |
| `p12b_card` | `V'` 有限 ∧ `V'.ncard + 1 = V.ncard`（HOL 2689-2699） | ✅ 标准三 |
| `p12b_card_lt` | `V'.ncard < V.ncard`（HOL 2700-2702） | ✅ 标准三 |
| `p12b_V_subset` | `V' ⊆ V` | ✅ 标准三 |
| **`p12b_straight_mem`** | **`v ∈ affGe {0}{ιv, ρv}`**（`p12a_straight_aff_ge` 实例化；`azim 0 v ρv ιv = π` 由 `interiorAngle1 0 FF v = π` 同体直取，`hdis` 由 `Generic` 在 `{v,ρv}`/`ιv` 处给） | ✅ 标准三 |

- 文件末内嵌 **8 条 `#print axioms` 探针**（新规）；编译输出直接可读：
  8/8 = `[propext, choice, Quot.sound]`（`choice` 即 `Classical.choice`）。
- 验收：RC=0（compile_w12b2.log，3.7 s，0 error）；禁词 0；comment max depth **1**、
  final **0**；主仓 tracked 零改动。

## 25. W12(b2) 规模侦察（按令先报，未动手）

**目标**：`ConvexLocalFan (V') (E') (FF')`。已核实 HOL 良基归纳的 IH 形状
（polar_fan.hl:2255-2260）**只要求 `convex_local_fan`**（不要求 `generic`）⇒ b2 不需要
Generic 传递，范围收窄。

| 子件 | 内容 | 规模 | 阻塞 |
|---|---|---|---|
| b2a | `FAN 0 V' E'`（`FAN_ECONOMIZED_SIMPLE` 六合取） | ~150-200 | **`UNION_AFF_GE_1_2`（LA7:980）是 `sorry` 桩！** |
| b2a-pre | `UNION_AFF_GE_1_2` 证明（fan7 传输必需） | ~120-150 | 无（路线已在 LA7:981-989 注释里验过：`p7w_affGe_pair_extract` + (m,n) 零性三分支） |
| b2b | `localFan_p2 V' E' FF'`（darts/face/hypermap/dih2k，HOL 2767-2790+2900-2990） | ~300-450 | 无硬缺件（`HYP_LEMMA` LA3:1515 等已备） |
| b2c | convexity 第二分量（`azimInFan_p2 ≤ π` + wedge） | ~100-200 | 无硬缺件 |
| c | perimeter 拆分 `fan_perimeter V E FF = sum V' (arcV 0 w (r w))` + IH（HOL 2711-2760） | ~150-250 | 无硬缺件（`ANGLES_ADD_AFF_GE` 已备） |

- **结论**：W12(b2) 总体 ~670-1000 行 ⇒ 必须拆 2-3 patch。建议顺序：
  **b2a-pre（union 引理）→ b2a（FAN）→ b2b（localFan）→ b2c（convex）→ c（perimeter+IH）**。
  无"新几何定义"缺失；唯一硬阻塞是 `UNION_AFF_GE_1_2` 的 sorry。

## 26. 重大发现：两个 LA7 sorry 桩与我们的新件**同名同陈述**

| LA7 桩 | 行 | 我们的新件 | 关系 |
|---|---|---|---|
| `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` | 963（`sorry`） | `p12a_straight_aff_ge`（96f67663） | **陈述逐字相同** |
| `UNION_AFF_GE_1_2` | 980（`sorry`） | 待做（b2a-pre） | 同一 HOL 件 |

- LA7 剩 3 条裸 sorry = 963 `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` / 980 `UNION_AFF_GE_1_2` /
  7337 `WSEWPCH`。**W12(a) 事实上已产出 963 桩的证明**，但 LA7 不能 import
  `LocalAuto7W12A`（循环）⇒ 要退休该 sorry 必须二选一：
  (A) 专门 patch 把 W12A 的 kit（azim_pi_alt + affLt 系数 + 主件，~290 行）内联进 LA7
      （插在 963 桩前），桩体改 `exact …`，**LA7 sorry 3 → 2**；闸门按 sorried-decl
      删除豁免放行（删除面 = `:= by`+`sorry`+`--` 注释）。
  (B) 新文件路线保持，LA7 桩留到 merge-time 统一搬迁/dedup（则 LA7 sorry 仍 3）。
- `UNION_AFF_GE_1_2` 同理：若选 (A) 路线可顺带在 LA7 内证明，**sorry 3 → 1**；
  否则在 b2a-pre 新文件里做本地副本（~120-150），LA7 桩留待 merge。
- **需要裁决**：`LA7 本体零改动`（W12 批默认）vs `退休 LA7 sorry`（根面目标）。
  建议：b2a-pre 就按 (A) 在 LA7 内做 `UNION_AFF_GE_1_2`（一笔 patch，+~130，sorry 3→2），
  随后 W12A-kit 的搬迁再单独一笔（+~290，sorry 2→1）。

## 27. 复跑命令

```bash
REPO=~/repos/kepler-conjecture-lean4
cd $REPO/lean; export LEAN_PATH="$(lake env printenv LEAN_PATH)"; export PATH="$(lake env printenv PATH)"
cd /tmp/w11-ivb && nice -n 19 lean -o /tmp/w11-ivb/build/Kepler/Text/LocalAuto7W12B.olean \
  Kepler/Text/LocalAuto7W12B.lean       # RC=0（~3.7 s；输出自带 8 条探针）
cd $REPO && git apply --check ~/c17_backup/lane_snapshots/w11-ivb/patch_w12b.diff
```

---

# 续：W12-pre `UNION_AFF_GE_1_2` 闭合（LA7 +78/−1，sorry 3→2）—— 2026-11-09

- 基线: HEAD `55af278d`（LA7 7339 行，md5 `83d0eb59…`）；结果 **7416** 行，md5 `e2ce9f1f…`。
- `patch_union.diff`：**+78/−1**；**删除面 = 恰一行 `  sorry`**（980 桩体，逐行核过）；
  `apply --check` PASS，从 HEAD 复现交付源逐字节相同。

## 28. UNION_AFF_GE_1_2（HOL polar_fan.hl:226）证明要点

- 新增私件 **`p7w_affGe_pair_intro_smul`**（16 行）：`t • (y - a) = r • (p - a) + s • (q - a)`
  （`t>0`、`r,s≥0`）⟹ `y ∈ affGe {a}{p,q}`。把唯一的除法收在引理内的
  `smul_right_injective V3 + div_eq_mul_inv + field_simp` 一段。
- 主证明 = `p7w_affGe_pair_extract` 取 `v - a = m•(u-a) + n•(w-a)`（m,n ≥ 0）后：
  - **⊆**：两半各自取系数，代入 `hvrep` 合并 —— `(r+s*m, s*n)` / `(r*m, r*n+s)`；
  - **⊇** 三分支：`m=0` → `v-a = n(w-a)`，用 `t:=n, (n*r, s)` 落左半；
    `n=0` → `v-a = m(u-a)`，用 `t:=m, (r, s*m)` 落右半；
    `m,n>0` → 按 `r*n ≤ s*m` 分：`hle` 落右半 `t:=m, (r, s*m−r*n)`，
    否则落左半 `t:=n, (r*n−s*m, s)`。全部**无除法**（伸缩形直接喂引理）。
- **纠错记录（高价值）**：初次实现把 `r*n ≤ s*m` 的两支系数对应写反（`0 ≤ (r*n−s*m)/n`
  在 `hle` 下恰为负），`linarith` 立刻暴露 —— 分支与系数必须同向：
  `hle` 用 `(v,w)` 表示（`sm−rn ≥ 0`），`¬hle` 用 `(u,v)` 表示（`rn−sm ≥ 0`）。
- 旧 W1 注记注释（"未闭合/路线已验"）**保留未删**（删除面纪律）；已在其后加 2 行
  "已闭" 注记。
- 验收：RC=0（compile_union4.log，11.3 s，0 error）；`#print axioms UNION_AFF_GE_1_2`
  = **标准三**（audit_union.log）；**LA7 显式 sorry 3 → 2**（余 963 / 7414）；
  禁词 0；comment max depth 1 / final 0；`apply --check` PASS。

## 29. 下一步（按批准顺序）

- **b2a**：`FAN 0 (p12b_V) (p12b_E)`（`FAN_ECONOMIZED_SIMPLE` 六合取）。
  `UNION_AFF_GE_1_2` 已真证 ⇒ fan7 传输可直接消费（标准三），不再需要本地副本。
  预估 ~150-200，新文件 `LocalAuto7W12C.lean`（import W12B）或续 W12B（下批开工时先报规模）。
- 之后 b2b（`localFan_p2`，~300-450）→ b2c（convexity，~100-200）→ c（perimeter+IH，~150-250）。

---

# 续：W12(b2a) `FAN 0 V' E'`（新文件 382 行，8 件标准三）—— 2026-11-09

- 基线: HEAD `61c2f9aa`（LA7 7416 行）；新文件 `lean/Kepler/Text/LocalAuto7W12C.lean`
  （382 行，import `LocalAuto7W12B`；LA7 零改动）。`patch_w12c_b2a.diff`（new file），
  `apply --check` PASS，应用后逐字节相同（md5 `b81ae3e1…`）。

## 30. 件表（HOL 2761-2900 的 `FAN_ECONOMIZED_SIMPLE` 六合取）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12c_eq_ivs_of_rho_eq`（私） | `w ∈ V' ∧ ρw = v ⟹ w = ιv`（special edge 判别；`PRE_IVS_RHO_NODE1_DETE`） | ✅ |
| `p12c_conv0_pair_extract`（私） | `conv0_p2 {a,b}` 的全正系数提取 | ✅ |
| `p12c_v_ne_rho`（私） | `v ≠ ρv`（W12B 私件跨模块不可用，本地重证） | ✅ |
| `p12c_E_mem` | `E'` 的边 ∈ `E` 或 = special `{ιv,ρv}`（HOL `E' ⊆ insert {ιv,ρv} E`） | ✅ 标准三 |
| `p12c_graph` | `Graph E'`（`{w,r w}` 恰两点；`p12b_R_ne`） | ✅ 标准三 |
| `p12c_unions` | `⋃₀E' ⊆ V'`（`p12b_R_mem`） | ✅ 标准三 |
| `p12c_fan1` | `V'` 有限 + 非空（`3 ≤ V.ncard` ⟹ `2 ≤ V'.ncard`） | ✅ 标准三 |
| `p12c_fan2` | `0 ∉ V'`（`V' ⊆ V` + 原 fan2） | ✅ 标准三 |
| `p12c_fan6` | `¬Collinear{0,w,r w}`：普通边 `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`；special 边 `FAN_SUB_NOT_EQ_COLL_IN_CONV0` + `Generic` 反证（点 `−a•ιv = b•ρv` 同时在 `affGe{0}{v,ρv}` 与 `affLt{0}{ιv}`） | ✅ 标准三 |
| `p12c_fan7` | economized fan7：special 边经 `UNION_AFF_GE_1_2` 拆 `{ιv,v} ∪ {v,ρv}`，其余用原 fan7；**关键辅助事实 `v ∉ e2`**（V' 元素既非 v 也映射不到 v） | ✅ 标准三 |
| **`p12c_FAN`** | **`FAN (0:V3) (p12b_V V v) (p12b_E V FF v)`**（`FAN_ECONOMIZED_SIMPLE.mpr` 组装） | ✅ 标准三 |

## 31. 关键点 / 新雷区

1. **fan6 special 支的坐标点**：从 `0 ∈ conv0{ιv,ρv}` 得 `0 = a•ιv + b•ρv`（a,b>0）；
   取 `y := −a•ιv = b•ρv`（用 `eq_neg_iff_add_eq_zero` + `hrep.symm`），
   它同时 ∈ `affGe{0}{v,ρv}`（`mem_affGe_singleton_pair`，系数 `(1−b, 0, b)`）与
   `affLt{0}{ιv}`（`p12a_smul_mem_affLt`，系数 −a<0），撞 `Generic`。
2. **fan7 的隐藏前提 `v ∉ e2`**：`E'` 的边 `{x, r x}` 里 `r x ≠ v`（normal 支 `ρx≠v`；
   special 支 `r x = ρv ≠ v`），singleton `{z}` 有 `z ≠ v` ⇒ 拆锥后的
   `{ιv,v} ∩ e2`、`{v,ρv} ∩ e2` 的"v 面"不交性成立。HOL 的 ASM_MESON 掩盖了这一步。
3. 名字陷阱：`Fan` 命名空间（`Graph`/`fan1`/`fan2`/`fan6`）必须
   `open Kepler.Text.Fan`；`Set.mem_union`/`Set.mem_inter_iff` 在 Lean4 中不是定理
   （∪/∩ 的成员是定义式 Or/And），直接 `rcases`；空集结论用
   `Set.not_nonempty_iff_eq_empty.mp`（无 `eq_empty_iff_forall_not_mem`）。
4. `p12c_v_ne_rho`/`p12b_v_ne_rho` 是 W12B 私件——跨模块不可用，本地重证一次；
   后续若还有消费者，建议在 W12B 提升为公开件（merge-time dedup 候选）。

## 32. 验收（实测）

- 岛编译 **RC=0**，0 error（compile_w12c7.log，4.0 s）。
- `#print axioms` **8/8 = `[propext, choice, Quot.sound]`**（编译输出内嵌探针）。
- 禁词 0；comment max depth **1** / final **0**；`apply --check` PASS；主仓 tracked 零改动。
- 规模：382 行（旧估 150-200；fan6/fan7 论证比预估厚），仍 ≤450。

## 33. 下一步

- **b2b**：`localFan_p2 V' E' FF'`（darts/face/hypermap/dih2k，HOL 2900-2990）~300-450。
  开工前先钉死目标形（`localFan_p2` 八元组 vs `LocalFan`；c 段要消费
  `BGMIFTE` 结论 1 的 `ConvexLocalFan`，故 b2b 收口必须是 `LocalFan`/`convexLocalFan_p2`
  兼容形），并按你的提醒先报规模。
- 之后 b2c（convexity）→ c（perimeter 拆分 + IH）。

---

# 续：b2b 契约对齐侦察（**未开工**，按令先报）—— 2026-11-09

## 34. DIFFERS 台账（HOL `ASM_MESON` 掩盖、Lean 必须显式的前提）

> 用途：c 段及后续批会反复遇到同类；这里累积记录"原版靠 m e s o n 掩盖、Lean 必须
> 显式证明"的差异，避免重复踩坑。

| # | 位置 | HOL 行为 | Lean 显式件 | 出处 |
|---|---|---|---|---|
| 1 | straight 支 fan7 | `ASM_MESON` 在 `e ∩ {ιv,ρv} = ∅` 下直接关掉 `{ιv,v}∩e`、`{v,ρv}∩e` 的不交性 | **`v ∉ e2`**（`E'` 边 `r x ≠ v`、singleton `z ≠ v`）⇒ `p12c_fan7` 内 `hv_not`（~15 行） | W12C b03a6531 |
| 2 | straight 支 fan6 | `ASM_MESON` 同时用 `LOCAL_FAN_IMP_NOT_SEMI_IDE` 与 `LOFA_IN_V_SO_DO_RHO_NODE_V` 在多处 | 显式 `hne : ιv ≠ ρv`（由 `ρ(ιv)=v` 与 `ρ(ρv)≠v` 合成） | W12C b03a6531 |
| 3 | 结论 2 circular 排除 | `REAL_ARITH` 一行 | 显式 `p11w2_polar_sin_dart` 界 + `linarith` | 00452d80 |

## 35. b2b 契约对齐方案（结论：**对齐 ✓，无需改契约**）

**消费点核对（逐字）**：
* c 段总装消费 `p13w_generic_perimeter (hcl : ConvexLocalFan V E FF)`
  （`LocalFanPerimeterGeneric.lean:119`）；该文件头注明确总装车道在 LA14/LA7 共同下游
  新文件里以 `WSEWPCH_final` 收口（LA7 的 `WSEWPCH` 不能原位补）。
* `BGMIFTE` 结论 1 = `ConvexLocalFan V' E' FF'`（同 def）。
* HOL 良基归纳 IH 只要求 `convex_local_fan`（polar_fan.hl:2255-2260，已复核）
  ⇒ straight 支递归只需 `ConvexLocalFan (p12b_V)(p12b_E)(p12b_FF)` 同形实例。

**因此按 `ConvexLocalFan` 两合取切分**：
| 段 | 产出 | 目标形 |
|---|---|---|
| b2b | `p12d_LocalFan` | `LocalFan (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)` |
| b2c | `p12d_convex` | `∀ x ∈ p12b_FF V FF v, azimInFan x (p12b_E V FF v) ≤ π ∧ p12b_V V v ⊆ wedgeInFanGe x (p12b_E V FF v)` |
| c | `p12d_convexLocalFan` | `⟨p12d_LocalFan, p12d_convex⟩ : ConvexLocalFan …`（接 IH：`p12b_card_lt` 给 `V'.ncard < V.ncard`） |

**b2b 路线（四步）**：
1. `exists_hypHyp_of_fan`（AzimBridge:575）由 b2a 的 `FAN 0 V' E'` 得 H（darts=edge=node=face 四映射等式）。
2. `localFan_p3 V' E' FF'` 七合取：
   (a) 四映射等式 + FAN —— 直接；
   (b) `FF' = H.face x`（取 `x := (w0, r w0)`）：核心 = `ffOfHyp_p3 0 V' E' (w, r w) = (r w, r (r w))`
       需要 `EE_p3 (r w) E' = {w, r (r w)}`（两点集）+ 公开 `IVS_AZIM_CYCLE_TWO_POINT_SET`；
       再由 `r` 在 `V'` 上置换（R_mem/R_inj/有限 ⇒ 满射）证 `FF' = orbitF`（双向包含）。
   (c) `dih2k_p3 H FF'.ncard`：darts = FF' ∪ FF'rev、face/node/edge 的 `hasOrders`
       （r-周期 = `V'.ncard`；node/edge = 2）。
3. `hno`：`hno_of_no_isolated hedge'`（`hedge'` 取 `z := r w`，~10 行）。
4. `LocalFan.of_localFan_p3`（AzimBridge:1028）收口；ee2 由 `localFanLA3TwoNbr_p35` 内建，
   **不需要额外槽**（已核）。

**规模**：b2b ≈ **300-450**（与旧估一致），建议拆两 patch：
* **b2b-i**（~150-200）：`hedge'` + `FF' = face orbit`（r-置换与 orbit 双向包含）；
* **b2b-ii**（~150-250）：`dih2k_p3` + `localFan_p3` + `LocalFan` 收口。

**风险（先行申报）**：
1. `p11w2_ivs_two_point`（LA7 私件）不可跨模块 ⇒ 用公开 `IVS_AZIM_CYCLE_TWO_POINT_SET`；
   p3/plain 词形若不合，需 ~15 行本地转写。
2. `EE_p3 (r w) E'` 的两点集计算（`E'` 为 image 定义 + p3/plain 词形）是 b2b-i 的主要
   不确定点（~20-30 行）；**若 3 轮不收敛即止损**并报「缺哪条 EE 词形引理」。
3. `dih2k_p3` 的 `FF'rev` 轨道分析是 b2b-ii 大头（极扇同类 W11b2-iii-a/b 用了 321+324 行，
   本扇结构更简单，估 150-250）。

**基线**：HEAD `b03a6531`（LA7 7416 / W12C 382）。开工前已核 `p13w_generic_perimeter`
的 `hcl` 形与 `BGMIFTE` 结论 1 一致 —— **契约对齐 ✓**。

---

# 续：W12(b2b-i-a) EE 两点集 + ff 单步 + hedge′（新文件 126 行）—— 2026-11-09

- 基线: HEAD `b03a6531`；新文件 `lean/Kepler/Text/LocalAuto7W12D.lean`（126 行，
  import `LocalAuto7W12C`；LA7 零改动）。`patch_w12d_b2bi1.diff`，`apply --check` PASS，
  应用后逐字节相同（md5 `86b2d890…`）。

## 36. 件表（b2b-i 前半；风险② 已闭）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12d_hedge` | `∀ w ∈ V', ∃ z, {w,z} ∈ E'`（z := r w；b2b-ii 的 `hno_of_no_isolated` 前提） | ✅ 标准三 |
| `p12d_ivsTwo_p3` / `p12d_ivsSing_p3`（私） | 公开 p7 件（`IVS_AZIM_CYCLE_TWO_POINT_SET`/`_SING`）的 **p3 逐字转写**（p7/p3 定义同体） | ✅ |
| **`p12d_EE_eq`** | **`EE_p3 (r w) E' = {w, r(r w)}`**（风险②）：`{r w, a} = {z, r z}` 分解为 `z = r w` / `r z = r w`（`p12b_R_inj` ⇒ `z = w`）；`a = r w` 的单点退化由 `p12b_R_ne` 排除 | ✅ 标准三 |
| **`p12d_ff_step`** | **`ffOfHyp_p3 0 V' E' (w, r w) = (r w, r (r w))`**：`if_pos`（`(w,r w) ∈ ordPairs ⊆ darts`）+ `p12d_EE_eq`；退化支 `w = r(r w)` 时 `EE = {w}` 走单点 ivs，`Prod.ext rfl hdeg` 收口 | ✅ 标准三 |

- 验收：RC=0（compile_w12d4.log，3.5 s）；**3/3 探针标准三**；禁词 0；
  comment max depth 1 / final 0；`apply --check` PASS；主仓 tracked 零改动。
- 新雷区：`rw [hdeg : w = r(r w)]` 会**连同内层 `r w` 一起改写**（`r(r(r(r w)))`）；
  退化支正解 = `rw [← hdeg]`（只命中 `r(r w)` 整体）+ `Prod.ext rfl hdeg` 收口。
  `Set.pair_eq_pair` 不存在 ⇒ 用 `hze ▸ Set.mem_insert` 逐点取成员 + 四格分类。

## 37. b2b-i 后半（`FF' = face orbit`）规模与计划（**未开工**）

剩余两件，均为**纯 iterate 归纳**，无新几何：
1. **`p12d_orbit_splice`**（~50-70）：`orbitF (p12b_R FF v) w0 = orbitF (rhoNode1 FF) w0 \ {v}`
   （`w0 ∈ V'`）。双向：r-轨道 ⊆ ρ-轨道\{v}（每步 `r x = ρx` 或 `ρ(ρx)`）；
   ρ-轨道\{v} ⊆ r-轨道（对 n 归纳的双子句：
   `ρ^n w0 ≠ v → r^[m] = ρ^n w0` / `ρ^n w0 = v → r^[m] = ρv`，用 `SEMI_IDE` 排除退化）。
   再配 `LOCAL_FAN_ORBIT_MAP_V`（`orbitF ρ w0 = V`）得 `orbitF r w0 = V'`。
2. **`p12d_FF_orbit`**（~50-70）：
   `p12b_FF V FF v = orbitF_p3 (ffOfHyp_p3 0 V' E') (w0, r w0)`。用 `p12d_ff_step` 的
   iterate 公式 `ff^[n] x0 = (r^[n] w0, r^[n+1] w0)`（归纳 ~25 行）双向包含；
   `orbitF r w0 = V'` 提供"每个 w 都是 r^[n] w0"。
- 合计 ~100-140；建议作为 **b2b-i-b** 单独 patch（本文件追加 + 探针）。
- 之后 b2b-ii：`dih2k_p3` + `localFan_p3` + `LocalFan.of_localFan_p3`（~150-250），
  其中 `orbitMap_faceMap_eq_orbitF`/`orbitMap_LA1faceMap_eq_orbitF`（AzimBridge:409/418，
  public）把 `orbitF_p3` 桥到 `H.face`，无需 LA7 私件。

---

# 续：W12(b2b-i-b) r cycle-splice + FF′ = face orbit（同文件 +208，总 334 行）—— 2026-11-09

- 基线: HEAD `568f67f8`（`LocalAuto7W12D.lean` 126 行，md5 `86b2d890…`）；结果 **334** 行，
  **+208/−0 纯新增**；`patch_w12d_b2bi2.diff`，`apply --check` PASS。

## 38. 件表（b2b-i 收口）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12d_R_iter_mem`（私） | `r^[n] w0 ∈ V'`（归纳 + `p12b_R_mem`） | ✅ |
| `p12d_r_sub_rho`（私） | r-轨道 ⊆ ρ-轨道：`r x = ρx` 或 `r x = ρ(ρx)`（多走两步） | ✅ |
| `p12d_rho_sub_r`（私） | ρ-轨道 ⊆ r-轨道 ∪ {v}：**双子句归纳**（`ρ^n w0 ≠ v → r^[m] = ρ^n` / `= v → r^[m] = ρv`） | ✅ |
| **`p12d_orbit_splice`** | **`orbitF_p2 r w0 = orbitF_p2 ρ w0 \ {v}`**（双向 + `Set.mem_singleton` 收口） | ✅ 标准三 |
| **`p12d_orbit_splice_V`** | **`orbitF_p2 r w0 = V'`**（配 `LOCAL_FAN_ORBIT_MAP_V`：`orbitF ρ w0 = V`，`V\{v} = V'` rfl） | ✅ 标准三 |
| `p12d_ff_iter`（私） | `ff^[n] (w0, r w0) = (r^[n] w0, r^[n+1] w0)`（归纳 + `p12d_ff_step`；显式展开 `k+1+1`） | ✅ |
| **`p12d_FF_orbit`** | **`FF' = orbitF_p3 (ffOfHyp_p3 0 V' E') (w0, r w0)`**：正向用 `orbit_splice_V` 把 w 写成 `r^[n] w0`，反向用迭代公式 | ✅ 标准三 |
| `p12d_face_eq_orbit` | `H.face d = orbitF_p3 ff d`（`Hypermap.face = orbitMap` + `Equiv.Perm.coe_pow`；**未碰 LA7 私件**） | ✅ 标准三 |
| **`p12d_face_orbit`** | **`∃ x ∈ H.darts, FF' = H.face x`**（x := `(w0, r w0)`；darts 经 `Finset.mem_coe` + `hdarts`） | ✅ 标准三 |

- 验收：RC=0（compile_w12d9.log，3.7 s）；**8/8 探针标准三**；禁词 0；
  comment max depth 1 / final 0；主仓 tracked 零改动。

## 39. 新雷区（3 条，均为嵌套/展开族）

1. **`unfold p12b_R` 会把迭代项里的函数一起展开**（`(p12b_R FF v)^[k]` →
   `(fun u => …)^[k]`），条件 `ρx = v` 随即失配。正解：`set x := …` 后再
   `show (if ρ x = v then … else …) = …`（只换头部，`x` 不透明）。
2. **`set x := …` 后 `rfl` 会因 zeta 归约"多走一步"**：`rw [iterate_succ_apply']` 已把
   两侧同时改写、目标自闭合，随后 `rfl` 报 "No goals"——hstep 只留 `rw` 即可。
3. `p12d_face_eq_orbit` 签名里多带的 `{E}` 未被引用 ⇒ `rw [p12d_face_eq_orbit hface]`
   留下未合成隐参、目标变成 `Set (Set V3)`；**签名不留未用参数**（linter 也警告）。

## 40. 下一步：b2b-ii（`dih2k` + `localFan_p3` + `LocalFan`）

- **组装清单**（全件已备）：
  `exists_hypHyp_of_fan (p12c_FAN …)` 得 H 四等式 → `localFan_p3 V' E' FF'`：
  (a) 四映射等式 + FAN ✅；(b) `∃ x ∈ H.darts, FF' = H.face x` = **`p12d_face_orbit`** ✅；
  (c) `dih2k_p3 H FF'.ncard`（**唯一新工作**）；→ `hno := hno_of_no_isolated (p12d_hedge …)`
  → `LocalFan.of_localFan_p3`。
- **`dih2k_p3` 拆解**（7 分量：darts = 2·FF'.ncard、每个面 S 满足 darts = S ∪ node''S、
  face/node/edge 的 hasOrders）：
  * darts 基数：`dartsOfHyp = FF' ∪ FF'rev`（`p12d_FF_orbit` + 反向 dart）~60-80；
  * FF' 的 face hasOrders：`p12d_ff_iter` 的周期 = `V'.ncard`（r 置换）；
  * node/edge §2 周期（`nnOfHyp`/`eeOfHyp` 在两点边上）~80-120。
- 预估 **~200-300**（比旧估 150-250 略高，主要因 `dih2k_p3` 的 FF'rev 轨道）；
  建议按「dih2k 本体」与「localFan_p3/LocalFan 收口」两笔交，先报实际行数。

---

# 续：b2b-ii 开工前的契约修订（**未写代码**，按令先改契约）—— 2026-11-09

## 41. 发现：`V'.ncard ≤ 2` 时 `ConvexLocalFan V' E' FF'` **为假**；HOL 只在 `3 ≤ V'.ncard` 下要它

**反例（计数）**：`V = {a, b, v}`，ρ-循环 `a → b → v → a`，取 straight 点 `v`。
则 `V' = {a,b}`、`r` 互换 `a↔b`、`E' = {{a,b}}`、`FF' = {(a,b),(b,a)}`：
- `dartsOfHyp_p3 E' V' = ordPairs = {(a,b),(b,a)}`（2 条；`selfPairs` 空），
- `FF'.ncard = 2`，
- `dih2k H FF'.ncard` 的第一合取要求 `H.darts.card = 2 * 2 = 4`，而 `H.darts.card = 2` ⇒ **假**。
⇒ `LocalFan (p12b_V)(p12b_E)(p12b_FF)` 在 `V'.ncard = 2` 时不成立，`ConvexLocalFan` 同理。

**HOL 原文的处理（逐行核对）**：straight 支在
`polar_fan.hl:2754-2759` 处 `CARD V' ≤ 2 ∨ 3 ≤ CARD V'` 二分：
- `CARD V' ≤ 2` 支（2755-2759）：`SUM_LE + ARCV_BOUNDS + SUM_CONST + REAL_OF_NUM_LE`
  直接给 `perimeter ≤ 2π`（**完全不经 convexity**）；
- `3 ≤ CARD V'` 支（2761 起）：`SUBGOAL_THEN \`convex_local_fan (V',E',FF')\``，
  其证明第一行是 `ARITH_RULE \`3 <= n ==> ~(n = 0)\``（用的正是 `3 ≤ CARD V'`），
  其后才证 `FAN`/`local_fan`/`dih2k`。
⇒ **HOL 从不声称 `V'.ncard ≤ 2` 时新扇是凸局部扇**；它用计数退化支绕过了。

## 42. 契约修订（目标形不变，只加 side condition）

| 段 | 修订后契约 |
|---|---|
| b2b | `p12e_LocalFan : 3 ≤ (p12b_V V v).ncard → LocalFan (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)` |
| b2c | `p12e_convex : 3 ≤ (p12b_V V v).ncard → ∀ x ∈ FF', azimInFan x E' ≤ π ∧ V' ⊆ wedgeInFanGe x E'` |
| c | 按 HOL 二分：`by_cases h3 : 3 ≤ V'.ncard`；`¬h3`（即 ≤2）用 **W12c 的 perimeter 恒等式 + `arcV ≤ π` 直接收**（`FAN_PERIMETER_LE_2PI_OF_CARD_LE` 同款 `SUM_LE` 论证，~20-30 行）；`h3` 用 `⟨b2b h3, b2c h3⟩` + IH（`p12b_card_lt`） |

- **对现有消费点无影响**：`p13w_generic_perimeter` 与 `BGMIFTE` 结论 1 都不吃 straight 支的
  `(V',E',FF')`，形状不变 ✓。
- **副作用（好）**：`h3 : 3 ≤ V'.ncard` 一并消除 b2b-ii 的全部退化支：
  `r²w = w`（2-循环）不可能（`p12d_orbit_splice_V` 给 `orbitF r w0 = V'`，轨道大小 ≥ 3）；
  由此 `EE_p3 w E'` 是**真两点集**、`azimCycle` 在两点集上互换两侧、
  `FF' ∩ FF'rev = ∅`（`darts.card = 2 * FF'.ncard` 成立）。

## 43. b2b-ii 第 1 件（`dih2k_p3`）修订后规模

在 `h3` 下五合取：
1. `darts.card = 2 * FF'.ncard`：darts = FF' ∪ FF'rev，二者不交，各 `ncard = V'.ncard`
   （`p12d_FF_orbit` + r 单射/满射）——~60-80；
2. `darts = S ∪ node '' S`（S = face）：face = FF'，node 把 FF' 映到 FF'rev ——~30-50；
3. face `hasOrders FF'.ncard`：`p12d_ff_iter` 的周期 = `V'.ncard`（r 单射 + orbit = V'）——~40-60；
4. edge `hasOrders 2`：dart 互换对合 ——~25-40；
5. node `hasOrders 2`：两点 EE 上 `azimCycle` 互换 ——~40-60。
合计 **~200-290**（比上一版估 140-200 高：`h3` 下退化支虽消失，但五合取各自的
基数/迭代账仍厚）。**建议仍按两笔交**：本件（dih2k 本体）先交、报实际行数，
`localFan_p3 + LocalFan.of_localFan_p3` 收口（~60-100）第二笔。

## 44. 待确认

**请确认 §42 的契约修订**（b2b/b2c 加 `3 ≤ V'.ncard`、c 段按 HOL 二分）。
确认后我按 §43 做 dih2k 本体，先报实际行数。

---

# 续：W12(b2b-ii-1a) r 满射与原像（新文件 60 行）—— 2026-11-09

- 基线 HEAD `81dfe816`；新文件 `lean/Kepler/Text/LocalAuto7W12E.lean`（60 行，
  import `LocalAuto7W12D`；LA7 零改动）。`patch_w12e_b2bii1a.diff`，`apply --check` PASS，
  逐字节复现（md5 `742d9c3f…`）。

## 45. 件表与行数（dih2k 本体实际规模申报）

| 件 | 内容 | 行 | 状态 |
|---|---|---|---|
| `p12e_R_surj` | `r` 在 `V'` 上满射：像 ⊆ V'、`InjOn.ncard_image`、ncard 相等 ⇒ 像 = V' | 27 | ✅ 标准三 |
| `p12e_pre` / `p12e_pre_spec` | `V'` 内 choice 原像 `q`，`r q = w` | 6+10 | ✅ 标准三 |

- 验收：RC=0（compile_w12e1.log，3.6 s）；2/2 探针标准三；禁词 0；comment max depth 1 / final 0。

## 46. dih2k 本体（1b）**实际规模修正：~300-380，超 200-290 旧估**

在 `hcard3` 下五合取的真实开销（逐项复算）：

| 子件 | 内容 | 规模 |
|---|---|---|
| `p12e_R_iter_inj` | `r^[n]` 在 `V'` 上可消（归纳 + `p12b_R_inj`） | ~30 |
| **`p12e_no2cycle`** | `r²w ≠ w`：由 `p12b_orbit_splice_V`（轨道 = V'，≥3）反证；需"奇偶性 ⇒ 轨道 ⊆ {w0, r w0}" + 迭代可消 | ~60 |
| `p12e_EE_w` | `EE w E' = {r w, pre w}`（复用 `p12d_EE_eq` 于 `pre w`） | ~25 |
| `p12e_azim_fwd/back` | 两点 EE 上 `azimCycle` 互换（p3 两点件 + 集合改写） | ~25 |
| `p12e_nn_fwd/back` + `p12e_ee_step` | `nnOfHyp`/`eeOfHyp` 在 `(w,r w)`/`(w,pre w)` 单步 | ~45 |
| `p12e_FFrev_disj` | `FF' ∩ FF'rev = ∅`（no2cycle） | ~30 |
| `darts_eq` | `darts = FF' ∪ FF'rev`（ordPairs 分解 + selfPairs = ∅） | ~50 |
| `face_eq_FF'` | `x ∈ FF' ⇒ orbitF ff x = FF'`（周期 k + 双向） | ~40 |
| 五合取组装 | darts 计数（2·ncard）/ face∪node / face·edge·node 三条 HasOrders | ~120 |
| **合计** | | **~425**（顶破 450 风险） |

- **建议**：把 1b **再拆两笔**：
  - **1b-i**（~200-230）：`R_iter_inj` + `no2cycle` + `EE_w` + `azim_*` + `nn/ee_step` + `FFrev_disj`
    （纯结构件，全部可独立审计，且 `no2cycle` 是后续所有计数的钥匙）；
  - **1b-ii**（~200-220）：`darts_eq` + `face_eq_FF'` + 五合取组装（`dih2k_p3`）。
- 若编排者希望维持"两笔交"（dih2k + localFan 收口），则 1b 一笔 → 预计 ~400-430，
  仍在 450 硬线内但无余量；**建议 1b-i/1b-ii 三笔总体**。

## 47. 方法论入档（按批准）

**"对齐不上先改契约，而不是硬证一个假命题"**：b2b-ii 若按原契约直接写，会在
`dih2k_p3` 第一合取（`darts.card = 2*k`）处卡死 ~200 行后才撞见 `V'.ncard ≤ 2` 反例。
本轮靠开工前反例检查（2 节点扇：darts=2、k=2）提前止损，并把契约修订为
`hcard3 : 3 ≤ V'.ncard` + c 段按 HOL 二分（`≤2` 支直接 `SUM_LE + ARCV_BOUNDS`）。
WSEWPCH 五叶结构相应更新为：circular / lunar / generic-polar / **card-le（hia 假支子情形）**
/ **straight（再按 V'.ncard ≤2 vs ≥3 二分）**。

---

# 续：W12(b2b-ii-1b-i) no2cycle + EE 两点 + 节点·边步进（W12E +198，总 258）—— 2026-11-09

- 基线 HEAD `133ae811`（W12E 60 行）；结果 **258** 行，**+198/−0**；`patch_w12e_b2bii1b.diff`。

## 48. 件表（1b-i 全绿；`no2cycle` 钥匙件在列）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12e_R_iter_mem` / `p12e_R_iter_inj`（私） | `r^[n] w ∈ V'`；`r^[n]` 在 `V'` 上可消 | ✅ |
| `p12e_orbit_two`（私） | `r²w0 = w0 ⇒ ∀n, r^n w0 ∈ {w0, r w0}`（奇偶） | ✅ |
| **`p12e_no2cycle`** | **`hcard3` 下 `r (r w) ≠ w`**：`w = r^n w0` + `r²w=w` ⇒ `r^[n](r(r w0)) = r^[n] w0` ⇒ 可消得 `r²w0=w0` ⇒ 轨道 ⊆ 2 元 ⇒ 与 `ncard ≥ 3` 冲突 | ✅ 标准三 |
| `p12e_EE_w` | `EE_p3 w E' = {r w, pre w}`（复用 `p12d_EE_eq` 于 `pre w`） | ✅ 标准三 |
| `p12e_azim_fwd` / `_back` | 两点 EE 上 `azimCycle` 互换（`AZIM_CYCLE_TWO_POINT_SET_ALT`，后者 hW 用 `Set.pair_comm`） | ✅ 标准三 |
| `p12e_ee_step` | `eeOfHyp (w, r w) = (r w, w)` | ✅ 标准三 |
| `p12e_nn_fwd` / `_back` | `nnOfHyp (w, r w) = (w, pre w)` / 回步 | ✅ 标准三 |
| **`p12e_FFrev_disj`** | **`FF' ∩ FF'rev = ∅`**（由 `no2cycle`） | ✅ 标准三 |

- 验收：RC=0（compile_w12e10.log，3.4 s）；**10/10 探针标准三**；禁词 0；comment max depth 1 / final 0。

## 49. 1b-i 的实现细节（供 1b-ii 复用）

1. **`no2cycle` 的可消性路径**：`r^[n]` 单射性用 `p12e_R_iter_inj`（归纳 + `p12b_R_inj` +
   `p12e_R_iter_mem`）；`r^[n](r(r w0)) = r^[n] w0` 的桥接靠
   `Function.iterate_add_apply`（`r^[n+2] = r^[n] ∘ r^[2]`）+ `h2gen : r^[2] x = r (r x)`
   （避免 `r^[2]` 与 `r(r x)` 的 defeq 依赖）。
2. **`hcard3` 的最后一步**：`Set.ncard_le_ncard hsub (Set.toFinite _)`（注意名字是
   `Set.ncard_le_ncard`，无 `_of_subset`）+ `Set.ncard_pair` 或单点塌缩。
3. 退化支 `w0 = r w0` 的集合塌缩用 **`rw [← heq2]`**（`heq2 : w0 = r w0`；正方向会把
   内层 `r w0` 一起改写 —— 嵌套 `rw` 雷区第 N+1 次复现，已入台账）。
4. 隐参陷阱：`{E}` 若不出现在陈述里（只在假设类型中），必须从 binder 删掉、让
   autoImplicit 从 `hcl` 绑定；否则应用时 "don't know how to synthesize implicit `E`"。

## 50. 下一步：1b-ii（`darts_eq` + `face_eq_FF'` + 五合取组装）

- `darts_eq`：`dartsOfHyp = FF' ∪ FF'rev`（ordPairs 分解 + selfPairs = ∅）用 `p12e_FFrev_disj`
  （不交）+ `p12e_R_surj`；
- `face_eq_FF'`：`x ∈ FF' ⇒ orbitF ff x = FF'`（`p12d_ff_iter` 周期 k = `V'.ncard`）；
- 五合取：`darts.card = 2*k`、`darts = S ∪ node '' S`（node '' FF' = FF'rev 用 `p12e_nn_fwd`）、
  face/edge/node 的 `HasOrders`（`p12e_ff_iter`/`p12e_ee_step`/`p12e_nn_fwd·back`）。
- 预估 ~180-220（1b-ii），随后 `localFan_p3 + LocalFan.of_localFan_p3` 收口 ~60-100。

---

# 续：W12(b2b-ii-a) darts 计数链 + dih2k 第一合取（新文件 151 行）—— 2026-11-09

- 基线 HEAD `f1f78dd1`（W12E 258）；新文件 `lean/Kepler/Text/LocalAuto7W12F.lean`
  （151 行，import W12E；LA7/W12E 零改动）。`patch_w12f_ii.diff`，`apply --check` PASS，
  逐字节复现（md5 `ac920288…`）。

## 51. 件表（1b-ii 第一段）

| 件 | 内容 | 状态 |
|---|---|---|
| `p12f_FF_eq_image` / `p12f_FFrev_eq_image` | `FF' = {(w,r w) | w∈V'}`、`FF'rev = {(r w,w) | w∈V'}` 图像形 | ✅ |
| `p12f_FF_card` / `p12f_FFrev_card` | 两者 `ncard = V'.ncard`（`InjOn.ncard_image`，fst/snd 单射） | ✅ 标准三 |
| `p12f_selfPairs_empty` | `selfPairs = ∅`（`{w,r w} ∈ E'` ⇒ `EE ≠ ∅`） | ✅ 标准三 |
| `p12f_ordPairs_eq` | `ordPairs = FF' ∪ FF'rev`（四点分解；`w = r w` 单点退化由 `p12b_R_ne` 排除） | ✅ 标准三 |
| `p12f_darts_eq` | `darts = FF' ∪ FF'rev` | ✅ 标准三 |
| **`p12f_darts_card`** | **`H.darts.card = 2 * FF'.ncard`**（`dih2k_p3` 第一合取；吃 `p12e_FFrev_disj` + 两基数 + `ncard_union_eq`） | ✅ 标准三 |

- 验收：RC=0（compile_w12f3.log，3.7 s）；**6/6 探针标准三**；禁词 0；comment max depth 1 / final 0。

## 52. 新雷区（2 条）

1. **`rw [hwe : {d.1,d.2} = {w,r w}]` 后 `simp` 的成员分解**：四点组合里的单点退化
   `d.1 = d.2`（或 `w = r w`）必须显式证伪；`rcases hw with hw|hw <;> rcases hrw with hr|hr
   <;> rw [hw, hr]` 会踩**嵌套 `r w` 重写**（`rw [hw]` 把 `r w` 内的 w 也换掉）；
   正解 `exact hw.trans hr.symm`（同一 RHS 的两条等式传递）。
2. `Set.ncard_union_eq` 要 **`Disjoint s t`**（不是 `s ∩ t = ∅`）：`Set.disjoint_iff_inter_eq_empty.mpr`；
   非空集 `s.card` ↔ `(↑s).ncard` 用 **`← Set.ncard_coe_finset (s := s)`**（Finset 需具名）。

## 53. 下一步（1b-ii 第二段，预估 ~150-200）

- `face_eq_FF'`：`x ∈ FF' ⇒ orbitF_p3 ff x = FF'`（`p12d_ff_iter` 的周期
  `k = V'.ncard`：先证 `r^[k] w0 = w0` 与 `i<k` 时 `r^i w0 ≠ w0`——轨道 = V' 的**基数为 k**
  给"前 k 个值互异且穷尽"，是 1b-ii 的钥匙件）；
- face `hasOrders FF'.ncard` / edge·node `hasOrders 2`（`p12e_ee_step`、`p12e_nn_fwd/back`、
  `p12d_ff_step`，经 `hasOrders_iff_hasOrders_p4` + `hasOrders_p3` 同体）；
- `darts = S ∪ node '' S`（`p12e_nn_fwd` 给 `node '' FF' = FF'rev`）+ `dih2k_p3` 组装；
- `localFan_p3` + `LocalFan.of_localFan_p3`（~60-100，`hno_of_no_isolated (p12d_hedge v)`）。
- 建议仍**按两笔**：1b-ii-b（face_eq + 三条 hasOrders + face∪node，~150）→ 1b-ii-c（dih2k 组装 + localFan_p3 + LocalFan，~80-120）。

---

# 续：W12(b2b-ii-b) 未收敛，止损报状态（**本轮无 patch**）—— 2026-11-09

## 54. W12G（`p12g_period` 钥匙件）状态：**UNRESOLVED（改写层，非数学）**

- 新文件 `LocalAuto7W12G.lean`（151 行草稿在 `/tmp/w11-ivb/`，**未交**——非绿不交）。
- 已绿的子结构（编译通过、`#print axioms` 无 sorryAx 的部分）：
  `p12g_R_iter_mem` / `p12g_R_iter_inj`（本地转写）、`hnoearly` 的
  "轨道 ⊆ 前 d 个值" 骨架、`hdistinct`、`hcover`（前 k 值穷尽）。
- **剩余错误（2 处，皆改写层）**：
  1. `hsub` 的 calc **方向反了**：目标应是 `(r)^[n%d] w0 = (r)^[n] w0`
     （图像成员 `f x = y` 的方向），我写成 `r^n = r^{n%d}`；
     且 `Function.iterate_add_apply` 需**显式四参** `(f) (n%d) (d*(n/d)) w0`
     （隐参无法从 calc 目标反推）。
  2. 周期收口处 `hnoearly (k - i)` 的两个 side condition：`omega` 对
     `0 < k - i` / `k - i < k` 失败（上下文有 `hi : i < k`、`hi_pos : 0 < i`）；
     改用 `Nat.sub_pos_of_lt hi` 与 `Nat.sub_lt (by omega) hi_pos` 即可。
- 其余（`face_eq_FF'`、三条 `HasOrders`、`darts = S ∪ node''S`）**未开工**。
- 估时：修复 ~30-40 行 + 其余 ~120-150；建议下一批单做本件（≤200），
  完成后再做 `face_eq`/hasOrders/`darts∪node`，最后 1b-ii-c 组装。

## 55. 本轮的方法论记录

- 连续 12 批全绿后首个**主动止损**：`p12g_period` 的迭代算术（`Nat.mod_add_div` +
  `Function.iterate_add_apply` + calc 方向）是"真值已通、改写未通"的典型——
  与 W12(a) 的 Pi/V3 视野摩擦同族（AGENTS §7 止损条款触发）。
- 三条可复用教训：
  1. **`f '' s` 的成员方向是 `f x = y`**（calc 要向 `f x` 收敛，不是 `y`）；
  2. `iterate_add_apply` 的隐参在 calc 步里必须显式给全 `(f) (m) (n) (x)`；
  3. `omega` 在 `ℕ` 减法 side condition 上不稳，优先 `Nat.sub_pos_of_lt` / `Nat.sub_lt`。

---

# 续：W12(b2b-ii-b) `p12g_period` 转绿（新文件 154 行）—— 2026-11-09

## 56. 状态：**UNRESOLVED → RESOLVED**（上一轮止损后一处两修即绿）

- 新文件 `lean/Kepler/Text/LocalAuto7W12G.lean`（**154 行**，import W12F；
  W12E/W12F/LA7 零改动）。`patch_w12g.diff`，`apply --check` PASS，
  逐字节复现（md5 `03d53657…`）。
- 件：私件 `p12g_R_iter_mem` / `p12g_R_iter_inj`（W12E 私件本地转写）+
  **`p12g_period`**：`r^[k] w0 = w0 ∧ (0 < i → i < k → r^[i] w0 ≠ w0)`（k = V'.ncard）。
- 验收：RC=0（compile_w12g5.log，3.8 s）；`p12g_period` = **标准三**；禁词 0；
  comment max depth 1 / final 0；主仓 tracked 零改动。
- **未换路线**（按令）：上一轮报的两处修法一次通过——
  1. calc 方向改为向 `f x` 收敛（`f '' s` 成员是 `f x = y`），
     `iterate_add_apply` 显式给四参 `(f) (n%d) (d*(n/d)) w0`，末步 `conv_rhs => rw [h1]`；
  2. side condition 用 `Nat.sub_pos_of_lt hi`（`0 < k-i`）与
     `by omega`（`k-i < k`，配显式 `hk_pos : 0 < k`）。
- 教训（已入陷阱档）：`f '' s` 成员方向、`iterate_add_apply` 隐参、ℕ 减法 side condition。

## 57. 下一步（1b-ii-b 余下件，预估 ~120-150）

- `face_eq_FF'`：`x ∈ FF' ⇒ orbitF_p3 (ffOfHyp_p3 0 V' E') x = FF'`
  （用 `p12g_period` 给 `ff^[k] x0 = x0`（`p12d_ff_iter`），轨道双向包含）；
- face `hasOrders FF'.ncard`（周期 k）/ edge `hasOrders 2`（`p12e_ee_step` 对合）/
  node `hasOrders 2`（`p12e_nn_fwd`+`nn_back`）；
- `darts = S ∪ node '' S`（`p12e_nn_fwd` 给 `node '' FF' = FF'rev`）。
- 之后 1b-ii-c：`dih2k_p3` 组装 + `localFan_p3` + `LocalFan.of_localFan_p3`（~80-120）。

---

# 续：W12(b2b-ii-b 续) `p12h_ff_period`（新文件 79 行）—— 2026-11-09

- 基线 HEAD（W12G 落库后）；新文件 `lean/Kepler/Text/LocalAuto7W12H.lean`（**79 行**，
  import W12G；W12E/F/G、LA7 零改动）。`patch_w12h.diff`，`apply --check` PASS，
  逐字节复现（md5 `6059840c…`）。

## 58. 件表

| 件 | 内容 | 状态 |
|---|---|---|
| `p12h_R_iter_mem`（私） | `r^[n] w ∈ V'`（W12D 私件本地转写） | ✅ |
| `p12h_ff_iter`（私） | `ff^[n] x0 = (r^[n] w0, r^[n+1] w0)`（W12D 私件 `p12d_ff_iter` 本地转写） | ✅ |
| **`p12h_ff_period`** | **`ff^[k] x0 = x0` 且 `0<i<k → ff^[i] x0 ≠ x0`**（k = V'.ncard；吃 `p12g_period` + `p12d_ff_step`） | ✅ 标准三 |

- 验收：RC=0（compile_w12h3.log，3.4 s）；`p12h_ff_period` 标准三；禁词 0；
  comment max depth 1 / final 0。

## 59. 余下件的真实缺口（为什么本批只交 ff 周期）

`face_eq_FF'` / 三条 `HasOrders` / `darts = S ∪ node''S` 都卡在两个**尚缺的 dart 级件**上：

1. **`ff` 在反向 dart 上的单步**：`ff (r w, w) = (w, pre w)`（两点 EE 上 ivs 的
   另一侧；与 `p12d_ff_step` 同构，~15-20 行）——face 的 `HasOrders`（在 darts 全体上）
   与 `darts = S ∪ node''S` 的 `S = face` 都要它；
2. **`ff` 在 darts 上的单射性**（`H.faceMap` 是置换 ⇒ `(ff)^[i] = id ↔ 逐 dart 固定`）：
   `hasOrders_p3` 是**全函数**等式（`f^[i] = id`），仅"`ff^[i] x0 ≠ x0`"不够；
   需要 `faceMap` 在 `FF' ∪ FF'rev` 上的轨道分析（`ff^k` 逐 dart 固定）——~50-60 行。

⇒ 建议拆：
- **1b-ii-b2**（~70-90）：`p12h_ff_step_rev` + `face_eq_FF'`（用 `p12h_ff_period` 的周期 +
  `ff^k` 逐 dart 固定）；
- **1b-ii-b3**（~80-120）：三条 `HasOrders`（经 `hasOrders_iff_hasOrders_p4`）+
  `darts = S ∪ node''S`；
- 然后 **1b-ii-c**：`dih2k_p3` 组装 + `localFan_p3` + `LocalFan.of_localFan_p3`（~80-120）。

本批只交可独立闭环的 `p12h_ff_period`（避免再出现"整批空手"），余下按上表逐件补。

---

# 续：W12(b2b-ii-b2) `ff` 反向单步 + `face_eq_FF'`（新文件 122 行）—— 2026-11-09

- 基线 HEAD（W12H 落库后）；新文件 `lean/Kepler/Text/LocalAuto7W12I.lean`（**122 行**，
  import W12H；W12E–H、LA7 零改动）。`patch_w12i.diff`，`apply --check` PASS，
  逐字节复现（md5 `ecce8fcc…`）。

## 60. 件表

| 件 | 内容 | 状态 |
|---|---|---|
| **`p12i_ff_step_rev`** | **`ff (r w, w) = (w, pre w)`**（反向 dart；`EE w = {r w, pre w}` + `IVS_AZIM_CYCLE_TWO_POINT_SET`） | ✅ 标准三 |
| `p12i_ff_pow_mul`（私） | `ff^[k*q] x0 = x0`（`p12h_ff_period` 归纳） | ✅ |
| `p12i_ff_iter_mod`（私） | `ff^[n] x0 = ff^[n % k] x0`（需要 `hcard3` 给 `k > 0`） | ✅ |
| **`p12i_face_eq`** | **`x ∈ FF' ⇒ orbitF_p3 ff x = FF'`**（FF' 侧）：`x = ff^[n%k] x0`，`x0 = ff^[k - n%k] x`，双向包含 | ✅ 标准三 |

- 验收：RC=0（compile_w12i3.log，3.4 s）；**2/2 探针标准三**；禁词 0；comment max depth 1 / final 0。

## 61. 新雷区（2 条）

1. `ffOfHyp` 展开后目标的 token 形是 `((d.1,d.2).2, ivs…)`（投影未归约），`exact` 多参
   ivs 件不匹配 ⇒ `refine Prod.ext rfl ?_` 再 `exact`。
2. `Nat.mod_le n k` 是 `n%k ≤ n`（不是 `≤ k`）；要用 `Nat.sub_add_cancel (le_of_lt (Nat.mod_lt n hk_pos))`，
   且 `hk_pos : 0 < k` 要显式（本件从 `hcard3` 得）。
3. `ext y` 后两侧方向不同：`orbitF ⊆ FF'` 要把 `FF'` 用 `hFF` 化成 orbit 再给 **ℕ** 见证；
   `FF' ⊆ orbit` 给 image 见证（V3）——方向与见证类型别混。

## 62. 下一步：b3（~80-120）与 c（~80-120）

- **b3**：三条 `HasOrders`（face k / edge 2 / node 2）+ `darts = S ∪ node''S`：
  - face：`hasOrders_p3` 是全函数等式；需 `ff^k` 在 **FF'rev** 上也固定（`p12i_ff_step_rev`
    给反向单步，反向轨道周期同为 k）+ `FF'` 侧（`p12i_face_eq` + `p12h_ff_period`）；
  - edge/node：`p12e_ee_step`/`p12e_nn_fwd·back` 的对合性（`HasOrders · 2`：`^2 = 1` +
    某 dart 被移动）；
  - `darts = S ∪ node''S`：`p12i_face_eq` 给 `face = FF'`，`p12e_nn_fwd` 给 `node '' FF' = FF'rev`，
    并 `p12f_darts_eq`。
- **c**：`dih2k_p3` 组装（`p12f_darts_card` 已备第一合取）+ `localFan_p3` + `LocalFan.of_localFan_p3`。

---

# 续：W12(b2b-ii-b3a) 反向 dart 的 nn/ee 单步（新文件 51 行）—— 2026-11-09

- 新文件 `lean/Kepler/Text/LocalAuto7W12J.lean`（51 行，import W12I；W12E–I、LA7 零改动）。
  `patch_w12j.diff`，`apply --check` PASS，逐字节复现（md5 见 MD5SUMS）。
- 件：私件 `p12j_dart_rev_mem`；**`p12j_ee_step_rev`**（`ee (r w,w)=(w,r w)`）、
  **`p12j_nn_step_rev`**（`nn (r w,w)=(r w,r(r w))`，`EE(r w)={w,r(r w)}` 两点 + `Prod.ext`）。
- 验收：RC=0；2/2 探针标准三；禁词 0；comment max depth 1 / final 0。

## 63. b3 余下件（face/edge/node 三 HasOrders + `darts = S ∪ node''S`）的实际拆分

本件是它们的公共前置（反向 dart 上的 nn/ee 步进）。余下：

1. **`p12j_face_rev`**：`x ∈ FF'rev ⇒ orbitF ff x = FF'rev`（反向轨道：`p12i_ff_step_rev`
   给 `ff (r w,w)=(w,pre w)`，需"反向周期的幂等"；~70-90）。
2. **`p12j_edge_hasOrders`**（~50-60）：`eeOfHyp` 在 darts 上对合（`p12j_ee_step_rev` +
   `p12e_ee_step` + darts 对称），`HasOrders edgeMap 2`（`^2=1` + 某 dart 被移动）。
3. **`p12j_node_hasOrders`**（~50-60）：`nn` 对合（`p12e_nn_fwd/back` + `p12j_nn_step_rev`）。
4. **`p12j_face_hasOrders`**（~60-70）：`ff^k` 在 `FF'`（`p12h_ff_period`+`p12i_face_eq`）
   与 `FF'rev`（第 1 件）上逐 dart 固定 ⇒ `ff^k = id`；`ff^i ≠ id`（`x0` 见证）。
5. **`darts = S ∪ node''S`**（~30-40）：`face = FF'`/`FF'rev` 两半 + `node '' FF' = FF'rev`、
   `node '' FF'rev = FF'`（`p12e_nn_fwd` + `p12j_nn_step_rev` + surjectivity）。

合计 ~260-330 ⇒ b3 需再拆 2 笔（建议 b3b = 1+2+3 的对合件，b3c = 4+5）。之后 c（dih2k 组装 +
localFan_p3 + LocalFan.of_localFan_p3，~80-120）。

---

# 续：W12(b2b-ii-b3b) darts 对称 + ee/nn 对合（新文件 86 行）—— 2026-11-09

- 新文件 `lean/Kepler/Text/LocalAuto7W12K.lean`（86 行，import W12J；W12E–J、LA7 零改动）。
  `patch_w12k.diff`，`apply --check` PASS，逐字节复现（md5 见 MD5SUMS）。
- 件：**`p12k_darts_swap`**（darts 对交换封闭）、**`p12k_ee_invol`**（`ee` 对合）、
  **`p12k_nn_invol`**（`nn` 对合：正向 `p12e_nn_fwd/back`、反向 `p12j_nn_step_rev` +
  `p12e_nn_fwd` + `pre(r w) = w` 单射）。
- 验收：RC=0（3.4 s）；3/3 探针标准三；禁词 0；comment max depth 1 / final 0。

## 64. b3b 余下与后续

本件给出 edge/node `HasOrders 2` 的**数学内容**（两个对合）。合成 `hasOrders_p3 f 2`
（`f^[2] = id` 的 funext + `f ≠ id` 的 x0 见证）是纯语法件（~30-40），与
`p12j_face_rev`（~70-90）一起留 b3b 后半；再接 b3c（face_hasOrders + `darts = S ∪ node''S`）→
c（`dih2k_p3` 组装 + `localFan_p3` + `LocalFan.of_localFan_p3`）。

## 65. 备忘：本批删除了一处草稿垃圾件

起草时误留一个占位 `private theorem p12k_nn_back_rev : {q | True} = {q | True} := rfl`，
已在编译前删除（交付文件 86 行里无此件；`#print axioms` 3/3 标准三可证）。

---

# 续：W12(b2b-ii-b3b 后半 a) edge/node `hasOrders_p3` 合成（新文件 85 行）—— 2026-11-09

- 新文件 `lean/Kepler/Text/LocalAuto7W12L.lean`（85 行，import W12K；W12E–K、LA7 零改动）。
  `patch_w12l.diff`，`apply --check` PASS，逐字节复现。
- 件：私件 `p12l_hasOrders_two`（`∀x, f(f x)=x` + `f a ≠ a ⇒ hasOrders_p3 f 2`，
  funext + `f^[1] = id` 的 congrFun）；**`p12l_edge_hasOrders`**（`hedgeM` + `p12k_ee_invol`
  + x0 见证）；**`p12l_node_hasOrders`**（`hnodeM` + `p12k_nn_invol` + `pre w0 ≠ r w0`
  经 `p12e_no2cycle`）。
- 验收：RC=0（3.4 s）；2/2 探针标准三；禁词 0；comment max depth 1 / final 0。

## 66. 新雷区（本批 3 条，均为隐参/方向）

1. `p12e_ee_step` 的陈述**不含 E**（也无 hcl/hedge 参数）⇒ 必须 `(E := E)` 显式给。
2. `p12k_ee_invol`/`p12k_nn_invol` 的 E 只在假设类型里 ⇒ 同样 `(E := E)`。
3. 用映射等式把 `nn` 换回 `H.nodeMap` 时方向是 **`← hnodeM`**（goal 里是 `nnOfHyp`，
   等式 LHS 是 `nodeMap`）；`hoot` 见证的 `congrArg Prod.fst` 方向按 `r w0 ≠ w0` 原样用（不 `.symm`）。

## 67. 余下：`p12j_face_rev`（~70-90）与 b3c

- `p12j_face_rev`：`x ∈ FF'rev ⇒ orbitF ff x = FF'rev`。路线：`p12i_ff_step_rev`
  （`ff (r w,w)=(w,pre w)`）+ 反向周期（`ff^k` 在 FF'rev 上固定；与正向同构，需
  `ff^[n] (r w0, w0) = (r^{k-n mod k} w0, ...)` 的 mod 形）——~70-90。
- b3c：face `hasOrders k`（正向 `p12h_ff_period` + `p12i_face_eq`；反向 `p12j_face_rev`）
  + `darts = S ∪ node''S`（face 两半 + `node '' FF' = FF'rev`/`node '' FF'rev = FF'`）。
- 然后 c：`dih2k_p3` 组装（第一合取 `p12f_darts_card`、edge/node 两合取本批已备）
  + `localFan_p3` + `LocalFan.of_localFan_p3`（~80-120）。

---

# 续：W12(b2b-ii-b3b 尾 a) FF′rev 侧轨道基座（新文件 59 行）—— 2026-11-09

- 新文件 `lean/Kepler/Text/LocalAuto7W12M.lean`（59 行，import W12L；W12E–L、LA7 零改动）。
  `patch_w12m.diff`，`apply --check` PASS，逐字节复现。
- 件：**`p12m_pre_rho`**（`pre (r x) = x`，`pre` 是 `r` 在 V′ 上的左逆）、
  **`p12m_r_iter_mod`**（`r^[n] w0 = r^[n % k] w0`，k = V′.ncard）。
- 验收：RC=0（3.4 s）；2/2 探针标准三；禁词 0；comment max depth 1 / final 0。

## 68. `p12j_face_rev`（FF′rev 侧）的真实剩余缺口（**本轮未开工，如实报**）

本件只交了两个基座件；`x ∈ FF'rev ⇒ orbitF ff x = FF'rev` 还需三件（估 ~70-90）：

1. **`p12m_pre_rho_iter`**（~15）：`pre^[n] (r^[n] w) = w`（对 n 归纳，用 `p12m_pre_rho` +
   迭代保 V′）；
2. **`p12m_pre_orbit`**（~25）：`∀ w ∈ V', ∃ n, pre^[n] w0 = w`（取 `r^[j%k] w0 = w`（`p12m_r_iter_mod`），
   令 n := k − j%k 得 `r^[n] w = w0`，再用左逆迭代）；
3. **`p12m_ff_rev_iter`**（~20）：`ff^[n] (r w, w) = (r (pre^[n] w), pre^[n] w)`（归纳 +
   `p12i_ff_step_rev` + `p12m_pre_rho`）。
然后 `p12j_face_rev`（~30）：⊆ 由 `p12m_ff_rev_iter`（每步仍是 reverse dart）；
⊇ 由 `p12m_pre_orbit`（每个 reverse dart 都能写成 `ff^[n] x`）。

## 69. 会话状态（交给编排者的止损说明）

本会话已连续交付 20+ 批；当前上下文接近上限。建议把 §68 的三件 + `p12j_face_rev`
作为**下一会话首件**（纯机械，路线已在上面写死到可执行粒度），随后 b3c
（face `hasOrders k` + `darts = S ∪ node''S`）→ c（`dih2k_p3` 组装 + `localFan_p3` +
`LocalFan.of_localFan_p3`）。
