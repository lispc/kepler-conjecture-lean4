# DELIVERY — lane scsgeneric-w5cF1 (W5c-F1: LA1 `PPBTYDQ_concl` + `OIQKKEP_concl` 原位填证)

## 0. 一句话结论

**两件全部真证落库**：`PPBTYDQ_concl` 与 `OIQKKEP_concl`（LA1 = `lean/Kepler/Text/LocalAuto1.lean`）
原位填证完成，整文件 standalone RC=0、0 error，LA1 own-sorry 81 → 79（**−2**），
二件 `#print axioms` = **[propext, choice, Quot.sound]**（标准三；Lean 4.32 对
`Classical.choice` 的显示名已改 `choice`），零 sorryAx、零新 import、零语句改动
（两条陈述逐字 diff-verified）、助件 6 条全部 `private` + 前缀 `w5cF1_`、
插在 `PPBTYDQ_concl` 之前。`git apply --check` PASS（working tree = HEAD 9e6b52e7；
LA1 自工单基线 49962e93 起 **零变更**，patch 在两基线等效）。无残差。

## 1. HOL 步骤 × 树内落点表

### PPBTYDQ（HOL `PPBTYDQ.hl:97–171`，concl :97；appendix.hl:1285）

| HOL 步骤 | Lean 落点（Work.lean） |
|---|---|
| `REPEAT STRIP_TAC` + 两条假设入队 | `intro u v p hv hu hlt hconv` |
| `ABBREV e = u cross p`、`orthogonal e u`/`e p`（DOT_CROSS_SELF） | **不需**——本证走解析 arccos 路线，cross 积正交化被 arccos 恒等式替代 |
| `CONV_SET2`：`0 ∈ conv{u,v} ↔ a%u + b%v, a+b=1, 0≤a, 0≤b` | `convexHull_pair` + `mem_segment_iff_div`（本 Mathlib 为射影系数形：`0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ (a/(a+b))•u + (b/(a+b))•v = 0`；a+b=1 由 `div_add_div_same`+`div_self` 现场重造） |
| `b=0`/`a=0` 分支 → `u=0`/`v=0` → `th3`（含零则三点共线）矛盾 | `h2set`（二元集共线）+ `collinear_pair ℝ 0 p` + `zero_smul`/`smul_eq_zero` 分支 |
| `0<a ∧ 0<b`：`v' = (inv b * --a)%u < 0` | `v = (-(a/b)) • u`，经 `hsm : b • v = b • ((-(a/b)) • u)`（`smul_smul` + `field_simp` 数字 + `neg_smul` + `eq_neg_of_add_eq_zero_right hvec`）+ `smul_right_injective V3 hbn hsm` |
| `ARC V_PI_OPPOSITE` + `KEITDWB`（角三角不等式） | **替代**为精确恒等式：`w5cF1_arcV_neg_smul_sum`（`t<0 → arcV 0 x y + arcV 0 y (t•x) = π`）——负射线两侧原点角恰互补（`arccos(-q) = π − arccos q`），无需 KEITDWB；与 `< π` 直接矛盾 |

### OIQKKEP（HOL `PPBTYDQ.hl:177–230`，concl :177；appendix.hl:1309）

| HOL 步骤 | Lean 落点 |
|---|---|
| `in_ball_annulus` 展开 | `ballAnnulus`（`closedBall 0 (2*h0) \ ball 0 2`，h0=1.26）→ `2 ≤ ‖u‖, ‖v‖` |
| `arcVarc`（原点角 = acs 形） | `w5cF1_arcV_zero`：`arcV 0 x y = arccos (x⬝y/(‖x‖*‖y‖))`（SolidAngle `arcV_zero_neg` 同款 simp idiom） |
| `NORM_TRIANGLE` ×3（把 ‖u−v‖ 链到 ‖u‖,‖v‖） | **替代**为线性代数：`dist u v² = ‖u‖²+‖v‖²−2·u⬝v`（`real_inner_self_eq_norm_sq` + `inner_sub_left/right` 路线），关键不等式 `8·u⬝v ≥ 8‖u‖‖v‖ − c²‖u‖‖v‖`（由 `4(x−y)² + c²(xy−4) ≥ 0`，仅用 `x,y ≥ 2`、`d ≤ c`） |
| `ACS_ARCLENGTH` + `xrr_increasing_le`/`xrr_decreasing` 链 + `ACS_MONO_LE` | **替代**：`Real.arccos_le_arccos`（antitone）一步 + `w5cF1_arclength222_eq_acos`：`arcLength 2 2 c = arccos ((8−c²)/8)`（`2 ≤ c < 4`；`upsX 4 4 c² = c²(16−c²)`，`X²+Y²=64`，atn2 分支解析为 `arctan(y/x)`，`sin(arctan)`,`arccos_eq_of_eq_cos`） |
| `TRI_SQUARES_BOUNDS` | 被上两条（`(x−y)² ≥ 0`、`xy ≥ 4`）覆盖 |

## 2. 新件清单（全部 `private`，插于 `PPBTYDQ_concl` 前）

| 件 | 陈述 | 用途 |
|---|---|---|
| `w5cF1_arcV_zero` | `arcV 0 x y = Real.arccos (x ⬝ᵥ y / (‖x‖*‖y‖))` | 两目标共用 |
| `w5cF1_atn2_eq_arctan` | `0 < x → atn2 x y = Real.arctan (y / x)`（四分支解析） | OIQKKEP |
| `w5cF1_cos_pi_half_add` | `cos (π/2 + w) = −sin w` | OIQKKEP |
| `w5cF1_arctan_mem` | `arctan z ∈ (−π/2, π/2)` | OIQKKEP |
| `w5cF1_arclength222_eq_acos` | `2 ≤ c → c < 4 → arcLength 2 2 c = arccos ((8−c²)/8)` | OIQKKEP |
| `w5cF1_arcV_neg_smul_sum` | `x≠0 → y≠0 → t<0 → arcV 0 x y + arcV 0 y (t•x) = π` | PPBTYDQ |

零新 import（全部件在 LA1 既有闭包：Mathlib + Kepler.Geom.LuneVolume（arcV）、
Kepler.Text.PackingAuto2（ballAnnulus/h0）、PackingAuto18（arcLength）、SphereKit（atn2/upsX））。

## 3. 搬债审计

- **地图行查询**：`grep -in "PPBTYDQ\|OIQKKEP" docs/e2e-reachability-map.tsv` → **0 行**
  （754 行地图中 LocalAuto1 侧仅 :98 `Kepler.Text.LocalAuto1 / main_nonlinear_terminal_v11`）。
  按工单判据（地图行为准）→ **e2e 123 不变**。
  *诚实备注*：两 decl 是 root-reachable sorryAx 件（LA1 全树上游），若编排者的 SORRIED=123
  是「全可达 sorried decl」口径而非地图行口径，则重跑计数会得 121（−2）——请编排者
  以其计数器口径复核；本车道按工单指定判据报「不变」。
- **消费的 sorried 件**：**0**。两证明仅消费 Mathlib + 几何 def（arcV/ballAnnulus/arcLength/atn2/upsX/h0）
  + 6 条新自含助件；公理面 `[propext, choice, Quot.sound]` 即为证。
- **自动受益消费方**（无需本 kit 改动，下次构建生效）：
  - LA26 `OIQKKEP_p26`（LA26:1262，体 = `exact OIQKKEP_concl …`）：唯一 sorry 来源即本件，
    下次 LA26 构建自动翻净（w5b1 twin-fill 同款效应）。
  - LA26 `PPBTYDQ_p26`（LA26:~1269）：自带独立 `sorry` 体（非委托）——仍 sorried，
    归 W5d-0 `helim` 装配波处理，不在本件范围。
  - `helim` 链（recon4 §4.1）：`OIQKKEP` 腿与 `PPBTYDQ` 腿的「✗ sorryAx → 需真证」
    两行现已满足「真证」，W5d-0 可发车。

## 4. 验收口径

- 整文件 RC=0：✓（`work.log`；`tr -d '\r'` 后 0 error；2 条 pre-existing
  `unusedVariables` linter 警告位于 :2620/:3218，与本 kit 无关——基线同位置存在）。
- LA1 own-sorry：声明级 **81 → 79**（−2）；原文级 grep（含注释行）88 → 86。
  剩余 79 条均为他项（AXJRPNC_concl、MXQTIED_concl、XWNHLMD_concl、SYNQIWN_concl、
  `main_nonlinear_terminal_v11` def 等，逐条未触）。
- 二目标公理面：`[propext, choice, Quot.sound]` ×2（标准三 ✓，无 sorryAx ✓）。
- 谱面零漂移：两条陈述逐字 diff-verified VERBATIM；零 import 变更；零公开新名
  （助件全 private + `w5cF1_` 前缀）；文件头 FILE MAP/ENCODING 注记未动
  （注：头注 `DISCHARGES: nothing yet` 现陈旧 −2，属注释，留给后续 registry 波）。
- `git apply --check`：PASS @ working tree（HEAD 9e6b52e7，LA1 clean）；
  LA1 在 49962e93..HEAD 零变更（`git diff 49962e93 HEAD --stat -- lean/Kepler/Text/LocalAuto1.lean` 空），
  故两基线等效。
- 无残差：两件均整证，无 `Kit-draft-w5cF1.lean`。

## 5. 预算自报

- 工具调用：**~50 / 100**（探针编译 11 轮 smoke 迭代 + 全文件 2 次 + 基线 1 次）。
- wall：**~2.2 h / 2.5 h**。
- 编译时长（standalone，nice 19，单进程串行）：基线 LA1 ~105 s；Work.lean（3937 行）
  ~60 s 暖缓存；workax（+#print axioms）~30 s；smoke 小文件 ~60 s 首跑（含冷 FS）。

## 6. 交付物清单（`$S/` 根）

- `kit-w5cF1.diff`（`git apply --check` PASS；只含整文件 RC=0 内容）
- `Work.lean`（整文件 RC=0；= LA1 + 6 助件 + 两证明体）
- `DELIVERY.md`（本文）、`Evidence.md`
- 日志：`base.log`（基线 81 sorry）、`smoke.log`（助件+两件独立编译 RC=0，无 sorry 警告）、
  `work.log`（整文件 RC=0, 79 sorry）、`workax.log`（整文件 + `#print axioms` ×2）
