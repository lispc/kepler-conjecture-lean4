# DELIVERY — lane `la6-arcv-w1` — ARCV 三件全闭（LA6 own-sorry 5→2）

日期：2026-11-05　基线：HEAD `431ee3f3`
施工副本：`/tmp/la6-arcv-w1/Work.lean`（= `LocalAuto6.lean` 基线拷贝 + 本波证明）
产物：本目录 `patch.diff`（+433 / −9，单文件）、`RECON.md`、`logs/`。

## 1. 一句话结论

**LA6 ARCV 三件全部真证关闭：`ARCV_DETER_DIRECTION`、`ARCV_EQ_IMP_NORMIZE`、
`AZIM_AND_ARCV_EQ_IMP_PARA`。** own-sorry **5 → 2**（仅剩
`LUNAR_DEFORM_INJ` 与尾部总装，按车道令未碰）。
3/3 `#print axioms` 恰 `[propext, Classical.choice, Quot.sound]`；
整文件 standalone `lake env lean` RC=0、0 error、仅 2 条 sorry warning；
陈述逐字节未改；零新增 import；无 `axiom`/`admit`/`native_decide`/新 `sorry`。

## 2. 逐件状态

| 件（HOL `local_lemmas1.hl`） | 状态 | Work.lean 行 | 证明行数 | axioms |
|---|---|---|---|---|
| `ARCV_DETER_DIRECTION`（:269） | **CLOSED** | 405（助手 `w1_cos_arcV_zero` 390） | ~111（+13 助手） | 标准三 |
| `ARCV_EQ_IMP_NORMIZE`（:363） | **CLOSED** | 526 | ~72 | 标准三 |
| `AZIM_AND_ARCV_EQ_IMP_PARA`（:443） | **CLOSED** | 717（6 个 `w1_` 助手 599–715） | ~121（+~117 助手） | 标准三 |

- `logs/axioms.log`：四行（含 `SIN_ARCV_EQ_0_EQ_LAP` 回归）全部标准三，
  `grep -c sorryAx = 0`。
- `logs/workcheck_final.log`：RC=0 / 0 error / 2 条
  `declaration uses 'sorry'`（Work.lean 930 `LUNAR_DEFORM_INJ`、6802 尾部）。
- `logs/baseline.log`：基线 5 条 sorry warning。
- `logs/own_sorry_count.log`：base 5 处（393/406/412/509/6390），
  work 2 处（`LUNAR_DEFORM_INJ` / 尾部）。

## 3. 证明路线

### `ARCV_DETER_DIRECTION`（~124 行，含助手）
未走 HOL 的正交基 `u'` 路线（`NOT_COLL_ORTHONORMAL` 已在库但本件未消费），改用更短的
纯代数路线：
1. `arcV` 角度等式 → `cos` 等式 → 分数等式 → `⟨u,x⟩ = ⟨u,y⟩`
   （助手 `w1_cos_arcV_zero` + `Real.cos_arccos` 的 [-1,1] 界 + `div_left_inj'`）。
2. 令 `a = ⟨u,u⟩ > 0`、`b = ⟨u,y⟩`，由 `x = tu•u + ty•y`、`‖x‖=‖y‖=1` 得
   `tu a + ty b = b` 与 `tu²a + 2tu ty b + ty² = 1`。
3. `b=0` 与 `b≠0` 两分支；后者用严格 Cauchy–Schwarz（`norm_inner_eq_norm_iff`）
   得 `b²<a`，代入消去 `tu` 后 `(1-ty²)(1-b²/a)=0`，故 `ty=1`。
4. 成功分支直接 `rw` 得 `x = y`。

### `ARCV_EQ_IMP_NORMIZE`（~72 行）
按 HOL 归一化路线：
`COLL_AFF_GT_2_1` 展开 `x = t2•u+t3•y`（`t3>0`）→ 证 `x≠0`（否则经
`COLL_EQ_DEPENDENT` 反推共线矛盾）→ `nx=(1/‖x‖)x`、`ny=(1/‖y‖)y` 均单位
→ 用 `WHEN_A_B_POS_ARCV_STABLE`（`a=1`）把 `arcV` 等式搬到 `nx/ny`
→ 直接调用刚闭的 `ARCV_DETER_DIRECTION` → `simpa [normize]`。

### `AZIM_AND_ARCV_EQ_IMP_PARA`（~238 行，含 6 个助手）
四分支装配（与 HOL 同构，公共桥私助手化）：
- **y 共线 + x 共线**：`collinear3_iff_smul` 写 `x-v0=a(u-v0)`、`y-v0=b(u-v0)`；
  `w1_arcv_line_smul_eq`（由 `ARCV_ORI_DIRECTIONS` 分符号）给 `(a=b=0) ∨ 0<a*b`；
  `b≠0` 时取 `t=a/b>0`，`b=0` 时 `y=v0`。
- **y 共线 + x 不共线**：`y=v0` 走左支；否则
  `COLLINEAR_SIN_ARCV_0` + `harc` 得 `sin(arcV v0 u x)=0`，
  `w1_sin_arcv_eq_zero_lap` + `w1_arcv_zero_or_pi_collinear` 反推 x 共线，矛盾。
- **y 不共线 + x 共线**：`x=v0` 时取 `t=0`；否则 `harc` 经同一对桥反推 y 共线，矛盾。
- **双不共线**：`azim_eq_azim_iff_alt` + `COLL_AFF_GT_2_1` 给
  `x-v0=t2(u-v0)+t3(y-v0)`（`t3>0`）；平移后 `ARCV_EQ_IMP_NORMIZE` 给
  `x-v0=s(y-v0)`（`s>0`）；用 `(u-v0, y-v0)` 线性独立（`COLL_EQ_DEPENDENT` 逆否）
  比较系数得 `t2=0`、`t3=s`，故目标取 `t=t3>0`。

## 4. 陈述 / 删除面核对

- `logs/statement_cmp.log`：`ARCV_DETER_DIRECTION`、`ARCV_EQ_IMP_NORMIZE`、
  `AZIM_AND_ARCV_EQ_IMP_PARA`、`SIN_ARCV_EQ_0_EQ_LAP`、`LUNAR_DEFORM_INJ`
  五条陈述 **IDENTICAL**。
- `patch.diff` 删除面恰 9 行：3 条 docstring 的 “— giant.” 尾注、3 条闭件
  statement 末行 `:=`（新增侧 `:= by`）、3 条 `sorry`；无其它 `-` 行。
- `grep '^+' | grep '^+import' = 0`；新增 `sorry` = 0；新增
  `axiom|admit|native_decide` = 0。
- 无新增 import；未改任何其它模块。

## 5. patch 验证

- `git apply --check /tmp/la6-arcv-w1/patch.diff` 于主仓 HEAD `431ee3f3`：
  **PASS**（`logs/git_apply_check.log`）。
- 隔离目录 base + `patch -p1` 后与 `Work.lean` `cmp`：**IDENTICAL**
  （`logs/patch_apply.log`）。
- `git apply --stat`：1 file changed, **+433 / −9**。

## 6. 主仓状态

- 本车道施工全在 `/tmp/la6-arcv-w1/`；未写主仓 tracked 文件。
- 观察：主仓 `git status` 有一条**本车道之外**的既有改动
  `M lean/Kepler/Text/LocalAuto16.lean`（非本波产生，未触碰）。本波 patch 不包含该文件。

## 7. 剩余阻塞 / 是否值得再发 w2

- **ARCV 三件无剩余阻塞**；LA6 只剩两条本波明确不做的巨人：
  `LUNAR_DEFORM_INJ`（HOL `local_lemmas1.hl:679`）与尾部总装。
- 本波不需要为 ARCV 再发 w2。若继续 LA6，应另发一条以
  `LUNAR_DEFORM_INJ` 为目标的侦察/施工车道（需先做 HOL `:679` 的独立侦察；
  不应把本波 patch 当作未完成的 ARCV 续作）。
- 备注：`AZIM_AND_ARCV_EQ_IMP_PARA` 使用了一个局部私助手
  `w1_sin_arcv_eq_zero_lap`，因为公开的 `SIN_ARCV_EQ_0_EQ_LAP` 与
  `ARCV_BOUNDS` 在文件中声明在其后（前向引用不可用）；公开件本体与陈述未动。
