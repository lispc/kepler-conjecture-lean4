# penthex-w4 交付（2026-11-13 晚）—— LA19 双件真证：minimizer_cases 本体 + terminal_pent_cases

## 交付物

- `patch-1.diff`（唯一补丁，a/b 同路径 `lean/Kepler/Text/LocalAuto19.lean`，
  对 HEAD `a8b0e64d`——docs-only 台账勘误，LA19 自 w3 基线未动，`git apply --check` PASS）
- 删除面 = 恰 2 条 `sorry` + 5 行过时 docstring/NEEDS 注（闸允许类目）；**陈述零改动**
  （两条 theorem 头均为 diff 上下文行）。
- 增量 +93/−8 行（diff 统计）。无 admit/native_decide/新 sorry/新 axiom。

## 探针终态（logs/probe_final.log，对装池字节）

```
'Kepler.Text.taud_minimizer_cases_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.taud_minimizer_terminal_pent_cases_p19' depends on axioms: [propext, Classical.choice, Quot.sound]
```

基线债面（logs/probe_base.log）：两件原均 = `[propext, sorryAx, Classical.choice, Quot.sound]`。

验收复跑：
```
cd lean && lake env lean <本交付字节 LocalAuto19.lean>   # RC=0 / 0 error（compile5.log）
lake env lean <探针: import Kepler.Text.LocalAuto19; #print axioms 两件>   # 恰标准三
```

## 件 1：`taud_minimizer_cases_p19`（HOL pent_hex.hl:937，LA19:1005）

HOL 结构逐块复刻（REWRITE LET / 三选一 ASM_CASES / s' 开集 / SECOND_DERIVATIVE_TEST 五料装配 /
sqrt>0 清分母）：

- 三分支 `eq_or_ne`（z1=a / z1=b / d=deltaY）直接喂前三析取。
- 否则 `lt_of_le_of_ne` 从成员性（hz1.1.1/.1.2/.2）榨出 a<z1<b ∧ d<deltaY z1。
- 开集：s' = `Ioo a b ∩ {d < deltaY q}`；用已落 `continuous_preimage_open_p19`
  + `isOpen_Ioo`/`isOpen_Ioi` + `delta_y_continuous_p19` 的 `.mono (Set.subset_univ _)`
  （连续性域须与被拉着色函数一致，不能裸给 univ 版）。
- 装配 `SECOND_DERIVATIVE_TEST_p19`（fd293d51）：
  f=taud、f'=D1num/√Δ、f''=D2num/√Δ³，s=s'；
  hf ← `derived_form_taud_ALT_p19`（各 x∈s' 有 0≤x 自 ha、0<Δ 自 0≤d）；
  hf' ← `deriv_form_taud_D2_p19`；hfc ← `derived_form_taud_D3_p19` 取 ∃f' 即可导⇒连续；
  hmin' 把全局最小从 Icc 集压到 s' 子集。
- 收口：`div_eq_zero_iff` + `ne_of_gt (Real.sqrt_pos.mpr hdz)` 得 D1num=0；
  `le_div_iff₀ (pow_pos hsqrt 3)` 得 0≤D2num。

## 件 2：`taud_minimizer_terminal_pent_cases_p19`（HOL pent_hex.hl:1053，LA19:1018）

HOL 结构：`taud_minimizer` 取最小点 z1 → `taud_minimizer_cases` 四分支 →
静止分支按 `deltaY z1 < 20` 二分，两子支分别吃 DB `6601228004` / `1347067436`
（**不需要 tau_x kit**——1347067436 的四号析取在树内已是 `yOfX taudX_t11` 的
y-形，`taud_x_taud` 桥用 sqrt(y²)=y 本地重建）。

- 非空：`Set.Nonempty.ne_empty ⟨y1, hy1⟩`。
- DB 取用范式同 `lemma_5546286427_p19`（LA19:1443）：
  `h "<id>" (by simp [mainNonlinearTerminalV11Ids_t11])` + `unfold mainEstimate_<id>`。
- 界换算：`2*h0 → 2.52` 用 `h0_num_p19.2.1`（**rw 正向 at hc**，与既有
  `rw [← ...]` 反向用法相对——此处是 Icc 2 (2*h0) 的界换成 DB 的 2.52 字面量）。
- **p19↔t11 双生定义桥**（`_t11` 与 `_p19` 数值器逐字同体，唯 D1num 的
  `sol0/(2*h0-2)` vs `sol0/0.52`）：
  - bD2：`rfl` 直接过（默认透明度 defeq）。
  - bD1：`unfold yOfX taudD1numX_t11 taudD1numX_p19; rw [h0_num_p19.2.2]; exact rfl`。
  - bX（`yOfX taudX_t11 z1 … = taudP19 z1 …`）：`unfold yOfX taudX_t11 flatTermX_t11
    taudP19 deltaY` + `Real.sqrt_mul_self`（z1,y2,y3≥0）+ `exact rfl`。
  - **坑（新雷区候选）**：`rw` 收尾自带的 rfl 是 **reducible 透明度**，吃不下
    `flatTerm_t11 ≡ flatTerm_p19` 这类同体 def 的默认透明度展开——必须显式
    `exact rfl`（默认透明度）收口。
- deltaY<20 支：`6601228004` 三析取（D2num_t11<0 / Δ>20 / Δ<0）被 hD2(bD2 桥)、
  hd20、le_trans hd hz1.2 逐一 linarith 矛盾。
- deltaY≥20 支：`1347067436` 五析取前三个被 hD1(=0)/hD2 矛盾，第五个被 hd20'
  矛盾，第四个 `taudX>0.12` 经 bX 桥变成 `0.12 ≤ taudP19 z1`。

## 断点影响

w3 所记 234 门剩余 = OWZLKVY4（tau_x kit）+ 件 1/件 2 本体 + DB 直取。
**本车道清偿件 1/件 2 两件本体**；`taud_minimizer_terminal_hex_cases_p19`
（LA19:1573）消费件 1 + DB `6877738680`/`9692636487` 的通道现已无本体阻碍，
但其另一依赖 `taud_x_taud`/tau_x kit 仍 BLOCKED（树内 `taumX_p19`/`tauResidualX_p19`
是 0 常量锚）。全树 grep 确认两件暂无下游消费者（纯叶，供后续 234/hex 链道取用）。

## 纪律自查

- 主仓 tracked：仅装池时 transient 覆盖 `lean/Kepler/Text/LocalAuto19.lean`，
  每次 `git checkout` 还原；收工 `git status` 干净。
- 装池：`.lake/build/lib/lean/Kepler/Text/LocalAuto19.olean` = 本交付字节
  （旧池备份 `/tmp/penthex-w4/LocalAuto19.olean.bak`）。
- 1 lean 并发；orch_guard 每次编译前 source；直编禁 lake build；全程遵守。
- `lake env lean < /tmp 文件>` 会报 "must be contained in root directory"——
  /tmp 侧只能做无 `-o` 直编验证，装池必须原位 copy-compile-restore。
- 文件 namespace 是 `Kepler.Text`（非模块名）：探针/验收的全名是
  `Kepler.Text.<件名>`（`auto_gate.sh` 从 `^namespace` 取 NS 同理）。

## 用时

开工 20:56 → 双件探针净 21:31 左右，约 35 分钟（含 2 轮试错：匿名构造器
不展开 Set.Ioo/Icc 成员、hasDerivWithinAt_univ 的 mp/mpr 方向、membership-型
假设须具名 have 才能 le_of_lt）。
