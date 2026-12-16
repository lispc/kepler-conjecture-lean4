# DELIVERY — fhb-seam-curve-w1（2026-11-18）

## 判定：UNRESOLVED（核心代数与归约接口已机器落地；γ4 正性的超越部分按止损规则交付精确义务）

## 交付物

1. **`lean/Kepler/Text/FhbEtaCurve.lean`（新文件，patch.diff 纯新增）**：
    - 精确代数：η² 商式（fhb_eta_sq）、upsX 正性（fhb_upsX_pos，垃圾区清零）、
      边界二次等价（fhb_boundary_quad）、因式判别式（fhb_disc）、
      显式根式参数化（fhbX2Root/fhbY2Star）+ 是根（fhbX2Root_is_root）+
      D>0（fhbD4_pos）+ 根两界（fhbX2Root_bounds）+ 曲线在盒内（fhbY2Star_mem_box）+
      曲线在边界（fhbY2Star_boundary）。
    - 归约接口（全证）：`nliRestFHBVYXZa_of_eta_disj`、`fhb_eta_disj_of_hba`、
      `fhb_hba_of_floor3`。
    - 三检：RC=0、0 error、12 个 `#print axioms` 全部恰 `[propext, Classical.choice,
      Quot.sound]`，零 sorryAx。
2. **Assembly 候选接线（草案，未落库）**：
   ```lean
   -- Assembly.lean rest 22/62 替换 `theorem nliRestFHBVYXZa : bank_FHBVYXZa := sorry`
   theorem nliRestFHBVYXZa : bank_FHBVYXZa :=
     Kepler.Text.nliRestFHBVYXZa_of_eta_disj
       (Kepler.Text.fhb_eta_disj_of_hba
         (Kepler.Text.fhb_hba_of_floor3 fhb_m3 fhb_m4 fhb_m5 fhb_g3pos))
   -- fhb_m3/m4/m5 = 地板单调性（Gamma4Deriv 链，义务 A）
   -- fhb_g3pos    = 3-D guard 正性（义务 B：N3D + 7 片 + 1-D 曲线证书）
   ```
   陈述逐字未动。需 Assembly import Kepler.Text.FhbEtaCurve（岛编后接线）。
3. **Evidence.md**：完整数学侦察、符号表、归约树（数值边距）、精确义务清单。
4. **work/**：g4eval.py（60dps 求值器，与 B0 数值 12 位吻合）、curve_math.py
   （精确系数推导）、sign_recon.py / g2_recon.py / sym_check.py / surf_recon.py /
   pin_down*.py（符号与结构侦察）、compile.sh（锁纪律编译）。

## 真实 −1？——否（候选接线）

`nliRestFHBVYXZa` 的 sorry 仍在（主仓零改动、未落库）。本车道把它从"整块未知"
收缩为「代数核心已证 + 3 个接口已证 + 剩余义务精确列出」。

## 是否转 v2a？——建议否（至少先补 FHBa 义务）

- FHBa 的余量 +7.36e-3 已极紧且曲线非单调；v2a 更紧（+1.66e-3，B0 标 TIGHT），
  同构方法（η135 对称）但所有证书边距减半，曲线在 y1=2hplus 端值 0.00166。
- 建议：先由后续车道补 FHBa 的义务 A（m3/m4/m5）与 1-D 曲线证书；
  v2a 的代数切片（x6=4 换成 x2=4 型）可平行预制，但**不要**在 FHBa 曲线证书
  落地前启动 v2a 超越部分。

## 主要发现（相对 B0 草案的修正）

- B0 §4.3 称"其余四短边单调性符号 8 个、max 沿各坐标离开 2 递增"：实测
  ∂γ4/∂y3,∂y4,∂y5 全盒为正（地板归约有效），但 **∂γ4/∂y6 在 guard 上变号**
  （44 采样 24 负），不存在 y6 单调归约；∂/∂y2 亦变号（G2 面需分段）。
  ⇒ "四个符号"落地为 m3/m4/m5（+1 个 g3pos 打包义务），不是简单的四坐标推进。
- 3-D guard 无内点驻点（304 种子 Newton 全否定），支持 min-on-∂G3 归约树；
  全局最小确在 (2hplus, y2*, 2⁴)，y2* = 2.05892 为曲线内点。

## 止损执行

按工单：未转 85 支/农场/量产；未对 max(g,c−η²) 立凹性；未套 96 角点表；
主仓 tracked 零改动、未 commit、未改 priority queue、未派子 agent。
