# DELIVERY — FCHKUGT W1（Lane BL）：FUEIMOV_K + MCELL4_EXTREME_POINT

日期：2026-10-23。基线 HEAD `311e1118`（f3ec53335a180f7f8bf79e216479d9c7）。
工作区：/tmp/p4pP（APFS clone，`git reset --hard HEAD` 后开工；零 git 写操作）。
lane 文件唯一改动：`lean/Kepler/Text/PackingAuto18.lean`（+25/−6，EV11 消费删除）。

## 1. 件清单（2/2 真证）

| 件 | 位置（开波行号） | 证法摘要 |
|---|---|---|
| `FUEIMOV_K` | PA18:5334（现 :5334， proof 体 :5337-5351） | 照 HOL leaf_cell.hl:2732-2749 逐段装配：`barV V 3 (ccUh V ·)` 由 `cc_uh_exists` 的 choose_spec 供（两条）；`ccKe ∈ {0..4}` 由 `CC_KE_34` rcases；hvol 以 ccCell 拼写陈述（defeq 合法），`rw [heq, Set.inter_self]` 归到 `ccCell V vl` 后用 `CC_CELL_NOT_NULLSET`（hl2）供非零测；最后 `AJRIPQN V (ccUh V ul) (ccUh V vl) (ccKe V ul) (ccKe V vl) …` 取 `.1` 得 `ccKe V ul = ccKe V vl`。消费先例 = 同文件 AJRIPQN_0（:4569，本波未动）。 |
| `MCELL4_EXTREME_POINT` | PA18:5342（现 :5353-5367） | 照 HOL :2779-2810：`FUEIMOV_K … ).symm.trans h4` 传 `ccKe V vl = 4`；omega 出两支 `¬(ccKe · = 3)`；`hpu/hpv` 用 `if_neg` 把 `CC_CELL_CONVEX_HULL_INJ`（:5311，已证）的 pu/pv 实例化为 `(ccUh V ·).getD 3 0`（ke=4 走 else 支）；`rw [SET_OF_LIST_CC_UH ×2]`（:3323，已证）把目标两边各化成 getD 四元集，与 INJ 结论逐字对位 exact。 |

## 2. 三分类

- 机械可填：2（FUEIMOV_K、MCELL4_EXTREME_POINT）——**全部闭合**。
- 卡具名桥/外部锚：0。
- 疑似假陈述：0（陈述零误植，与侦察 §1.2 一致；前提形、结论、实参表逐字未动，statements 冻结）。

## 3. AJRIPQN 政策闸探针记录（W1 首建，SCOUT §5.4）

- 探针（已删）：`import Kepler.Text.PackingAuto17` + `#print axioms Kepler.Text.AJRIPQN`，在 /tmp/p4pP/lean 下 `lake env lean` 运行。
- 实测输出：`'Kepler.Text.AJRIPQN' depends on axioms: [propext, Classical.choice, Quot.sound]`。
- **裁决：标准-三 PASS。** PA2 `XNHPWAB1_concl`(:5405)/`MXI_EXISTS_concl`(:5484) 在册债**未**经 PA12 流入 AJRIPQN 证明子树；本 lane 落库口径 = 全净标准三，无需 SF-51 模式裁决。
- 两件新证 axiom 审计（`import Kepler.Text.PackingAuto18` 探针，已删）：
  - `'Kepler.Text.FUEIMOV_K' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Kepler.Text.MCELL4_EXTREME_POINT' depends on axioms: [propext, Classical.choice, Quot.sound]`

## 4. 构建与记账

- 终验：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.PackingAuto18`（/tmp/p4pP/lean）→ **EXIT=0，0 error，"Build completed successfully (8707 jobs)"**，且终验在最后一次编辑之后（收笔终查合规）。
- 中途自查：`lake env lean` ×2；唯一一轮错误 = MCELL4_EXTREME_POINT 中 `FUEIMOV_K` 结论方向（`ccKe V ul = ccKe V vl`，改 `.symm.trans h4`）后全绿。
- bare sorry 行（`^\s*sorry\b`）：**24 → 22，净降 2 = 闭合数**。文件级 `sorry` 提及：37 → 34（−2 bare + −1 NEEDS 注记文本）。
- 构建日志确认：`declaration uses 'sorry'` 警告中 FUEIMOV_K / MCELL4_EXTREME_POINT 均消失。
- 新增行禁词（sorry/admit/native_decide，含注释）：diff `+` 行 grep = 空。**零新增 sorry。**

## 5. 陈述层观察（只记录不修）

- MCELL4_EXTREME_POINT 与 STEM_OF_LEAF 的 docstring 写 `leaf_cell.hl:2793-?`，实测正本划界分别为 :2779-2810 / :2803-2809（SCOUT §5.1 已录）。docstring 属既有行，按纪律未动，交编排者统一更新。
- 其余零发现：前提/结论/HOL 逐字一致，零误植。

## 6. 给 W2/W3/W4/W5 的接口说明

1. **本波产出可消费件**：`FUEIMOV_K`（结论 `ccKe V ul = ccKe V vl`，前提 hs/hp/hl1/hl2/heq）、`MCELL4_EXTREME_POINT`（结论 `setOfList (ccUh V ul) = setOfList (ccUh V vl)`，额外前提 `h4 : ccKe V ul = 4`）——均 public，PA18 内直接引用即可。
2. **W3（FUEIMOV_4，侦察 :5364）**：硬前置 W1 已清。kit 全就位：LIST_OF_CC_UH(:3315)、EL_CC_UH(:3220)、LENGTH4_SET2(:5095)、LENGTH4_SET2_SWAP01(:5143)、K4_CHI_MSB_POS(:3374)、chi_msb_swap_23(:2726)、chi_msb_swap_01(:2717)、STEM_OF_LEAF。注意 getD↔EL 编码换算与 LIST_OF_CC_UH 收口（侦察 WAVES.md W3 处方）。
3. **W2（MXI kit）**：无前置、不依赖 W1 产出；行号漂移：W1 落库后 :5334 以下整体 **+19 行**（W2 目标 MXI_NOT_IN_V :5376→:5395、MCELL_V_INTER_EXTREME :5385→:5404、MCELL_EXTREME_DIFF_V :5392→:5411；W3 FUEIMOV_4 :5364→:5383、W4 FUEIMOV_3 :5396→:5415）。
4. **W5（FCHKUGT 本体）**：本波两件是 §1.3 骨架 k=3/k=4 分支的共用底座；桥件（AFF_GT_SUBSET_AFFINE_HULL :9812 后位、X_IN_AFF_GT_X 闭包外）仍按 SCOUT §5.3 本地复制。
5. **与 BG 无耦合**（SCOUT §2.3 实证）：本波施工段 :5334-5367 与 BG :5405-5480 不相交；文件排队即可。
6. PA25 侧 `p25_leaf_azim_inj` 等消费 FCHKUGT（W5）而非本波两件，本波不触发其转净。
