# DELIVERY — fchkugt-w3（Lane W3）：FUEIMOV_4 原位真证

日期：2026-10-23。工作区：`/tmp/fchkugt-w3/repo/lean`（APFS 克隆，基线 `20ff16c3`）。
唯一施工文件：`Kepler/Text/PackingAuto18.lean`。

## 1. 填证清单

| 定理 | 位置 | 证法摘要 |
|---|---|---|
| `FUEIMOV_4` | :5383-5494（原 :5383-5389 stub） | HOL leaf_cell.hl:2810-2894 茎对二择双支完整移植：FUEIMOV_K ⇒ ke(vl)=4 → MCELL4_EXTREME_POINT 四极点集相等（SET_OF_LIST_CC_UH 展开）→ STEM_OF_LEAF 把 `stem ul = stem vl` 化为二元集相等并内联拆出两序（pa18c_pair_eq_cases 同型论证，因其在 :5634 后置不可前引，改为证明体内联 have）→ 每支按 LENGTH4_SET2 / LENGTH4_SET2_SWAP01 二分：对位支经 list3_eq 三坐标全同得 `ul = vl` 与 `hne` 矛盾；交叉支将 hchiU/hchiV（K4_CHI_MSB_POS 双正）经 chi_msb_swap_23 / chi_msb_swap_01 变号后 linarith 反证；分支 2 交叉对位即 LIST_OF_CC_UH 装配出结论 |

支撑微观件（全部为证明体内联 `have`，零新增顶层声明、零孪生）：
- `hUstep/hVstep`：`∀ q, chiMsb ul q = chiMsb [getD 0, getD 1, getD 2] q`——照
  K4_CHI_MSB_EQVL(:3356) 先例 `conv_lhs => rw [list3_eq]`，在 `∀ q` 束缚下运输
  chiMsb 的列表参，绕开 "rw 会钻进 `ccUh V ul`" 陷阱（q 取 `(ccUh V ul).getD 3 0`
  时整体 `rw [hul3] at h` 会把 d 参一起改写成 `ccUh V [ul0,ul1,ul2]`）。
- `sol4`：`({a,b,c,d} : Set V3) = setOfList [a,b,c,d]`——照 LENGTH4_SET2 自身
  :5098-5100 先例，供 hset 从集形换 setOfList 形喂 LENGTH4_SET2/SWAP01。
- `hcard4`：CC_CELL_EXTREME_CARD 实例化到 `pp := (ccUh V ul).getD 3 0` 后经
  EL_CC_UH 三式改写为叶坐标形。

## 2. 验收实测

- **构建**：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake -d /tmp/fchkugt-w3/repo/lean build Kepler.Text.PackingAuto18`
  → **BUILD_EXIT=0**，`grep -cE '(^|[ :])error'` = **0**，
  `Build completed successfully (8707 jobs)`。（`lake env lean` 迭代两轮亦 0 error。）
- **#print axioms**：`'Kepler.Text.FUEIMOV_4' depends on axioms:
  [propext, Classical.choice, Quot.sound]`——**标准三**，零 sorryAx。
- **diff 统计**：+105/−2，单 hunk `@@ -5385,8 +5385,111 @@`；删除 = 1 bare
  `sorry` 行 + 1 紧邻 `-- NEEDS (GIANT)` 注记行（EV11 先例）；statement 区
  :5383-5387 逐字冻结（hunk 上下文行）；文件 10478 → 10581 行。
- **bare sorry 计数**：17 → **16**（与处方预期一致）；grep 正则
  `^\s*sorry(\s*$|\s*--)`。剩余 16 枚含 FUEIMOV_3（现 :5611，W4 件，未触碰）。

## 3. 三分类清单

- **机械已填（1）**：FUEIMOV_4（本波唯一目标，全支真证，标准三）。
- **卡桥显式前提槽（0）**：本波未发生降级；证明链上所有件（FUEIMOV_K、
  MCELL4_EXTREME_POINT、EL_CC_UH、CC_CELL_EXTREME_CARD、K4_CHI_MSB_POS、
  LENGTH4_SET2/SWAP01、chi_msb_swap_01/23、LIST_OF_CC_UH）均已是树内真证。
- **疑似假陈述（0）**：FUEIMOV_4 陈述与 HOL 逐字同义（scout §"无误植" 复核一致，
  本波真证本身即最强旁证）。无 SF 通道件。

## 4. 陈述问题清单

无新发现。

## 5. 给 W4（FUEIMOV_3，:5611）与 W5 的接口注记

1. **可直接复制的 kit**：本波 `hUstep/hVstep` 运输件、`sol4`、`hpair` 二拆、
   `hcard4` 的 EL_CC_UH 叶坐标归一——都在 FUEIMOV_4 证明体内，W4 可整块照抄
   （FUEIMOV_3 同样要过 "茎二择 + 极点集相等 + LIST_OF_CC_UH 记账"）。
2. **注意 W4 的茎前提形状不同**：FUEIMOV_3 的 `hst` 是 getD 集形
   `({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} : Set V3) = {(ccUh V vl).getD 0 0,
   (ccUh V vl).getD 1 0}`（:5504-5505），不是 `stem ul = stem vl`——不需要
   STEM_OF_LEAF，二拆直接在 ccUh-getD 变元上做；但换序支里 "叶坐标全同 ⇒ ul = vl"
   一步仍需 EL_CC_UH 换边。
3. **pa18c_pair_eq_cases（:5634，private）在 FUEIMOV_3 之后**——W4 若要复用须
   再等一位或继续内联；该件本身是 BG 波（lane BG）的既有产出，勿动。
4. **W4 的 chi_msb 排除**：ke=3 支没有 K4_CHI_MSB_POS（那是 ke=4 专属）；
   scout 处方是 MXI kit 剥 mxi（W2 的 MXI_NOT_IN_V / MCELL_V_INTER_EXTREME /
   MCELL_EXTREME_DIFF_V 已全真证）+ chi_msb_swap_01 排除交换支，CARD4_IMP_DISTINCT
   处直接用 GBEWYFX + Nat.card 替代（树内 `CARD4_ALL_DISTINCT` :5044 可引）。
5. **W5 消费口**：FCHKUGT case k=4 支 d 的对位是
   `FUEIMOV_4 [u0,u1,u2'][u1,u0,u2]`（hl2 := ZASUVOR 交换叶）+ LIST_OF_CC_UH
   [u1,u0,u2]；第二下游 PA25:4377 WEDGE_UNIQUE_CC_CELL 现已解锁。
6. **本波实测雷区（供 §5.3/§6 沉淀）**：
   ① 对含 `ccUh V ul` 子项的假设做 `rw [list3_eq] at h` 必然误伤 d 参
   （`ccUh V ul` → `ccUh V [ul0,ul1,ul2]`）——`∀ q` 束缚 + `conv_lhs =>` 是稳路；
   ② `exact hne h` 的目标是原结论（非 False）时要 `.elim`（HOL 的
   PROOF_BY_CONTR_TAC 语义 = exfalso，装配位不能照抄成 exact）；
   ③ rw 自动 rfl 不认 EL_CC_UH 两侧的命题等列表（`ul.getD 1 0` vs
   `(ccUh V ul).getD 1 0`）——链尾补 `e1, e0, e2` 改写；
   ④ 删除的 `--` 注记行在 `git diff | grep -v '^---'` 过滤器里会伪装成 diff 头
   （`--- NEEDS ...` 三连杠）——闸门统计删除行时注意此假阴性。

## 6. git

零 git 写操作（仅 `git show`/`git diff` 只读检查）。闸门与落库归编排者。
