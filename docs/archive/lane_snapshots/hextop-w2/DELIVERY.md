# DELIVERY — hextop-w2（hex 塔顶 `terminal_hex_taum` 末叶收口）

车道：`hextop-w2`（hextop-w1 的末叶收口继任，直继其 WIP）。
起点 HEAD：**`e131e023`**（= pent4-w1 `e10fd1cd` 落库后；LA19 最近一笔即 pent4-w1）。
本车道全程零仓库改动（工作区 `/tmp/hextop-w2`，主仓 `git status` 空）。
**FULL-WIN：全文件 RC=0 / error 0，18 项 `#print axioms` 全部恰标准三。**

## 0. 判词与产物

- **`patch.diff`**：相对 HEAD `e131e023` 的 `lean/Kepler/Text/LocalAuto19.lean`
  **纯追加 +834 行**（0 删除）；`diff --git` 双侧 `a/lean b/lean`（§7.1-26），
  index 行为双方真实 blob 哈希；`git apply --check` PASS；对基线副本应用后
  与成品 **byte-identical**（`cmp` 实证）。
- 成品：`LocalAuto19.lean.final`（= patch 应用结果，4183 行）。
- **rebase 说明**：WIP 基线为 `ddf5c0a7`，与 HEAD 的差异即 pent4-w1
  （+503/−54，全部落在基线 :1980–:2209 的 pent 塔区/对称块搬迁）。
  本车道插入区在 :2901 后、与 pent4 变动面无交叠 ⇒ rebase = 纯追加
  （已核对 `git diff ddf5c0a7 e131e023` 全部 hunk 区间 < 2900）。
- 全程：零 axiom / 零 sorry / 零 admit / 零 native_decide 新增。

## 1. 末叶路线（r755_noS45S56_1_p19 的 S3 case-树直证）

按 w1 §7 工单执行：放弃双放电级联（透传 mvar 跨 ∀ 逃逸，雷区 4），改为
**六 S3 置换帧直证**。u=y4, v=y5, w=y6；每序域选一「自身两侧析取皆假」的
源帧，`hraw` 在该帧实例化后经 slot-shuffle 链（1–3 hop）传回 F 帧，
源的第 6/7 析取用 linarith 依序域假设击毙，其余按组合置换注入。

```
rcases lt_trichotomy y6 y4                       -- w ⋚ u
├─ w<u ─ le_total y4 y5 ─ u≤v → σF (y3,y2,y1,y6,y5,y4)          [1 hop jik]
│            └─ v≤u ─ le_total y6 y5 ─ w≤v → ρσF (y3,y1,y2,y6,y4,y5) [2 hop ikj·jik]
│                         └─ v≤w → τF (y2,y1,y3,y5,y4,y6)        [3 hop ikj·jik·ikj]
├─ w=u ─ le_total y6 y5 ─ w≤v → F 本体                            [0 hop]
│            └─ v≤w → τF（同上 3 hop）
└─ w>u ─ le_total y6 y5 ─ w≤v → F 本体                            [0 hop]
             └─ v≤w ─ le_total y4 y5 ─ u≤v → ρF (y1,y3,y2,y4,y6,y5) [1 hop ikj]
                          └─ v≤u → σρF (y2,y3,y1,y5,y6,y4)       [2 hop jik·ikj]
```

C 槽注入（组合置换，逐 hop 方程复合核实）：
- 1-hop jik（σF）：pos3→goal4, pos4→goal3, pos5→goal5（同 noS45/r755_body_jik）。
- 1-hop ikj（ρF）：pos3→goal3, pos4→goal5, pos5→goal4（同 r755_body_ikj）。
- 2-hop ikj·jik（ρσF）：pos3→goal4, pos4→goal5, pos5→goal3。
- 2-hop jik·ikj（σρF）：pos3→goal5, pos4→goal3, pos5→goal4。
- 3-hop ikj·jik·ikj（τF=σρσF）：pos3→goal5, pos4→goal4, pos5→goal3。
pos1 一律 `Or.inl (by linarith)`（D 槽和项 AC 换位由 linarith 吸收）；
pos2/pos8 直通；源侧 s45/s56 原子不被 shuffle 触碰，按各叶序域 linarith 击毙。

eulerA 走捷径：`eulerA_x_sym_cases_p19` 的四个合取直接覆盖 #6 帧（`.1`）与
#4 帧（`.2.1`），这两叶免去中间 hop 的 eulerA 逐跳改写；σρF 叶无直达合取
仍走 hop-wise（jik@ρF 的 `.2.2.1` + ikj@F 的 `.2.2.2`）。

## 2. 对 w1 §7 工单的勘误（序域→帧映射两处）

w1 真值表（各帧 s45/s56 与覆盖域）经本轮逐帧重算**全部正确**；但其
「序域→实例」R 映射有两处笔误，实际直证时必须用下列修正（本轮已按修正执行）：

- **R2b（w<u ∧ v≥w ∧ v<u）= #4 (ρσF)，不是 #3**。#3 的两假域为
  v≥u ∧ w≥v，与 v<u 矛盾；#4 的两假域 v≥w ∧ u≥v 恰好覆盖 R2b。
- **R3（w=u ∧ v<w）= #6 (τF)，不是 #2**。#2 的 s56=v<u 在 w=u ∧ v<w 下
  为真；#6 的两假域 w≥v ∧ u≥w 覆盖（等号成立）。

另：w1 §7「σρF = (y2,y3,y1,y5,y4,y6)」系笔误，正确为
**σρF = (y2,y3,y1,y5,y6,y4)**（slot5=y6, slot6=y4；#5=(v,w,u) 才成立）。
#6=(v,u,w) 仍需第三 hop 的结论不变（τ=σρσ=ρσρ，τ²=id，本轮 3-hop 链
ikj·jik·ikj @(#5→#3→F 参数) 一次通过）。

## 3. 验证（编译 + 探针原文）

- 全文件编译：`lake env lean LocalAuto19.lean`（1-lean，护栏 green）
  **RC=0，error 0**（compile1.out；本车道仅 1 轮即收敛——末叶工单§7的
  注入模板/shuffle 语义已被 w1 预先验证到位）。
- error 轨迹（跨车道）：w1: 101→…→1（compile3–29）；w2: **1→0**。
- 探针（成品副本尾 `open Kepler.Text` + 18 条 `#print axioms`，probe.out
  原文节选，全部一致）：

```
'Kepler.Text.terminal_hex_taum_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755D234_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755D126_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755D135_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755C234_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755C126_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755C135_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_bridge_t11_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_res_clean_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_res_s45_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_res_s56_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_res_both_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_body_ikj_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_body_jik_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_noS45_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_noS56_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_noS45S56_1_p19' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.r755_clean_feed_p19' depends on axioms: [propext, choice, Quot.sound]
```

（任务书所说「13 新引理」按 §4 清单实为 17 项 + 塔顶 1 项 = 18 项，全部列出核查。）

## 4. 雷区补遗（本轮实烧/实防）

1. **rw 名单内 eulerA 捷径与 hop-wise 混用会撞「pattern not found」**：
   若用 `.1`（eulerA@#6 = eulerA@F）一步到位，后续 hop 名单里就必须**删掉**
   eulerA 条目（其 LHS 在中间帧，h 里已不存在）；要么全程 hop-wise，要么
   捷径到底。半混名单 rw 直接报错。
2. **多 hop rw 链的引理实参 = 目标侧帧实参**（w1 规则复核正确）：hop 方程
   `term@π(a) = term@a` 的 `a` 取转换**目标**帧；源帧恰为 π(a)。
   τ 链三跳参数：ikj@(#5 参数) → jik@(#3 参数) → ikj@F。
3. **同深度 case 叶文本雷同，批量 Edit 必须带唯一上下文**：两条 τ 叶 rw 名单
   仅缩进不同、与 σρ 叶 hop 名单大面积同文，replace_all 会误伤——先 grep 定位
   缩进差异再动手。
4. **组合置换注入不能凭单 hop 直觉外推**：2-hop ikj·jik 的 C 槽映射
   (pos3→4, pos4→**5**, pos5→**3**) 与 1-hop jik 不同（中间经 C135 中继）；
   必须逐 hop 按方程复合（本 DELIVERY §1 已列全部五种，后续车道照抄）。
5. patch 生成（§7.1-26 合规做法）：`git diff --no-index old/... new/...` 的
   头行路径会带目录前缀，正确姿势是生成后**重写头三行**为
   `diff --git a/lean/... b/lean/...` + 真实 blob 哈希 index 行 + `--- a/` `+++ b/`，
   再 `git apply --check` + 基线副本应用后 `cmp` 成品逐字节比对。

## 5. 产物清单

- `patch.diff`（+834/−0，apply-check PASS，byte-identical 验证过）
- `LocalAuto19.lean.final`（4183 行 = HEAD 3349 + 追加 834）
- `logs/compile1.out`（RC=0 / error 0 全量）、`logs/probe.out`（18 项 axioms 全量）
- 工作区 `/tmp/hextop-w2/`（base_head.lean、tail_wip.lean、probe.lean、
  make_patch.sh、applytest/ 验证残留）

## 6. 落库提示（编排者）

1. `git apply --check` 后应用；**一个落库一笔 commit**。
2. 闸：模块级 `lake build Kepler.Text.LocalAuto19`（或单文件 lean）+ 岛协议 +
   编排者亲跑 `#print axioms Kepler.Text.terminal_hex_taum_p19` 复核。
3. 对表：`docs/priority-queue.md` §1/§8——hex 塔顶全通（塔身 5T1 + 塔顶
   terminal_hex_taum_p19），LA19 剩余 sorry 为基线既有（:333 等，非本车道面）。
