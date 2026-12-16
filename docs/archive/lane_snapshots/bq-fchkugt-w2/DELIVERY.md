# Lane BQ — FCHKUGT W2（MXI kit 三件）交付报告

- 车道工作区：`/tmp/bq-fchkugt-w2/repo/lean`（APFS 克隆，基线 `becc223e`，零 git 操作）
- 目标文件：`Kepler/Text/PackingAuto18.lean`（唯一 tracked 改动）
- 收工：2026-10-23

## 1. 验收实测

- **构建**：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build
  Kepler.Text.PackingAuto18`，自然退出 **EXIT=0**，`0 error`，
  `Build completed successfully (8707 jobs)`（日志见 BUILD_LOG.txt）。
- **#print axioms 三件实测**（探针 `/tmp/bq_w2_axioms.lean`，`open Kepler.Text`）：

```
'Kepler.Text.MXI_NOT_IN_V' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_V_INTER_EXTREME' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_EXTREME_DIFF_V' depends on axioms: [propext, Classical.choice, Quot.sound]
```

  三件全部标准三，零 sorryAx。
- **bare sorry 计数**：收工前 20 行 → 收工后 17 行（恰为本次真证的 3 枚 sorry 桩行，
  其余 17 行全部原位未动）。
- **diff 统计**：`+90 / −3`（`git diff --stat`：`1 file changed, 90 insertions(+), 3 deletions(-)`）。
  删除行逐字节核验 = 恰好 3 行 `  sorry`（三桩各自的原位桩行），纯追加成立。
- **新增行禁词扫描**：90 行新增行 grep `sorry|admit|native_decide` = 0 命中
  （全文件余下命中均为既有文件头注记/在册债注记，一行未动）。
- **陈述冻结**：三条 theorem 陈述行逐字未改；`-- NEEDS:` 既有注释行原位保留。

## 2. 填证清单（按文件内顺序）

1. `MXI_NOT_IN_V`（原 :5392 桩，HOL leaf_cell.hl:2894-2948）——`cc_uh_exists` 取
   `barV V 3 (ccUh V ul)` + `truncateSimplex 2 (ccUh V ul) = ul`；`ccKe = 3` 经
   `unfold ccKe + by_contra + if_pos (lt_of_not_ge hcon)` 得 `√2 ≤ hl (ccUh V ul)`
   （照 MXI_BETWEEN 同款惯用法）；`MXI_IN_VORONOI_LIST` 供点给
   `dist ((ccUh V ul).getD 0 0) (mxi V (ccUh V ul)) = √2`；头点 ∈ V 走
   `BARV_SUBSET V 3 + SET_OF_LIST_CC_UH`；反证 = `Packing.dist_ge_two` 给
   `2 ≤ dist`，与 `√2 < 2`（`Real.sqrt_lt'`）矛盾。
2. `MCELL_V_INTER_EXTREME`（原 :5399 桩，HOL :2949-2976）——`ext q` 双向：
   ⊆ 侧 `Set.mem_of_mem_inter_left/right` 拆 inter 后四路 rcases，前三路
   `EL_CC_UH + list3_eq + BARV_SUBSET` 送 `setOfList ul`，第四路
   `MXI_NOT_IN_V` 反证；⊇ 侧 `Set.mem_inter` 装配（`hsubV hq` + 显示集成员，
   `list3_eq` 把 `setOfList ul` 归约成三元析取）。
3. `MCELL_EXTREME_DIFF_V`（原 :5407 桩，HOL :2977-3000）——`ext q` 双向：
   ⊆ 侧 `(Set.mem_sdiff q).mp` 拆差集，前三路 `hsubV hmem_i` 与 `q ∉ V` 矛盾
   （absurd），第四路 simp 收 singleton；⊇ 侧 `(Set.mem_sdiff q).mpr` 装配，
   右支即 `MXI_NOT_IN_V`。

零新增辅助引理（全部消费既有 kit：`MXI_IN_VORONOI_LIST:3884`、`EL_CC_UH:3220`、
`SET_OF_LIST_CC_UH:3323`、`BARV_SUBSET`（PA5:1469）、`list3_eq`（PA18:2430 private）、
`cc_uh_exists:1080`、`Packing.dist_ge_two`（Statement.lean）），零孪生新增。

## 3. 三分类清单

- **机械已填：3 / 3**（MXI_NOT_IN_V、MCELL_V_INTER_EXTREME、MCELL_EXTREME_DIFF_V）。
- **卡桥（显式前提槽）：0**。
- **疑似假陈述（→ SF 通道）：0**（与 HOL 逐字同义，scout §1.2 误植表复认）。

## 4. 给 W4（FUEIMOV_3）的接口注记

- **消费面就位**：FUEIMOV_3（HOL :3000-3103）剥 mxi 所需的两条集合论推论
  `MCELL_EXTREME_DIFF_V` / `MCELL_V_INTER_EXTREME` 已原位真证、陈述冻结逐字未改，
  W4 按名直引即可（同文件无 import 事项）。`MXI_NOT_IN_V` 亦可为 W4 的
  "mxi 不在 V" 直接复用（W4 若走 GBEWYFX+极点集记账，这两个件 + `CC_CELL_EXTREME_CARD`
  是 4→3 元集相等的全部原料）。
- **同文件可复用微观 kit（本次实跑验证）**：
  `have h3l : ul.length = 3 := hl'.1.1`（barV 长度 defeq）→
  `list3_eq ul h3l : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0]` →
  `hmem_i : ul.getD i 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]` →
  `BARV_SUBSET V 2 ul hl'.1 : setOfList ul ⊆ V`；
  显示集成员四路拆解照 CELL_NN:3527 的 `simp only [Set.mem_insert_iff,
  Set.mem_singleton_iff] at h` + `rcases … with rfl | rfl | rfl | h` 惯用法
  （rfl 方向 = 消 ext 变元，目标里留下 ccUh-getD 原子，再 `rw [f_i]` 转 ul 形）。
- **ccKe=3 的 hl 提取**：`unfold ccKe at h3; by_contra hcon;
  rw [if_pos (lt_of_not_ge hcon)] at h3; norm_num at h3`（MXI_BETWEEN:3393 逐字同款）。
- **本波实测雷区三条（W3/W4/W5 都会踩）**：
  1. `ccUh V ul` 与 `Classical.choose (cc_uh_exists V ul)` **kabstract 不匹配**
     （`rw [hbar.2.1]` 直接报 Did not find occurrence）——必须先显式 ascription：
     `have hbar : barV V 3 (ccUh V ul) := hbar0.1`、
     `have htr : truncateSimplex 2 (ccUh V ul) = ul := hbar0.2.1`（EL_CC_UH 同款）。
  2. `Real.sqrt_lt'` 收**显式** `(hy : 0 < y)`——`Real.sqrt_lt'.2` 点记法非法
     （Invalid projection on function）；用
     `(Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).2 (by norm_num : (2:ℝ) < 2 ^ 2)`。
  3. `Set.mem_inter_iff` 的 x/a/b 全显式——`.mp/.mpr` 点记法非法；用
     `Set.mem_of_mem_inter_left/right`（拆）与 `Set.mem_inter`（装）。
     `Set.mem_sdiff` 收显式点：`(Set.mem_sdiff q).mp/.mpr` 合法。
- **axiom 面**：本波三件标准三；其上游消费面（cc_uh_exists→NWVRFMF→cc_pe_exists 链）
  经本次 `#print axioms` 传递实测不含 sorryAx（三件的闭包覆盖该链）。
