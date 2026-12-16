# Pool B W5 lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean`（池 B W5：MCELL_IN_WEDGE + CC_CELL_SUBSET_WEDGE 双闭合）。
Work copy: `/tmp/p4pE`（APFS 克隆）。
**基线（重定）**：任务开工时基线 = 34ea6b29 版 PA25（MD5 `61cc793ee13ccb3e2cf2c1bf131ab4fe`，
备份 `/tmp/origPA25_w5.lean`）；施工中途主仓 HEAD 推进到 `290afd48`（SF-50
CFFONNL 前提复 HOL 原序，PA25 侧 MCELL4_LEAF_S_LEAF 涟漪 +60/−22）。
因两目标区块（:2398/:3758）在 SF-50 涟漪区（:2927-3033）之外，用 `diff3 -m`
三方合并把交付文件**重定基线到 290afd48**（合并零冲突），并把克隆 PA18 同步到
主仓 HEAD（md5 `6cc084c415251333ffdae398b95c2ce5` 两侧一致）做诚实终验。
交付文件 MD5 `666389dd42ae7085621f415b91637074`（对照 290afd48 基线 +323/−14）。

## 0. 结论摘要

- **W5 全闭合（超预算交付）**：MCELL_IN_WEDGE + CC_CELL_SUBSET_WEDGE 双双原位真证，
  池 B 链（W1-W4 kit → WEDGE_COMPLEMENT → MCELL_IN_WEDGE → CC_CELL_SUBSET_WEDGE）
  PA25 侧全部落账。下游 K4_CC_WI_ALT/K4_CC_WIM/K3_CC_WI_ALT/K3_CC_WIM_ALT
  四枚从"池B∧池A"降为只欠池 A 侧债。
- 文件 sorry 面：**95 → 93**（对照 290afd48 基线；两枚目标件原位 sorry 替换，
  新增行零 sorry/admit/native_decide）。
- 终验：闸门同款 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto25` **自然退出 EXIT=0、0 error、
  Build completed successfully (8714 jobs)**，日志 `/tmp/w5_finalbuild3.log`。
  （第一轮终验 8711 jobs 亦绿，随后因 SF-50 入仓重定基线复验。）env-lean
  迭代自查全程双格式 grep，11 轮迭代收敛。

## 1. 填证清单（按文件内顺序）

### 原位填证（陈述冻结未动；删除行 = 恰 2 行 bare `  sorry` + 12 行 NEEDS 纯注释）

| 定理 | HOL | 证法摘要 |
|---|---|---|
| `MCELL_IN_WEDGE`（:2462 起） | OXLZLEZ3.hl:1231-1408 | MCELL_AVOID_LEAVES 取 v；反证 hncv（v 共线 ⇒ 落 f 0 半平面，避点矛盾）；顶片二择：v ∈ wedge(f(n-1),f 0) 时以 n-1 为证（PRE n 归一 + 周期 f n = f 0），否则 WEDGE_COMPLEMENT 给 v ∈ wedgeGe(f 0, f(n-1)) ⇒ azim(f 0) v > 0（azim_eq_zero_iff_alt 反证）；num_MAX 用 `Finset.Ico 0 n` 的 filter + `Finset.max'`（h0mem/le_max'）取极径角 m；两个 AZIM_BASE_SHIFT_LE 差等式拼 azim 链：0 < azim(f m) v（shift1+azim_self）、azim(f m) v < azim(f m)(f(m+1))（w0-序单调给 h6'，shiftO+hvSle+hne 差分正性）；AZIM_ZERO_SHIFT 前向引用内联 2 行（azim_eq_azim_iff.trans azim_eq_zero_iff_alt.symm）+ p25w5_azim_sym2 + azim_eq_zero_iff 收口 hne；最后 `key`（v 落开楔）喂 BDXKHTW 拖全 X 进闭楔，azim≠0 由 LEAF_RANK_AZIM_NZ |
| `CC_CELL_SUBSET_WEDGE`（:3952 起） | OXLZLEZ3.hl:2998-3101 | j→j%n 归一（p25_f_mod + (j+1)/(j+n-1) 的 mod 配对，feq_of_mod 辅助）；he 的二择 hswap（{u0,u1}={elV ul 0,elV ul 1} 四支含两退化支，退化支从 he 直接提取等式打 h01）；共享 core：MCELL_IN_WEDGE 套在 ccCell V [b,b',f i] 上（茎边 {b,b'}∈edgeX 由 STEM_EDGEX+EL_CC_UH+hbset 桥接），U2_IN_CC_CELL+EL_CC_UH.2.2 给 f i ∈ ccCell，S_LEAF_IN_WEDGE_GE 二择叶点落边界：正支 i=i'（mod_eq_of_lt+subst 平凡）取左并集支；负支 i%(n)=(i'+1)%(n) 分 i=i'+1/i'=n-1 两支归 MOD 记账（feq_of_mod）取右并集支；b,b' 两取向分别用 s_leaf_leaf 叶与 ZASUVOR 交换叶（Set.pair_comm 收 hbset） |

### 追加私件（MCELL_IN_WEDGE 前，4 件全自证零债）

| 私件 | 来源 | 备注 |
|---|---|---|
| `p25w5_toFinset3` | PA18 `pa18_toFinset3` 带前缀副本 | PA18 原件 private 且在同文件远端，前向引用不可能（AF 先例）；原件 canonical 保留 |
| `p25w5_collinear3_line_affGe` | PA18 `pa18_collinear3_line_affGe` 带前缀副本 | 线⊆半平面（Affsign 组合记账）；依赖 ne₁₂/₁₃/₂₃_of_not_collinear（Mathlib 公开）+ collinear3_iff_smul（Geom 公开） |
| `p25w5_affGt_le_affGe` | 新（本波） | affGt s t ⊆ affGe s t，符号函数 le_of_lt 换向 5 行 |
| `p25w5_azim_sym2` | 新（本波，=HOL AZIM_EQ_0_SYM2） | azim=0 在末两参换位下不变，azim_compl 双向 if_pos；PA18 的 pa18_azim_sym2_ne 在 AB 波文件尾且克隆不可见，故本地重推 |

## 2. 剩余 sorry

- PA25 文件：**95 → 93**（对照 290afd48 基线；两目标件闭合，其余原位未动）。
- 定理证明 sorry 与 def 桩口径：本轮无 def 桩新增；消费两笔**已在树账本**的债：
  BDXKHTW（PA18，W4，卡池A SF-50 后续）与其传递。
- 附带发现：主仓 HEAD 已推进到 `290afd48`（SF-50 入仓，CFFONNL 前提复 HOL 原序、
  删 pa18_ccCell_swap）——**W4（BDXKHTW）的唯一剩余阻塞（池A SF-50）已清除**，
  下一波可按 AB/AF 两波 DELIVERY §5 的接线图直接攻 BDXKHTW。

## 3. 禁区合规自证（机检）

对照基线 /tmp/mainPA25_now.lean（290afd48 版，`/tmp/w5_final.diff`）：
- **删除行 = 恰 14 行**：2 行 bare `  sorry`（两目标件原位）+ 12 行 NEEDS 复评纯注释。
  零结构性删除；两定理陈述行逐字未动。
- **新增行禁词机检**：`diff | grep '^>' | grep -inE "sorry|admit|native_decide"` → 0 命中
  （323 新增行）。
- **hunk 清单**（diff -U0）：两块——MCELL_IN_WEDGE 原位（:2462 区）与
  CC_CELL_SUBSET_WEDGE 原位（:3952 区），全在禁区外；SF-50 涟漪区
  （MCELL4_LEAF_S_LEAF :2927-3033）逐字节未动（`diff3` 合并自 main_now）。
- **PackingAuto18.lean lane 侧未触碰**；克隆内其内容仅按"对主仓 md5 一致"纪律
  同步到主仓 HEAD（见基线段），非本 lane 编辑。

## 4. 三分类统计

- 机械未填：0（W5 两目标全闭合）。
- 卡具名桥/外部锚：0（本波目标面）；下游 K3/K4 四枚仍欠池 A 侧链
  （SF-50 已落地，剩 CFFONNL 消费链验证 + 池 C MCELL4_FULL_WEDGE + 池 D FUEIMOV_4）。
- 疑似假陈述：0。

## 5. 给下一波的上下文笔记

1. **W4（BDXKHTW）现在完全就绪**：SF-50 已把 CFFONNL 修复落地（PA18:290afd48），
   AB DELIVERY §5.2 + AF DELIVERY §5.1 的接线图（反证 + PREP 四件套 +
   interpret 两行 + cc 二择）可直接施工。BDXKHTW 落地后，本波两件的
   axiom 面自动从 sorryAx（经 BDXKHTW 一跳）升标准三。
2. **克隆/主仓漂移教训**：长施工期内主仓会推进（本波 SF-50 半路入仓）——
   收工前必须 `git log <baseline>..HEAD -- <lane文件>` 复查；区块不重叠时
   `diff3 -m` 三方合并零成本重定基线；PA18 侧依赖变更（CFFONNL 新陈述）会让
   旧克隆 build 假红，需同步克隆 PA18 再复验。
3. **MCELL_IN_WEDGE 的 azim 链配方**（后续 azim 排序族可复用）：
   AZIM_BASE_SHIFT_LE 是**差等式** `azim b1 w2 − azim b1 w1 = azim b2 w2 − azim b2 w1`
   （非单向不等式）；两个 w0-序单调差分 + 一个 ≠ 即收口；linarith 不咬
   Ne-原子——把"差 > 0"单独 `have`（by_contra + le_of_not_gt + le_antisymm 打 Ne）。
4. **refine 匿名构造器不开 setOf 目标**（wedge/wedgeGe 成员目标）：本波两次实锤
   （`exact ⟨hncv, hv1, hv2⟩` 报 Exists.intro 期望 ℕ）——先 `have hwmem : <展开的
   And>` 再 exact（单次 defeq 转换）；obtain/rcases 反方向则无碍。
5. **Finset.max' 本版 API**：`Finset.le_max' (s) (x) (H2 : x ∈ s) : x ≤ s.max' ⟨x, H2⟩`
   三参；`max' s H` 的 H 走 proof irrelevance，但**不要把 max' 项 `have` 成不透明
   局部**再与 le_max' 对接（elaborator 不展开 have-体）——把 max' 项内联进
   ∃-statement 一次成型。
6. **rw 的 add_mod 级联双改陷阱**：`rw [Nat.add_mod, Nat.add_mod]` 第二发会命中
   第一发改写刚产生的 `(a % n + b % n) % n` 外壳（自嵌套）——两侧各自的
   mod 归一要么分两行 `rw ... at`，要么改用更细引理（本波 case-α 直接
   mod_eq_of_lt + subst 归零，case-β 用 hsum 显式整式改写）。
7. **PA25 下游地图刷新**：CC_CELL_SUBSET_WEDGE 闭合后，`WEDGE_UNIQUE_CC_CELL`
   （NEEDS 注三重债）的第一债 MCELL_IN_WEDGE 已清，剩 MCELL4_FULL_WEDGE（池C）+
   FUEIMOV_4（池D）+ CFFONNL 消费链；`LEAF_RANK_BIJ`（:2646 区）消费
   MCELL_IN_WEDGE + MCELL_WEDGE_UNIQUE，后者仍 sorry（卡同族楔唯一性）。
