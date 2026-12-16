# PA25 Lane U (pa25dihx) — MCELL2_DIHX_POS 纯装配收口 — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean`（单目标：MCELL2_DIHX_POS，O/pa25wim
留下的粘贴级处方）。Work copy: `/tmp/p4pE`（APFS 克隆；开工同步主仓 PA25，
基线 MD5 `74ee43d2fa8fe32008951e678fde590a` 核对一致；备份
`/tmp/origPA25_dihx.lean`）。

## 0. 结论摘要

- **闭合：MCELL2_DIHX_POS 已真证收口**（原 :2461，现 :2543），PA25 定理证明
  sorry **82 → 81**（def 桩 2 不变）。
- 证法一句话：非零测（`he` 茎边成员经 `BumpP4.RIJRIED`+`BumpP4.MCELL2` 反证）
  → `MCELL2_DIHX`(PA21，import 闭包内) 把 `dihX` 化归 `dihV` → `0 ≤ dihV`
  内联两行 arccos（PA19 不在闭包）→ `≠ 0` 支 = 本文件尾部
  `DIHV_EQ_0_PI_EQ_COPLANAR_ALT` 的论证 + PA21 已证
  `NOT_COPLANAR_EXTREME_MCELL2` 供 ¬Coplanar。
- **对 O 处方的两处修正（4 轮未收口的真因）**：
  1. **`DIHV_EQ_0_PI_EQ_COPLANAR_ALT` 位于文件尾(:8919)，:2461 处前向引用
     不可能**（Lean 同文件禁前向引用；O §5.4 处方把"本文件 :8830 已证"当可引
     件是致命误导）。解法：在其原位之前新增私件
     `p25_dihV_ne_zero_of_not_coplanar`（Ne 形，证明体逐字复制尾部 ALT 件；
     其全部原料 `collinear3_iff_smul`/`smul_vsub_vadd_mem_affineSpan_pair`/
     `azim_dihv_same`/`azim_eq_zero_iff`/`affGt_pair_iff`/`azim_dihv_compl`/
     `azim_lt_two_pi`/`coplanar_triple` 均为 Kepler.Geom/Mathlib 公开件，
     :2461 前可用）。这是**必要孪生**（文件序约束），后续可让尾部 ALT 件反向
     消费该私件去重（需编排者裁决，本轮未动——陈述冻结）。
  2. **O 处方第④步"手工重建共面⇒零测"整段不需要**：PA21 的
     `NOT_COPLANAR_EXTREME_MCELL2`(PA21:7150，B2 波已证、公开、在 PA25
     import 闭包内) 直接给出
     `¬Coplanar {elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3}`——
     处方里 `p25m_list4_eq`/`SetLike.le_def.mp`/`p25_affGe_subset_affineSpan`
     那一整套 hdV/getD/affGe 换形工程坑全部绕开（O §5.3 的雷区清单即卡在此路）。
- 本 lane 交付：+102/−14 行（删 13 条原位 NEEDS 注释 + 1 条目标 sorry；
  新增行禁词 sorry/admit/native_decide = 0）。

## 1. 填证清单

1. `p25_dihV_ne_zero_of_not_coplanar`（新私件，:2465）——¬Coplanar 四点组 ⇒
   dihV ≠ 0；azim<π 支走 azim_dihv_same+azim_eq_zero_iff+affGt_pair_iff 归
   affineSpan 三点面，azim≥π 支走 azim_dihv_compl 与 azim_lt_two_pi 夹逼。
2. `MCELL2_DIHX_POS`（:2543，目标件）——subst hX 后三步装配：
   RIJRIED 反证非零测 → MCELL2_DIHX 化归 → lt_of_le_of_ne（下界 arccos 内联 +
   Ne 非零支）。注：本 toolchain `lt_of_le_of_ne` 的 Ne 参形状是 `0 ≠ D`
   （a ≠ b 型），私件结论需 `.symm`。

## 2. 剩余 sorry

| 口径 | 填前 | 填后 |
|---|---|---|
| 定理证明体裸 sorry | 82 | 81 |
| `:= sorry` def 桩 | 2 | 2 |

## 3. 三分类统计（本 lane 目标域）

- 机械未填 0；卡桥或外部锚 0（本目标全部收口）；疑似假陈述 0。
- 原位注记指认的"下一枚" `MCELL3_DIHX_POS`（:2700 区域）**不属纯装配**，维持
  卡点：其化归件 `MCELL3_DIHX` 全树不存在（PA21/PA18 无对应桥，本轮 grep 复核）
  且共面支需 `MCELL3_SUBSET_AFF_GE` 类引理侦察——按任务书"无则收工"未动。

## 4. 验证记录

- 迭代自查：`lake env lean Kepler/Text/PackingAuto25.lean`——3 轮
  （iter1 发现前向引用错误；iter2 发现 `lt_of_le_of_ne` Ne 方向；iter3
  EXIT=0 error=0，/tmp/p25_dihx_iter3.log）。
  ⚠ grep 教训复训：本轮首错是新格式
  `error(lean.unknownIdentifier):`，`(^|[ :])error:` 双格式 grep 抓不到——
  迭代自查一律加 `grep -cE "error"` 兜底（§5.3 CF-4b 条已录，本轮再实证）。
- 终查（闸门同款）：`source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto25`，锁内自然退出 **EXIT=0，
  `Build completed successfully (8711 jobs)`，error=0**
  （/tmp/p25_dihx_final_build.log）。MCELL2_DIHX_POS(:2543) 与新私件(:2465)
  均无 `declaration uses 'sorry'` 警告。
- `diff orig work`：删行 14 = 13 纯注释 + 1 目标 sorry（非注释删行仅
  `  sorry` 一条，机检确认）；新增 102 行禁词 0。
- 交付副本 = 工作文件，MD5 `61cc793ee13ccb3e2cf2c1bf131ab4fe`（MD5SUMS）。

## 5. 给下一波的上下文笔记

1. **MCELL3_DIHX_POS**：唯一缺口 = `MCELL3_DIHX`（dihX→dihV 化归，PA21 无桥，
   需移植 Tskajxy 对应件或 cellParams 路线）。化归一旦落地，positivity 装配
   完全照本波 MCELL2_DIHX_POS 模板（RIJRIED + 内联 arccos + 共面支经
   NOT_COPLANAR_EXTREME_MCELL3 类引理——若 PA21 届时有 mcell3 版）。
2. **`NOT_COPLANAR_EXTREME_MCELL2`(PA21) 是 mcell2 系 positivity/lower-bound
   类件的万能非共面前提**，凡见"需 ¬Coplanar {el0,el1,mxi,ω3}"直接引，勿再
   从 MCELL2_SUBSET_AFF_GE 重建。
3. **PA25 文件内引用纪律**：:2461 段（MCELL 系）引用尾部 backfill 段(:8900+)
   的任何件都是前向引用——写处方时必须核"被引件行号 < 使用点行号"或出自
   import 闭包。O 的 §5.4 处方即折在此。
4. 孪生账：`p25_dihV_ne_zero_of_not_coplanar`(:2465) ≡ 尾部
   `DIHV_EQ_0_PI_EQ_COPLANAR_ALT`(:8996 现) 的 Ne 形复制（文件序强制）。
   去重方案：ALT 改写为 `fun h => p25_dihV_ne_zero_of_not_coplanar … h` 形
   （陈述冻结需走 SF 豁免，未动）。
