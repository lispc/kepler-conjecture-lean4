# DELIVERY — la2027-w2prep（LA20-27 波 2 孪生探测 + 落库 kit）

- 车道：la2027-w2prep ｜ 基线：主仓 `aacaf3e5`（2026-10-28）｜
  git status 全程仅 A2 untracked glue 一枚，**主仓 tracked 零改动**
- 探测纪律：**零 lake 子命令**（新铁律）——LEAN_PATH 直调 lean
  （`/tmp/leanpath.txt` + v4.32.2 工具链二进制，nice -n 19，/tmp 三枚单
  文件探针，零构建零锁零写盘）；禁 worktree / 禁 symlink .lake /
  禁触碰 lean/.lake
- 探针：3 枚全 exit 0 零 error——52 个 axiom 面 + 5 个 kit-check；
  原文与输出全部归档

## 每 kit 状态（w1asm-w2 六段规格）

| kit | 件 | 状态 | 公理面（探针原文） |
|---|---|---|---|
| kit1 | `EAPGLE_p27`（+ZITHLQN 总装） | **胶合已验**（/tmp 两形）/ 总装 NEEDS-WINDOW / **闸受 case bank 牵制** | glue 假设形 SORRYAX（唯链=AYQJTMD→case bank）；八 CASE 输入全标准三 |
| kit2 | `XWITCCN_CASE_4_IS_SCS_p24` | NEEDS-WINDOW（链况全图已探） | 四 case 全自体叶 SORRYAX；总装 UXCKFPE_p24 SORRYAX |
| kit3 | `XWITCCN_CASE_5_IS_SCS_p24` | NEEDS-WINDOW（kit2 镜像） | 同上 |
| kit4 | `XWITCCN_CASE_6_IS_SCS_p24` | NEEDS-WINDOW（kit2 镜像） | 同上 |
| kit5 | `XWITCCN_CASE_3_IS_SCS_p24` | NEEDS-WINDOW（最重，八件链全 sorried） | 同上；FINITE_J1_TS/tri_sy_explicit 验净可复用 |
| kit6 | `AQICLXA`（W2*） | **装配已验 CLEAN（SLICE 假设形）/ NEEDS-SLICE** | check 形 `[propext, Classical.choice, Quot.sound]`；real 形唯链=SLICE 自体 |
| kit7 | `FZIOTEF`（W2*） | **装配已验 CLEAN（SLICE 假设形）/ NEEDS-SLICE** | 同上 |

NEEDS-WINDOW 件的诚实口径：M 级本体无 /tmp 预验（体 = 编译窗施工输出），
kit 交付 = 链图（逐件 statement:sorry 锚）、施工顺序、闸面、commit 草案；
探针已排除「隐藏净件」——链上 sorried 件全数点名。

## 核心判词（对 scout 的翻案/确证）

1. **翻案①**：scout「EAPGLE 只差 ZITHLQN 总装、可与 CASE 链并行过闸」不
   完整——`AYQJTMD_p27` 探针 SORRYAX（链 SGTRNAF→UXCKFPE2→UXCKFPE_p24→
   case bank 四 sorry），glue 假设形 kit-check 实证剩余 taint 唯根是
   AYQJTMD 链。EAPGLE 闸 = case bank + 总装**双前置**。
2. **翻案②**：CASE_4/5/6 的通用 `HDPLYGY` 极小化器（HOL HDPLYGY.hl:1831）
   树内不存在（探针 + rg 双证）——三 kit 各增一件移植前置。
3. **确证**：scout 称「已证」的 LA25 八 CASE、FINITE_J1_TS_p24、
   tri_sy_explicit_p24、LA12 半箭头四件、FZIOTEF_TRANS/UNION、
   SCS_3M1/5M1/4M2_IS_SCS——按「已证一律待验」纪律逐条直探，全部属实且
   标准三；`s_init_scs_p27` 净性由推断升级为直证（且≠波 1 的
   `s_init_list_alt_p23`，同族异件防混淆）。
4. 沿革：scout「funlist 已证✓」翻案已在 twinprobe-w1(:89)/w1asm-w2 落档，
   波 2 无新增同型事件。

## 波 2 直源账

- 波 1 落地后基线 **10**；波 2 主清单全落 **−5**（EAPGLE −1、CASE_3/4/5/6
  各 −1）→ **5**；波 2* 条件位（QKNVMLB 落地）另 **−2** → **3**。
- 红利：case bank 四件落地即 UXCKFPE_p24/UXCKFPE2_p27/SGTRNAF_p27/
  AYQJTMD_p27/XWNHLMD 链自愈，`LocalConcl.XWITCCN2/AYQJTMD_discharged`
  真化；AQICLXA/FZIOTEF 落地即 OEHDBEN 六支去其二。

## 对波 1 的依赖

**零硬依赖**（五件主清单不消费波 1 四件）；case bank 落地反向净化波 1
记录的 BKOSSGE_p16 taint 的 XWNHLMD 支路。

## 交付文件

- `W2-PLAN.md`（成员清单/判词/顺序/直源账/翻案/未决）
- `kits/kit1-eapgle.md` … `kits/kit7-fziotef.md`（七件，六段规格）
- `kits/probeA_casebank_eapgle.lean|out`、`probeB_zithlqn.lean|out`、
  `probeC_w2star_assembly.lean|out`（探针原文+输出）
- `w2probe-ledger.tsv`（60 行波 2 探针台账，twinprobe 格式续档）
- `DELIVERY.md`（本文件）/ `PROGRESS.md`

## 给编排者的一句话

波 2 五件全数备好即插即用接口：两件 W2* 装配体已端到端验净（等 QKNVMLB 波
当日收割），CASE 四件的支撑链全图探明（唯二真缺口 = HDPLYGY 通用件移植 +
LA23 torsor 件），EAPGLE 胶合已验但**闸必须排 case bank 之后**（翻案①）；
建议窗口顺序 CASE_4 模板 → 5/6 镜像 → CASE_3 → ZITHLQN 总装 + EAPGLE →
（条件）SLICE 对收割，全落 −5（+条件 −2）。
