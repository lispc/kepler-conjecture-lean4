# DELIVERY — lkgr-w1asm-w1（LKGRQUI_p27 忠实装配收口）

- 车道：lkgr-w1asm-w1 ｜ 基线：主仓 HEAD `39d4452d`（续150 axaudit 后）。
- 硬约束：主仓 tracked 零改动（全程只读 + /tmp 副本施工）；禁 lake（用
  `lean -o` 私建 olean）；无 sorry/admit/native_decide/open Classical 新增；
  探针前 `ps aux | grep 'bin/lean '` 让其他车道（两枚他车道探针收尾后才发）。

## 0. 判定（一句话）

忠实装配**已成功落进 LA27 副本并全文件编译 EXIT=0**（sorry 警告 8→7，恰消
根位）；但根 axiom 面 = `[propext, sorryAx, Classical.choice, Quot.sound]`
——**本仓现况不可闭至标准三**，sorryAx 有两条精确具名链（引擎侧 EJRCFJD +
pmPlaneCrowding；witness 侧 LA24 case bank），装配体本身零 sorry，两链闭后
根**自动**升标准三、无需返工。

## 1. 考古结论（源件在哪、形差、装配是不是一行 exact）

1. **忠实装配源件 = 编排者自备 kit**：
   `$S/c4kit-orch-w1/kit-c4-lkgrqui.diff`（2026-10-29 02:12，+73/−5，仅
   LA27；体 = lkgrqui-engine-w1 `drafts/E4_LKGRQUI.lean` :58-112 real-form
   逐字），落库指引在 `la35stack-runbook-w1/LA35-STACK-RUNBOOK.md` §2「C4」
   段（含闸命令、commit 种子、核验口径）。**任务书猜测的 w1asm-w1 草案
   `drafts/LkgrquiAqiclxaFunouyh.lean` 不是落仓件**：该草案含自体 sorry
   占位 `half_slice_isScs_w1asm` 与三处形状错配（把 `isScsSliceV39` 当
   `d'/d''/mkj` 显参解构等），从未编译；其真实价值是路线图（与 c4kit 同构）。
   其唯一前置缺口 `half_slice_isScs_w1asm` 已由 LA35 六层 row1
   （lkgrqui-ffbf-w2）以 `SCS_HALF_SLICE_IS_A_SCS_p35` 闭死并落仓。
2. **与根陈述形差 = 零**：SF-68 修正后的根签名（LA27:893-895）已是忠实形
   三前提（`isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q`），
   与引擎件签名逐型吻合（`QKNVMLB1/3_p35` 均吃同一捆绑 `isScsSliceV39`）。
   装配 = 纯体替换（+1 import +2 helper），**不是**一次 `exact`（根的
   `∀ d' d'' mkj` 尾参在 `isScsSliceV39` 里实为 `s'.d / s''.d / s'.J 0
   (s'.k-1)` 的 let 形，须先解构捆绑再双实例化），但全部是机械装配、零新数学。
3. **引擎四件现况（fresh 实测，非台账旧账）**：`SCS_HALF_SLICE_IS_A_SCS_p35`、
   `SCS_SLICE_SYM_p35`、`QKNVMLB3_p35`（壳；LE4/Eq4 两叶六层 row6 已闭）
   全标准三；唯 `QKNVMLB1_p35` sorryAx（其 k>4 支经 `QKNVMLB1_LE4F_p35`）。
   台账 :414–420 七行旧账（QKNVMLB 组 2/7 sorryAx）与 axaudit 勘误行均已被
   本次 fresh 探针再核：现仅 `QKNVMLB1_p35`、`QKNVMLB1_LE4F_p35` 两名
   sorryAx（axaudit 口径正确；勘误行写「源 = QKNVMLB3_LE4/Eq4」系笔误，
   实测该两名标准三）。

## 2. 执行（装配形）

kit 对 LA27 上下文零漂移（LA27 自 10-28 mtime 未动；尾行无尾换行与 kit 旧侧
一致），逐字落进副本：

1. `import Kepler.Text.LocalAuto35`（LocalAuto24 后、Mathlib 前；无环复核：
   LA35 传递闭包不含 LA27——本车道独立 BFS 48 模块 + c4kit DELIVERY BFS 57
   模块双证；LA35 是叶模块，无 olean 错配面）。
2. helper 两件置于根 docstring 前：`mm_BBs_taustar_p27`（MMs 成员拆
   BBs+负 taustar）、`scsDiag_symm_p27`（对角对称）。
3. 根体 `sorry` + 3 行 DISCHARGES 注 → 真体（E4 装配：E1 双半片 isScs +
   SLICE_IS_UNADORNED 双无饰 + QKNVMLB1 双 BBs 迁移 + QKNVMLB3 taustar
   超加性 + SGTRNAF 双支 witness）。

**olean 防雷（本车道关键操作）**：主 build 的 `LocalAuto35.olean`
（10-31 17:29）**旧于源**（10-31 22:37，EV28 `dfd80a4a` 给 EJRCFJD_p35 加
hEE2 前提后未重建 olean）→ 先 `lean -o` 私建 fresh olean（EXIT=0）再编探针，
`LEAN_PATH=/tmp/lane_lkgr:<主build>` 私目录优先。**落地闸前编排者须先重建
LA35，否则闸机取旧账。**

## 3. 验收

| 项 | 结果 |
|---|---|
| 全文件编译 | **EXIT=0，0 error**（probe.log；含 38MB LA35 olean 加载 ≈1.5 min） |
| sorry 警告 | **8→7**（恰消根位；余 7 = 仓 :303/:321/:483/:515/:532/:869/:880 位移至 :304/:322/:484/:516/:533/:870/:881） |
| 根 `#print axioms` | `[propext, sorryAx, Classical.choice, Quot.sound]`——**非标准三，如实报不可闭** |
| helper 面 | `mm_BBs_taustar_p27` 标准三；`scsDiag_symm_p27` 零公理（与 runbook §2 核验口径一致） |
| 陈述零改动 | ✓ diff 审查：删行仅旧 docstring 1 + sorry 1 + 注 3；根陈述三行逐字未动（la27.diff，numstat +73/−5 与 kit 完全一致） |
| LA27 模块 sorry 计数 | 8 → **7**（净 −1，即本根） |

## 4. 不可闭定尺（sorryAx 精确归因，全 fresh 实测）

- **链 A（引擎侧，k>4 支）**：`LKGRQUI_p27` → `QKNVMLB1_p35`（sorryAx）
  → `QKNVMLB1_LE4F_p35`（sorryAx）→ 物理根两处：
  - `EJRCFJD_p35` 自体 sorry **LA35:9910**（EV28 后签名带 hEE2；ejrcfjd 线
    中间链 W0–W4b 已闭、唯根未闭，10-31 tip `/tmp/LA35_stack31u.lean` 线
    暂停待裁，根阻塞定尺 1,000–2,000 行。台账勘误行「EJRCFJD 链已闭待落仓」
    若指根本体则与实测不符——根仍在仓。）
  - `pmPlaneCrowding_p35` 自体 sorry **LA35:7583**（经 `TECOXBMv2_p35`
    sorryAx 传递；planemiss 线残支 (a)/(b)/(c)，runbook row7 续记 ≈500–700
    行）。
  - LA35 现仅此两处物理 sorry（cardff-land `0e3444a` 后 4→2；CARD_FF 双根
    已闭标准三——本次 AxCheck 佐证）。
- **链 B（witness 侧）**：`LKGRQUI_p27` → `SGTRNAF_p27`（sorryAx；本体
  LA27:568 真证构造）→ LA24 case bank 四件 `XWITCCN_CASE_3/4/5/6_IS_SCS_p24`
  **全部 sorryAx**（probe_la24case.log 实测；物理 sorry 例 LA24:1132/1167/
  1200/1391）。
- **已净件（排除出污染源）**：`SLICE_IS_UNADORNED_p27`（台账 SF-68 支路判定
  复核成立）、`SCS_HALF_SLICE_IS_A_SCS_p35`、`SCS_SLICE_SYM_p35`、
  `QKNVMLB3_p35`、`QKNVMLB1_EQ4F_p35`、`QKNVMLB3_LE4/Eq4_p35` 全标准三。
- **闭路**：链 A 两根闭（EJRCFJD W4 终装 + pmPlaneCrowding planemiss 残支）
  ⟹ QKNVMLB1/LE4F/TECOXBMv2/F_PRIME 族自动升标准三；链 B = LA24 case bank
  灌证（UXCKFPE k=3..6，独立在册真数学）。**两链全闭 ⟹ 本根自动标准三**
  （装配体零 sorry，不随根返工）。

## 5. 落地指引（编排者代为入仓）

```bash
git apply $S/c4kit-orch-w1/kit-c4-lkgrqui.diff   # 与本快照 LA27.new.lean 等价（la27.diff 即复验 diff）
cd lean && lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto27.lean LKGRQUI_p27 ; cd ..
```
- **硬序**：先重建 LA35（主 olean 落后源，见 §2 防雷）再闸。
- 闸为普通闸，rule 5 白名单放行 sorryAx（面 = §4 两链，写进 commit）。
- commit 种子：`LKGRQUI C4 落库: LA27:893 LKGRQUI_p27 真体装配 (c4kit E4
  real-form 复验 EXIT=0 @39d4452d; +import LA35 无环双证; 两 helper 标准三/
  零公理; 陈述零触碰 +73/−5) — axiom 面 = sorryAx 经 {EJRCFJD_p35:9910,
  pmPlaneCrowding_p35:7583 (经 QKNVMLB1_LE4F/TECOXBMv2), LA24 case bank ×4
  (经 SGTRNAF)}; 两链闭后自动标准三; M0 −0; 解锁 slice-wiring LA18×5/LA29/
  LA32×3/LA33×6 兑现通路`。
- M0 −0（LA27:151 非在册行）；价值 = 引擎入树 + 14 行 slice 兑现前置。
- **台账修注建议**：`docs/axiom-ledger.md` :412 `LKGRQUI_p27` 行更新为
  「装配已做（c4kit，本车道 39d4452d 复验 EXIT=0），面 = sorryAx 经 §4 两链；
  落地 = runbook §2 C4」；:420 勘误行「源 = QKNVMLB3_LE4/Eq4」改「源 =
  QKNVMLB1_LE4F（其面经 EJRCFJD/pmPlaneCrowding）」；LA1:1689–1692 注记可
  标「装配稿已由 c4kit 兑现，LA27 根落库即真体」。

## 6. 交付清单

| 文件 | 内容 |
|---|---|
| `LA27.new.lean` | 装配后 LA27 全文件（898 行；与 kit apply 结果逐字等价） |
| `probe.log` | 主探针 pty 全日志（EXIT=0；8 名 #print axioms + 7 sorry 警告） |
| `axioms.log` | 三源 axiom 面汇总（主探针 8 名 + LA35 AxCheck 22 名 + LA24 case bank 4 名） |
| `la27.diff` | 对仓 diff（陈述零改动证据，+73/−5） |
| `la35build.log` | fresh `LocalAuto35.olean` 私建日志（EXIT=0；防 stale-olean 雷） |
| `la24case.log` | LA24 case bank 四件面探针（EXIT=0） |
| `DELIVERY.md` | 本文件 |

工作稿（含探针原文件）在 `/tmp/lane_lkgr/`（probe_LA27_c4.lean =
LA27.new.lean + `end Kepler.Text` + 探针尾）。

## 7. 预算自报（2×）

- 调用：≈25/110 → 2× ≈50。
- 墙钟：≈40 min/2h → 2× ≈80 min。
（大头 = LA35 fresh olean 私建 ≈1.5 min + 主探针 ≈1.5 min + 考古 8 目录读档。）

## 8. 并发观察（编排者必读，2026-11-01 08:22）

本车道收尾时实测主仓工作树出现 `M lean/Kepler/Text/LocalAuto35.lean`
（+17,531/−532，mtime 08:22）——**非本车道**（本车道全程只读该文件；
`git show HEAD` vs 车道副本 `cmp` 逐字一致、LA27 零触碰，双 cmp 取证）。
改动形态 = EJRCFJD 大栈（stack31u 系）正在由并发车道**落仓进行时**，即台账
勘误行「EJRCFJD 链已闭待落仓」的兑现现场。推论：

1. 本 DELIVERY 的全部 axiom 面 = **HEAD `39d4452d` 语义**（基线副本 cmp
   取证），不受该落地影响；若该落地闭了 EJRCFJD 根，§4 链 A 的 EJRCFJD 支
   自动消失，根面进一步收敛——`#print axioms` 随新 olean 自动真化，装配体
   无需任何返工。
2. 落地指引 §5 硬序更新：**等并发 LA35 落地提交完成后**再跑 C4（不同文件
   零冲突，但闸必须在新 LA35 build 之后，取新账）。
