# DELIVERY — jet3-g0-w1（Gate-0 判定 pilot：C1 供给器紧度 + certified 包络回灌 B&B + P2 Lean 探针）
2026-11-17。工作区 /tmp/jet3-g0-w1；快照本目录；主仓 tracked 零改动
（`git status` 0 行，patch.diff 交付）。

## 0. 三行结论
1. **修复了一个 landed 缺陷并重开紧度**：`exprs.dihXf_t` 置换 dihY 原子的
   radicand floor 用错 x1 盒（未随 D_PERMS/S_PERMS 置换），非对称盒上
   产生**倒置 rad 区间**，thin 路径（fC/gC/HC/vertex）全污染——这就是
   certtm2-emitter-w1 certOk=0/188 的一大半根因。修复后 thin f(c) 宽
   1.4e-17（=float），certOk 从 0/188 → **132/188（70%，≥100 验收线 ✓）**。
2. **P2 decide 位点全通**：p3#29（最松闭合 T2 叶）83 行数据模块，岛协议
   直编 RC=0 / **3.89 s / 0.87 GB / axioms=[propext]**（零 sorry）——
   "内核 decide/叶 ≤3 min" 行 GO；farm import 探针二通。
3. **P1 叶数主判据 NO-GO（外推口径，未收敛实测）**：certified B&B 宽前沿
   每节点 60–120 s（50+ min 未满 100 节点，进度日志为证），收敛需数百
   CPU·h/件；叶数外推 p1/p2/p3 ≈ 440–1700 / 300–1150 / 250–950
   （≈3–30× HOL）→ **s* ≈ 35–80 ≫ 30**。建议：exprs 修复先落；Jet3 主线
   关门，43 条债走角点表路线（CORNER-TABLE）或用户明批的 Jet3-lite 复验。

## 1. 交付物索引（本目录）
- `P0_RHO1.tsv`→`out/p0_p{1,2,3}_RHO1.tsv`（188 叶逐分量 ρ1/TM 余项占比）
- `P0_LEAF.tsv`→`out/p0_p{1,2,3}_LEAF.tsv`（逐叶 certOk 判定：132/188）
- `P1_VERDICT.md`（P1 直测 + 外推口径 + 判据行）
- `P2_LEAN_PROBE.md`（探针源/日志/axioms 原文/耗时）
- `P3_MEMO.md`（§3.3 全表回填 + 替代路线成本对比 + 建议）
- `patch.diff`（双侧 a/pipeline b/pipeline；exprs.py 修复 + 新 tmcarry.py/
  engine_cert.py；干净仓 git apply --check PASS + apply 后 syntax ok）
- `probe/`（Jet3ProbeP3L29.lean / Jet3Smoke.lean）
- `scripts/`（p0_rho1.py / p1_certbb.py / emit_lean_probe.py / probe_oneleaf.py）
- `logs/`（p0 三件修复后跑 + P1 定案跑原始 log）
- `STATUS_WIP.md`（滚动状态，含过程记录）

## 2. 判定依据速览（详见 P3_MEMO）
- P0：certOk 132/188 = p1 53/81 + p2 39/60 + p3 40/47；闭合叶 boundA
  +5.2e-5~+0.13（T2 中位 0.0245 = 245×SAFE）；闭合叶 ρ1 中位 24.7；
  mpmath 40dps 抽检 |H_mp−H_float| ≤1.1e-6（float 真值可信）。
- P2：见上（§0.2）。
- P1：宽前沿 60–120 s/节点直测 + 叶数外推 NO-GO；未收敛如实标注
  （50+ min 不满 100 节点，log 零进度行）。

## 3. 诚实口径与余债
- P0 的 56 个 fail 叶是"测过档位（s≤3、max_cells≤512）内不闭"，
  非"证明不可闭"；P1 未收敛，叶数是外推。
- mpmath 真值只覆盖分层抽检（每 pilot ≤3 叶 + float-AD 全域 41 点/叶），
  ρ1 的真值分母用 float-AD（网格 ⊆ 真值域 → ρ1 是保守上界代理）。
- CPU·h 账面 ≈6.2/8（含被杀的重复跑）；同刻 ≤2 worker（编排者巡检后
  已收敛到 1）。
- 车道纪律：禁 lake build/auto_gate.sh 全程遵守（唯一 lean 走岛协议
  standalone lean + LEAN_PATH farm 前置）；主仓零改动；shell 检索 rg。
