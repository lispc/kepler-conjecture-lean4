# DELIVERY — wt0-hol-replay-w1（2026-11-26 23:35，PARTIAL + STRUCTURAL-STOP）

## 判词

**PARTIAL + STRUCTURAL-STOP（AGENTS §7，连续 Bisect1–8 超三轮；非平台超时、
非数学 NO-GO、非预算判定）。** 覆盖度按真实口径报告：

- 原版义务重建：cell0 = **80 pass / 79 glue 精确**（Python 复放 + 体积指纹机证，
  交付物 `data/cell0_tree80.json`）——**有效**。
- Lean 覆盖：**0/80 pass、0/79 glue**。无通过叶、无 case 级 `#print axioms`。
  两叶一阶证书源 + glue 源已生成但**编译未通过**（工程阻塞，见 §3）。

## 1. 已完成（机证）

1. **原版规格固定**（SPEC_RECONSTRUCTION.md）：ineq.hl:1372-1384 / prep.hl:18420-18435 /
   ineqs.txt 13067–13074 逐字复核；urban 8 案计数/时间/Hash 全录（cell0 = 80/79/
   147.508340 s/hash 1c30c9c5…；8 案合计 520/512/972.923540 s，与卡一致）；
   参数 pp=6、eps=1e-10、max_depth=200、最宽轴中心二分、0-based 分裂下标勘正。
2. **cell0 原版树重建**：urban 构造期**体积进度指纹**（持久化树形信号）8 案逐位吻合；
   13069/13073/13074 计数精确；其余各 1–2 个「指纹隐形分裂」（13067 +2 ⇒ **80/79 精确**）。
   歧义（隐形分裂放置 26–52 组等价候选）已记录，对覆盖无效。
3. **终树数据**：`data/cell0_tree80.json`——80 叶 + 79 glue 完整结构；
   **端点为精确有理数（勘正：非全 dyadic——经 hminus 十进制区间含 5^19 分母；
   Lean 侧盒为其外向 2^-200 取整）**；逐叶 upper6 余量 ∈ [−1.15e-2, −2.71e-4]、
   adaptive pp {3:77, 4:3}。
4. **Lean 环境探针**（logs/probe_compile.log，RC=0，5.4 s）：
   `bank_QZECFICwt0`/`nb18_unfold`/`nb18_indep`/`pc3` 全解析；
   `nb18_unfold` 与复放 DAG 逐槽语义一致。

## 2. Lean 首件尝试（未通过，保留全部真实产物）

- 选定 glue id 7（children = 叶 LLLLLLLL / LLLLLLLR，原轴 x5 中点分裂，
  `cut = 4130993701575/160000000000`）。
- 槽表 `emitter/wt0_table.py`（309 节点，x 空间含 15 个 sqrt 变量节点；
  delta_x4=A(B+C−A) 等恒等式经 mpmath 核验；表值与复放 f(c) 对拍到 1e-11）。
- 发射器 `emitter/gen_wt0.py`（自 wt1-m9 `gen_m9.py` 适配；matan 端点 hull 通道、
  门注册表纪律、T2 终端继承；552/552 门预检通过）。
- 两叶源各 12,083 行：**1,074,371 B（A）/ 1,074,315 B（B）**；
  T2 slack 发射侧 +3.09e-3 / +3.47e-3（>0，机制本可闭合）。
- glue 源 `WT0_13067_G7.lean`（5,956 B）：x5 ≤ cut / cut ≤ x5 双侧覆盖论证。

## 3. 工程阻塞（如实定性）

- **编译失败**：唯一跑完全文件的尝试 `lake env lean WT0_…LLLLLLLL.lean` →
  **Stack overflow，RC=134**；`/usr/bin/time -l`：37.51 real / 346.53 user / 13.32 sys，
  **max RSS 16,927,735,808 B（16.93 GB）**（`logs/leafA_compile.log` 全记录）。
- 2M maxRecDepth 时 101 个 "maximum recursion depth"：叶级 ev/p 引理中
  `(J…).value ≡ dMul (J…).value (J…).value` 型 defeq 单点展开 `Nat.rec ≈ 10^6`
  （`logs/bisect8.log` 46 MB 诊断追踪）；小探针（Probe3/7/8，同构式子）通过——
  随生成文件规模病态放大（12k 行/叶、61 位整数 kernel `Nat.sqrt`/`Int.log2` stuck-项）。
- **定性强限定**：这是**当前一阶超大生成表示**的工程阻塞；**不判 wt0 数学为假、
  不判 HOL 路线 NO-GO**。
- ERRATA：诊断中曾违令试探 maxRecDepth 2M→4M，4M 即崩（RC=134），未采纳为修复。

## 4. 路线差（不得误读）

- 本轮 Lean 件为**一阶**证书（`dcT2_pos`：中心值 + 盒上梯度，wt1 已落范式），
  **D2 DIFFERS**：不是 HOL 的二阶中心 Taylor 终端（f/∇f 在中心、∇²f 在盒的
  m_taylor_bounds）。**不得写成 faithful HOL pass。** 后续是否改做严格 HOL
  二阶单叶由用户裁决。

## 5. 文件清单（快照）

- `SPEC_RECONSTRUCTION.md` `STATUS.md` `Evidence.md` `PARITY_CARD.md` `SHA256SUMS`
- `src/`：Python 复放器 11 文件（84,399 B，前交付）
- `data/`：cell0_tree80.json（80/79 终树）、urban_seqs.json、cell0_tree.json、
  leaf_targets.json、wt0boxes.json
- `emitter/`：gen_wt0.py（55,053 B）、wt0_table.py（7,680 B）、dcrep.py（6,179 B）、gen_m9.py
- `lean/`：两叶证书源、WT0_13067_G7.lean、Probe/Bisect 诊断源 10 件
- `logs/`：leafA_compile.log、bisect8.log、probe_compile.log、measure.sh
