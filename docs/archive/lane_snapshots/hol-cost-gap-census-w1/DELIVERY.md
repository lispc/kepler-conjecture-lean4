# DELIVERY — hol-cost-gap-census-w1（nli 债「我们 vs HOL 当年」成本反差普查）

车道 `hol-cost-gap-census-w1`，2026-11-20（用户批「发」，pq 续1330）。纪律遵守：
**零 Lean、零 certtm、主仓 tracked 零写**（工作区 `/tmp/hol-cost-gap-census-w1/`）；
`reference/` 只读；shell 检索一律 `~/.kimi-code/bin/rg`；全部聚合用纯 Python（`-I`）。
证据分级：**[exact]** = 源日志逐行求和（可复现脚本随快照）；**[sampled]** 沿用原车道标注；
**[EST]** = recost TRUNC 外推；**UNRESOLVED** = 侧数据缺失，宁缺毋编。

---

## 0. 一句话总判词

**派单里的「280× / 千倍级」两个头号锚点经逐源核验后口径要修**：WKGUESBsym 的
13,337 s 是 **informal OCaml** 单发验证（`informal_code/interval_code/qed_log.txt:975`，
2010），不是 HOL 形式化成本；HOL 形式化成本在同仓 azure 日志里 **[exact] 存在且只有
256.8 CPU·h / 234 叶** ⇒ 形式化对形式化的真实反差是 **~4.1×**，不是 ~280×。
本次普查把 **39,196 行 `Time` 日志逐行聚合出了逐债 HOL 形式化成本底账**（此前档案只有
ox3q1h/ZTGIJCF4/GLFVCVK4 三个锚点），49+1 逐债反差见 `CENSUS.tsv`。反差谱系拉开后：
**真红旗只有两簇**（RQWUDDU ~2,780×、QITNPEA1 族 248–1,271×），其余 20–137× 的
农场档反差被「② 全树重放 vs 自适应剪枝」一条机制解释得住；而 **ox3q1h（0.03–0.11×）、
TEWNSCJ（0.76×）、TerminalV11（0.19×，EST）三条我们已经反超 HOL 当年**。
剪枝 kit：**K1（引理族整合）条件 GO、排产位次之；K2（发射器 mono 塌缩）NO-GO 作通用引擎，
但建议把 RQWUDDU mono-prescan 并入 WKGUESB 已排队的 P0-a/P0-b 探针批**（同工具两债一次批）。

---

## 1. 数据源与口径（先把账本钉死）

### 1.1 HOL 侧成本底账（本次新产出，全部 [exact]）

| 源 | 内容 | 聚合结果 |
|---|---|---|
| `reference/flyspeck/azure/results/output/**/stdout`（1,227 文件） | **原版 Azure 形式化验证运行**的逐叶 `Time` 行 | 23,223 行 / **5,002.1 CPU·h** / 中位 **404.6 s/叶**——与 g4hol-w1 档案锚（23,237 行 / 5,002.63 h / 404.4 s）对上（差 14 行 = out0.txt 单行格式件与 trig 残件，见勘误节） |
| `.../results/urban/**/stdout`（609 文件） | 同 23,237 叶的**另一台机器重跑**（慢 ~1.85×） | 9,274.9 h——**不混入「当年」口径**，仅作 cell3 wt1/wt2A 两条原版缺档债的第二参考 |
| `.../results/out-extra`（8 文件） | 少量补跑 | 3.5 h |
| `informal_code/interval_code/qed_log.txt` + `qed_log_2012.txt` | 2010/2012 **informal OCaml** 单发验证日志（823 条） | 216.4 h 合计；WKGUESB 13,337 s、RIBCYXU 15,596 s、IYOUOBF 4,307 s、XLLIPLS 73 s、OXLZLEZ 族 41.2 h、numeric 族 47.4 h（含重跑） |
| `afp-flyspeck-tame/ROOT` | Isabelle Computation session | `timeout = 50,400 s`（14 h 上限）；`ArchComp.thy` 恰 **8 条 `by eval`**（与 handoff §0.1 一致）；ArchStat 计数 Tri 9 / Quad 1,105 / Pent 15,991 / Hex 1,657；**实际耗时无档 → UNRESOLVED** |
| `formal_lp/` | HOL LP 验证 | 仓内无计时档 → UNRESOLVED（FARM_PLAN §6-④ 引 DOC「Verify_all 15+ h」照抄为 DOC，不升格） |

**聚合方法**（脚本随快照：`hol_time_agg.py` / `hol_cost_v2.py` / `qed_log_agg.py`）：
双格式正则（batch1-oxl 的 `Time  (label,sub):` 无索引格式 + 其余 `Time  N,(label,sub):`），
(output,sub) 去重取该树内末次。**定标三锚全中**：ox3q1h 7,318 叶 / 757.3 h ✓、
ZTGIJCF4 556 叶 / 76.0 h ✓、GLFVCVK4 主 bank 846 叶 / 127.9 h ✓——与
`g4hol-w1/EVIDENCE.md` 档案逐位一致。逐债数字见 §2 表与 `hol_costs_by_debt_v2.tsv`。

### 1.2 我们侧成本（来源标签照抄，不另立数字）

机器时一律以 `farm-ops-w1/DEBTS.tsv`（recost TRUNC 外推，[EST]）与
`nli-campaign.md` §9 卡为准；解析路线债的「成本」是车道日 + 行数（货币与 CPU·h 不同，
反差倍数一栏标 NC 不硬除）。XLLIPLS 全盒账 = prescan 18.88 + w2 15.78 + kernel 波
39–45 h ≈ **74–80 CPU·h [exact 账面]**。

### 1.3 机制三件套的逐源核验（对 strategy/nil-math §12 的两处精化）

1. **① 内核 vs 运行时**：只适用于 informal 锚（13,337 s 那类）。**形式化对形式化时这一条
   实际是反向的**——HOL 的形式叶验证中位 **404 s/叶**，我们 Rule P **27–31 s/叶**
   （TSKAJXY 6,612 叶实测）⇒ **单叶我们比 HOL 内核快 ~13–15×**。派单里「分钟/件 vs
   毫秒/eval」的 elaboration 税（③）对 nli 重放**不是**主要差速（真正中 ③ 的是 LP：
   66 s/叶、99.6% 数据字面量，§6.1）。
2. **② 全树重放 vs 自适应剪枝**：nli 反差的**主导机制**，但要在账面上拆成两个子旋钮：
   - **②a 叶数**：HOL `formal_ineqs` 单调维塌缩 + 导数剪枝
     （`informal_search.hl:266` `mono_depth=200`、`m_verifier.hl:798`
     `partial_convex_max`、informal 侧 `recurse.hl:189` `allow_derivatives`——三处源码
     锚全部在仓核验）把 10⁵–10⁶ 的朴素叶树压到 10⁰–10² 叶；
   - **②b 单叶证力**：HOL 的一「叶」= 二阶 Taylor + 凸性 glue 能**盖住半个盒**
     （RQWUDDU 两叶证毕是极端展示），我们单叶是点锚定 TM-hull / 一阶区间。
     红旗行全部集中在 ②b。
3. **③ elaboration 税**：对生成码体积（S2b 67 万行级）与 LP 数据字面量成立，
   对 nli 叶重放不成立（见 1）。

---

## 2. 逐债反差表（49 nli* 开集 + hLP + 三条参照行）

全表（12 列）见 **`CENSUS.tsv`**；本节给压缩版 + 机制对号。反差倍数 = 我们机器时 ÷ HOL
形式化 [exact]（农场口径才除，解析路线标 NC）。

### 2.1 反差谱系（按倍数排）

| 档 | 债 | HOL [exact] | 我们 | 倍数 | 机制 |
|---|---|---|---|---|---|
| **我们反超** | ox3q1h | 757.3 h / 7,318 叶 | S2 余 20–80 lean-h [EST] | **0.03–0.11×** | ②a 已用结构化角点表补齐剪枝；「85× = 导数剪枝有无」是 naive-farm 口径，结构化口径下我们赢一个量级 |
| | TEWNSCJ | 36.4 h / 71 叶 | 27.77 h [EST] | **0.76×** | F1 便宜档已到 HOL 同量级 |
| | TerminalV11 | 3,221.9 h / 10,848 叶（numeric-id 族，映射近似） | F3 600 h [EST] | **0.19×** | watch：EST 对 TRUNC 敏感，F1 校准是前置 |
| **~1× 拉平** | QITNPEA5400790175b | 85.4 h / 725 叶 | 99.77 h | 1.17× | ②a 部分（HOL 也切了 4 片） |
| | QITNPEAv24003532128 | 25.2 h / 48 叶 | 33.82 h | 1.34× | 同上 |
| **5–10×** | WKGUESBsym | 256.8 h / 234 叶 | 1,045 h [EST] | **4.1×** | ②a+②b；guard straddle 94–99% 是真难点，HOL 也付了大钱——「贵得有理」；**~280× 的旧口径是 informal 锚混用，勘误见 §6** |
| | TXQTPVC | 15.6 h / 40 叶 | 79.93 h | 5.1× | ②a |
| | FHBVYXZb | 49.7 h / 544 叶 | 332 h | 6.7× | ②a；B0 包络替代在队 |
| | PEMKWU（HOL 拼法 PEMKWKU） | 4.1 h / 23 叶 | 27.77 h | 6.8× | ②a |
| | GLFVCVK4 主 bank（4 record 合计） | 127.9 h / 846 叶 | 1,128 h/债 [EST] | 8.8×/债（族合计 35×） | ②a；HOL 自己也切 64 片 |
| **20–137× 农场档** | QITNPEA9939613598 | 50.7 h / 201 叶 | 1,169 h | 23× | ②a |
| | QITNPEA2134082733 | 40.7 h / 199 叶 | 1,169 h | 29× | ②a |
| | QITNPEA5400790175a | 35.5 h / 165 叶 | 1,100 h（两支改写后） | 31× | ②a+②b |
| | QITNPEA3848804089 / 565 / 581 / 620 | 18–21 h / 134–169 叶 | 1,161–1,169 h | 56–64× | ②a |
| | BIXPCGW 两债 | 2.2 h/9 叶、16.5 h/134 叶 | 149 h、1,122 h | 68× | ②a+②b（c_sqrt=3112 对 HOL 非障碍） |
| | FHBVYXZa / v2a（farm 兜底口径） | 15.0/16.3 h | 1,100 h | 67–73× | ②b（η 接缝非凹是真结构；解析路线在飞） |
| | IYOUOBFsym | 11.4 h / 80 叶 | 1,116 h | 98× | ②a；红旗注（§3-R3） |
| | RIBCYXUsym | 7.5 h / 96 叶 | 1,033 h | 137× | ②a；红旗注（§3-R3） |
| **248–1,271× 红旗簇** | QITNPEA1_1_0 / 1_2_0 / 1_1_1 / 1_1_2 | **4.52 / 2.09 / 1.14 / 0.89 h**（31/20/9/8 叶） | 1,122–1,128 h/债 [EST] | **248 / 540 / 984 / 1,267×** | ②b（HOL idv 模板债 ≤31 叶即闭；我们 TRUNC 下界 10⁵ 叶；fat1 解析另投 5+ 车道日未闭） |
| **~2,780× 红旗之首** | RQWUDDU | **0.396 h / 2 叶**（945.4+479.2 s，`output/` 逐行） | 1,100 h [EST]（两支改写后仍 10⁵ 叶） | **~2,780×** | **纯 ②b**：HOL 半盒一叶证毕（二阶 Taylor + 凸 glue）；主支 min −0.1536 我们必须先改写再轰 10⁵ 叶 |
| **货币不同（NC）** | ZTG 10 债 | 剩余 10 盒合计 72.5 h [exact 逐盒]（0_0_0_0 17.8、0_1_0_0 22.1、余 1–7 h） | joint-6+解耦4 合计 30k–70k 行 / 10–17 车道日；机器编译 0.5–2 h | NC | ②b 的手工替代（联合角点表）；机器时两侧同量级，差在一次性 kit/行数 |
| | cell3 wt0 / sqrt8 / wt1 / wt2A | 0.15 h/8 叶；**58.8 s/1 叶**（out0.txt）；wt1/wt2A 原版档 **UNRESOLVED**（urban 重跑 0.68/0.14 h） | 手工五件套 / 26-cell / 二阶塔 A′ / 52-cell（各 1–3 车道周） | NC | ②b 教材级案例：HOL 引擎 1–9 叶闭整盒，我们每债 bespoke 数学 |
| | XLLIPLS（已闭参照） | 3.0 h / 2 叶；informal 73 s | 74–80 h [exact] | 25× | ②a（盒宽 0.01 撑起 6,612 叶下界 + prescan 税） |
| **UNRESOLVED 双侧不可比** | IYOUOBFsharpv2 | 1 digest 叶、sharp-5 无 Time 行（informal v1 4,307 s） | BLOCKED-forensics（32 件已落库） | NC | 死因是发射器暗区不是数学（L23 三重证据） |
| | nliKcblrqcIneqDef / nliLpIneqs / hLP | HOL 侧无计时档（formal_lp UNRESOLVED） | 845 h + 0.83 TB 硬墙 [exact lp-pilot] | NC | 不许拍；我们的真杠杆是 packed b2 表示（49×），与 HOL 反差无关 |

### 2.2 与派单锚点的对账

- **585 枚举面（参照系）**：保持「千倍级」判词但加注——HOL informal 枚举秒级无档、
  Isabelle 8 条 `by eval` 只有 50,400 s 超时上限无实测（**双 UNRESOLVED**）；我们内核重放
  4,450–6,550 核时 [exact AGENTS §1]。~10³× 是对 informal 的量级判，不是逐位测量。
- **Ox3q1h**：757.3 h [exact] 复现 ✓；但档案里「85× = 导数剪枝有无」的对照对象是
  **naive-farm 64.6k h**，结构化路线落地后真实反差已**反转**为我们占优（0.03–0.11×）。
  引用它时必须带 naive-farm 限定（campaign §1.4.1 已有此口径，普查确认其成立）。
- **WKGUESBsym**：见 §0 与 §6 勘误。

---

## 3. 红旗行（扣完机制后仍异常的残差 → 路线改进候选）

三件套能解释 5–137× 的农场档（②a 缺导数剪枝是既定设计代价，Rule P 单叶还反超 HOL
13–15×）；**扣不掉的**是以下几条：

- **R1（红旗之首）RQWUDDU ~2,780×**：HOL 两叶半盒证毕 [exact]，我们 minimax 改写后
  仍 ~10⁵ 叶。残差 = **②b 单叶证力**：任何「二阶导数符号 + 凸性」进叶检查器的路线
  （CertTM2 形状）都该先拿这条定标。它是 kit 的天然 pilot 对象（§4）。
- **R2 QITNPEA1 族 248–1,271×**：HOL 的 idv 模板循环债每条 ≤31 叶 [exact]；我们
  F2a 每债 1,122 h [EST]。fat1（1_1_2）解析线已烧 5+ 车道日未闭；**并盒共享下界
  （`qitnpea1-shared-floor-w1`，§1.23）若真证一张面可服务 1_0/1_2/2_0 三债**，
  是当前排产里对这簇红旗唯一已量化的替代，等用户裁决。残差同 ②b。
- **R3 IYOUOBF/RIBCYXU sym 98–137× 的「均匀计价」**：同族 WKGUESB 对 HOL 也贵
  （256.8 h，guard straddle 94–99%），而这两条 HOL 只付 11.4/7.5 h（无 straddle）；
  我们的 bb_arb 对三者一律 ~1,033–1,116 h [EST]——**发射器不做 straddle 感知的
  维度选择**。改进候选 = ②a 侧的「按 ite 跨面率选切维」纯发射器改动（零信任面变化），
  可与 WKGUESB P0-a/P0-b 探针同批测。
- **R4（mild，已被 A′ 自愈）cell3 wt1**：一阶路线 2,902 叶 ≈ 10⁵ 行 BLOCKED-on-cost，
  二阶塔 A′ 用 d2 压到 50–60 件——这是「kit 数学第一次救场」的已发生实例，
  也是 §4 K1 最好的成本-收益证据。
- **非红旗声明**：WKGUESBsym 4.1×、GLFVCVK4 8.8×、FHBVYXZa/v2a 67–73×（farm 口径）
  都「贵得有理」——HOL 当年也为同款结构付了大钱（straddle / 64 片 / 两支改写），
  解析路线已在案。LP 族 HOL 侧 UNRESOLVED，不作反差判断，真杠杆在 packed 表示。

---

## 4. 跨债机会评估：「形式化自适应剪枝 kit」

### 4.1 共享数学的债全集（不止已知三家）

三笔侦察摸到的「二阶导数符号剪枝」同一块数学，逐笔核验后全集如下：

**Tier A（证据在手、已是要用它的路线）**
1. ZTG joint-6 + 解耦 4（10 债）——逐片 mono-up / 逐片凹性是成本主体（G4CORNER
   8–15k 行符号判定证书）；W0 kit 已落库 `ef273509`，W1 在飞。
2. WKGUESBsym——d2 混合偏导 **20/20 全正** [sampled 40dps，PR-47 复推翻案] +
   四条单调归约 +0.0926..+0.0946 [exact 角点表] + S4 对称 ⇒ 1 canonical + 3 置换搬运。
3. ox3q1h——S2a |f″|≤K 288 槽 + y4 单调塌缩 12/19 MONO+；P0 已闭（3,524 点档
   [exact]）。
4. FHBa/v2a——H1 槽纤维凹性（对角二阶 atan-free 闭式 + 凹桥，`b9134d34` 已落库）。
5. cell3 wt1——二阶塔 A′（∂²F/∂y5² ≤ −0.0071 全盒，50–60 件证书）。
6. cell3 wt2A / sqrt8 / wt0——anti-tone / 单调角点引理族（多数一阶，sqrt8 已闭）。
7. iyou-sharpv2——hmono 四轴 +0.13110（数学成立；L23 forensics 是发射器层另一案）。

**Tier B（红旗候选：换 kit 路线才动得了）**
8. RQWUDDU（R1）——minimax 改写在案，缺 d2 叶力。
9. QITNPEA1 族 4 债（R2）——共享下界与 d2 叶力两条候选，后者待 kit。
10. GLFVCVK4 5 债 / BIXPCGW 2 债——HOL 同引擎 127.9/16.5 h 闭族，农场 8.8–81×。
11. IYOUOBF/RIBCYXU sym（R3）——②a 侧 straddle 感知切维（一阶即可，同属 kit 接口）。
12. B0/FHBb 联合包络 6 债——逐片凹性证书（整盒凹性已证伪，逐片正是 kit 形状）。

### 4.2 kit 形状草案（两件，严格分开）

**K1 = 引理族整合件（证明侧，Shape 1）**——把已落库的散件收进一个消费面：
- d1 符号模板：`Gamma4Deriv1–8`（`c05928f5c`，已落库）；
- d2 对角闭式 + 凹桥：`Gamma4DerivSecond` + `Gamma4ConcaveBridge`（`b9134d34`，已落库）；
- **唯一新数学 = d2 混合偏导闭式族**（WKGUESB 的 20 对已有 40dps 数值底
  [sampled]；ZTG 侧 36 对已有 atan-free 代数形（§1.12））——估 ~600–1,200 行手写或
  ~2–4k 行生成；
- 通用 mono 塌缩消费引理：`∀ j ∈ S, ∂f/∂y_j ≥ 0 on box ⇒ min f = min face`（wt2A 的
  `NliBanks19` Δ-单调恒等、FhbFloorMono 归约三件套是两个已落地实例）；
- 装配接口：V5 角点链 + L2 压缩表示（joint-6 W0 先例）+ peel 模板（`9a4a9dc6`）。
参照先例 = ztg-joint6 的「kit 即量产单元」（W0–W4 战役包），及 XLLIPLS 管线对 sym
族的直接复用。

**K2 = 发射器 mono 塌缩（搜索侧，Shape 2）**——bb_arb 发射前的纯 Python `try_mono`
预扫描：数值 d1/d2 符号定号 → 建议塌缩维与预切片（HOL `informal_search.hl:137–139`
的 `try_mono` 同构）；**soundness 不变**（叶仍走现行检查器；塌缩的 Lean 侧义务由 K1 的
mono 引理承担 = HOL `Result_glue`（`certificate.hl:25,167–187,256–261`）的形式化对应物）。

### 4.3 逐债预期节省（对照现方案）+ 施工成本

| 债簇 | 现方案 | kit 后预期 | 净节省（EST） |
|---|---|---|---|
| ZTG 10 | 30k–70k 行（两包并跑） | K1 摊销（L1/L2 模板已在两包间共享） | 增量 ~20–40% 行数（kit 边际收益小，主收益是后续家族免重造） |
| WKGUESBsym | F2b 1,045 h [EST] | 若 P0-a/b 过闸：旁路 = face 2.4 h + 归约件（kit 供 d2/mono 层） | 潜在 **~40–400×**，全押在 P0 两探针上（已排队等批，kit 不抢跑） |
| FHBa/v2a | 5–9 车道日（解析） | H1 纤维凹性直接消费 K1 对角件（已落库，kit 增量≈0） | ~0（已经是 kit 路线） |
| cell3 wt1 | A′ 50–60 件 | 原子表与 K1 的 d2 族部分同源 | ~0–20%（A′ 已定型，勿重造） |
| RQWUDDU（R1） | F2c 1,100 h | K2 mono-prescan 先测叶数塌缩（纯 Python 1 车道日） | 若 10⁵→10² 叶成立：**农场账面 −90% 以上**；不成立则红旗归档为「②b 不可手工弥补」 |
| QITNPEA1 族（R2） | F2a 4×~1,122 h | 共享下界（已排队）优先；K2 同款 prescan 次之 | 待裁；两路线不得重复建胶水（§1.25 警告照抄） |
| IYOUOBF/RIBCYXU sym（R3） | F2b 2×~1,100 h | straddle 感知切维（K2 的 ②a 半边，一阶即可） | 潜在 2–10×（HOL 对照证明下界存在） |

**kit 施工成本**：K1 = 1–2 车道日装配 + d2 混合闭式族 2–4 车道日（含一个消费者 pilot）；
K2 = prescan 脚本 ~1 车道日（对 RQWUDDU + 顺带两条 sym）。

### 4.4 排序冲突分析（哪些改走 kit、哪些维持现路线）

- **维持现路线（勿动）**：ztg-joint6-build-w1 **W1 在飞**（0_0_0_0 −1 校正 2.5–4 车道日）
  ——K1 只做「剩余消费者的公共件」，不得让在飞车道改道；cell3 wt1 A′ 已定型；
  ox3q1h P0 已闭、S2a/S2b 等批不动；FHBa 解析两车道照 §9.2 卡走（其 H1 恰是 K1 的
  第一个真实消费者，等它落地即 K1 的 pilot 验收）。
- **改走/增补 kit**：RQWUDDU 的 K2 prescan **并入 WKGUESB P0-a/P0-b 探针批**
  （用户已在该卡上等批两探针；同工具、同批次、一次裁决——这是本普查对排产的唯一
  实质性增补建议）。R2 簇维持「共享下界优先、kit prescan 次之」，避免与
  `qitnpea1-shared-floor-w1` 重复建胶水。
- **明确不做**：CertTM2 通用引擎复活（Gate-0 NO-GO `12c81dee` 立着，K2 ≠ CertTM2
  ——K2 只改搜索侧叶数、不动叶检查器；若有人借 kit 之名重启 TM3 量产即违 §4 hold）。

### 4.5 结论行：kit GO/NO-GO

> **K1 条件 GO**（整合已落库资产 + 唯一新数学 d2 混合闭式族；入口 = FHBa H1 落地时
> 顺手收口，1–2 车道日级；排产位次之，不抢在飞/等批车道）。
> **K2 NO-GO 作为通用引擎**（Gate-0 先例 + 农场是用户保留项），**但 RQWUDDU 单点
> prescan GO**——并入 WKGUESB P0-a/P0-b 探针批呈批（1 车道日、零 lean、零主仓写、
> 纯 Python 叶数测量）；prescan 若证 10⁵→10² 塌缩不成立，R1 红旗就地归档
> 「②b 不可手工弥补，农场口径维持」。

---

## 5. 反差榜 Top（结论行）

| # | 债 | 反差（我们÷HOL formal） | 判读 |
|---|---|---|---|
| 1 | RQWUDDU | **~2,780×** | 贵得可疑（R1）：HOL 两叶半盒证毕；d2 叶力缺位的极端展示 |
| 2 | QITNPEA1_1_2（fat1） | ~1,267× | 贵得可疑（R2）：HOL 0.89 h vs 我们解析多轮 + 农场 1,128 h [EST] |
| 3 | QITNPEA1_1_1 | ~986× | 同簇 |
| 4 | QITNPEA1_2_0 | ~538× | 同簇 |
| 5 | QITNPEA1_1_0 | ~248× | 同簇 |
| 6 | RIBCYXUsym | ~137× | 半可疑（R3）：均匀计价 vs HOL 7.5 h |
| 7 | IYOUOBFsym | ~98× | 同上 |
| 8 | BIXPCGW/FHBVa 族 | 67–73× | 贵得有理偏边缘（②a 主导 + c_sqrt/η 结构真难） |
| 9 | QITNPEA 单债群 | 23–64× | 贵得有理（②a 既定设计代价；Rule P 单叶反超 HOL 13–15×） |
| 10 | [参照] 585 枚举面 | ~10³×（对 informal；Isabelle UNRESOLVED） | 完全清楚：信任基座经济学的既定终局裁决（AGENTS §1） |
| — | ox3q1h / TerminalV11 / TEWNSCJ | **0.03–0.19× / 0.76×** | **我们已反超**：结构化路线 + Rule P 单叶快于 HOL 内核 |

**一句话战略判读**：反差的主账不是「我们内核慢」（单叶我们反而快 13–15×），是
**「HOL 把剪枝押在 OCaml 信代码上，我们把剪枝的 soundness 逐案重造」**——所以
拉平发生在所有已走结构化路线的债上（ox3q1h/ZTG/XLLIPLS/cell3 已证）；残余红旗
（RQWUDDU、QITNPEA1 族、sym 双债）不是路线哲学错，是 **②b 单叶证力还没找到
对应的廉价形式化载体**，且都集中在农场冻结批里——用 K2 prescan 一次测量
（随 WKGUESB P0 批）即可判定是「补一块 kit」还是「农场口径维持」。

---

## 6. 勘误建议（不动主仓，呈编排者过目）

1. **WKGUESBsym「~280×」口径**（pq 续1330 ①、strategy §12、nli-campaign §9.3 卡）：
   13,337 s 是 informal OCaml 锚（qed_log.txt:975），形式化对形式化 = 1,045/256.8 ≈
   **4.1×**。建议引用时双锚并记（formal 4.1× + informal 3.7 h），删单用 280×。
2. **IXPOTPA「重放实测 163.36 s」**（§9.3 卡、pq 续1310）：azure 61 条 Time 行合计
   **163,524 s = 45.4 CPU·h**——原文疑似把千秒当秒（163.36 ks ≈ 45.4 h）。HOL 对照
   结论（61 片、单调塌缩同构）不受影响，量级勘误后 route c「机器时 ≤ HOL」的判读
   依然成立。
3. **cell3 wt1/wt2A 的 HOL 成本**：原版 output/ 无 Time 行（urban 重跑 0.68/0.14 h）。
   引用 HOL 对照时标 UNRESOLVED（原始档）+ urban 参考值，勿把重跑当当年。
4. **g4hol-w1 EVIDENCE「23,237 行 5,002.63 h」** 与本次 23,223 行 / 5,002.1 h 差
   14 行：batch1-oxl 的 out0.txt 单行 + trig 残件格式差；不影响任何家族级数字
   （三锚逐位复现）。

## 7. UNRESOLVED 清单（宁缺毋编）

- HOL 侧：wt1/wt2A/IYOUOBFsharpv2 原版耗时（sharp-5 无 Time 行）；LP 族（formal_lp
  无计时档，DOC「Verify_all 15+ h」不升格）；Isabelle 8 条 by eval 实测耗时（只有
  50,400 s 超时上限）；informal 枚举（585 面）逐类耗时。
- 我们侧：F2a/F2b/F2c 全部核时为 TRUNC 下界 [EST]，F1 是唯一校准点（不批不解冻）；
  TerminalV11 的 0.19× 反超判读押在 F1 校准不失真上；iyou-sharpv2 替代路线旧估
  （536 叶/3.5–4.5 h）已被 L23 判死，现值 UNRESOLVED。
- 映射近似：TerminalV11 行的 HOL 10,848 叶 = 全部 numeric-id prep 合计（含 ineq.hl
  单件 test C/E）；§1.9 census 的 74 显式 add 口径下严格映射未逐条重放，标
  [exact 聚合 / 映射近似]。

## 8. 复现与产物

| 文件 | 内容 |
|---|---|
| `CENSUS.tsv` | 49+1 逐债反差表（12 列；含 3 参照行） |
| `hol_cost_v2.py` / `hol_costs_by_debt_v2.tsv` | HOL 形式化逐债聚合（output/urban/out-extra 三树分开，双格式正则，三锚定标） |
| `hol_time_agg.py` / `hol_times_by_label.tsv` | 按 prep-label 聚合全树（807 label） |
| `hol_dedupe_check.py` | output/urban 重跑重叠核对（15,951 对） |
| `qed_log_agg.py` / `qed_by_family.py` | informal QED 日志聚合（823 条 / 216.4 h；按族合计） |
| `hol_dir_breakdown.py` | 按树分解（定位 batch1-oxl 双格式坑） |
| 本 DELIVERY.md | 判词 + 红旗 + kit GO/NO-GO + 反差榜 |

脚本均以 `python3 -I` 运行于 `/tmp/hol-cost-gap-census-w1/`；`reference/` 全程只读；
主仓 tracked 零改动；快照同步于 `~/c17_backup/lane_snapshots/hol-cost-gap-census-w1/`。
