# DELIVERY — ox3q1h-p0-split-w1（Ox3q1h P0 前置：split 链 hcorner 记账缺口重发修复）

日期 2026-11-20；车道 `ox3q1h-p0-split-w1`（用户批「发 2」）。
基线 HEAD `6c602ef8`；工作区 `/tmp/ox3q1h-p0-split-w1/`，快照本目录。
**零 Lean 编译、零槽位、零主仓写入、零 certtm 触碰、零陈述改动**（全程
Python 精确有理算术；主仓只读，68 个 git 状态条目均为他车道遗留未跟踪件）。

---

## 0. 结论行

**P0 完成（数据件就绪）**：split 链 hcorner 记账缺口已按 **SCOUT 推荐档
（3,524 点）** 闭合——19 条 split 合取全部 [exact] 可行（min
+1.4147e-5 @ #161）、**5,516 个非顶点 (行,格点) 对 margin 全部严格正
[exact Fraction]，全局最小 +1.321880e-3 @ #71**、1,216 个顶点对 ≥ 0
（argmin 角恰为 0，与 CONJ_TABLE 逐 Fraction 全等）。缺口闭合率
**100%**（39,792 → 3,524，−91.1%，全部入账）。
**S2a 施工就绪**：槽件清单 1,159 件已逐件枚举（S2A_SLOTS.tsv），全部
13 条 mono 槽有机器验证过的回退档（其中 #96/#126 回退为零成本）；
S2b 批产表 56 文件/2.36M 行（现式）或 0.39–0.88M 行（G4CORNER 压缩式）
已出。**安装（Lean 发射 + 编译 + 闸）是后续执行车道/编排者的事**——
本交付给出精确安装规格（§6）。

---

## 1. 重发口径与档位选择依据

**修法定性确认：纯常数重发，零陈述改动。** 落库链的 gate 消费形
（`c{n}_gate` 的 `hslp/hcorner` 槽）按名引用 `msplitN/cands_splitN/RSN/
BN`（已核 `Ox3q1hGateBatchA.lean:48`）；重发 = 换这些 def 的**值**，
gate/chain 定理文本零改动。K（`K{n}`）与 B（`B{n}`）**逐字不动**——
本车道对 19×6 K 与 19 B 做了落库 Lean def ↔ KENV ↔ CONJ_TABLE ↔
KREBATE 四源 [exact] 全等对表（resend_plan.py crosscheck，全 PASS）。

**档位选择 = 推荐档 3,524（/8 + K_dyadic + y4 mono 塌缩 + 逐维最优 m），
依据三条：**

1. **落库档 39,792 不可行**：Batch1 定标 670 行/点 ⇒ 26.7M 行、~70 h
   编译（SCOUT §3 已判不可接受）；且无必要——落库 Lean 链的 rebate 本就
   是 /8（`hstep_split_m` 给 `K·w²/8`；本车道 X6 从落库 `RSN` defs 逐字
   验证 19×6 全等 `K_dyadic·(W/m_min)²/8`），/4 只是数据层列的冗余安全。
2. **推荐档全绿闭合**（本车道验证）：可行性与逐点 margin 全正
   [exact]（§2），缺口闭合 100%。
3. **紧档 1,924 不取**：要求 S2a 证「无 25/16 安全的紧 K 采样 sup」，
   平添 S2a 风险而预算上无需要（3,524 档已满足全部行数/编译预算）。

压缩档相对落库的两处结构差异（均为 def 层）：
- **逐维最优 m**：落库 uniform `m_min`（route 维同 m）→ 推荐档 per-dim
  （NEW_SPLIT_PLAN.tsv `msplit_new` 列；#71 = (y2:3,y3:3,y5:4,y6:4) 等）。
- **y4 MONO+ 塌缩（13 行）**：y4 的 `RSN` 置 0、hstep 换 mono 桥
  （`hstep_of_mono`，安装件之一，§6）；y4 候选集保守保留 `{lo,hi}` 两端
  点（cands 形状与其它维统一，hi 端点面是 MONO+ 的高值面，其 margin 全正
  已验证）——比「只留 lo」的极限记账多出 y4=hi 切片，是刻意保守头寸。

**新计划 19 行速览**（[exact]，全文 NEW_SPLIT_PLAN.tsv）：

| 行 | 盒 | msplit_new (y1..y6) | mono | feas margin | 行非顶点新点 |
|---|---|---|---|---|---|
| 1/6/11 | 0 | 111112 | y4 | +4.09e-4/+4.30e-4/+4.09e-4 | 32/条（共享） |
| 16 | 0 | 111211 | – | +1.28e-4 | 32 |
| 41/46/51 | 5 | 123133 | y4 | +1.41e-4 级 | 704/条（共享） |
| 56/61/66 | 9 | 122122 | y4 | +7.17e-4 级 | 260/条（共享） |
| 71 | 13 | 133144 | y4 | **+4.48e-5** | 1,536 |
| 76 | 14 | 133133 | y4 | +1.82e-4 | 960 |
| 96/126 | 20/29 | 111111 | y4 | +3.26e-4/+4.01e-4 | **0** |
| 111/116/121/161/216 | 25..45 | 111111 | – | +8.19e-4…**+1.41e-5(#161)** | **0** |

注意 7 行「0 新点」：#96/#126 靠 mono 塌缩、#111/116/121/161/216 在 /8
下 m=1 全维整区间 rebate 即可行（落库的 y4:2 拆分是 /4 保守账的产物），
hcorner 全额由 64 顶点电池（bank）覆盖。

---

## 2. 机器验证（全部 [exact] Fraction；Evidence/MARGINS.log、RECONCILE.log）

证书协议 = 落库数据生成协议逐字复用（nogate `g4cert.py`：mpmath 60dps
→ 角度 slack 1e-10 / sqrt slack 1e-12 → 外向 dyadic 2^-60 → 树证
A/B 括号 [0.6443106485,0.6443107122]/[0.0647174928,0.0647175183] →
Fraction 装配）。三脚本合计 CPU ~11 s。

**R1 角点复算（对表）**：全部 **184** 合取 × 64 bank 角点的认证下界
逐 Fraction 重算 == `CONJ_TABLE.corner_bound_exact`（argmin 集含
`best_pid`）。⇒ ① 本车道机具 == 落库数据生成协议；② SCOUT §2.1 的
「184/184 角点电池 ≥ B_i」从 [sampled] 升级为 **[exact] 级复证**。

**R2 逐点 margin（核心验证）**：19 行新计划全格点 6,732 对
（非顶点 5,516 + 顶点 1,216）逐对 [exact]：
- 非顶点 5,516 对**全部严格正**：min **+1.321880e-3**（#71，
  P2068/P2071，y4 取 box13 的 lo 端点面）、p10 +1.756e-2、中位
  +5.401e-2、max +2.105e-1；直方 [0,0.1):4,805 / [0.1,0.2):708 /
  [0.2,0.3):3。最小值比括号损失量级（~1e-7）高 4 个数量级。
- 顶点 1,216 对全部 ≥ 0；52 个恰为 0 = 19 行的并列 argmin 角（构造使然，
  bank 证书覆盖）。
- `margin_failures.tsv` 空（0 条）。

**R3/R3b 双路抽查**：g4core float γ4/dihY 落括号内 3,524 点×2 全 PASS；
margin_engine.Conj.val_f 独立浮点路 300 样本与认证下界一致 PASS。

**X1–X7 旧账面/落库源对表（全 PASS，reconcile.py）**：
- X1 `KREBATE.rebate` 列 = 16:31 粗扫口径（census-K 量化 1e-12、box_sup
  宽、w>0.3 预拆 m=2）**逐字复现**（已被 19:39 KENV 取代，落库链与重发均
  不消费）。
- X2 `SPLIT_PLAN` 的 m_min 与 bound 列 = krebate.py plan-loop
  （census-K/4）**逐字复现**——m_min 的生成语义机器钉死。
- X3 `KENV.R_i == K_dyadic·W²/8`（kenv.py:82 语义）且 W == BOXES_EXACT。
- X6 **落库 `RSN` defs == K_dyadic·(W/m_min)²/8**（19×6 逐字）——落库
  Lean 链 /8 实况的直接源级证明。
- X7 落库 `msplitN` defs == SPLIT_PLAN route×m_min（19/19 逐字）。
- X4 CONJ_TABLE 恰 184 行（R1 覆盖面）；X5 Y4_PATCH 35 行纯数据层、
  落库 def 零消费（「624 y4-patch 点不需要」的形状级确认：落库 B 全等于
  未 patch 的 corner_bound）。

**F1 mono 回退档（R2 风险的机器兜底）**：13 条 mono 行逐一重算
「y4 不塌缩、其余维按新计划」的最小可行 m——**13/13 有解**。关键两条：
**#96/#126 回退 y4 m=1（整区间 /8 rebate 本就可性 +3.28e-5/+1.14e-4，
零新点**——mono 证书即便不过，这两行也无损闭合）；最薄回退 #6
（y4:2，+2.55e-6）与 #71（y4:4，+1.61e-5）。回退全部在预算内。

---

## 3. 记账对账表（旧 S2b 账面 vs 新账面；与 184/184 联合验证同口径）

| 项 | 旧账面 | 新账面 |
|---|---|---|
| split 链 hcorner 需求（非顶点） | **39,792**（落库 uniform-m 格点积，union 复现 [exact]） | **3,524**（推荐档，−91.1%） |
| 已入账/已验证 | **0**（40× 缺口） | 3,524（逐点 margin [exact] 全正，闭合率 100%） |
| 顶点 bank | 1,040 点库；S2b 剩 976 点/61 文件/~67 万行 | 不变（R1 全等复证 184/184） |
| S2b 总账 | 976（不含任何格点） | **976 + 3,524 = 4,500** |
| margin 分布（非顶点） | n/a（无件） | min +1.32e-3 / p10 +1.76e-2 / med +5.40e-2 / max +2.10e-1 |
| 行级可行性（B−ΣRS, [exact]） | 落库 /4 数据列 +1.33e-4(#71)…+1.42e-3(#111) | **+1.41e-5(#161)…+8.20e-4(#121)**，19/19 全正 |
| 落库 Lean /8 实况（重算） | +2.37e-4(#161)…+3.10e-3(#56 族) | 同左不变（K/B 未动） |

口径对齐声明：B 逐字不动（四源全等）、 rebate 家族同门（同
`K·w²/8` Lean 引理、同 K_dyadic）、点证协议逐字同源（R1 全等即证）。
SCOUT「rebate+split min +1.3299e-4 @ #71」= 落库 /4 数据列值（X2 逐字
复现）；新计划下 #71 的盒级认证下界 = B−ΣRS = +4.48e-5 [exact]，仍正。
**未引入任何新口径。**

---

## 4. S2a / S2b 解锁确认

前置依赖逐项核对（ox3q1h-close 施工链）：

- [x] S1 Lin46 `930d0dd1`、S2 骨架、S3 链 184、S4 gates 230、
  **S4.5 splits `8d6b04a8`**（ChainSplit1/2 + SplitKit 本车道逐 def 验读；
      **19/19 落库 `c{N}_gate` 的 hslp 已带盒约束**（`∀ j, y j ∈ Icc`，
      A–D 四批逐条 rg 全核）——SupplyKit 头注所述「unboxed hslp FALSE
      off-box5」的旧形状已被 S4.5 gate 重写修复，无 SF 阻塞）、
      SF 111 `b11c1627`、S2a pilot+SupplyKit、S2b Batch1 `8326ca5e`。
- [x] SplitKit `hstep_split_m/_box`（generic in M 与候选集；m∈{1..5} 全
      覆盖，m=1 整区间形已用于 5 条塌缩行）——零改动可用。
- [x] P0 数据件（本交付）：NEW_SPLIT_PLAN / GRID_POINTS /
      GRID_POINT_CERTS / ROW_GRID_MARGINS / S2A_SLOTS / S2B_BATCHES。
- [ ] **mono kit `hstep_of_mono`（唯一新 Lean 件，~50–150 行）+ msplit/RS
      常数重发**：安装车道照 §6 规格机械执行（本车道零 Lean，未发射）。
- [x] K 表头寸复核（无需升 K）：推荐档全部用现落库 K_dyadic（含 25/16
      安全），SCOUT §2.7 的 y2 族 1.12× 风险面不变、处置（机械升 K 重发）
      仍是回退项，本轮未触发。

**S2a 槽件清单（快照 data/S2A_SLOTS.tsv，1,159 件逐件枚举）**：
CONCAVE_WHOLE 1,014 + REBATE_WHOLE 41 + REBATE_PIECE 91 + MONO_Y4 13。
对比：落库计划净装配数 1,243（extra pieces 139）→ 新计划 1,159（extra
55）——**S2a 义务比落库方案还少 84 件**。SCOUT 的「~1,350 件」EST 基数
= 1,104 基础 + 落库档 202 片毛记 + 12 mono ≈ 1,318 上取整；本清单为
净装配精确数，**施工按 1,159 派产**。编译预算复核：维持 20–80 lean-h
（K 头寸 1.12× 风险在，取上半档；件数下降是余量不是降档理由）。

**S2b 批产表（data/S2B_BATCHES.tsv）**：格点 3,524 → 64 点/文件共 56 件
（box0:1 / box5:11 / box9:5 / box13:24 / box14:15）；行数现式 2,361,080
（670/点）→ 编译 ~6.2 h（Batch1 6.3 s/点定标）；G4CORNER 压缩式
387,640–881,000 行 → 1–2.5 h。加 S2b-a 顶点批 976 点（0.65M 行/1.7 h 现
式）。点证数据（GRID_POINT_CERTS.tsv，POINT_CERTS 同构 + box 列）可被
pilot_emit.py 同款机具直接消费；全部 3,524 点 deltaX>0 断言零触发。

---

## 5. ERRATA（诚实账）

- **E1（SCOUT 正文级，机数不受影响）**：mono 行实为 **13/19**（
  mono_result.json：1/6/11/41/46/51/56/61/66/71/76/**96**/**126**），非
  「12/19」；「7 条 y4-MIXED 维持 96」对推荐档不成立——#111/116/121/
  161/216 在 /8 下塌回 m=1 纯顶点电池（0 新点）、#16 维持 y4:2、
  #96/#126 是 MONO+ 非 MIXED；「15 条 5 维大格行」实为 11 条。机器数
  （10,556/3,524/1,924）始终按 JSON 计算，本车道独立重算全复现。
- **E2（SCOUT §3 余量区间）**：「可行性余量 4.9e-5…1.4e-3」与重算
  [exact] 区间 **+1.4147e-5(#161)…+8.1953e-4(#121)** 不符（疑为别档/
  早期口径残留）；机器真值 = NEW_SPLIT_PLAN.tsv `feas_margin` 列。
- **E3（确认 SCOUT §7 自记）**：aggressive_result.json 两档标签互换——
  「lemma /8 Ktight」(3,524) 实为 /8+K_dyadic（推荐档=本交付），
  「lemma /8 Kdyadic」(1,924) 实为 /8+紧K。
- **E4（本车道自记）**：reconcile 首跑 X1/X2 用错列语义（KENV-K×/4）
  产生全行假 mismatch；且我曾把首跑 tail 裁切窗口误读为「X1/X2 PASS」。
  改用生成器源码（krebate.py/kenv.py）钉死语义后 X1–X7 全 PASS。判
  「对表通过」必须以完整输出为准，与 PR-13/PR-22 同科。
- **E5（措辞钉死）**：recompress.py 注释「the /4 rule actually used by
  the landed plan」不精确——落库 Lean 链用 **/8**（X6 源级逐字），
  /4 只是 KREBATE/SPLIT_PLAN 数据列口径（X1/X2 语义）。

---

## 6. 安装规格（给执行车道；本车道未发射任何 Lean）

1. **常数重发**：`emit_split.py chains` 模式改两点——(a) `ms` 改读
   NEW_SPLIT_PLAN.tsv 的 per-dim `msplit_new`（替换
   `route×m_min` 单值逻辑）；(b) mono 维 `RSN` 条目 = 0（**不是**
   K·W²/8），其 `RSNv_def` 桥换成 mono 桥定理（`RSN y4 = 0` by rfl +
   mono 步供给 `∃ c ∈ cands, f ≤ f y + 0`）；`feas_split_idxN` 的
   norm_num 数字串全部由 NEW_SPLIT_PLAN.tsv 的 RS/sumRS/B 列直读。
   K/B defs 零改动（KENV-K 与 CONJ_TABLE-B 已四源全等）。
2. **mono kit**（新文件 ~50–150 行，仿 `hstep_split_m_box` 结构）：
   `hstep_of_mono {n f blo bhi} (i) {lo S} (hmono : ∀ y, (∀ j,
   y j ∈ Icc (blo j) (bhi j)) → f (update y i lo) ≤ f y)
   (hmem : lo ∈ S) (y) (hybox) : ∃ c ∈ S, f (update y i c) ≤
   f y + 0`——`final_bound` 消费形不变（RS=0 走同一 ∃-步槽）。13 条
   hmono 的证明义务 = S2A_SLOTS.tsv 的 MONO_Y4 槽（**区间级收口，
   mono_result.json 的采样不得当已验资产**；逐行回退档见 §2 F1）。
3. **验收**（安装车道）：岛协议编译 ChainSplit1/2 + MonoKit
   （`lake env lean -o ...`，1 进程串行），逐定理 `#print axioms` 恰
   标准三；GateBatch A–D 零文本改动重编译；随后 S2b-b 56 件按
   GRID_POINT_CERTS.tsv 发射（建议直接采 G4CORNER 压缩式 110–250 行/点），
   emitter 内建 margin tripwire（本交付 ROW_GRID_MARGINS.tsv 为对账
   基准：逐点认证 margin 应 == 该表 margin 列）。
4. **回退链**：mono 槽证不过 → 按行取 F1 回退 m 重发（#96/#126 零成
   本；其余行格点增幅 ≤2.5×，均在批产预算内）；K 头寸收不进 → 升 K
   重跑三表（SCOUT 备好脚本）。

## 7. 复现

```
python3 work/resend_plan.py     # 计划重优化 + K/B 四源对表 + 3,524/39,792 复现
python3 work/resend_certs.py    # R1 复算全等 + R2 逐点 [exact] margin + R3 双路抽查
python3 work/reconcile.py       # X1–X7 旧账面对表 + F1 回退 + S2A/S2B 清单
```
只读输入：`ox3q1h-nogate-w1/corner184/*`、`g4feas-w1/conjuncts.json`、
`ox3q1h-corner-scout-w1/work/mono_result.json`、主仓
`lean/Kepler/Text/Ox3q1h*`（K/B/RS/msplit def 逐字解析）。合计 CPU ~11 s。

## 8. 纪律核对

零 Lean 编译 ✓（无 .lean 发射/编译）；零陈述改动 ✓（gate/chain 文本
零触，K/B 四源全等，重发仅 def 值）；主仓零写入 ✓（68 个 git 状态条目
均为他车道遗留）；`~/.kimi-code/bin/rg` 检索 ✓；certtm/TM3/Mono*/D 未
触碰 ✓；PR-47 ✓（无「不可行」判词——全部正面闭合；唯一薄项 #161 feas
+1.41e-5 为 [exact] norm_num 可证，且其盒级下界与落库 /8 实况
+2.37e-4 相比是**更强**的紧化选择，已如实标注）；计算零卡死 ✓
（3 脚本合计 11 s）。UNRESOLVED：无。
