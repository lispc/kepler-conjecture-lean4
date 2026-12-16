# DELIVERY — `nli-retriage-greenlist-w1`

日期 2026-11-28 · 零 Lean · 只读主仓 · 基线 HEAD `eb17f51f`（`git status` 0 行）
产物：`GREENLIST.md` / `Evidence.md` / 4 张 PARITY CARD / `logs/`（7 份原始日志）

---

## 1. 做了什么

1. 把 `docs/nli-campaign.md` §9.5 的 **50 `nli*` + hLP** 逐条刷新到 2026-11-28 的资产面：
   每条给「当前是否 `sorry`（file:line）/ 家族 / 最优路线 / 成本量级 / 阻塞类型 / 四分类 / 零 Lean 前置动作」。
2. 用 **`Nli/Assembly/Nli.lean` 源码 ∧ `docs/e2e-reachability-map.tsv` 48 行 SORRIED** 双源核对：
   52 条 `:= sorry` = **47 现役 + 5 条锥外 `*Ids` 影子**；hLP 1 条；`lean/Kepler/Nli/` 其它文件 **0 sorry**。
3. 出四分类（GREEN / WAIT / NO-GO / BLOCKED）并做 48 条自检（`logs/07`，14 条非 WAIT 逐名双源 `map=1 src=1`）。
4. 按「债务条数 × 成本 × 置信度」给 GREEN 的 4 个工作单元排序，为前 3 出 PARITY CARD（第 4 名 FHBa 附 advisory 卡）。
5. 复核三处易错口径（RQWUDDU / sym 694+711 / QITNPEA 17=4+13 与 11/13 出处），并抓出 8 条文档矛盾/失效锚。

## 2. 四分类计数

| 类 | 条数 | 名单摘要 |
|---|---:|---|
| **GREEN**（现在可开：无农场、无用户解冻、无新公理、≤1 Lean 车道） | **11** | `nliRestFHBVYXZa` + ZTG joint-6 ×6 + ZTG 解耦-4 ×4 |
| **WAIT**（只差 ①②③④⑤ 解冻或一个明确裁决） | **34**（33 `nli*` + hLP） | 1 cell3-wt0 + 13 QITNPEA + 3 tsk-sym + 4 rest-F1 + 1 BIX9455898160 + 5 GLF + 1 FHBb + 1 RQWUDDU + 1 TerminalV11 + 1 Ox3q1h + 2 LP + hLP |
| **NO-GO / ARCHIVED**（附判词出处） | **1** | `nliRestIXPOTPA`（路线级 NO-GO：γ23 单调角点归约被 A/B 精确反例否决，pq 续1351；**原定理未反证**；完整外证 0%/pending=1） |
| **BLOCKED**（缺资产，写明缺什么） | **2** | `nliTskIYOUOBFsharpv2`（缺 replica 暗区定界或新谓词）；`nliRestFHBVYXZv2a`（缺 FHBa 闭合） |
| 合计 | **48** = 47 `nli*` + hLP | 与 pq 文件头一致，无遗漏/双计 |

## 3. 前 3 条 GREEN 及其理由

| 排名 | 单元 | 债 | 成本 | 置信度 | 为什么 |
|---|---|---:|---|---:|---|
| **1** | **ZTG joint-6 trio**（基债 `1_0_0_0` + 两次对称搬运） | 3 | 2.5–4 车道日 | 0.85 | 唯一「数学模板全落 + 两次搬运**已证**」的 −3 单元：`ZTGTrioWide`（113 声明，含 `ztgTrio1000_deltaY_pos`）+ `ZTGTrioSym`（18 声明，含 `ztg_main_0010_of_1000`/`ztg_main_0001_of_1000`）+ 176 条角点定理 + 130 条因子包络已在库；缺件只剩「表→main 组装 + `ztgDMainSecond≤0` 7 片 + 接线」。HOL 136 case / 20.06 CPU·h，我们 D1 48 条 = **0.35×** |
| **2** | **joint-6 W2 + W3 + W4**（`1_0_0_1` / `0_0_0_0` / `0_1_0_0`） | 3 | 3–6 车道日 | 0.70 | 同一 kit，边际成本低；`0_0_0_0` 的 96 角三表（456+456+162 声明）已物化；W2「9 片全凹/18 角/12 值」、W4「2.2 一刀 8 子片 mono-up」结构干净。HOL 248 case / 44.35 CPU·h，我们 D1 161 = **0.65×**。风险集中在 `0_0_0_0` 的 7 片 f''（二阶 pilot 0/2） |
| **3** | **ZTG 解耦-4** | 4 | ≥5 车道日（UNRESOLVED） | 0.30 | 债务条数最多（4），dihY 半边已闭（`decbc61c`）、32 角+128 元组+`hstep⇒hG⇒bank` 消费链已落（`3e12214e`）；唯一阻塞 = 36 片 hstep 的 sound f'' 证书。新线索（有理 Bernstein 原子包络）只走到 f'' 上界 +8.94（仍 >0），无 pilot ⇒ 置信度低，但**零 Lean 预认证便宜且有翻盘可能** |

> 第 4 名 `nliRestFHBVYXZa`（1 条，4–7 日，0.60）附 advisory 卡：若只看置信度，它高于 #3；按"条数×成本"排在 #4。

**三张卡的共同判词**：D1/D5/D6 全 `PARITY`（0.05–0.65×）；D2/D4 属 `STRUCTURAL-DIFF`（SD-1/SD-2）；
**唯一致命项是 D3 的章程字面读数**——HOL 对象源码只有 1,434 B（16 债共享一个 `make_F4` 循环生成器），
我们的等价物是物化角点表（joint-6 + 解耦 4 合计 **7.99 MB**，机制层 0.92 MB）。机制层 = **0.38× PARITY**，
字面 = **5,573×**。⇒ 按 `docs/hol-parity-gate.md` §3，**量产须用户明批 D3 口径**；
建议沿用 wt1 先例（`PARITY_CARD_wt1_value_L1.md`：机制层 PARITY / 物化层单列 / 用户明批 B）。

## 4. 发现的文档矛盾 / ERRATA（8 条，详见 GREENLIST §5）

| 编号 | 一句话 | 关键证据 |
|---|---|---|
| **E1** | §8「11/13 γ4-基 + **两个 γ3 债例外**」与 13 条花名册不符：13 条里含 γ3 的只有 `5400790175b`；第二 γ3 债 `FHBVYXZb` 不在 13 条内；族内另一例外是 `2134082733`（凹性失效） | `nli-campaign` §8:978；`qitnpea-scout-w1/DELIVERY.md:39-40`；`QITNPEA-SCOUT.md:86/251-261` |
| **E2** | **所有 `Assembly.lean:NNNN` 行号锚已失效**（P4 `502414b0` 搬迁；Assembly 1,972→318 行）。hLP 卡写 `:7114`，实际 `:222/225`；IXPOTPA `:1408`→`:1150`；wt1 `:425`→`:164`；FHBa `:1569`→`:1311` | `MIGRATION-436` §9；`DEBTS.tsv.asm_line` |
| **E3** | §9.5 wt2A 行写「验收下沉 `Kepler.Targets.Wt2A`」，仓内无 `Kepler/Targets/`；实际 `Nli/Banks/Cell3/Wt2A.lean:18` | `ls`/rg |
| **E4** | §9.5 trio 行「可启动（W1 trio，−3）」**低估已落资产**：437 声明已在库、M1/M2 两层已闭 | `logs/05` |
| **E5** | 「36 角」与 176 条 `ztgTrioT_t*` 的映射未说明（UNRESOLVED） | `logs/05` |
| **E6** | `DEBTS.tsv` ZTG 10 行仍 `SCOUT-NEEDED/TODO`，被 2026-11-19 `ztg-joint6-scout-w1` 与 W0–W4 方案取代（`unfreeze=none` 仍对） | `DEBTS.tsv` 行 4–13 |
| **E7** | `FhbFloorMono`（9.2 卡列为 FHBa 已落依赖）现被 B5 搬入 `lean/legacy/Kepler/Text/` | `find lean -iname '*FloorMono*'` |
| **E8** | 解耦-4 的成本口径两存：§9.1「新施工成本未估，不沿用旧 4–7 车道日」vs `CENSUS.tsv` 仍引「4 债 1.2–2.4 万行/4–7 车道日」 | `nli-campaign`:1135 |

## 5. 建议的后续车道顺序

1. **零 Lean（1 日，可并行 2 条）**
   - `ztg-d3-caliber-w1`：D3 双读数 + wt1 先例呈批；产「基债 `1_0_0_0` 缺件清单」+ 176 角点↔36 角映射（E4/E5）。
   - `ztg-dec4-bernstein-pre`：解耦-4 的有理 Bernstein 原子包络 pilot（目标：同一 cell 的 f'' 上界 ≤0，或 256 盒不可达证明）。
2. **Lean 1**：`ztg-joint6-trio-w2` —— 基债表→main + 7 片 `ztgDMainSecond≤0`（预期 −3，含两次已证搬运的消费）。
3. **Lean 2（可并行，同 kit 异文件）**：`ztg-joint6-w2w4-w1` —— `1_0_0_1` + `0_1_0_0`（预期 −2）。
4. **Lean 3**：`ztg-joint6-w3-w1` —— `0_0_0_0`（96 角已落；须先过 7 片 f'' 的零 Lean 预认证）。
5. **Lean 4**：`fhba-h1-w1` —— m3/m4/m5 对角二阶 + 凹桥（先拉回 `FhbFloorMono`，E7）。
6. **零 Lean**：QITNPEA 的 D3 口径（逐波 2.11× / 家族 0.73×）+ 11 片 `ConcaveOn` 清单 —— 为解除 2026-11-27 暂停准备输入。
7. 其余 33 条 WAIT 等 ①②③④⑤ 或用户裁决；解冻前不起农场/LP 车道。

## 6. 边界与纪律

- **零 Lean**：无 `lean`/`lake` 进程；无新 axiom/sorry/native_decide；未跑证书农场/LP/非线性重放。
- **主仓 tracked 零改动**（`git status --porcelain` = 0）；所有产物在本快照目录。
- **不预支减债**：U1 的 −3 只有基债 `1_0_0_0` 真闭 + 两次搬运被消费后才成立；单闭 `0_0_1_0`/`0_0_0_1` 而基债仍 sorry = **0 减债**。
- **UNRESOLVED 清单**（GREENLIST §7）：ZTG D3 字面/D2 真下界、176↔36 映射、解耦-4 的 D3/D5、FHBa 二阶义务条数、sym 的 R3 叶数收益、QITNPEA 13 条逐条角点 census。
- 数字只引用不抄：48/585 引 pq 文件头与 `e2e-reachability-map.tsv`（基线 AR 2026-11-27）；HOL 成本引
  `CENSUS.tsv`（`[exact]`）+ 本车道对 digest/ineqs.txt 的双源计数；我方字节/声明数是本车道 `wc -c`/`rg -c` 实测（HEAD `eb17f51f`）。
