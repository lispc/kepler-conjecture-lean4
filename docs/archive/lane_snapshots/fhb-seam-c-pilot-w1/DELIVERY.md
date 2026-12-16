# DELIVERY — lane `fhb-seam-c-pilot-w1`（FHB R2-Hybrid **C 档封装**，Lean pilot）

- 日期：2026-12-02。工具链：**Lean 4.32.2**（`.lake` 默认池）；池 =
  `lean/.lake/build/lib/lean` 的 APFS clone（`/tmp/fhb-seam-c-pilot-w1/pool432`，
  shadow 删除，`find -type l` = **0**）+ lane 内重编 NLI6 kit（9/9 rc=0）。
- 工作区 `/tmp/fhb-seam-c-pilot-w1/`；快照
  `~/c17_backup/lane_snapshots/fhb-seam-c-pilot-w1/`（0 symlink）。
- **本车道对主仓 tracked 零改动**（`git status --porcelain -- lean/` = 0；收工 HEAD `f8eac361c`、全仓 status = 0；中途 `docs/priority-queue.md` 的 modified 为编排者更新并已由其提交）；
  无 `lake build`、无 certtm/bb_arb；无新增
  `axiom`/`sorry`/`admit`/`native_decide`；全程未设任何超时；lane ≤1 lean。
- 输入：`fhb-gamma4-leaf-probe-w1`（`PROBE.md`/`PARITY_CARD.md`/R1 工单）、
  `fhb-hybrid-pilot-w1`（Gate-A 记录/发射器/3 叶）、`docs/hol-parity-gate.md`。

## 0. 判词（一句话）

**`PASS`（C 档成立，且 D4/D5 均优于 [EST]）**：`FhbSeamKit6`（六常数 +
`litOK/preC` + 紧凑节点 `nq/ns/nk/n2` + 通用 `mkCtx`/SJet/`litJetOf`/
`fhbStepAgree`/`fhbLeafPos`）编译 rc=0/0 error/标准三；3 张代表叶（γ4 两 + η 一）
岛编 **rc=0 / 0 error**、`#print axioms` ⊆ 标准三、零 `sorryAx`；
**γ4 11,590 / 11,547 B/叶（≤12 KB）、η 4,498 B（≤5 KB）**；
D3 实测投影 **全项目 3.19–4.69 MB、15.6–23.0×**（用户 14–29× 带内）；
**D4 实测 0.336–0.561 GB（比 A 档 −44%）**；**D5 不升反降 15–18%**
（γ4 124.5–127.4 s、η 6.29 s；G2 45 s 帽仍 2.77–2.83× 破）。

## 1. C 档实现（新增 1 模块 + 发射器；零既有文件改动）

### 1.1 `FhbSeamKit6`（`lean/Kepler/Text/TaylorSecond/FhbSeamKit6.lean`，377 行 / 27,289 B）

| 段 | 内容 | 出处/性质 |
|---|---|---|
| 六常数 | `piV/piLit … mm2Lit` + 6 条 `*VMem`（tag-7 外括 + kit `*_mem` widening）+ `litOK` + `preC` | **从 A 档 `FhbSeam14287L57.lean` 逐字节提取**（含 doc 注释块 13,670 B，`sha256=74ccc48c…`） |
| 紧凑节点 | `nq/ns/nk/n2` **`def` 构造子**（同值、同 10 字段） | 每叶源码从 `⟨10 字段⟩` 降到 ~14 B/节点；展开值 = A 档字面量（§3.2 `rfl` 探针） |
| 通用上下文 | `mkD/mkC/mkW/mkC_mem/mkCtx`（4 条 box 边条件 → `NLCtx cert`） | 替代每叶 `boxC/cC/wC` 与 4 条 box 引理；`hcdef/hW := rfl`，`hconv/hw` 泛化 |
| 语义实例 | 6 条 `SJet`（`piS…mm2S`，参数为 `ctx`）、`litJetOf` + 6 条派发引理、`fhbSStep`、`fhbStepAgree`（= 通用 `hstepC`）、`fhbLeafAux`、`fhbLeafPos` | 从 A 档语义尾（10,400 B，逐叶 byte-identical）泛化 |
| 编译 | rc=0 / 0 error；**4.52 s / 5.76 GB（5,759,188,992 B）**；olean **832,096 B**；`fhbStepAgree`/`fhbLeafAux`/`fhbLeafPos` = 标准三 | `logs/kit/FhbSeamKit6_final.{out,time}` |

**设计迭代（诚实记录）**：先实现过宏（纯记法）版本并通过 3 叶（rc=0/标准三），
但宏版本 Kit olean 1,107,560 B、γ4 叶 olean 2,321,808 B、γ4 wall 146.0/151.8 s；
改为 **`def` 构造子**后 Kit olean 832,096 B、γ4 叶 olean 1,756,248 B、
γ4 wall 127.4/124.5 s——**def 版本在 D4/D5 上全面更优**，故最终交付 def 版本。
两版都不需要 `maxRecDepth`/`maxHeartbeats` 选项。

### 1.2 发射器（`gen/gen_seam_c_emit.py`）

- 输入 = **与 A 档同一份 Gate-A 真实叶记录**（`gate_a_leaves_records.json`，
  复用 `gen_gate_a_emit.py` 的 `mk_ctx/node_of_jet/qrs`/`JETV`/`DISJ`）；
- 每叶只发：4 条 box 数组、`def fhbCert`（紧凑节点）、
  `ctxC := mkCtx fhbCert …`（4 条 `show` 数值引理）、`sStepC := fhbSStep ctxC`、
  `fhbCheck := by decide +kernel`、
  `leaf_pos := by rw [show sStepC = fhbSStep ctxC from rfl]; exact fhbLeafPos … fhbCheck`；
- 输出目录按模块路径 `Kepler/Text/TaylorSecond/NLI6/`（模块名/FQN 与 A 档一致）。

### 1.3 叶形（源码，实测）

| 叶 | record/closer | 节点 | A 档源码 | **C 档源码** | 压缩比 |
|---|---|---:|---:|---:|---:|
| `FhbSeam14287L57`（γ4 med-slack） | 57 / #0 | 407 | 60,392 B | **11,590 B** | 5.21× |
| `FhbSeam14287L162`（γ4 min-slack） | 162 / #0 | 407 | 60,349 B | **11,547 B** | 5.23× |
| `FhbSeam14287L132`（η） | 132 / #2 | 48 | 29,821 B | **4,498 B** | 6.63× |

kill 线对照：γ4 ≤12 KB（12,288 B）✓；η ≤5 KB（5,120 B）✓；14 KB/6 KB 的
“停”线均未接近。

## 2. 编译结果（岛协议；逐叶独立 `nice -n 19 lean -j 1 --threads=1 -R … -o …`）

| 叶 | rc/error | wall | CPU(user+sys) | 峰值 RSS | olean |
|---|---|---|---|---|---|
| `L57` | **0 / 0** | **127.43 s** | 127.43 s | **10,168,221,696 B（10.17 GB）** | 1,756,248 B |
| `L162` | **0 / 0** | **124.49 s** | 124.49 s | 10,167,877,632 B（10.17 GB） | 1,735,232 B |
| `L132` | **0 / 0** | **6.29 s** | 6.29 s | 6,192,709,632 B（6.19 GB） | 615,712 B |

`#print axioms` 原文（`logs/leaf/<leaf>.out`）：

```
L57:  fhbCheck = [propext];  leaf_pos = [propext, Classical.choice, Quot.sound]
L162: fhbCheck = [propext];  leaf_pos = [propext, Classical.choice, Quot.sound]
L132: fhbCheck = [propext];  leaf_pos = [propext, Classical.choice, Quot.sound]
```

**零 `sorryAx`**；无标准三以外的公理。

## 3. 数据同一性（“同数据”是 C 档的前置条件）

### 3.1 逐字段对表（`gen/verify_c_vs_a.py`，**ALL-PASS**）

- `fhbLo/fhbHi/fhbCq/fhbWq` 四行：**字符串逐字节相同**；
- `fhbCert` 的 `lo/hi/cq/wq` 脚手架：相同；
- `fhbCert.nodes`：**407/407、407/407、48/48** 个节点的全部 **10 个字段**
  （op, a, b, p0..p3, n0, n1, lit）与 A 档**逐字符串相同**（`node_diffs = []`）；
- `fhbCheck` 与 `leaf_pos` 的**陈述行**（`:=` 之前）逐字相同（两档均为 `… .f x := by`）。

### 3.2 构造子与 A 档字面量的 `rfl` 等价（Lean 探针 `ProbeNodes.lean`）

四类节点各抽一例，`(nq …)/(ns …)/(nk …)/(n2 …) = (⟨10 字段字面量⟩ : NNode 6)`
全部由 **`rfl`** 关闭（rc=0/0 error，3.53 s）——`def` 构造子的展开值与 A 档记录
**定义相等**。

### 3.3 骨架普查（C 档数据，`gen/skeleton_census.py`）

- γ4 `L57` vs `L162`：407 节点中 **11 个不同，全部是 op6（sqrt）括号**
  （下标 55,112,143,179,198,234,253,289,308,344,399）——与探针 A 档实测一致；
- η `L132` vs **另一 closer-#2 叶（record 0）**：**48 节点全部相同**，box 不同
  （补齐探针 UNRESOLVED 4 的“抽 2 叶对表”建议）。

## 4. 尺寸/D3 投影（实测叶字节，非 [EST]）

口径同探针：混比 316 γ4 : 95 η；HOL `v2a` 专用数据 **204,016 B**；全项目 =
缝合 + Gate-B 4 板 × 211,893 B + 桥/角点 100,000 B（后两项沿用探针 [EST]）。

| 叶数 | C 缝合源码 | C 缝合 D3 | C 全项目源码 | C 全项目 D3 |
|---:|---:|---:|---:|---:|
| 226 | 2.25 MB | 11.0× | **3.19 MB** | **15.6×** |
| 302 | 3.00 MB | 14.7× | **3.95 MB** | **19.3×** |
| 377 | 3.75 MB | 18.4× | **4.69 MB** | **23.0×** |
| 全 γ4 最坏（226/302/377） | 2.61/3.49/4.36 MB | 12.8/17.1/21.4× | 3.56/4.44/5.31 MB | 17.5/21.8/26.0× |

- 混比每叶 **9,934.2 B**（A：53,309.2 B，5.37×）。
- **用户带**：全项目源码 **3.19–4.69 MB ∈ [3,6] MB**；D3 **15.6–23.0× ∈ [14,29]×**。
- 与探针 [EST]（3.18–5.28 MB、15.6–22.8×）吻合；上端 +0.2× 来自实测叶字节
  （9,934 vs [EST] 9,821 B/叶）。
- 破 29× 的叶数（线性外推）：混比 ≈**501 叶**（全 γ4 ≈429 叶）。

## 5. D4 实测（C 档是否降低？→ 降 **44%**，优于 [EST]）

| 项 | A 档 | **C 档（def）** | 比 |
|---|---:|---:|---:|
| γ4 单叶 olean | 3,057,408 / 3,032,072 B | **1,756,248 / 1,735,232 B** | 1.74× ↓ |
| η 单叶 olean | 1,393,216 B | **615,712 B** | 2.26× ↓ |
| 混比每叶 | 2,663,001 B | **1,484,541 B** | 1.79× ↓ |
| 共享 `FhbSeamKit6.olean` | — | **832,096 B（一次）** | — |
| 缝合块 @226/302/377 | 0.602 / 0.804 / 1.004 GB | **0.336 / 0.449 / 0.561 GB** | **0.558×（−44%）** |

- 探针 [EST]“C 档外提常量/尾可望降一部分，量级仍 0.3–0.9 GB”被实测 **确认并优于**
  （0.336–0.561 GB）；仍高于 SD-1 可实现下界（4.7–60 MB）约 **6–9×**。
- 说明：D4 下降来自 **六常数/`litOK/preC`/SJet/`litJetOf`/`hstepC` 固定头外提
  + 每叶证书节点改 `def` 应用（oleans 不再逐叶存 407 个 10 字段字面量展开）**。

## 6. D5 实测（是否按预期不变？→ 不升反降 15–18%）

| 叶 | A 档 wall | **C 档 wall** | 比 |
|---|---:|---:|---:|
| γ4 L57 | 150.54 s | **127.43 s** | 0.846× |
| γ4 L162 | 151.57 s | **124.49 s** | 0.821× |
| η L132 | 7.44 s | **6.29 s** | 0.845× |

- 峰值 RSS：γ4 10.17 GB（A 10.21）、η 6.19 GB（A 6.22）——略降。
- `FhbSeamKit6` 一次性 **4.52 s / 5.76 GB**（摊销到 226–377 叶 <0.03 s/叶）。
- 证书值/内核 `decide` 工作量未变；wall 的下降来自 elaborated term 更小
  （def 应用 vs 10 字段字面量）。**G2 45 s/叶帽仍 2.77–2.83× 破**（既有
  `PAUSE_COST`，本档未关闭）。

## 7. 全量投影（226–377 叶，叶数仍 [EST]）

- 源码：**2.25–3.75 MB（仅缝合）/ 3.19–4.69 MB（全项目）**；
- D4：**0.336–0.561 GB**（含 Kit 一次）；
- D5：γ4 支占成本 96% ⇒ 按本档单叶率 **6.2–10.3 CPU·h**（比 A 档 7.4–12.3 降 15–18%）
  + Kit 0.0013 CPU·h；
- 每叶仍需一条 `rw [show sStepC = fhbSStep ctxC from rfl]`（§UNRESOLVED 1）。

## 8. 判词与 kill 线对照

| kill 线（探针 R1） | 实测 | 判定 |
|---|---|---|
| 通用封装 2 次编译不过 | `FhbSeamKit6` 首版 1 处 `mkCtx.hw` 失败 → 修复后 rc=0；另经历宏/def 记法迭代（均 rc=0） | 未触发 |
| 任一 γ4 叶源 >14 KB / η >6 KB | 11,590 / 11,547 / 4,498 B | 未触发 |
| `#print axioms` 出现标准三以外 | 3 叶均 ⊆ 标准三，零 sorryAx | 未触发 |
| 陈述/FQN 任何变化 | 叶 FQN 不变；`leaf_pos`/`fhbCheck` 陈述行逐字相同；DAG/box 逐字段相同 | 未触发 |

**判词 = `PASS`**：C 档封装可落地；D3 达用户带；D4 −44%（仍高于 SD-1 下界，
属待用户表态维）；D5 降 15–18%（G2 帽问题照旧）。

## 9. 交接（若编排者重开 `fhb-hybrid-pilot-w1`，本文件即工单附件）

- **可直接复用**：`FhbSeamKit6.lean`（`patch.diff`，纯新增，`git apply --check`
  PASS）+ `gen/gen_seam_c_emit.py`（按记录批量发射）+ `gen/verify_c_vs_a.py`（数据对表）。
- **全量工单要素**：叶数 226–377 [EST]；源码 3.19–4.69 MB 全项目；D4 0.34–0.56 GB；
  D5 6.2–10.3 CPU·h（γ4 主导）；每叶编译 ~125–127 s/10.17 GB、η ~6.3 s/6.19 GB；
  377 叶内核 ≈ 13.0 CPU·h。
- **风险**：① D4 仍 0.34–0.56 GB（需用户明批或另立削减设计）；② G2 45 s 帽
  2.77–2.83× 破（既有 PAUSE_COST）；③ 叶数 [EST]；④ `leaf_pos` 的 2 行 mustache
  （§UNRESOLVED 1）必须进发射器模板。
- **不做**：不接线、不减 SORRIED、不动 FHB 陈述/定义；本快照不含任何 in-tree 改动。

## 10. 纪律自检

- [x] 主仓 tracked 零改动（`git status --porcelain` = 0；收工 HEAD `f8eac361c`）
- [x] 快照 0 symlink（收工实测）
- [x] 生成源禁词（`sorry|admit|native_decide|^axiom`）= 0（4 个 Lean 文件逐文件 0 命中）
- [x] 无 `lake build`、无 certtm/bb_arb、无 `exec` 起 lean、lane ≤1 lean
- [x] 全程未设任何超时；全局 lean 并发峰值 3（他车道 2 + 本车道 1，pressure=1，
  RSS 峰值 15.2 GB < 24 GB）
- [x] `patch.diff` 双侧 `a/lean/... b/lean/...`，`git apply --check` PASS
- [x] 池：APFS 复制式 clone；开池三查（新鲜度锚 + η 深消费叶探针 + 收线链证据 9/9 rc=0）

## 11. UNRESOLVED（诚实边界）

1. **`leaf_pos` 需要 2 行 mustache**：直接 `exact fhbLeafPos fhbCert ctxC fhbCheck`
   时，`isDefEq` 在统一 `sStepC`（叶内 def）与 `fhbSStep ctxC`（Kit 泛型式）时
   触发默认 `maxRecDepth`；当前修复 = `rw [show sStepC = fhbSStep ctxC from rfl]`
   （语法重写；探针 PASS，陈述不变）。全量发射器必须带这两行。
2. **`ctxC` 的 4 条 box 引理**需 `show ((fhbLo i).toQ : ℝ) ≤ …` 先做 defeq 转换
   （直接 `norm_num` 不展开 `fhbCert.lo`；`norm_num [fhbCert,…]` 会 simp 递归）；
   成本已含在 §2 wall 内。
3. **D4 仍 0.336–0.561 GB**，高于 SD-1 下界 6–9×；C 档把它从 0.60–1.01 GB 降到
   0.34–0.56 GB。是否接受由用户裁决（探针 R3 条件仍未关闭）。
4. **叶数 226–377 仍是 [EST]**（HOL 150–250 × 1.51）；按实测 9,934 B/叶，混比
   **≈501 叶**时全项目 D3 触 29×（302/377 叶时 19.3/23.0× 仍在带内）。
5. **D5 的 −16% 是记法收益，不是证书值变化**：G2 45 s 帽仍 2.77–2.83× 破；
   若要真正压到帽内，需另立“内核重算型证书/叶率”设计（超出 C 档）。
6. **“同数据”的 Lean 级跨模块 equality** 未做（A/C 模块同名/FQN 相同，不能同时
   import 到同一环境）；以 §3.1 逐字段字符串 + §3.2 构造子 `rfl` 探针替代。
7. **宏版本已弃用**（保留为负结果）：宏 Kit olean 1,107,560 B、γ4 叶 olean
   2,321,808 B、wall 146.0–151.8 s；def 版本全面更优，故最终交付 def。

## 12. 证据索引

| 文件 | 内容 |
|---|---|
| `src/FhbSeamKit6.lean` | C 档共享封装（= `patch.diff` 的新增文件） |
| `src/leaves/FhbSeam14287L{57,162,132}.lean` | 3 张 C 档代表叶（实测编译源） |
| `src/probes/ProbeNodes.lean` | 构造子 → A 档字面量的 `rfl` 等价探针 |
| `gen/` | `gen_kit.py`、`gen_seam_c_emit.py`、`verify_c_vs_a.py`、`skeleton_census.py`、`project_d3.py`、`project_d4.py`、复用的 `gen_gate_a_emit.py`/`fhb_exprs.py`/`const_brackets.*` |
| `work/` | `env432.sh`、`compile432.sh`、`chain_kit.sh`、`compile_leaves.sh`、`collect_evidence.sh` |
| `logs/` | `kit_stats.tsv`、`leaf_stats.tsv`、`kit/`、`leaf/`、`probe/`、`verify_c_vs_a.json`、`skeleton_census_c.json`、`d3_projection_c.json`、`d4_projection_c.json`、`evidence_collected.txt` |
| `patch.diff` | 纯新增 `lean/Kepler/Text/TaylorSecond/FhbSeamKit6.lean`（377 行）；`git apply --check` PASS |
| `Evidence.md` | 命令 + RC + wall/RSS/olean + axioms 原文 + 池/快照核验 |
| `SHA256SUMS` | 快照全文件（0 symlink） |
