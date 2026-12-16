# DELIVERY — lane `packingconcl-c1-stage1`（PackingConcl 进 e2e，Stage 1）

- 主仓：`~/repos/kepler-conjecture-lean4`，HEAD = **5384f11d**
- 日期：2026-11-03
- 工单：`docs/lane-brief-template.md` §0 + 2026-11-03 树优先验收口径；`DECISIONS.md` 顶条（PackingConcl 进 e2e / 批 1 三槽）

**结论：工单 A/B 全部完成。** PackingConcl 整文件 standalone **RC=0 / 0 error**；Assembly standalone
**RC=0 / 0 error**；3 个新公开件公理面 = `[propext, sorryAx, Classical.choice, Quot.sound]`；61 件既有
PackingConcl 声明公理面零漂移；`Kepler.Assembly.textCapstone` 与 e2e root 公理面与基线**逐字相同**；
地图 shadow = **旧锥 31 / 新锥 37 / 新边 7**（与 F1 一致，**但须用 HEAD 源重建的 PA25 olean**，见 §6
环境告警）；两 kit 对 HEAD `git apply --check` **PASS**（只读，未 apply）；未运行 `auto_gate.sh`。

---

## 1. 改动文件、kit 与 Work 件

| 文件 | 改动 | kit |
|---|---|---|
| `lean/Kepler/Text/PackingConcl.lean` | +191 / −1（793 → 983 行） | `kit-packingconcl-c1-stage1.diff` |
| `lean/Kepler/Assembly.lean` | +2 / −1（7144 → 7145 行） | `kit-assembly-c1-stage1.diff` |

- `Work-PackingConcl.lean` / `Work-Assembly.lean` = HEAD + 上述 kit（整文件拼接态）。
- 仓内 tracked **零改动**、未跟踪**零文件**；`git status --porcelain` 空；未触 `lean/.lake/`；未用 `lake`。
- 其它文件（`PackingAuto2/19/25`、`LocalConcl`、…）**零改动**；F1 的 `kit-f1-upfzbzm.diff` 只读参考，**未 apply**。

kit 头形（仓相对双头，`git apply --stat` 只显示仓内路径）：

```
lean/Kepler/Text/PackingConcl.lean | 192 ++++++++++++++++++++++++++++++++++++
 1 file changed, 191 insertions(+), 1 deletion(-)
lean/Kepler/Assembly.lean | 3 ++-
 1 file changed, 2 insertions(+), 1 deletion(-)
```

roundtrip：`patch -p1` 到 HEAD 副本后与两份 `Work-*.lean` **cmp 一致**。

## 2. 新件（`namespace Kepler.Text`）

| 件 | Work 行 | 可见性 | 证法一句话 |
|---|---|---|---|
| `hlPairAdd_pc` | 544 | private | `setOfList` 二元展开 + PA19 `RADV_TRANS_EQ (0,a,u)` + `zero_add` ⇒ `hl [0,a] = hl [u,a+u]`（`a ≠ 0`） |
| `setSumCongr_pc` | 557 | private | `by_cases Set.Finite s`；两侧 `unfold setSum` + `dif_pos/dif_neg` + `Finset.sum_congr` |
| `setSumImage_pc` | 569 | private | `dif_pos` 两侧 + `Set.Finite.toFinset_image` + `Finset.sum_image`（`Set.InjOn`） |
| `rdwkarcConcl_pc` | 591 | public | F1 `rdwkarcConcl_p25` 逐字移植：unpack 反例 → `¬lmfunInequality`（PA19 `UPFZBZM` + `JGXZYGW_KY` 与密度上界矛盾）→ 取边和 >12 的 `u` → witness `{v｜v+u∈V} ∩ ballAnnulus`（`PACKING_TRANS`）→ annulus 和沿 `v ↦ v+u` 重编（`setSumImage_pc`/`setSumCongr_pc`/`hlPairAdd_pc`）→ `linarith` |
| `PACKING_CHAPTER_MAIN_CONCLUSION_discharged` | 716 | public | `refine rdwkarcConcl_pc hkc ?_ ?_`；第一腿 `intro V hp hs; exact OXLZLEZ V hnl hox hp hs`，第二腿 `intro V X hs hp hm hcrit; exact TSKAJXY V X hnl hs hp hm hcrit` |

- 3 私助件照 F1 `_p25` 版**逐字移植**，只改前缀 `_p25 → _pc`（docstring 内同源注记保留并改写为 `_pc`）。
- `rdwkarcConcl_pc` 体与 F1 `rdwkarcConcl_p25` 逐字同源（`UPFZBZM` 由 PA19 提供；PA2 的 `UPFZBZM_concl` 不再在路径上）。
- 新件零 `sorry` / `admit` / `native_decide`；未新增 `open Classical`（含 `in` 形）；未新增任何 import
  （PackingConcl 原本已 import `PackingAuto19` 与 `PackingAuto25`）。

## 3. 陈述冻结（脚本比对，全部 MATCH）

| 检查 | 结果 |
|---|---|
| `rdwkarcConcl_pc` 与 `PackingAuto2.RDWKARC_concl` 陈述逐字（仅声明名不同） | **MATCH** |
| `PACKING_CHAPTER_MAIN_CONCLUSION_discharged` 与 `PackingAuto25.PACKING_CHAPTER_MAIN_CONCLUSION` 陈述逐字（仅声明名不同） | **MATCH** |
| `RDWKARC_concl_discharged` 陈述 HEAD ↔ Work 逐字未动（只有体 `RDWKARC` → `rdwkarcConcl_pc`） | **MATCH** |
| `RDWKARC_concl_discharged` 的 `:=` 体改动 | 唯一一行 `  RDWKARC` → `  rdwkarcConcl_pc` |

> 假 discharge 已修：旧体 `:= RDWKARC` 指向的 PA19 `RDWKARC`（`PackingAuto19.lean:1067`）本身是 `sorry`；
> 新体 `rdwkarcConcl_pc` 是真实重推，路径上的 7 个 sorry 源是 PA15×5 + PA16 `QZYZJMC` + PA2 `GRUTOTI1_concl`。

## 4. 公理表（`#print axioms` 原文，本 Lean 4.32 下 `Classical.choice` 打印为 `choice`）

| 声明 | 公理面 |
|---|---|
| `Kepler.Text.rdwkarcConcl_pc` | `[propext, sorryAx, choice, Quot.sound]` |
| `Kepler.Text.RDWKARC_concl_discharged` | `[propext, sorryAx, choice, Quot.sound]` |
| `Kepler.Text.PACKING_CHAPTER_MAIN_CONCLUSION_discharged` | `[propext, sorryAx, choice, Quot.sound]` |
| `hlPairAdd_pc` / `setSumCongr_pc` / `setSumImage_pc`（private） | `[propext, choice, Quot.sound]`（标准三） |
| `Kepler.Assembly.textCapstone` | 基线 = 终稿 = `[propext, sorryAx, choice, Quot.sound]` |
| `Kepler.Assembly.the_kepler_conjecture_from_interfaces` | 基线 = 终稿 = **628 条逐字相同**（4 逻辑公理 + 624 native_decide ax；零非常规 axiom 新增） |
| PackingConcl 其它 61 件 | **逐件零漂移**（基线/终稿 61/61 全等） |

## 5. 地图 shadow（proof-term BFS，与 `lean/scripts/e2e_reach_map.lean` 同法）

| root | TOTAL_REACHABLE | SORRIED | AXIOMS |
|---|---|---|---|
| 旧锥 `Kepler.Text.PACKING_CHAPTER_MAIN_CONCLUSION`（PA25，HEAD 源重建环境） | 5,326 | **31** | 0 |
| 新边 `Kepler.Text.rdwkarcConcl_pc` | 1,987 | **7** | 0 |
| 新锥 `Kepler.Text.PACKING_CHAPTER_MAIN_CONCLUSION_discharged` | 5,533 | **37** | 0 |
| 全 e2e root（改后 Assembly） | 2,077,600 | **129** | 624 |
| 基线 TSV（`docs/e2e-reachability-map.tsv`） | 2,077,226 | 123 | 624 |

- 新锥 − 旧锥（按 `(module, name)` 对）：**+7**（= 新边 7 件逐字相等）**−1**（PA2 `UPFZBZM_concl`）。
- 7 新源：PA15 `BOUNDS_VGEN_klemma` / `CARD_MCELL_CONTAINS_POINT_klemma` / `MCELL_SUBSET_BALL_4` /
  `PACKING_BALL_BOUNDARY` / `SUM_PAIR_2_SET`、PA16 `QZYZMJC`、PA2 `GRUTOTI1_concl`。
- 全 e2e 增量 = **123 → 129（+6）**，与 `DECISIONS.md` 顶条预期一致；属「接口 shim 翻除 ⇒ 真实债显形」。

## 6. 环境告警（**重要，编排者必读**）

本机主仓 `lean/.lake/build/lib/lean/Kepler/Text/PackingAuto25.olean`（mtime **2026-11-03 11:52**）**不是 HEAD 源编译产物**：
`#print Kepler.Text.PACKING_CHAPTER_MAIN_CONCLUSION` 显示其体为

```
fun hkc hnl hox =>
  Kepler.Text.rdwkarcConcl_p25 hkc (fun V hp hs => Kepler.Text.OXLZLEZ V hnl hox hp hs) ...
```

即 **F1 kit 已进过该 olean**（`rdwkarcConcl_p25`），而 HEAD 源（`git status` 干净）仍是 `refine RDWKARC_concl ...`。
后果：**直接拿现成 olean 测「旧锥」会读到 37 而不是 31**（本车道首测复现：旧锥 37 / 新锥 37）。
`Assembly.olean` mtime 12:00 亦像是并发车道/回归在重建（非本车道写入）。

本车道所有 shadow 数字均改用**仓外 scratch + HEAD 源重编的 PA25 olean（RC=0，21.8s）** + 本车道新
`PackingConcl.olean` 的 symlink farm 测得；重编后三数 **31 / 37 / 7** 与 F1 完全一致。
**建议**：编排者做 map 复验前先 `lake build` 或按同法用源重建 olean，避免读到被 F1 污染的旧 olean；
本车道对 `.lake` **零写入**。

## 7. 删除行逐条说明 + REWIRE allowlist

两处删除，均为**证明项换 donor**，非声明头/签名/注释：

1. `PackingConcl.lean`（`RDWKARC_concl_discharged` 体）：
   - 删除：`  RDWKARC`
   - 新增：`  rdwkarcConcl_pc`
   - allowlist：`allow-rewire-packingconcl.txt`（内容即上面删除行）
   - `RW_DONOR=rdwkarcConcl_pc`
2. `Assembly.lean`（`textCapstone` packing 调用）：
   - 删除：`  obtain ⟨W, hWp, hWsub, hWlai⟩ := PACKING_CHAPTER_MAIN_CONCLUSION hneg hpnn hox3`
   - 新增：`  obtain ⟨W, hWp, hWsub, hWlai⟩ := PACKING_CHAPTER_MAIN_CONCLUSION_discharged hneg hpnn hox3`
   - allowlist：`allow-rewire-assembly.txt`（内容即上面删除行）
   - `RW_DONOR=PACKING_CHAPTER_MAIN_CONCLUSION_discharged`

建议闸命令（**先 apply 两 kit**；编排者执行，本车道未跑）：

```bash
cd ~/repos/kepler-conjecture-lean4/lean
GATE_MODE=REWIRE \
  RW_ALLOW=~/c17_backup/lane_snapshots/packingconcl-c1-stage1/allow-rewire-packingconcl.txt \
  RW_DONOR=rdwkarcConcl_pc \
  LANE_FILES="Kepler/Text/PackingConcl.lean,Kepler/Assembly.lean" \
  bash scripts/auto_gate.sh Kepler/Text/PackingConcl.lean RDWKARC_concl_discharged

GATE_MODE=REWIRE \
  RW_ALLOW=~/c17_backup/lane_snapshots/packingconcl-c1-stage1/allow-rewire-assembly.txt \
  RW_DONOR=PACKING_CHAPTER_MAIN_CONCLUSION_discharged \
  LANE_FILES="Kepler/Text/PackingConcl.lean,Kepler/Assembly.lean" \
  bash scripts/auto_gate.sh Kepler/Assembly.lean textCapstone
```

已按 `auto_gate.sh` 的 REWIRE 分支手工模拟（只读）：两文件删除行 ⊆ allowlist、无声明头删除、donor 在 adds 中、
added `sorry`/`admit`/`native_decide` 零命中。

## 8. 下波 Stage 2 工单（建议）

1. **假 discharge 清扫（本波只修了 `RDWKARC` 一处）**：对 PackingConcl 61 件逐一判「体是否只是引用一个自身
   `sorryAx` 的上游同名接口」，候选高价值项：
   - `GRUTOTI1_concl_discharged` 现引 `PackingAuto24.GRUTOTI1_concl_p24_pub`（axiom 含 sorryAx）；PA23 `GRUTOTI`
     据 docstring 已在 GT-5/GT-6 波真证。Stage 2 可评估「加 `import Kepler.Text.PackingAuto23` + 改接 PA23」，
     需按 §0 做 BFS 无环 + 全文件 warning/axiom 漂移核（PackingConcl 现已在 e2e 闭包内，可用 lake 正常重建）。
   - `REUHADY_concl_discharged` / `REUHADY_concl_version2_discharged`（PA24 `_p24` 体，含 sorryAx）同法评估上游真件。
   - `OXLZLEZ_concl_discharged` 的两处 `by sorry` bank：接口不带 `hnl/hox`，无法在本文件内消；Stage 2 可保留，
     并明确「带 bank 的调用方应走 `PACKING_CHAPTER_MAIN_CONCLUSION_discharged`（本波已提供）」。
2. **used-interface 全量接线**：按 `docs/e2e-reachability-map.tsv` 逐个检查 PackingConcl 中仍在 e2e 锥内、
   但 body 仍为单个上游常量的 `*_concl_discharged`，能重推的重推，不能的写明 mismatch/缺口。
3. **多根覆盖**：把 `Kepler.Text.rdwkarcConcl_pc`、`Kepler.Text.PACKING_CHAPTER_MAIN_CONCLUSION_discharged`
   加入周期性 typecheck / map root 集合；PackingConcl 本波起有 importer（Assembly），Lake 会随 e2e 重建。
4. **PA2 退役 SF**：`PackingAuto2.RDWKARC_concl` 与 `UPFZBZM_concl` 在本波后已离开 e2e 锥（仅剩 PA25 旧 capstone
   可达，而 PA25 capstone 已不在 Assembly 锥）；删除/退役属陈述面变更，走 SF，Stage 2 处理。
5. **指标复核**：落库后由 `map-metrics-v2` 复算 K-REACH/COVERAGE/SHIMS/ORPHANS；预期 e2e `SORRIED 129`、
   `AXIOMS 624`（本车道全量 BFS 实测）。

## 9. 验收对照

| 验收项 | 结果 |
|---|---|
| PackingConcl 整文件 standalone RC=0、0 error | ✅ `logs/final-pc.log`（RC=0，`: error:` 0，4.1s） |
| Assembly 整文件 standalone RC=0、0 error | ✅ `logs/final-asm.log`（RC=0，`: error:` 0，32.0s） |
| 新三件公理面 = `[propext,sorryAx,choice,Quot.sound]` | ✅ `logs/ax-work3.log` |
| textCapstone / e2e root 公理面与基线逐字一致 | ✅ `logs/asm-base-ax-clean.log` vs `logs/asm-work-ax-clean.log`（4 / 628，全等） |
| PackingConcl 其它件零漂移 | ✅ 61/61 全等 |
| 地图 shadow 31 / 37 / 7 | ✅（HEAD 源重建环境；见 §6 环境告警） |
| 两 kit `git apply --check` PASS | ✅（只读，未 apply） |
| allowlist 各 1 行、REWIRE 模拟 PASS | ✅ §7 |
| 新件零 sorry/admit/native_decide；禁 open Classical；零新 import（PC） | ✅ |
| 未运行 `auto_gate.sh` / 未用 `lake` / 主仓零改动 | ✅ |

## 10. 预算自报

- 工具调用约 **55 / 120**；墙钟约 **1h10m / 3h**（含两次 33s Assembly 全文件编译、PA25 源重编 22s、
  全 e2e BFS 2m06s、五次 4s 级 PackingConcl 编译）。
- 未用 `lake`；未写仓内文件；未触其它车道 scratch；F1 快照只读。
