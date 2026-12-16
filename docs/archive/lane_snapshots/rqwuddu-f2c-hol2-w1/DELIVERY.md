# DELIVERY — rqwuddu-f2c-hol2-w1

> 基线 `40b1b174e494a6fbabb45b103d99a76b5e7c4a73`；工作区
> `/tmp/rqwuddu-f2c-hol2-w1/`；快照
> `~/c17_backup/lane_snapshots/rqwuddu-f2c-hol2-w1/`。
> 详细数学与源码锚见 `Evidence.md`。

## 0. 最终判词

**HOL 两顶层 split 可对照复刻；“2 个终端叶完成 Lean 证明” NO-GO。**

原 Azure 证明不是两个 Taylor 叶：split 0/1 分别有 **3363 / 6831** 个终端 Taylor pass，
各有 **3362 / 6830** 个普通二分 glue；合计 **10194 叶 + 10192 glue**，且
`pass_raw=mono=glue_convex=0`。两个顶层盒的切割面确为 `y1=2.52` / `x1=6.3504`，
三支仅是 HOL 负式与 Lean 正式的同一析取改写。日志、计数器源码和根盒数值检查都支持这一判词；
它不是旧 mono-prescan NO-GO 的替代说法，也没有把 HOL 存在证明冒充 Lean 已证。

**修域另有独立阻断：工单指定分子 `2645184458` 错误。** 它等于
`2.463519999757409…`，高于 `2.4635` 和实际 `2*hminus=2.463508844180608…`，会切掉真域。
候选 patch 改用精确外向下界 **`2645162983/2^30=2.463499999605119…`**。
纯覆盖 Lean 探针已证下界、上界和 split 覆盖，三个定理均只有标准三公理。
这只证明覆盖，不承诺修域后引擎收口。

## 1. 交付结果

| 工单项 | 结果 |
|---|---|
| RQWUDDU 旧盒反例 | 100 dps 三支全负；eta 两支另有 `Fraction` 负分子/正分母证据 |
| 修域数据 | `data/RQWUDDU.corrected.json`；两 split 候选同目录 |
| 修域 patch | `patch/patch.diff`；主仓 `git apply --check` PASS，/tmp 副本实际 apply PASS |
| SF/DEF-FIX | 不适用：bank 陈述与定义不动，覆盖由现有 hminus 定理胶水完成 |
| 同族审计 | **48 = 9 FATAL_CEX + 1 SOUND_DEAD_HMINUS + 38 UNRESOLVED** |
| HOL 对照 | `out/HOL_TWO_BOXES.tsv`、`out/hol_two_boxes.json` |
| 数值复现 | exact Fraction、60/80/100 dps、根盒 IA + 第一层 `x2=6` 切分；未跑 full-run |
| Lean 实测 | 仅签名与覆盖探针，RC=0；未做两叶证明 pilot，未关闭 `nliRestRQWUDDU` |

九个致命 case：CIHTIUM、GCKBQEA、JSPEVYT、MKFKQWU halfwt、
QITNPEA 2134082733、QITNPEA 3848804089、QITNPEA 5653753305、RQWUDDU、
TSKAJXY-RIBCYXU。九个 witness 均通过第二求值器 80 dps 和精确盒成员复核。
`SOUND_DEAD_HMINUS` 仅指 TSKAJXY-DERIVED 的人工死维无害，不是整案 Lean 已证；
其余 38 件不猜测。

## 2. 成本与下一道真实闸

10194 个 HOL 终端叶若机械套用既有 Rule P 27–31 s/叶，为 **76.455–87.782 CPU·h [EST]**；
不含树路径恢复、表达式适配、glue 和编译，不是完整收口预算。

下一闸不是重启农场：

1. 采用正确 RQWUDDU 分子并勘误旧文档；9 个 FATAL case 先逐案修端点、排除 witness，未修不得发射。
2. 从 HOL `Informal_search.construct_certificate` 导出或重建真实 `result_tree`；现有 Azure
   stdout 只有聚合计数，没有 10194 个终端盒路径。
3. 只对恢复出的 1–3 个真实终端盒验证 Lean 同款 Taylor 条件兼容性，再决定是否复刻整树。

## 3. 文件索引

- `Evidence.md`：完整证明方案、审计判据、HOL 源码锚和勘误清单。
- `patch/patch.diff`：仅 `pipeline/interval/out/cases/RQWUDDU.json` 一个分子的一行替换。
- `data/`：原 case、修正 case、两个 HOL 对齐 split 候选。
- `out/hminus_audit.tsv` / `.json`：48 案主表。
- `out/witnesses/*.json`：47 个搜索点；其中 9 个为致命 witness。
- `out/fatal_recheck.json`：9 件第二求值器复核。
- `out/hminus_repair_map.tsv` / `.json`：192 行逐端点保守修复映射，无闭叶承诺。
- `out/correctness.json`：精确端点、真根、旧反例、等振数值。
- `out/HOL_TWO_BOXES.tsv`、`out/hol_two_boxes.json`、`out/hol_corners.json`：HOL 对照与复现。
- `probe/RqwSignatures.lean`、`probe/RqwCoverage.lean`：小型 Lean 探针。
- `scripts/`：全部复现脚本；`logs/`：对应运行日志。

## 4. 复现顺序

在 `/tmp/rqwuddu-f2c-hol2-w1` 执行（均单进程、`nice -n 19`，无 wall-clock 超时设置）：

```bash
python3 -I scripts/inventory.py
python3 -I scripts/correctness_rq.py > logs/correctness.log 2>&1
python3 -I scripts/audit_hminus.py --random 64 > logs/hminus_audit.log 2>&1
python3 -I scripts/recheck_fatal.py > logs/fatal_recheck.log 2>&1
python3 -I scripts/repair_map.py > logs/repair_map.log 2>&1
python3 -I scripts/hol_two_boxes.py > logs/hol_two_boxes.log 2>&1
python3 -I scripts/hol_corner_repro.py > logs/hol_corner_repro.log 2>&1
python3 -I scripts/make_patch.py
```

patch 验证：

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check /tmp/rqwuddu-f2c-hol2-w1/patch/patch.diff
```

Lean 探针依赖复制岛（快照不重复保存 4.9 GB olean）：

```bash
rsync -a --copy-links \
  ~/repos/kepler-conjecture-lean4/lean/.lake/build/lib/lean/Kepler/ \
  /tmp/rqwuddu-f2c-hol2-w1/island/Kepler/
test -z "$(find /tmp/rqwuddu-f2c-hol2-w1/island -type l -print -quit)"
bash scripts/run_lean_probe.sh
bash scripts/run_lean_probe.sh \
  /tmp/rqwuddu-f2c-hol2-w1/probe/RqwCoverage.lean \
  /tmp/rqwuddu-f2c-hol2-w1/logs/lean_coverage.log
```

脚本使用全局 3 槽信号量、`orch_guard`（本车道预设至多再占第 3 个 lean、RSS<24 GB、
pressure<2）、PPID=1 自杀、EXIT 释锁、`nice -n 19`，无 `exec`、无 lake build。

## 5. 纪律与未决项

- 主仓 tracked 零改动、未 commit/push；主仓 `.lake` 只读。复制岛无符号链接。
- 零新增 axiom/sorry/admit/native_decide/假定理；未动 certtm、auto_gate、地图或农场。
- 38 个 case 保持 UNRESOLVED；完整 HOL 终端树路径未恢复；Lean 整证未做。
- 旧文档中 `2645184458` 的十进制换算和“RQWUDDU 两叶/凸 glue”口径需编排者勘误，
  本车道未直接修改 tracked 文档。
