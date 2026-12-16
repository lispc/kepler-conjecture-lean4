# DELIVERY — aq8-w3ae（AQ8 B 路收口换血）

> 车道：`/tmp/aq8-w3ae/`；主仓 tracked 零改动；产物在
> `~/c17_backup/lane_snapshots/aq8-w3ae/`。基线：开工时 `45cd4ec2`，
> **交付时 HEAD 已前进到 `cee26a78`**（他车道落库；`lean/Kepler/Text/TameSpine`
> 只新增 `JcajyduAqLeaf13W4a2b.lean`，不在本件依赖闭包内）。patch 为纯新文件，
> 在 `cee26a78` 上 `git apply --check` **PASS**，编译也在 `cee26a78` 工作树上完成
> （比 @45cd4ec2 更严）。

## 1. 件数与行数

- **1 个新文件**：`lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ae.lean`，**290 行**。
- 公开件 **3**：
  - `aq8w3ae_partsFstHdInjSND`：`∀ u v ∈ parts SND, (FST∘HD) u = (FST∘HD) v → u = v`（三支：W3yI / W3yII / case C）
  - `aq8w3ae_coreSNDNodup`：**hB 槽逐字陈述**（`W5:47` 的 binder 形，`.2` + `map head!.1`）
  - `aq8 : aq8Concl L hL`（W5 骨架一行代入；塔 **12/13**，只剩 AQ13）
- 私件 **7**：`aq8w3aeArc3`/`aq8w3aeFarc`/`aq8w3aeSn`（3 载体 abbrev）、
  `aq8w3ae_getLastMem`、`aq8w3ae_sndEq`（split 折平桥，`nextElPrevElUniq`）、
  `aq8w3ae_lastOfSub`（接缝不切）、`aq8w3ae_noTwoInParent`（同 r-part 两 part 收口）、
  `aq8w3ae_partsArc3OfHead`（head ∈ arc3 ⇒ part ⊆ arc3）。

## 2. axioms（`#print axioms` 输出，逐字）

```
'Kepler.Text.TameSpine.aq8w3ae_partsFstHdInjSND' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.aq8w3ae_coreSNDNodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.aq8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**零 `sorryAx`**，标准三。

## 3. 编译结果

- 命令（单文件、独立、`nice -n 19`；`-o` 父目录先 `mkdir -p`）：
  `cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" && nice -n 19 lake env lean -o /tmp/aq8-w3ae/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ae.olean Kepler/Text/TameSpine/JcajyduAqLeaf8W3ae.lean`
- **RC = 0，error = 0，warning = 0**（日志只有 3 条 `#print axioms`）。
- olean：`/tmp/aq8-w3ae/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ae.olean`
  （221,704 B，md5 `bd21c045dd70e691314351d17a3e7859`）；交付源 md5 `4d4cc34f45287dc49789ee855f34d99b`。
- 禁词：仅头注纪律框 + 探针行（第 11/287 行）出现 `axiom/sorry/...` 字样；代码零
  `axiom`/`sorry`/`admit`/`native_decide`。注释 depth max 1 / 末 0（6 开 6 合，无嵌套）。

## 4. `git apply --check` 结果

- `git apply --check ~/c17_backup/lane_snapshots/aq8-w3ae/patch_aq8w3ae.diff` → **PASS（RC=0）**
  @ `cee26a78`（工作树仅 `??` 本文件时先移出，check 后未回灌；主仓现为 clean +
  他车道未提交的 `M docs/priority-queue.md`（**非本车道改动**））。
- patch：`patch_aq8w3ae.diff`（296 行 = 5 行 diff 头 + 290 行新文件），路径带 `lean/` 前缀，
  `new file mode 100644`。

## 5. 数学路线（与前任裁决一致）

- 三支分派按 `u.head!/v.head! ∈ SND = arc3 ++ farc`：
  ① farc×farc → `aq8w3yI_farcHeadsEq`；② 交叉 → `aq8w3yII_crossHeadsNe`；
  ③ arc3×arc3 → `aq8w3z_partsSubArcRefine` 取同一 r-part `p`（`uniqParts` +
  `nodup_map_iff_inj_on` 的 r-side 单射），再 **接缝不切**：
  `lastOfSub` 证「`w ⊆ p ⊆ r`、`w ⊆ arc3`、末元 ≠ y ⇒ 末元 = p 末元」——
  否则 `nextElPartsUnlast`+`partsNextUnlast`（e-步）与
  `normalListPartsNextLast`（f-步）+ `nextElCat1`+`aq10_nextElPrefix` 相撞，
  经 `fListInjDarts` + `isRestrictedEListNondeg` 矛盾；
  `noTwoInParent` 分 `y ∈ p` 用 `aqs_lastPartsYNotCat`、`y ∉ p` 两种，
  末元相等后 `uniqSublistUnique` 收口。
- 收口：`uniqParts` + 本单射 + `nodup_map_iff_inj_on`；`hsN`（SND ∈ ntrans 1）
  由 `ntrans1` + `memReplaceFstMem` 自证（**hB 槽零额外前件**）。
- **无需 fLastSpine 直接投影**：`normalListPartsNextLast` 内部已消费它；
  已按工单机器核实路径（见 ERRATA）。

## 6. ERRATA（机器证据，勘误前任 §AQ8W3ae-0）

- `fLastSpine L r` = `hm.1.2.1.2.2.1 r hm.1.2.2.1` ✓（前任记录正确）。
- `loopListSpine L r` = **`hm.1.2.1.2.2.2.1 r hm.1.2.2.1`**（前任记录
  `hm.1.2.1.2.2.2` **少一个 `.2`**；probe 两例均编译通过，见
  `logs/probe_A1.log`）。

## 7. 与工单的偏差（如实报）

- **行数 290 > 工单估 ≤150**。原因：三支主定理本体 **58 行**（198-255；工单估 40–60，
  符合），但 case C 的 LAST 链需要 3 个私枢纽
  （`lastOfSub` 45 / `noTwoInParent` 46 / `partsArc3OfHead` 39 = 130 行）——
  工单的 40–60+8–12+≤5 预算未含此层。仍 < AGENTS §7 的 ~450 止损线，
  且未拆文件（工单要求单新文件）。
- `aq8` 已交（工单可选件），非留边界。
- 环境：起编时 `ps aux | grep 'bin/lean'` 有 2 个**他车道** `lean --run`
  （`/tmp/biefjhu-tm/...M0/M1.lean`，解释执行，不属于本依赖闭包）；本车道全程
  单文件 `nice -n 19`，总并发 ≤3（AGENTS §3）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器。

## 8. logs / 产物路径

- `~/c17_backup/lane_snapshots/aq8-w3ae/patch_aq8w3ae.diff`
- `~/c17_backup/lane_snapshots/aq8-w3ae/JcajyduAqLeaf8W3ae.lean`（= patch 内容）
- `~/c17_backup/lane_snapshots/aq8-w3ae/logs/compile_final.log`（RC=0，0err/0warn）
- `~/c17_backup/lane_snapshots/aq8-w3ae/logs/compile_315line.log`（压缩前同结果）
- `~/c17_backup/lane_snapshots/aq8-w3ae/logs/probe_A1.log`（fLast/loopList 投影 + split 桥 + 依赖签名 #check，0 error）
- olean：`/tmp/aq8-w3ae/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ae.olean`
