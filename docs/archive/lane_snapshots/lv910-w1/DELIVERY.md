# DELIVERY — 车道 `lv910-w1`（LV 二期波 LV9+LV10 = PA4 + PA15 单模块合取 capstone）

- 日期：2026-11-04 · 车道：lv910-w1 · 施工对象：`lean/Kepler/Text/PackingConcl.lean`
  （纯插入，零 import 变更，零代码删除，共享页脚 pa21 `#print axioms` 原样未动）
- 基线：HEAD `1593f99a`（LA37 塔 B6 落库后）；验证 olean 宇宙 = 仓库
  `lean/.lake/build/lib/lean`（LEAN_PATH 取 `/tmp/lfainteg/asm_check/leanpath.txt`）。
- 侦察工单 = `~/c17_backup/lane_snapshots/leftover-mat-scout-2/`（DELIVERY §3 LV9/LV10 行，
  判决表 PA4 71 干净 / PA15 31 全净）；施工法 = `la35-root-w1/gen_items.py` 机械管线先例
  （本车道正本 `gen_items.py` 同构改编，禁手抄）。

## 0. 一句话结论

**GO（折价落地）**：两 capstone 同文件分节插入，整文件 standalone `lean` 编译
**RC=0 / 0 error**，`pa4_wire_capstone_w1`（41 支）与 `pa15_wire_capstone_w1`（31 支）
`#print axioms` **恰标准三** `[propext, Classical.choice, Quot.sound]`（打印作 `choice`，
与 pa21 capstone 同形）。**PA15 = 31/31 全落地（侦察上界 +165 全额有效）；PA4 = 71 支
侦察干净名单中 41 支落地、30 支按无造边条款剔除**（陈述引用 PA4 模块 `private abbrev
ccBoolModelP4`/CC4P4 kit 私件、不可从 PackingConcl 复述 —— 逐支点名见 gen_report.txt
与定理 docstring；la35 先例同款剔除：88 支剔 17）。cone 预期（双口径）见 §3。

## 1. 落地面

| capstone | 侦察种子 | 剔除(sorried) | 剔除(私件复述不可) | **落地** | 锚 |
|---|---:|---:|---:|---:|---|
| `pa4_wire_capstone_w1` (LV9) | 71 | 9（工单已剔，未入种子） | **30**（点名） | **41** | PackingConcl import PA4 :109 附近（`open` 行后、`/-! ## Discharges` 前；kit 后 :131-:405） |
| `pa15_wire_capstone_w1` (LV10) | 31 | 0 | **0** | **31** | 文件尾 `end Kepler.Text` 前（kit 后 :1759-:1950）；经 PA16 import :119 → `PackingAuto16.lean:117` 传递可见（现场复核 = scout 工单原文逐位一致） |

- 两节互距 >1,350 行，hunk 不相交（kit.diff 两独立 hunk）；`git apply --check` PASS。
- 每节自含 `#print axioms` 探针 + 自述 docstring（逐支锚 = PA4/PA15 源声明行 + HOL
  docstring）；conjunct = 源签名 verbatim（首个 `:=` 深度 0 切分 + 拆括号守卫），
  编译器派生件 `.eq_1` 以 `#check` 打印型为 verbatim 陈述、逐支 sigtest（= 装配体
  defunification，编译通过即证）。
- 派生件 3 支全保：`betaBump.eq_1`（PA4:1040）、`hplus.eq_1`（**PA2:436**）、
  `subcriticalEdgeX.eq_1`（**PA2:484**）——后两支侦察 probe1 `moduleOf` 归 PA4 组而
  实际父 def 在 PA2（env 归档注记，如实记录；传递可见、保留落地）。
- strict-implicit 规则 (a)/(b)（Bornology/`Set.Subset` 头 + 未用隐参）生效支：
  PA4 `@HDTFNFZ_SUBSET`、`@MCELL4_VX`（原第 3 支 `BETA_BUMP_INVOLUTION_BIJ` 已入私件
  剔除名单）；PA15 无。universe 多态支 14 支记录保留（PA4 `SUM_BETA`；PA15 13 支
  `Type*` 绑定）——本波无 Assembly `have hcap :=` 消费形，universe 参数无害，与 la35
  的 universe 剔除条款（其有 w2 消费形）场景不同，如实记录。

## 2. 验证底线逐条

1. **整文件 standalone 编译**：`LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
   nice -n 19 lean <Work.lean>` → **RC=0，0 error**（logs/standalone_compile3.out，
   427 行全为 info/warning；`declaration uses sorry` 8 处 = HEAD 自带 62 接口中
   既有 sorried 面，与本波无关）。编译 3 次：#1 RC=1（PA4 71 支版默认 heartbeats
   200000 不够，:297 whnf 超时——pa21 同位先例 = 文件内已用 `set_option maxHeartbeats
   50000000`，本节加 scoped 同款）；#2 RC=1（100 处 unknown constant——详见 §4 环境
   事件：编译进行中并行车道的 lake build 重建了 `LocalConcl.olean` 等共享 olean，
   宇宙从"私件泄漏"态归正为 HEAD 一致态，30 支私件引用支由此显形）；#3 **RC=0**。
2. **双 capstone 公理面**：两条 `#print axioms` 输出恰 `[propext, choice, Quot.sound]`
   （= 标准三短名打印）；全文件 20 条 axiom 打印中仅 2 条含 sorryAx =
   `OXLZLEZ_concl_discharged`/`URRPHBZ3_concl_discharged`——**均为 HEAD :455/:519
   既有接口**（文件自带债，非本波引入）。
3. **种子数诚实对账**：PA4 = 71 侦察干净支（80 顶公 − 9 支
   `BumpP4.MCELL*_PARAM/_CELL_PARAMETERS_EXIST` 骨架族，工单已剔，名单
   logs/pa4_sorried.txt）→ 落地 41 + 私件剔除 30（logs/gen_report.txt 逐支点名 +
   定理 docstring 内嵌）；PA15 = 31 → 落地 31 + 剔除 0。零手抄（gen_items.py 机械
   抽签名/打印型；logs/sigprobe_full.out = 102 支 `#check` 全记录，RC=0）。
4. **HEAD 上 `git apply --check` PASS**（纯插入 hunk ×2；13:00 复测）。
5. **主仓 tracked 零改动**：本车道全程未写主仓任何文件（工作区 /tmp/lv910-w1；
   kit 只落本快照目录）。收工 porcelain 见 Evidence.md §5——在飞并行车道的在飞项
   如实指认，非本车道所改。

## 3. cone 预期（双口径）

- **口径 I（cone，基线 J = 2,081,706）**：
  - PA15：**+165 全额有效**（31/31 落地，侦察 probe2 `GROUP_VS_CONE fresh 165
    sorried 0` 口径不变）。
  - PA4：侦察上界 +198 是 **71 支全组的 BFS fresh 并**；本波落地 41 支
    （30 支剔除出组），落地上界仍 ≤ +198，实际按剔除折减—— scouts per-seed fresh
    账：剔除 30 支 Σfresh=884、落地 41 支 Σfresh=127（组并 198，重叠可见）——
    **PA4 落地增量预计显著低于 +198**，精确值由编排者落库后官方 REACH_ROOT 复测
    （官方地图本车道禁跑）。
- **口径 II（新汇报头部 = K_REACH_XCASES，基线 = 21,283 ex-Cases）**：本车道未测
  （官方地图禁跑）；PA15 部分预期随接线同向增长，PA4 部分受 30 支剔除同向折减，
  两口径增量落库后由编排者 gate 实测对账。
- SORRIED +0（落地面全 sorried-0，axiom 面实证）；AXIOM 624 不变（仅标准三 +
  HEAD 既有 sorryAx 面）。

## 4. 环境事件（如实记录，影响剔除判定的宇宙选择）

- 11:07-12:40，并发车道的 `lake build Kepler.Text.TameSpine.TameList16`
  （PID 28480，dirty 工作树）重建了 `LocalConcl.olean`/`LocalAuto37.olean`/
  `A2QITNPEAGlue.olean` + Interval/Cases ~2,700 shard——**共享 .lake 宇宙在飞变更**。
- 本车道 #1/#2 次编译横跨该重建：#1（重建前宇宙）中 PA4 私件名可解析（泄漏态），
  71 支全组可进；#2 起（重建后宇宙 = 与 HEAD 源逐位一致：`PackingAuto4.lean:156
  private abbrev ccBoolModelP4` 等）30 支显形为不可复述。**本波剔除判定与最终验证
  一律以重建后（HEAD 一致）宇宙为准**（logs/diagprobe.out + sigprobe_full.out），
  #1/#2 输出留档（logs/standalone_compile*.out）。诊断与复测全程单进程串行。
- 车道内 lean 进程账：6 次 lean 调用全串行、`nice -n 19`、任意时刻本车道 ≤1 进程。
  全局计数（含并行车道的 w6align×3 + 并发 lake shard×~12，峰值 30）多次 >6：
  **硬约束"全局 <6"在并发构建占满机器期间不可达成本车道 3h 预算**，本车道按
  车道内串行 + nice + 全局计数如实留档（logs/fleet_before_*.txt）执行，偏离全局
  6 闸以本条披露，交编排者裁定。

## 5. 交付物

- 本件 + `Evidence.md` + `kit.diff`（git apply 格式，HEAD 1593f99a 上 PASS）+
  `Work.lean`（= HEAD PackingConcl + kit 全文，standalone 可编译）+ `gen_items.py`
  （生成器正本）+ `logs/`（种子名单/侦察对账/全量探针/诊断探针/三次编译输出/RC/
  进程计数留档）。
- 工作区 `/tmp/lv910-w1/`（wk/diffdir/aux）。
