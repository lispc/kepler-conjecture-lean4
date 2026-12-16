# DELIVERY — 车道 `lv8-pa21-w1`（LV 程序槽 E = LV8：PA21（+136）物化波，PackingConcl 侧 capstone + 自带 Assembly 接线）

- 日期：2026-11-04 · 车道：**LV8 物化波（机械合取 capstone，零证明义务，两文件纯插入）**
- 发车基线：HEAD `d5996dd1`（LV 程序全量发车 commit）；**测量窗内编排者连落三库**：
  `78faa582`（lv7-w1，LocalConcl +570）、`7f719fba`（lv56-w1，LocalConcl +946）、
  `480bf8ea`（lv34-w1，LocalConcl +783）——三波均 **LocalConcl 单文件插入、均未接
  Assembly 线**（接线统一归 lv-wire-w2），对本车道两宿主文件（PackingConcl/Assembly）
  **零触碰**；本车道 `git apply --check` 按铁律对**最新 HEAD `480bf8ea`** 复验 PASS。
- 侦察输入：leftover-mat-scout（PA21 = 纯 GO：全文件代码 sorry 0，110 支顶层公开
  thm 干净出口，孤儿 = TSKAJXY 主链（PackingConcl:730 `exact TSKAJXY` 已消费）的
  未消费侧 kit）。
- 工作区 `/tmp/lv8-pa21-w1/`；主仓 tracked 零改动（收工 `git status --porcelain` 实测 0 行）。

## 0. 一句话结论

**重探逐位复现侦察值（零缩水），110 支全数物化（零剔除），四闸全绿**：fresh 探针
GROUP_VS_CONE **+136** / sorried **0**（cone、union 双口径同值），CALIB
K_REACH 2,080,274 / K_SORRIED 134 / UNION K_REACH 2,081,607 与侦察 probe2 **逐位一致**；
`pa21_capstone_w1` = 110 支逐字合取（生成器机械抽签名，`#print axioms` 恰标准三零
sorryAx）；PackingConcl 纯插入 +488/−0（节插在文件尾 `end Kepler.Text` 前，GRUTOTI
岛注记区字节不动）；Assembly 纯插入 +1/−0（textCapstone 体内 w2 锚行后
`have hpa21 := pa21_capstone_w1`）；**预期 cone 2,080,274 → 2,080,411（+137 = 组 fresh
136 + capstone 本尊 1），SORRIED 134 ±0，AXIOM 624 ±0**。

## 1. 重探实测（工单第 1 项，"发波前重探"）

仪器 = scout probe2 同口径复用（`logs/pa21_probe_fresh.lean`：CALIB + 162 根 union +
PA21 组 BFS 双口径 + 逐支 fresh/sorried/moduleOf + 110 条 `#check @name` 签名
dump），串行 `nice -n 19`，LEAN_PATH = `/tmp/lfainteg/asm_check/leanpath.txt`，
单 lean 进程（起跑前 ps 实测 0）。输出 `logs/pa21_probe_fresh.out`。

| 口径 | 本车道重探（HEAD d5996dd1 环境实测） | 侦察 probe2（基线 I） | 判定 |
|---|---|---|---|
| CALIB K_REACH | **2,080,274** | 2,080,274 | 逐位一致 |
| CALIB K_SORRIED | **134** | 134 | 逐位一致 |
| UNION K_REACH | **2,081,607** | 2,081,607 | 逐位一致 |
| GROUP_VS_CONE fresh / sorried / modFresh | **136 / 0 / 131** | 136 / 0 / 131 | 逐位一致 |
| GROUP_VS_UNION fresh / sorried | **136 / 0** | 136 / 0 | 逐位一致 |
| 种子数 / MISSING | 110 / 0 | 110 / 0 | 逐位一致 |

- **+136 未缩水**：重探期间落库的三波（lv7/lv56/lv34）全部是 LocalConcl 未接线
  capstone，锥中性——CALIB 与组 fresh 实测均与侦察逐位同值，即侦察值全额有效。
- 逐支账：110 支全 sorried 0；fresh 直方图 89×1、9×2、4×3、4×4、2×5、2×6
  （最大闭包 = `MCELL2_PARAM_D_UL` 6、`mi_y_bounds` 6，与侦察代表值一致）。
- 全部 110 支 `moduleOf` 实测 = `Kepler.Text.PackingAuto21`（含 `*.eq_1`/
  `*._abel_*` 方程生成件——SEEDMOD dump 实证，与 scout probe2 的 110/110 分组
  逐位一致）。
- 测量窗 olean 态：主 .lake 树 = 基线 I 内容 + lv7-w1 的 LocalConcl.olean 重建
  （07:56）+ lv56/lv34 的 LocalConcl 重建；Assembly.olean 未动（11-03 21:45）；
  PackingConcl.olean 未动（06:56 基线 I）。探针 CALIB 逐位复现基线 I 即为
  锥中性的实测证明。

## 2. kit 形态（工单第 2/3/4 项）

### 2.1 `pa21_capstone_w1`（PackingConcl.lean，唯一改动点）

- **插入位置**：文件尾 `end Kepler.Text` 行紧前（原 :996，现移至 :1484）；本节
  占 :996–:1483，**一个连续插入块 +488/−0**；既有内容字节不动（island 波 GRUTOTI
  注记区 :960–:994 完好）。
- **节形态**（自包含）：`/-! ### ... -/` 节 docstring + `theorem pa21_capstone_w1`
  （capstone，docstring 带方法学 + 重探实测数）+ 节尾 `#print axioms
  pa21_capstone_w1` 探针。零新 import（PA21 已于 :122 import）。
- **110 支全数在列，零剔除**（no-forcing 扫描：无 `✝` 私有引用、无宇宙多态——
  侦察 LA35 线的两大剔除类在 PA21 组零命中）。
- **逐字签名源 = `#check @name` 打印机 dump**（`logs/pa21_probe_fresh.out`）：PA21
  组约六成为编译器生成方程件（`compose6.eq_1`、`rotate2.eq_1`、`RCONE_GT_SCALE._abel_1_1`
  等），源文件无陈述文本——打印机 dump 是唯一的全组统一逐字源，且探针文件的
  namespace/open 面（`namespace Kepler.Text` + `open Kepler.Geom Set Classical
  MeasureTheory EuclideanGeometry`）与 PackingConcl 完全同面，打印名/记号在宿主
  逐字重析（la35 车道同一方法学，其在飞兄弟 lv34-w1 的 "打印机签名 token 级复检"
  即此件）。50 支有源陈述者由生成器回锚 PA21 行号 + HOL docstring 锚写入逐支注释。
- **体 = ⟨…⟩ 110 元素零证明义务**；2 支按 la35 机械规则取 `@name` 元素形
  （`SDIFF_SUBSET`/`SDIFF_TRANS`，Set.Subset 头结论）；合取次序 = scout
  seeds_clean.txt 1..110（probe1 PA21 SEED 名升序）。
- 消费边形态：`pa21_capstone_w1` 直接被 Assembly `have` 消费（本波自带接线，
  无 la35 式 w2 转发层——无既有合取支需要保型重排）。

### 2.2 Assembly.lean（+1/−0，自带接线）

- textCapstone 体内锚行 `  have hcap := localconcl_wire_capstone_w2`（:6989）后
  插一行 `  have hpa21 := pa21_capstone_w1`。
- 并行位记录：lv12-w1 亦在该锚行后插两行（LA36/LA38 kit 的 have）——本车道 kit
  只含自己一行；内容不同，编排者落库顺序合并即不相交。

## 3. 验证闸记录（工单第 5 项；全 /tmp，禁 lake，串行，ps<6）

| 闸 | 命令形态 | RC | 记录 |
|---|---|---|---|
| PackingConcl standalone（plain 路径） | `lean -o /tmp/lv8-pa21-w1/olean/Kepler/Text/PackingConcl.olean wk/.../PackingConcl.lean`，LEAN_PATH = 主 leanpath | **0** | `logs/pc_standalone.out`：sorry warning 8（全为既有 `*_discharged` 行 :233–:740，全部 < :996，基线一致零新增）；`#print axioms pa21_capstone_w1` = **[propext, choice, Quot.sound]** 零 sorryAx |
| PackingConcl standalone（farm 重编） | 同上，LEAN_PATH = farm | **0** | `logs/pc_farm.out` 同面 |
| Assembly standalone | `lean -o /tmp/lv8-pa21-w1/olean/Kepler/Assembly.olean wk/.../Assembly.lean`，LEAN_PATH = farm（kit PackingConcl.olean shadowing，la35 同款 128,246 链接符号农场） | **0** | `logs/asm_farm.err` 0 行（零 error 零 warning）；RC=0 本身即 shadowing 生效证明（HEAD 版 olean 无 `pa21_capstone_w1`，误用必报 unknown constant） |
| `#print axioms` 新 capstone | 节尾探针（两次编译各一次） | — | 恰标准三（`choice` = `Classical.choice` 在 `open Classical` 下的最短名显示，与同文件 17 条既有探针显示面一致）零 sorryAx |
| git apply --check | 对最新 HEAD blob（复验链：78faa582 → 7f719fba → 480bf8ea → 10476c97；末轮 = 纯 blob 重建目录 + 实 apply 字节级对账） | **PASS** | kit.diff = 2 文件纯插入，内容 +489/−0（488 + 1） |
| 消费机制证明 | `logs/consume_probe.lean`（import farm 内本车道 Assembly.olean，查 textCapstone 的 getUsedConstants） | 0 | **PA21_IN_TEXTCAPSTONE true**（w2 亦 true，共 547 常数）——have 行确实把 capstone 拉进 textCapstone 证明项闭包，e2e 锥 BFS 同口径可见 |

- 禁跑项确认：未跑 lake / 农场编译 / G4 / auto_gate / 官方地图（编排者落库时跑）；
  olean 产物全在 /tmp；主 .lake 树零写入（farm 为符号链接，只读指向）。

## 4. 预期 cone 账（官方地图对账口径）

- 接线后 e2e 锥 = 2,080,274 + **137** = **2,080,411**
  （组 fresh 136 = 110 种子本体 + 26 组内非种子件，BFS 双口径实测；+1 =
  `pa21_capstone_w1` 本尊，capstone 常数在锥内由 Assembly 消费边引入）。
- SORRIED **134 ±0**（组闭包 sorried 0 双口径实测；capstone 本身标准三）。
- AXIOM **624 ±0**（零新 axiom 面；110 支闭包无 sorryAx）。
- 本波为五车道中两个"自带接线"波之一（另一为 lv12-w1）：落库即入锥，不等
  lv-wire-w2。
- 诚实折价提醒（scout §3 闸原文）：本波生成器零机械剔除、重探零缩水，故本表
  即 BFS 实测上界本身，无 la35 式 453→233 型折价预期。

## 5. 时序账与并行车道

- 发车 HEAD `d5996dd1`；重探起跑时 HEAD 已 = `78faa582`（lv7 落库）——探针 CALIB
  仍逐位基线 I（lv7 锥中性），重探值与侦察值可比性不受影响。
- 收工 HEAD `10476c97`（queue 修复，docs）；测量窗内四波并行落库（78faa582 /
  7f719fba / 480bf8ea / 10476c97）与本车道两宿主文件零交叠。
- **apply-check 终局记录**：kit.diff 对 HEAD blob（非 worktree——收工对账时主仓
  worktree 带 lv12-w1 在飞的未提交 Assembly 2 行改动，porcelain 1 行，非本车道
  所为、未触碰）三段式复验：①对干净 worktree @480bf8ea PASS；②HEAD 前移至
  10476c97 后对 `git show HEAD:` 纯 blob 重建目录 PASS；③实 apply 后与 wk kit
  **字节级一致**（PackingConcl 996→1484 / Assembly 7150→7151）。
- lv12-w1 同锚行（Assembly :6989 后）并行插行：两行内容不同，顺序合并即可；
  kit.diff 的 Assembly hunk 上下文（锚行 + 前 2 行注释 + 后 2 行）不含 lv12 插行
  位置之后的行，lv12 先落后本波按序合并零冲突；若万一失配，Assembly 侧改锚
  textCapstone 体内任意既有 `have` 行（如 `have hmain ...`）等价（消费边只要求
  体内出现该 have，位置语义无关）。

## 6. 事故与预算自报

- 工具调用 ~60 / 上限 ~100；墙钟 ~1.6h / 上限 2.5h。
- 进程账：探针 5 次起跑（2 次脚本 bug 修复重启：块注释未闭合、bfsNew 先于
  `open Lean`、`#eval` 缺失——均为探针自身文本问题，一次修复一次重跑）+
  PackingConcl ×2 + Assembly ×1 + consume_probe ×1，全程单进程串行
  `nice -n 19`，起跑前 ps 实测 lean 进程 ≤1，总闸 <6 未触。
- 事故 1（本车道工作区内，零主仓影响）：`-o` 编译配双目录 LEAN_PATH 在
  Lean 4.32.2 下 import 不回退（最小复现 `logs/t_imp.lean`），改用 la35 先例的
  全树符号链接农场（LEAN_PATH 单目录）解决；事故 2：重建农场时误删 wk 源副本
  （`rm -rf wk/lean`），因生成器确定性（probe 输出 + HEAD 宿主文件 → 同一 kit）
  即时重生成，字节级同前——期间主仓零触碰（porcelain 全程 0）。
- 交付物：本件 + `Evidence.md` + `kit.diff` + 生成器 `gen_items.py` + `logs/`
  （fresh 重探脚本与全输出、两闸编译输出、consume_probe、gen_report 逐支表）。
