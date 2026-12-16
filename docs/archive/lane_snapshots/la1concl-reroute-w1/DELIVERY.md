# DELIVERY — la1concl-reroute-w1（2026-11-01）

车道：la1concl-reroute-w1。任务：把 la1reroute-w1 已验证施工图（(c1) 上移装配点：
LocalConcl `_discharged` 装配层进 e2e 锥，LA1 注册表 22 件唯一通路；账目 151→157
净 +6）做成可落地执行 kit 并在 /tmp 副本上编译验证。

- kit 基线：**HEAD `6d45f712`**（施工图基线 `725699f4`，漂移见 §2）。
  车道进行中编排者落了 `797fd06a`（续155，未触两 kit 文件）：kit 已对新 HEAD
  复跑 `git apply --check` 通过，基线陈述以「≥ `6d45f712`」为准。
- 主仓 tracked 零改动（`git status` 空输出为证）；零 lake 子命令；`.lake/` 零写入
  （符号链接 overlay 只读）；`/tmp/lfainteg/` 未触碰。
- 探针全部 `/tmp` + `LEAN_PATH`（`/tmp/leanpath.txt` 9 项）+ `nice -n 19` 直调 lean。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `kit-reroute.diff` | **正本 kit**（任务规定头格式：`--- <主仓绝对路径>` / `+++ <Mod>.patched.lean`；2 文件 6 hunks，+95/−5 行） |
| `kit-gitapply.diff` | 同 hunks 的 `git apply` 便捷形（`a/lean/…` `b/lean/…` 头），已对 HEAD `--check` 通过 |
| `patch.py` | 生成器（锚唯一性断言；重跑可复现两副本） |
| `build/LocalConcl.patched.lean` `build/Assembly.patched.lean` | 应用后全文（与 diff 逐字一致） |
| `logs/` | 编译/axioms/剖面 8 份原始日志 |
| `probes/` | site_probe.lean、olean_probe.lean、错误剖面归一化对（orig/patched_errs.norm） |

## 2. 施工图 → HEAD 漂移清单

| 文件 | 漂移 | 对 kit 的影响 |
|---|---|---|
| `LocalConcl.lean` | **零**（mnt11_anchor:487、21 出口 :536-:1220、WKEIDFT_discharged:1309、OEHDBEN_discharged:1489、`end Kepler.Text`:1637 全部同施工图行号） | 无——kit 锚位照用 |
| `LocalAuto16.lean` | **零**（breakdown :384、JEJTVGB_p16 :488-505、包装 :516-518） | 无 |
| `LocalAuto1.lean` | +821 行：wkeidft2/3-w3 落仓（private `la1p1_*` kit）+ SF-85 忠实化——`WKEIDFT_concl` 加 `b1` 束缚 + 4 guards 且**已真证**（:3049，proof 零 sorry）；其余 21 件 `_concl` 陈述逐字未动；**LF-α（LocalFan 第 6 合取支）未落地**（diff 0 行），kit 无涉 | 第 22 件叙事变（见 §6） |
| `LocalAuto20.lean` | EQ_DIAG_STAB_6I1_02/03 体改按 corpus 形 `WKEIDFT_concl` 实例化（新 helper `diag6_add2/3_p20`、`b_diag_6I1_p20`） | 不触 kit（phase-1 不动 LA20） |
| `LocalAuto24.lean` | `WKEIDFT_concl_p24` re-export 升 corpus 形 | 同上 |
| `LocalAuto33.lean` | +380 行（追加；LocalConcl 消费的 8 件 p33 在场且签名未动——LC 副本 EXIT=0 侧证） | 无 |
| `Assembly.lean` | A2 落地（+7 import 行 :44-50 + QITNPEA 代入真证）→ **消费点位移 :6338→:6348、:6347→:6357**；注释锚 :1215→:1225、:6342→:6352、:6431→:6441 | kit 锚位全部按 HEAD 重定（patch.py 锚为文本锚非行号，天然免疫） |
| EV29（LA35） | 已落仓（`8fbc3452`）；LocalConcl 仍不 import LA35（m1asm B 批未落） | 与施工图预设一致，无锚位影响 |

## 3. 逐文件改动表（hunk 级）

**`lean/Kepler/Text/LocalConcl.lean`（2 hunks，+82/−0）**
1. LEDGER 记档段（+21 行，插于「Classic discharges」段前）：`ASSEMBLY WAVE 2026-10
   (consumption upshift)`——21 WIRE 出口改为本文件内被 `JEJTVGB_p16_discharged`
   消费、Assembly 换名、债面逐字不变、151→157 静态精算、无环证据指引（施工图 §4
   的文件级 docstring 义务）。
2. 文件尾 `end Kepler.Text` 前（+61 行）：`JEJTVGB_p16_discharged`（陈述 =
   `LocalAuto16.JEJTVGB_p16` :488 逐字；体 = `JEJTVGB_case_breakdown_p16` 21 槽
   `_concl→_discharged` 重填；a01 槽保 `(OEHDBEN h)`、a23 槽保 `BKOSSGE_p16`——
   与施工图 probe 1 逐字同文）+ 3 行包装
   `nonlinear_imp_lp_main_estimate_p16_discharged`（镜像 LA16:516-518）+ 2 行
   `#print axioms`（沿文件既有尾块惯例）。

**`lean/Kepler/Assembly.lean`（4 hunks，+13/−5）**
1. `import Kepler.Text.LocalAuto16` 后插入注释 6 行 + `import Kepler.Text.LocalConcl`
   （无环：全树 importer=0 + 模块闭包计算，施工图 §1.2，本车道复核 importer 仍=0）。
2. `:6348`（linearProgrammingResults）`(nonlinear_imp_lp_main_estimate_p16 hnl.2.2.1))`
   → `…_discharged hnl.2.2.1))`。
3. `:6352` 注释 + `:6357`（textCapstone）`have hmain : lp_main_estimate :=` 换名。
4. `:6441` T2 记档注释换名（另 `:1225` 消费链注释换名——与 hunk 3 相邻归并）。

## 4. 副本编译验证（/tmp，禁 lake）

| # | 探针 | 结果 |
|---|---|---|
| 1 | 补丁 LocalConcl 副本全文编译（`logs/log_lc_gate.txt`） | **EXIT=0** |
| 2 | 同文 `#print axioms`（`log_lc_axioms.txt`） | 64 枚全打印；新 2 件 =
  `[propext, sorryAx, choice, Quot.sound]`（与施工图 probe 1 预言一致；sorryAx =
  ASSEMBLY WAVE 2026-09-21 契约「债随证明项流动」，非新债——两新定理体零新
  sorry token）；21 出口 axiom 面逐字未动 |
| 3 | `lean -o` 重建 LocalConcl.olean + 符号链接 overlay 解析（`log_lc_olean.txt`
  / `log_oleanprobe.txt`） | `import Kepler.Text.LocalConcl` 解析到补丁 olean，
  新定理可见（模块名正确） |
| 4 | 补丁 Assembly 副本全文编译 vs **HEAD 原文副本** vs **`b8085328`（在库
  olean 同源文本）**（`log_asm_gate/orig/prev.txt`） | 三者错误剖面**逐位等同**
  （25 errors 全为既有 instance-defeq 类 + 全部 warning 位点；+8 位移归一化后
  `diff` 空——`probes/orig_errs.norm` vs `patched_errs.norm`）。即：kit 对
  Assembly 引入的编译面变化 = **零**；两换名位点在补丁副本中无新报错 |
| 5 | site probe（`probes/site_probe.lean`，`log_site_probe.txt`） | **EXIT=0**：
  两消费点精确形（`nonlinear_imp_lp_main_estimate_p16_discharged hnl.2.2.1` /
  `have hmain : lp_main_estimate := …_discharged hmnt`）elaborates；新旧 4 名
  共存、签名逐字、零遮蔽 |
| 6 | sorry token 计数（**模块口径**） | LocalConcl 54→54、Assembly 113→113
  （插入文本零 `sorry`/`admit`/`native_decide`/`open Classical`——`patch.py`
  字面量为证；原文既有命中如 LC:373 "re-admit"、ASM native_decide 注释未动） |

**诚实备注（验证 #4）**：HEAD 的 Assembly.lean 用裸 lean 直调（pinned
v4.32.2，与 lean-toolchain 一致）本就报 25 个 instance-defeq 错，且
`b8085328` 文本（正是 Oct 28 11:13 在库 olean 的源，时间戳吻合）同样 25 错
——裸 lean 直调对**该模块**是已知假阴性 oracle（lake 实际调用环境差异），
且在库 olean（Oct 28）落后于源（Oct 30 A2 落地）＝HEAD Assembly 文本尚未被
任何成功构建覆盖。因此本 kit 的 Assembly 侧验证 = 剖面等同（#4）+ 位点
elaborate（#5）+ `git apply --check` 过；**C2 闸必须由编排者
`lake build Kepler.Assembly` EXIT=0 落实**（施工图 §4 原判词不变）。

## 5. 影响面核验（装配点迁移后旧消费者逐一 grep）

| 对象 | 落地前消费面（全树实证） | 迁移后 |
|---|---|---|
| `import Kepler.Text.LocalConcl` | importer = **0**（Kepler/ + scripts/ 全树） | kit 加**唯一 1 条**（Assembly）；无环前提保持 |
| `nonlinear_imp_lp_main_estimate_p16` | 实消费 = Assembly:6348/:6357 **唯二**（其余 = 注释 4 处 + LA16:516 本体） | 两点全部随 kit 换名；旧名保留于 LA16（零删除）＝**零断链** |
| `JEJTVGB_p16` | 消费 = LA16:518（nonlinear 包装）唯一 | 包装被换名后失消费，本体留库存档（删除另立裁决，施工图 §3.1） |
| `JEJTVGB_case_breakdown_p16` | 文件级 = LA16（本体）/LA22/LA23（注释记档）/LocalConcl（kit 新引） | LA22/23 仅为注释，零动作 |
| 21 件 `*_concl`（LA1 注册表箭头） | 文件级 = {LA1（陈述）、LA16（旧实参表）、LocalConcl（docstring 记档）}，**零第三方**（11 名抽查逐一实证） | 出锥无残留路径；旧链在库完好 |
| e2e TSV | 无任何 LocalConcl 行（781 行，SORRIED 151） | C2 落库后重扫，预期进 §6 名单 |

## 6. 落地步骤（编排者视角）

1. **前置**：主仓 HEAD ≥ `6d45f712`；若 m1asm B 批（LocalConcl +LA35 import）在飞，
   先落或先 rebalance 本 kit（同文件串行，语义零耦合，施工图 §4 冲突面）。
2. **入仓**：repo root 执行 `git apply kit-gitapply.diff`（或 `cd lean &&
   patch -p5 -u < kit-reroute.diff`；注意 patch(1) 会偏好 `+++` 短名做 -p 剥离，
   故推荐 git apply 形）。应用结果 = `build/*.patched.lean` 逐字。
3. **build**：`lake build Kepler.Text.LocalConcl` EXIT=0（C1，可独立先落）→
   `lake build Kepler.Assembly` EXIT=0（C2，依赖 C1 olean）。与 A2 的 Assembly
   编辑编译窗互斥（同文件不同 hunk）。
4. **闸（THM）**：`#print axioms Kepler.Text.JEJTVGB_p16_discharged` /
   `Kepler.Text.nonlinear_imp_lp_main_estimate_p16_discharged` 含 sorryAx
   （本 kit `logs/log_lc_axioms.txt` 为凭）；随后 `lake env lean
   scripts/e2e_reach_map.lean` 重扫落库。验收断言 = 施工图 §4 C2 行：
   SORRIED = 落地日基线 **+6**；新进锥行名单 LA18=5、LA24=8、LA29=1、LA32=3、
   LA33=11、LA17=1、LocalConcl=1（mnt11_anchor）。
5. **C3/C4（phase-2 WKEIDFT/OEHDBEN 栈）不在本 kit**，理由见 §7。

## 7. 账目与 phase-2 的 HEAD 修正（诚实边界）

1. **151→157 口径**：施工图的静态子锥精算，本车道未重跑（不可 lake）。落地日
   以 C2 重扫实数立账。
2. **基线 151 本身已待刷新**：在库 TSV（SORRIED 151 / TOTAL 218433）落后于 HEAD
   ——`WKEIDFT_concl` 已在 LA1 真证（SF-85 + wkeidft lanes 落仓），其行若仍达
   锥已非债行；TSV 未重扫前无法精确定位当日基线（152→151 的 A2 落账与本次
   真证都未反映）。**验收断言按「基线 +6」相对式表达，不锁绝对数。**
3. **第 22 件（WKEIDFT）经济性已变**：施工图 phase-2 需「LA24 v2 链真证」前置；
   现在 LA1 corpus 形 `WKEIDFT_concl` 已真证且 LA24 `WKEIDFT_concl_p24` 升为
   corpus 形 re-export ⇒ LocalConcl:1309 `WKEIDFT_discharged`（HOLD(b) 显式
   sorry，体不引孪生）存在**廉价直翻 WIRE 通路**（体改按 corpus 形实例化，dropping
   guards 即得原 light 形陈述）——比施工图 probe 4 的整栈上移便宜。另注意
   施工图 phase-2 草案文本相对 HEAD 已漂移（「体=LA20 逐字」不再成立，LA20 体
   已改按 corpus 形实例化）。**建议 phase-2 另立车道重验**，本 kit 不含 C3/C4。
4. LF-α（LocalFan 第 6 合取支）未落地（diff 0 行），对本 kit 零影响；落地时
   编排者 rebalance 即可（施工图 21 出口皆 ScsV39 侧陈述，不经 LocalFan）。
5. 全仓 sorry 计数的「1,839」口径本车道无法在禁 lake 约束下复现（那是构建期
   `declaration uses sorry` 告警口径）；本 kit 以**模块 token 口径**（54/113
   不变）+ 新定理零新 sorry token 作等价闸。
6. 主仓 tracked 零改动（git status 空）；`.lake/` 零写入（overlay 为指向其内
   olean 的只读符号链接，/tmp 侧）；/tmp 工作区含 `tree/` overlay（约 1400 符号
   链接）与中间件，均不回流主仓。

## 8. 预算自报（2×）

- 调用：约 38 / 110 上限（未触 55 简报线）。
- 用时：约 70 min / 2h 上限。
- 纪律：lake 子命令 0；`lean` 直调 ×11 全部 `nice -n 19` + LEAN_PATH；
  `#print axioms` 置 namespace 外；探针文件零 `open Classical`。
