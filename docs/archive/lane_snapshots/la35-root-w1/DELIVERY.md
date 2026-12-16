# DELIVERY — 车道 `la35-root-w1`（LA35 出口聚合 capstone kit 落库件）

- 日期：2026-11-03 深夜 · 车道：**R1 落库 kit（w1 合取 capstone + w2 保型转发 + Assembly 一行 re-point）**
- 基线 HEAD：`0c445f94466cdbdd57133cdbb48e1df66762021a`（工单点名锚，实测一致；
  Assembly `have hcap := localconcl_wire_capstone_w1` 锚在 :6989 无漂移）
- 结论：**GO**。两文件 standalone 编译全绿、公理面达标、`git apply --check` 干净可 apply。
- 交付：本件 + `kit.diff`（+1751/−1）+ `gen_items.py`（生成器）+ `Evidence.md` + `logs/`
- 工作区：`/tmp/la35-root-w1/`（wk/ 副本 + 生成器 + 日志）；主仓 **tracked 零改动**
  （收工 `git status --porcelain` 仅余一行 `?? kit_histo.diff` —— **非本车道创建**：
  20:53 出现于仓库根的 0 字节未跟踪文件，疑为并发车道工件，本车道未触碰，如实报）

## 0. 一句话

`la35-mat-scout` 工单 R1 已落成可落库 kit：`la35_wire_capstone_w1`（71 出口逐字合取、
体 = 出口常量装配、公理面**恰好标准三**）+ `localconcl_wire_capstone_w2`（p16 switch ∧
la35bundle ∧ S1 其余 47 合取支的保型转发，体 = S1 capstone 投影重包装）+ Assembly
`textCapstone` :6989 一行 re-point（`_w1` → `_w2`，`.1` 投影语义不变）。88 出口名单中
**17 支按工单 no-forcing 规则机械剔除并逐支如实报**（§3），71 支在库。

## 1. 编译读数（LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)，串行，nice -n 19）

| # | 编译 | RC | sorry warning | error | 说明 |
|---|---|---|---|---|---|
| 1 | 基线 HEAD LocalConcl standalone | **0** | **23**（=21 HOLD+2 注入锚，与 scout §5 闸①一致） | 0 | `lean lean/Kepler/Text/LocalConcl.lean`，logs/baseline_localconcl.out |
| 2 | kit LocalConcl standalone（-o kit olean） | **0** | **23**（与基线完全一致，不加不减） | 0 | 从 wk/ 编译；另产 `/tmp` kit olean |
| 3 | kit Assembly standalone（re-point 后文本） | **0** | 82 | 0 | `lean -o /tmp/la35-root-w1/Assembly.olean Assembly_repoint.lean`，**REWIRE 等价手核**（绝未跑 `lake build Kepler.Assembly`） |
| 4 | 对照：HEAD Assembly 文本（_w1 行）× kit LocalConcl olean | **0** | 82（与 #3 逐位一致） | 0 | 证明 re-point 警告中性：同一 kit 环境、只换那一行、读数不变 |

- 未跑 auto_gate.sh、未跑 e2e_reach_map（按工单留给编排者）；全程无 lake、无农场/G4/shard。
- 起跑前 `ps` 闸实测 lean 进程 ≤4（<6）；lean 进程全串行。
- 收尾 olean 全在 /tmp（`/tmp/la35-root-w1/wk/lean/...`、`/tmp/la35-root-w1/Assembly.olean`），
  **共享 .lake 零写入**（对照实验通过 LEAN_PATH 前置 /tmp kit 目录 + 对 .lake 模块树做
  只读符号链接农场实现 shadowing，未改 .lake 任何文件）。

## 2. 公理面逐条（kit 环境 `#print axioms` 实测，logs/kit_localconcl.out / exit_axprobe5.out）

| 名 | 公理面 | 判定 |
|---|---|---|
| `Kepler.Text.la35_wire_capstone_w1` | **[propext, Classical.choice, Quot.sound]** | ✅ 恰好标准三，无 sorryAx——71 出口闭包全净（工单核心期望达成） |
| `Kepler.Text.localconcl_wire_capstone_w2` | [propext, **sorryAx**, Classical.choice, Quot.sound] | ⚠ 见偏差①：结构上必然——体引 S1 capstone，其既有债随型走 |
| `Kepler.Text.localconcl_wire_capstone_w1`（S1，对照） | [propext, sorryAx, choice, Quot.sound] | 与 HEAD 行为一致，未被本波扰动 |
| 抽样 5 出口：SUM_AZIM_EQ_ANGLE_LE4 / TECOXBMv2_step04 / HAFL2_RED / eePermOfHyp_p35_apply / w1_azim3 | 全部恰好 [propext, Classical.choice, Quot.sound] | ✅ 与 scout axprobe 31 件结论一致；含 @[simp] 件与 variable 域件两类边角 |

## 3. 与工单偏差（如实报，共 4 条）

1. **w2 公理面含 sorryAx（工单期望「恰好标准三」对本名不可达）**：w2 的型含 S1 其余
   47 合取支（保型转发 mandated），其任何证明项必然引用 sorried twin → sorryAx 流入。
   新增债 = **零**（82 Assembly sorry warning 与对照编译逐位一致；23 LocalConcl 警告
   与基线一致）。标准三达成者是工单真正的增量对象 `la35_wire_capstone_w1`。
2. **88 → 71 支在库，17 支机械剔除**（logs/gen_report.txt 逐支+理由）：
   - **12 支 private 引用**：EJRCFJD_W4_ASSEMBLY/_SGNFREE/_OF_RESIDUE、KCHMAMG_thm、
     W4_SGN_OF_KCH、dwDhplaneOfCircular/DartCross、dwDkchPair/SlotU/SlotW、
     frSplitAsmCheck、w1OrigWindow —— 陈述引用 LA35 `private def`
     （W4AsmKchSlot_p35 :30635 / W4AsmWindowSlot_p35 :30653 / W4RootSplitSlot_p35 /
     kchPlane_p35），文件外不可命名（探针打印 `✝` 机械检出）。
   - **2 支 def-kind**：KCHMAMG_p35（:21824）、kchKOMWBWC_p35（:22261）—— `def : Prop`
     陈述定型，非已证出口（kchKOMWBWC 仅有 private 证明件）。
   - **3 支宇宙多态**：FFBD_PER1_p35（`Sort u`）、NEXT_PRO_IMP_ALLS_STRICT_p35、
     permOfBijOn_permutesOn_p35（`Type*`）—— capstone 会继承宇宙参数，破坏工单
     mandated 的 `have hcap := <名>` 消费形（实测 "failed to infer universe levels"）。
   闭合影响：+fresh 数将低于 scout 的 +453 上界（该数按全 88 实测），精确值请按闸④
   `REACH_ROOT=Kepler.Text.la35_wire_capstone_w1` 复测收口。
3. **S1 capstone 实为 48 合取支（工单/scout 记「47」为简写）**：机械切分 S1 陈述得 48
   （= 47 twin 出口 + p16 switch），与 S1 体元素数逐一核对一致；w2 = 49 支
   （p16 ∧ la35bundle ∧ 47 尾支），体 49 元素（末元 = S1 最深右叶，无 `.1` 后缀）。
4. **签名抽取走「源文逐字」而非探针打印**：`#check @name` 打印型对少数件不可重析
   （打印丢 `(x : Set V3)` ascription、affineSpan→`↑line[...]` coe 变形，synthInstance
   失败，见 logs/subset_variant.lean 实验）。生成器改为机械抽取 LA35 源签名
   （binder/conclusion 深度 0 切分 + 逐字拷贝 + LA35:27585 `variable {V}{E}{FF}` 作用域
   组内联展开），探针输出保留为交叉参照（logs/sigprobe_88.out）；每支「合取型 ≡ 出口
   常数型」由 ⟨…⟩ 装配的逐项 defeq unification 编译验证（错一字即 RC≠0）。

## 4. 生成器说明（gen_items.py，先例 slice-wiring-w1/drafts/gen_items.py）

零手抄。`python3 gen_items.py probe` 产 88 连 `#check` 探针；`python3 gen_items.py gen`
读取探针 stdout + LA35 源 + HEAD LocalConcl/Assembly 副本，机械产出：
- **w1**：种子名单序合取（工单二选一之「seeds 名单顺序」，剔除按名单序移除）；每支 =
  源签名逐字（binder/conclusion 深度 0 切分；variable 组展开），支前注释带
  `LA35:行号 + 文件内 docstring HOL 锚 + 节题`；体 = 出口常数装配。元素形式机械规则：
  默认裸名（implicit-lambda 正确引入隐式望远镜）；结论头连接词为深度 0 `⊆`
  （Set.Subset 型，如 ePrime/vPrime_subset、TECOXBMv2_step03-06 等 21 支）→ `@名`
  （禁用 implicit-lambda，规避 Set.Subset 内藏 strict-implicit binder 的误引入）；
  「隐式 binder 全程未用」件（kchS0NeZeroOfPlane_p35 的 `{E'}`）同入 `@` 类。
- **w2**：陈述 = S1 支1（p16 switch 逐字）∧ la35bundle（= w1 陈述文）∧ S1 支2..48
  （paren 深度切分逐字重拼）；体 = `⟨localconcl_wire_capstone_w1.1, la35_wire_capstone_w1,
  localconcl_wire_capstone_w1.2.1, …, localconcl_wire_capstone_w1.2^47⟩`（49 元素，工单
  §3 R1 推荐款逐字落地）。
- **Assembly**：单行替换 `have hcap := localconcl_wire_capstone_w1` → `…_w2`（锚计数
  校验 =1）。
- **页脚**：既有 `#print axioms localconcl_wire_capstone_w1` 后追加两新名打印。
- LocalConcl 既有内容零改动（diff 删除面 = 0；唯一删除行在 Assembly，即工单点名的
  re-point 行）。

## 5. 落库后闸（编排者执行）

1. `git apply kit.diff`（已 `--check` 通过于 `0c445f94`）。
2. auto_gate：LocalConcl standalone（module 级）；Assembly 走本件 §1 #3 的等价手核已做。
3. `#print axioms la35_wire_capstone_w1` = 标准三（kit 编译已证）。
4. `REACH_ROOT=Kepler.Text.la35_wire_capstone_w1 lean scripts/e2e_reach_map.lean` 复测：
   预期 K_REACH = 2,079,707 + Δ（Δ ≤ 453，scout 上界按 88 支测；71 支在库、17 支剔除
   后 Δ 待实测）、K_SORRIED 135 不变、K_AXIOM 624 不变。

## 6. 预算自报

- 工具调用 ~66；墙钟 ~2.5h（session 内含 10 次 lean 编译，约 8 分钟纯 lean CPU）。
- 进程账：全部单进程串行 + nice -n 19；ps 闸每次起跑实测 ≤4 lean 进程；未用 lake、
  未跑农场/G4/shard、未跑 auto_gate/e2e_reach_map；主仓 tracked 零改动。
- 说明：diffstat +1751/−1 = LocalConcl 纯插入 +1750 行（含 w1 71 支、w2 49 支、
  两行页脚追加、节 docstring）+ Assembly −1/+1（工单点名 re-point 行）。
