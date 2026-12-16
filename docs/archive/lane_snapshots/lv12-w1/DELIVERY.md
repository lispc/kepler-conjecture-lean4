# DELIVERY — 车道 `lv12-w1`（LV 程序槽 A = LV1 LA36 + LV2 LA38 clean 侧物化波）

- 日期：2026-11-04 · 车道：**双波单模块机械物化（la35-root-w1 `a8e35ccf` 同款 + 自带
  Assembly 接线），单文件干净出口逐字合取 capstone**
- 起测基线：HEAD `1e139a28`（基线 I：cone 2,080,274 / SORRIED 134 / AXIOM 624）；
  **测量窗内编排者连环落库**：lv7-w1（`78faa582`，la22_capstone_w1 +570/−0）→
  lv13/lv9/lv18/lv34 三波对表 `8bac5d9b`（LocalConcl 累计 +2,299/−0，各锚互距共存编译全绿）
  ——本车道 kit 重生成于 `78faa582` 并按其复测全部编译闸（hunk 级不相交：本车道锚 =
  页脚 `#print axioms localconcl_wire_capstone_w1`；其余各波锚相距 >500 行）；
  **`git apply --check` 在收工时最新 HEAD `8bac5d9b` 复测 PASS**（工作order 闸满足于最新 HEAD；
  全量编译闸在 `78faa582` 内容上完成——本车道插入文本与宿主其他波插块互不影响，
  编排者落库时 e2e 闸复测）。
  签名源文件 LocalAuto36/38.lean 各窗口内零改动（signatures 与基线无关）。
- 工作区 `/tmp/lv12-w1/`；主仓 tracked 零改动（收工 `git status --porcelain` 实测 0 行，
  Evidence.md §5）。

## 0. 一句话结论

**双 capstone 落地**：`la36_capstone_w1`（131 支逐字合取）+ `la38_capstone_w1`（62 支逐字
合取），LocalConcl 纯插入 +1520/−0（单连续块：节 docstring + 两 theorem + 节尾各自
`#print axioms` 探针行，紧贴既有页脚探针行之前）；Assembly textCapstone 体内
`have hcap := localconcl_wire_capstone_w2` 行后 +2 行消费边（`have hla36 := la36_capstone_w1`
/ `have hla38 := la38_capstone_w1`）。**两 capstone 公理面实测恰标准三
`[propext, choice, Quot.sound]`、零 sorryAx**；LocalConcl standalone RC=0（sorry warning
0 = HEAD 基线逐位；全部既有常数公理面逐位不变）；Assembly standalone RC=0（/tmp shadow
olean 等价手核）；`git apply --check` 对最新 HEAD `78faa582` PASS。**预期接线后 cone
+452 上界（LA36 +240 / LA38 +212，scout 实测上界），19 支机械剔除折价 ≤35 fresh
（逐支账见 §3），诚实区间 ≈ +417..+452，精确值由编排者 e2e 闸复测**；SORRIED 134 ±0、
AXIOM 624 不变（两 capstone 零 sorryAx，BFS 干净子集 GROUP_SORRIED=0 ×2）。

## 1. 双波明细（种子账 = leftover-mat-scout probe1.out 逐件 SEED 行）

| 波 | 模块（宿主） | 顶层公开 thm 出口 | 干净种子 | **入 capstone** | 机械剔除 | sorried 剔除 | 预期 cone（上界） |
|---|---|---:|---:|---:|---|---:|---:|
| LV1 | LA36 XWITCCN（LocalConcl :507 已 import） | 149 | 138 | **131** | 7 生成件 | 11 | +240 |
| LV2 | LA38 terminal（LocalConcl :509 已 import） | 110 | 74 | **62** | 4 生成件 + 8 宇宙多态 | 36 | +212 |
| 合计 | | 259 | 212 | **193** | **19** | **47** | **+452** |

- conjunct 次序 = 干净种子名单序（probe1.out 每模块字母序）；体 = ⟨…⟩ 出口常数装配
  （@-前缀元素两模块均为 0 支），**零证明义务、零新 import、零手抄**——每支 conjunct
  文本 = 该出口在其模块源文件中的声明签名逐字（生成器 gen_items_lv12w1.py 机械抽取：
  声明头锚 → 花括号深度感知的体分隔 `:=` 切分 → binder/conclusion 分离 → ∀-形重排），
  `#check @name` 打印机 dump（logs/sigprobe_212.out，212 支全中）留作交叉参照；语义恒等
  由 ⟨…⟩ 装配的逐支 definitional unification 终检（LocalConcl standalone RC=0 即全数通过）。
- 每支 conjunct 上方注释携带：模块源声明行号 + 文件内 docstring HOL 锚（LA36 全 131 支
  有锚、LA38 61/62 支，`DIHV_NN_4PT` 无 docstring 锚行如实注记）。

## 2. 剔除支记录（逐支，工作order 剔除令）

### 2a. sorried 出口剔除（47 支 = 11 LA36 + 36 LA38，逐支全名单在
`logs/excl_la36_sorried.txt` / `logs/excl_la38_sorried.txt`，零支进入 capstone）

- LA36 11 支：`CARD_SLICE_EQ`、`HDPLYGY_CASE_3`（→ §2-1 GIANT 线）+
  `XWITCCN_CASE_3/4/4_3/4_sqrt8/5/5_pro_cs/5_sqrt8/6`、`XWITCCN_TYPE`（9 支 sorried 桩
  → §2-12 波 2 XWITCCN×4 + EAPGLE 线，scout §2 LA36 行正主）。
- LA38 36 支：`OWZLKVY0..4` 系列 terminal 不等式桩（LA38:3037 起，HOL terminal.hl:2239）
  等 → **§5-M1 terminal11/mnt11**（20 证书待粘 + 89 farm）+ nli farm y1..y6（scout §2
  LA38 行正主）。

### 2b. 机械剔除（19 支，生成器 no-forcing 规则，逐支在 `logs/gen_report.txt`）

- **LA36 7 支生成件**（def 方程/同余引理，源文件无文本声明、无签名可逐字抽取）：
  `B_SY1_nc2_p36.eq_1`、`aPro.eq_1`、`change_type_v2.eq_1`、`change_type_v3.eq_1`、
  `cycRow_p23.eq_1`、`scsToStableSyD_p36.congr_simp`、`vecmats_p4.eq_1`。
  佐证实验 `logs/t_eqlemma_microtest.lean`：打印机签名再具体化 **不可靠**（`⋯` 省略项
  重解到错误类型 `Set (ℕ → ℝ)` ≠ `Set (FinVec m 3)`；无 `⋯` 者亦遇 stuck typeclass
  metavariable）——RC=1 实测，故整类剔除而非用打印文本。（对照：lv7-w1 对同类 34 支走了
  打印机签名 token 级复检路线并过闸；两车道对生成件的不同诚实路线并录，不影响对方。）
- **LA38 4 支生成件**：`funlistAV39.eq_1`、`lnazim.eq_1`、`rho.eq_1`、`taum.eq_1`（同类同证）。
- **LA38 8 支宇宙多态**（陈述含自由 universe，`Type u` 会给 capstone 带宇宙参数、破坏
  `have hla38 := la38_capstone_w1` 消费形；la35 先例 FFBD_PER1_p35 同类）：
  `FUNLIST_EXPLICIT`(LA38:1660)、`IMAGE_SUBSET_IN`(:562)、`INSERT_SUBSET`(:3032)、
  `SUM_INTER`(:433)、`funlistA_diag`(:1719)、`funlistA_sym`(:1709)、
  `periodic2_funlistA`(:1691)、`periodic_vv_inj`(:3524)。
- **LA36 uncovered=1 件**：`_private.Kepler.Text.LocalAuto36.0.Kepler.Text.bFlat3_p36.eq_1`
  （probe1 UNCOVERED_LIST 唯一支）——模块私有派生件，结构不可达，记录不强制。

## 3. 预期 cone 折价账（诚实区间）

- scout 双口径上界（全 138+74 干净闭包 vs 基线 I 锥 fresh）：LA36 +240 / LA38 +212 = **+452**。
- 本 kit 19 支剔除的**逐支 fresh 上界折损**（probe1 SEED 行 fresh 值，闭包重叠故为上界）：
  LA36 7 支 Σfresh = 13（B_SY1_nc2_p36.eq_1 4、aPro.eq_1 2、change_type_v2.eq_1 2、
  scsToStableSyD_p36.congr_simp 2、change_type_v3/cycRow_p23/vecmats_p4.eq_1 各 1）；
  LA38 12 支 Σfresh = 22（funlistA_sym 4、periodic_vv_inj 3、FUNLIST_EXPLICIT/SUM_INTER/
  funlistA_diag/periodic2_funlistA 各 2、IMAGE_SUBSET_IN/INSERT_SUBSET + 4 生成件各 1）。
- ⇒ 诚实预期 **≈ +417..+452**（SORRIED +0、AXIOM 624 不变）；**精确值由编排者
  e2e 闸官方地图复测**（la35 先例：上界 453 → 落地 233，折价以闸内实测为准）。

## 4. 闸门记录（全部在本车道工作区，nice -n 19 串行、单 lean 进程、olean 全落 /tmp）

| 闸 | 结果 |
|---|---|
| 签名探针 | `sigprobe_212.lean` 212 支 `#check @name` RC=0，212 记录双射零缺零多、零 `✝` 私名 |
| 生成器守卫 | 212 支源签名抽取全数 bracket-平衡（新增机械守卫，见 §5 事故 (a)）；la36 节修复前后逐字节相同 |
| LocalConcl standalone（改后） | `lean -o /tmp/lv12-w1/olean/Kepler/Text/LocalConcl.olean` **RC=0**；`declaration uses sorry` warning **0** |
| LocalConcl standalone（HEAD 基线） | RC=0，warning **0** —— **逐位一致**；`depends on axioms` 全面 diff：**唯一 delta = 新增两行 la36/la38 标准三**，既有全部常数（含 `*_discharged`、w1/w2、la22/la35 capstone）公理面逐字节不变 |
| 两 capstone 公理面 | `#print axioms la36_capstone_w1` / `la38_capstone_w1` = `[propext, choice, Quot.sound]` **恰标准三零 sorryAx** |
| Assembly standalone | `lean -o /tmp/lv12-w1/olean/Kepler/Assembly.olean` **RC=0**（环境 = 8 个 Mathlib 包路径 + build 库全量 APFS 私有克隆 `/tmp/lv12-w1/fulllean`，其中 `Kepler/Text/LocalConcl.olean` = 本车道产物——克隆只读源、对主仓 `.lake` 零写入；克隆环境自证 impC：`#print axioms Kepler.Text.la36_capstone_w1 / la38_capstone_w1` RC=0 标准三）；warning 132（其中 `declaration uses sorry` 82）全部为主仓 HEAD 既有 Assembly 债，零条涉及本车道两行 |
| `git apply --check` | 收工时对最新 HEAD `8bac5d9b` **PASS**（kit.diff 两 hunk：LocalConcl @@ -5842,6 +5842,1526 纯插入（基于 `78faa582` 行号，apply 按内容上下文定位）、Assembly @@ -6987,6 +6987,8 两行）；编译闸在 `78faa582` 内容完成 |
| 未跑（按令） | auto_gate / 官方地图 / lake / 农场 / G4 —— 编排者落库时跑 |

- 接线边锚：Assembly `textCapstone` 体内 `have hcap := localconcl_wire_capstone_w2`
  （:6989）后插两行 `have`——消费即入锥，与 la35 w2 行同构、不动其余任何行。

## 5. 事故与诚实边界

1. **（已修复）`funlistA_empty` 截断 bug**：源陈述 `funlistAV39 [] False False
   (A := Prop) k = fun _ _ => False` 含具名实参 `(A := Prop)`——其 `:=` 在括号深度 1；
   la35 生成器先例的「首个 `:=` 切体」规则在此把陈述截断为 `... (A`（净括号 +1），
   首轮编译 RC=1（`unexpected token ':='` @ 节尾）。修复 = 切分规则改**深度 0 `:=`**
   + 新增「抽取陈述 bracket 平衡」机械守卫；修复后 la38 块 27 全陈述、la36 节
   逐字节不变、全 212 支过平衡守卫、重编译 RC=0。la35 已落库件不受影响（LA35 源无
   具名实参陈述；此为本车道新发现并回填生成器）。
2. **基线跨窗（1e139a28 → 78faa582）**：签名探针与首轮编译在 1e139a28 内容上完成
   （签名源两窗零改动，探针结论不受落库影响）；kit 最终版对 78faa582 重生成，全套
   闸（编译 RC=0 / axioms / sorry 逐位 / git apply --check）按 78faa582 重测。
   lv7-w1 的 la22_capstone_w1 +135 属其车道，不计入本车道预期。
3. **共享 .lake 窗口事件**：probe 期一次 `LocalConcl.olean does not exist` 瞬时错误，
   主仓 olean mtime 显示他车道并行重建窗口；本车道全程零触碰主仓 build 目录
   （`-o` 全指 /tmp），重跑即清。
4. 生成件（11 支）与宇宙多态（8 支）剔除是**诚实折价非丢失**：生成件的正文等号 RHS
   已随其 def 进入其余 193 支的闭包面（def 本体在锥内即语义在），宇宙多态 8 支转
   单待 L3 型可见性波（与 la35 FFBD_PER1_p35 同性质）。
5. 调用预算自报：~80 / 120；墙钟 ~3.0h / 3h。诚实部分交付不适用——双波全量落地。
6. **时序提醒（收工实测）**：lv-wire-w2 的 +5 have（hla22/hla13/hla9/hla18/hla34）已在
   主仓 worktree **未提交**（porcelain 唯一脏行，内容零 lv12 名字——非本车道产物，
   本车道全程零写主仓）。本车道 kit `git apply --check --cached` 对已提交 HEAD
   `10476c97` **PASS**；对含 lv-wire-w2 未提交行的 worktree RC=1（同锚冲突，预期内）
   ——lv-wire-w2 落库后本车道 Assembly 两行 trivial rebase（重跑生成器即可，锚行唯一），
   消费边互不冲突（名字不同、capstone 不同）。
