# DELIVERY — la27-zithlqn-w1（2026-10-28 执行、快照基线 2026-11-01）

车道：la27-zithlqn-w1（LA27 战役波 2：ZITHLQN 总装 → EAPGLE 链全净）。
工单原目标 = 填 `ZITHLQN_concl`（LA1:650-653）sorry 体。**首日复核翻案：LA1 侧不可闭**；
经协调者批准改道（中途回执 dfab6f17），按最小补件原则把总装落在唯一架构合法位置
= **LA25 `ZITHLQN_p25` 真体化**（去循环 re-export，陈述逐字不动）。

- 结论：**`ZITHLQN_p25` 真体化完成**。循环出口件（`ZITHLQN_p25 := ZITHLQN_concl h`，
  LocalConcl HOLD(b) 记档的循环路径）清除；体 = Section-A kit 全量装配
  （+420/−9 行，其中功能体 ≈400 行）。工作副本全文件编译 **EXIT=0、0 errors**、
  零新 sorry（LA25 仍恰 4 根既有 sorry）、零新 axiom 引入。
- 陈述冻结复核：`ZITHLQN_p25` 的 theorem 签名逐字未动（diff 仅替换其 docstring 与
  `:= ZITHLQN_concl h` 体）；八 CASE 件、全部既有件陈述零接触；LA1 **零编辑**
  （工作副本 LA1.lean 从仓拷贝后保持 pristine）。零新 sorry/admit/native_decide、
  无 `open Classical`。主仓零改动（git status 干净），kit 对 HEAD **pristine apply-check PASS**。

## 1. 首日复核（工单第一件事）——翻案三条

1. **牵动 LA25 双 sorry：确认**（recon §7.4「初审不需」翻案，EAPGLE 车道判断正确）。
   HOL 正本 ZITHLQN 总装（ZITHLQN.hl:2465-3200）六分量中五个用 `exists_vv`
   （k=4/5/6、5_sqrt8、4_3；:2519/:2578/:2637/:2827/:3153），两 pro 分量用
   `exists_vv_FF`（5_pro_cs/4_pro_cs，需 vv 0=v0、vv 1=w0 锚）。两件在仓 =
   LA25:303/:316 双 sorry，NEEDS = FF→rhoNode1 dart 层桥，LA25 头注明言
   non-vacuous 不可行 = corpus 级阻塞。
2. **模块方向翻案（比预想重）**：八 CASE 件 + exists_vv3 + SMALL_BALL trio + mod kit
   全在 LA25，而 LA25 import LA1。LA1:650 体在依赖方向上不可引用任何 `_p25` 件；
   照 WKEIDFT/SF-85「LA1 注册表装配惯例」原位闭合需整包移植（≈千行级）且仍撞
   exists_vv 阻塞。⇒ **LA1 侧根本车道不可闭，「EAPGLE 链全净」本波不成立**
   （e2e −1 顺延，编排者已改账）。
3. **LA25 CASE_5_pro_cs_p25 陈述带强化（移植偏差，新发现）**：HOL 正本
   （ZITHLQN.hl:1482）非边槽是 **2*h0 带**，LA25 落地孪生写成 **sqrt8 带**——
   而 JEJTVGB_pent_pro_concl 恰只提供 2h0 带 ⇒ 该件在总装中不可用（陈述冻结，
   不能削弱）。处置：私有 `zithlqnCase5Pro2h0_w1` 直接从通用
   `bbsV39_aPro_cycle_p25`（hlow 槽本就 a2-参数化，a2:=2*h0）重建 2h0 形；
   总装不消费 CASE_5_pro_cs_p25。**此偏差建议记入编排者对账清单**（quad 件
   CASE_4_pro_cs_p25 的 sqrt8 带与 quad_pro_concl 一致，无此问题）。

## 2. 装配法（kit 内容）

- **六分量接线**（JEJTVGB_assume_v39 = std ∧ std3 ∧ pent_diag ∧ pent_pro ∧
  quad_pro ∧ quad_diag，逐项 `refine ⟨?_,…⟩`）：
  - std（dTame k ≤ tauFun，k∈{4,5,6}）：`exists_vv_p25` 参数化 fan →
    `ZITHLQN_CASE_4/5/6_p25` 出 `BBsV39` → 波假设给 `0 ≤ taustarV39 s vv` →
    展开 `taustarV39 = tauFun(range vv)… − dsvV39` + `dsv_scs_init_p25`
    （dsv = s.d = dTame k）→ linarith。私件 `zithlqnStd_w1`（k/d/s/CASE-件/hmem/
    hseq/hsd 参数化）×3 实例。
  - std3：显式 mod-3 证人 + `exists_vv3_p25`（已证）出 fan 侧事实 →
    `ZITHLQN_CASE_3_p25` → taustar 的 k≤3 枝 = `tau3 v1 v2 v3 − dTame 3`，
    dTame 3 = 0（rfl）→ linarith。
  - pent_diag/quad_diag：`exists_vv_p25` + `ZITHLQN_CASE_5_sqrt8_p25`/
    `ZITHLQN_CASE_4_3_p25`，d = 0.616/0.467。
  - pent_pro/quad_pro：`exists_vv_p25`（无锚）+ **旋转重标**——定位 pro 边在
    回路像中的下标 i0，按 {vv i0, vv (i0+1)} = {p,q} 的两向分裂，私件
    `zithlqnRot_w1`（平移不变性：周期、下标单射、三组 range 等式）把证人
    重标到 0/1 位——替代 HOL 的 `exists_vv_FF` 锚定，从而**绕开
    exists_vv_FF_p25 与缺失的 LOFA_IN_E_IMP_IN_FF 桥**（该桥在 LA5 的
    localFan_p2 世界，本 import 世界无）。私件 `zithlqnPro_w1`（c1=表带参数、
    c2=非边带参数）×2 实例。
- **继承面收敛**：六分量全部只走 `exists_vv_p25` 单根（`exists_vv_FF_p25`
  不再被总装需要）。`#print axioms`（fullax.log）：
  `ZITHLQN_p25 = [propext, sorryAx, choice, Quot.sound]`；
  根本体 `exists_vv_p25` 同面；`ZITHLQN_CASE_5_pro_cs_p25` = 标准三 CLEAN。
  dart 层桥落地、`exists_vv_p25` 闭后，`ZITHLQN_p25` **零改动自动升标准三**。
- 私有支撑件（全 `private`，`_w1` 后缀）：`zithlqn_mem_w1`（8 入口成员关系桥，
  List.Mem 构造子直造，避 simp 过度化简）、`zithlqnRot_shift_w1`/`zithlqnRot_w1`、
  `zithlqnStd_w1`、`zithlqnCase5Pro2h0_w1`、`zithlqnPro_w1`。

## 3. EAPGLE 链闭合核算（如实）

- **本波未闭 LA1 侧根**：`EAPGLE_p27` 的 taint 根之一 `ZITHLQN_concl`（LA1:653）
  仍 sorry——方向阻塞 + exists_vv 阻塞双重（§1.1/1.2）。e2e −1 本波不记账。
- **本波实得**：① LA25 直源 sorry 4→4（不变，ZITHLQN_p25 原本不是 sorry 而是
  循环体）但 **循环 re-export 债清偿**（工单「不得 re-export」本意达成）；
  ② ZITHLQN 箭头 corpus 首次有真体（继承单根）；③ LocalConcl 的
  `ZITHLQN_discharged` HOLD 现可机械翻 WIRE（消费 `ZITHLQN_p25`，继承同根）
  ——归 LocalConcl 波的机械步，不在本车道；④ tau3 间接口（JEJTVGB_std3）的
  证明内容首次入册（经本箭头）。
- 下游自动升级路径：exists_vv_p25/exists_vv_FF_p25 双闭（dart 桥波）⇒
  `ZITHLQN_p25` 标准三 ⇒ 若编排者后续把 EAPGLE_p27 体改指 `ZITHLQN_p25`
  （LA27 需加 import LA25，无环：LA25 只依赖 LA1/LA23）或把 LA1:650 改 WIRE
  形（需解冻决策），EAPGLE 链即全净。本车道不动 LA27/LA1。

## 4. 落地重锚提示（锚点依赖）

kit 只动 **lean/Kepler/Text/LocalAuto25.lean** 三处（全部文本锚，无行号依赖）：
1. 文件头 FILE MAP `ZITHLQN_p25` 括注（锚：文本
   "(proved; re-export of the LocalAuto1 registry arrow"）；
2. 文件头 ENCODING NOTES 「The 7 circuit-concl twins」段（锚：该文本）；
3. `ZITHLQN_CASE_4_pro_cs_p25` 之后的旧 `ZITHLQN_p25` docstring+体
   （锚："/-- HOL `ZITHLQN` (ZITHLQN.hl:2465)"/"`theorem ZITHLQN_p25`），
   替换为私有支撑件块 + 新 docstring + 同签名真体。
LFα 落地（LA1 定义区 +8 行）与 W-B 落地（LA1 注册区三语句改形）均不触 LA25，
与本 kit 零冲突；本 kit 亦不依赖其落地序。

## 5. 诚实边界

- `ZITHLQN_p25` 是**继承级闭合**：axiom 面 = 标准三 + sorryAx，唯一根 =
  `exists_vv_p25`（LA25:327@new，原 :316；corpus 级 dart 层阻塞件）。
  语义内容 = HOL ZITHLQN.hl:2465 全部分量，无 sorry-in-body。
- `exists_vv_FF_p25`（另一根 LA25 sorry）现 **无任何总装消费**（旋转重标替代），
  但其自身 sorry 仍在仓（本车道不定尺闭它——其 NEEDS 与 exists_vv_p25 同为
  dart 层桥，闭桥波一并处理）。
- `ZITHLQN_concl`（LA1）sorry 未动：关闭它需要 (i) dart 层桥落地使
  exists_vv 可闭，且 (ii) LA1 解冻范围内允许整包移植或陈诉改形——超出本波，
  留给编排者重开定尺。
- CASE_5_pro_cs_p25 的 sqrt8-带强化是**对仓内既有陈述的观察**，本 kit 未改其
  陈述（冻结），仅绕行；是否回正（削弱至 2h0 正本形）交编排者裁决。
- 配额纪律：截断副本迭代 7 轮（head-999 + 块，迭代器 iter25.lean）；
  全文件直译 2/2 用满（run1 = LocalAuto25_new.lean 门跑 EXIT=0；
  run2 = LocalAuto25_ax.lean 尾部 #print axioms 捕获 EXIT=0，ax 追加件未入交付
  文件——交付件 LocalAuto25_new.lean 不含 #print）。探针一律
  `LEAN_PATH="$(cat /tmp/leanpath_pm12.txt)"` + `nice -n 19` 直调 lean，
  `script -q` 包裹读 `tr -d '\r'`；未触 lake、`.lake/`、/tmp/lfainteg、
  /tmp/pm12_oleans（只读）。

## 6. 验证记录

| # | 探针 | 结果 |
|---|---|---|
| 1-7 | 截断副本（LA25 头 999 行 + 块）迭代 | 第 7 轮 **EXIT=0**、0 error（前 6 轮暴露：omega 变量模不支持→ModEq 链、Nat.add_mod_self/add_sub_cancel' 签名漂移、+1 关联序、h0 遮蔽、simp 过度化简、未 β 目标） |
| 8 | 全文件门跑（fullgate.log） | **EXIT=0**、0 error；warning 恰 4 条既有 sorry 位点（:305/:319/:1572/:1686），零新增 |
| 9 | 全文件 + 尾部 #print axioms（fullax.log） | **EXIT=0**；`ZITHLQN_p25` = [propext, sorryAx, choice, Quot.sound]（根=exists_vv_p25）；CASE_5_pro_cs_p25 标准三 |
| 10 | `git apply --check`（主仓 HEAD，零写入） | **PASS**（pristine） |

## 7. 交付物（$S/la27-zithlqn-w1/）

| 文件 | 内容 |
|---|---|
| `kit-zithlqn.diff` | 正本 kit。**头 = `a|b lean/Kepler/Text/LocalAuto25.lean`（与工单抬头 LA1 不同——改道偏离，编排者已批）**；1 文件 3 hunks，+420/−9；对 HEAD pristine apply-check PASS |
| `fullgate.log` | 工作副本全文件编译日志（EXIT=0，4 条既有 sorry warning） |
| `fullax.log` | 全文件 + 尾部 #print axioms 日志（axiom 面捕获） |
| `DELIVERY.md` | 本文 |

预算自报（2×）：工具调用 ≈ 66/110；用时 ≈ 105 min / 2 h。
工作副本 /tmp/la27-zithlqn-w1/（LA1.lean pristine 零编辑；LocalAuto25_new.lean =
套用 kit 后的完整目标文件，供落地复核）。
