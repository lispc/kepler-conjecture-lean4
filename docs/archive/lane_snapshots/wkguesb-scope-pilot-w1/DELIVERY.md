# DELIVERY.md — wkguesb-scope-pilot-w1（2026-11-30 开线；收线状态见文末）

车道：`wkguesb-scope-pilot-w1`（用户 2026-11-30 明批「发」；WKGUESB route B：
全 case 族 scoping + 证书族发射排产 pilot）。工具链 **Lean 4.32.2**（`.lake-432`
池冻结版）；工作区 `/tmp/wkguesb-scope-pilot-w1/`；**主仓 tracked 零改动**
（patch 外；收工时主仓 `git status` 里他人/编排者的在飞编辑见 §6 注记）；
产物交 `patch.diff` + 快照（SCOPING/CALIBRATION/logs/SHA256SUMS）。

---

## 0. §7.2 口径（开工即钉）

| 项 | 内容 |
|---|---|
| 原命题 | `bank_TSKAJXYWKGUESBsym`（PackingAuto21/Part01.lean:212 = ineq.hl:281 移植）：`∀ y ∈ [2hplus,√8]×[2.01,2hmin]×[2,2hmin]×[2hplus,√8]×[2,2hmin]², 0 < gamma4fgcy y lmfun ∨ y2<y3 ∨ y2<y5 ∨ y2<y6 ∨ y1<y4`。前台债 `nliTskWKGUESBsym`（Nli.lean:752，sorry）。 |
| 当前方法 | route B 证书族：x-space（x=y²）守卫忠实搜索（帽 64）→ 逐叶 jet 证书发射 → 4.32 逐叶 kernel 验证 → case 装配决策树。 |
| HOL 原版证明对象 | azure `check_cell`/`m_taylor` 逐 prep-cell 二阶 Taylor（234 子案，ineqs.txt:13269-13502；y-space 原条目 ineq.hl:281，prep x-form prep.hl:35321）。 |
| 证书单位/信任类别 | `HOL2Jet6` 二阶 jet + `roundOut` 2^−256 外向网格 + kit `pos_of_slack6`；无 `native_decide`/`sorry`/新 axiom；certtm 全程 hold。 |
| 终止参数 | 帽 64、最宽轴中点二分、守卫叶规则（＝sqrt-crosszero-w1 同款）。 |

## 1. Phase 0 scoping（验收项 1；判：完成，SCOPING.md 交付）

要点（全文/表见快照 `SCOPING.md`；此处只列结论）：

1. **234 case 族 = flat 重叠覆盖族**（非二叉树）；以基盒（2hmin→2.50 过度近似）做
   360,640 个初等 cell 的**精确覆盖验证：0 未覆盖**（`logs/parse_family.log`）。
2. **换域恒等式 RT1 数值验证**：`F_prep(y²) = −gamma4fgcy(y, lmfun)` 于 7 个盒代表点
   全部 ≤9e−16（`work/numeric_bridge_probe.py` + logs）——推导链全部定义性
   （Gram 配对＝term 级、lmfun 分支＝盒界、atn2 分支＝Δ>0）。
3. **RT2 预验**：deltaX 于基盒 64 角点最小 = **63999199/25000000 > 0**（精确分数）；
   C549 `quadMin2` 角点下降法可复用（ witnesses 需新算）。
4. **route theorem 缺口清单**（A1–A4 式）：RT0 盒桥（`mi_hminus_lt_h0` 复用）、
   RT1 恒等式（最大新资产，tsk_eval 体裁）、RT2 Δ>0（新 witnesses）、RT3 平凡、
   RT4 覆盖（234 族版需 case-split 链归纳）、RT5 case 装配（本 pilot 落地形态）。
5. **ERRATA（工单）**：azure 最贵子案是 **case 168 = 15,514 s**；case-140 = 2,953.6 s
   （≈中位）。工单背景「case-140 单案最贵 15,514 s」为误标（output 树逐行核）。
   pilot 本身不受影响（一切按 `(prep-...,140)` 逐字）。
6. **最小覆盖路线 NO-GO（范围钉死）**：{case 7, 8} 两盒虽精确覆盖基盒，但 case 7
   忠实搜索（帽 64）出现 **≥2,658 个 depth-64 未闭 cell** ⇒ 细分粒度是闭合必要性；
   234 族是正确生产粒度。已按资源护栏停搜（判词不变，范围＝当前帽/当前镜像）。

## 2. Phase 1 pilot（case-140 全链；判：GO，批量编译在跑）

全链每步实测（CALIBRATION.md §1 全表）：

* **搜索**：290 叶 / 深 17 / 未闭 0 / 156–181 s（sqrt-crosszero-w1 记录，本车道复算）。
* **发射**：290 叶 95.8 s；closer 分布 199 fg + 88 y2<y3 + 3 y2<y5（与搜索直方图一致）；
  min slack 2.2e-4（`logs/emit_stats.json`）。
* **逐叶 4.32 kernel 验证（编排者仲裁缩量：抽样 ≤30 叶）**：叶定理
  `leaf_pass : ∀ x ∈ D, <闭合析取 >0 形态>`；**抽样 21 叶全部 rc=0、
  `#print axioms` 全 = `[propext, Classical.choice, Quot.sound]`**
  （closer {0:11, 1:7, 2:3}，深度 3..17；fg 叶均值 560 s / 8.5–17 GiB，
  排序叶均值 7.7 s / ≤3.2 GiB——`logs/compile_all.csv` 逐件 rc/wall/RSS）。
  单件预检 L0 6.4 s/3.3 GB、L3（fg 旧版布局）527.9 s/12.56 GB 亦全过。
  **全 290 叶编译按仲裁移交 fleet W2**（compile_batch.sh 续跑即自动跳过已编件）。
* **共享链模块 WkgFGDefs**（pilot 的工程改进）：closer-0 叶的 canonical f_gamma
  383-def 链 hoist 成共享模块，`Fg = [标准三]`；跨模块桥接实验证明裸 `rfl` 在
  383 深链上卡死（`logs/bridge_probe.out`，真 RC=1 + sorryAx 陷阱复现，已按
  §7.1-9 记），共享模块方案把桥接归零——**fleet 量产采用此布局**。
* **case 装配**：`gen_assembly.py` 从叶记录重建二叉切割树（自检：每节点切轴=
  最宽轴、每叶恰属一侧），发射 `Wkg140Asm.lean`（6,724 行）：
  `case140_disj : ∀ x ∈ D140, Disj5 x`，叶定理 + linarith 路径盒隶属 +
  289 by_cases 决策树 + 0 跨模块桥。**编译移交 fleet W2**（仲裁缩量项；
  前置预验 linarith-atom 与 `sub_pos` 探针 rc=0，`logs/`）。

## 3. Phase 2 全族排产（验收项 3；判：PAUSE_COST，范围钉死）

* 原版侧 256.84 CPU·h [census 逐位复现]；我方叶数与 azure 时间**弱相关**
  （case 114=1,552 叶 vs case 140=290 叶）⇒ 全族叶数须逐案实测（W3 工单）。
* 按实测单价投影：叶编译总量 ∈ [6.5k, 40k] CPU·h ⇒ 3 槽墙钟 ∈ [90, 550] 天
  ⇒ **PAUSE_COST**（范围＝当前证书单位/当前发射格式/当前编译成本）。
  降本路径两条（发射格式压缩 / 证书单位增粗）写入 CALIBRATION §3.4，
  不判数学 NO-GO（原命题真、case-140 实测全闭、RT1 数值验证过）。
* Fleet 工单草案 W2/W3/W4 + RT 批：CALIBRATION §4。

## 4. 交付物（快照 `~/c17_backup/lane_snapshots/wkguesb-scope-pilot-w1/`）

| 件 | 内容 |
|---|---|
| `SCOPING.md` | case 族全景 + 覆盖验证 + RT 缺口清单 + 资产 file:line |
| `CALIBRATION.md` | 单价表 + 全族投影 + fleet 工单草案 + GO/PAUSE + ERRATA |
| `DELIVERY.md` | 本文件 |
| `patch.diff` | **纯新增 8 文件 9,908 行**：`lean/scripts/qitnpeaemit/wkguesb/`（README、parse_family.py、search_case.py、emit_case.py、gen_assembly.py、compile_batch.sh、numeric_bridge_probe.py、data/wkguesb_family_boxes.json）；`git apply --check` PASS 于 `140413a94`；8 个 `@@` hunk、双侧 `a/… b/…` |
| `logs/` | parse_family.log/json/tsv（234 盒+覆盖+逐案秒）、emit_stats.json、compile_L0/L3、cmp_fgdefs、bridge_probe（rfl 卡死证据）、compile_all.{csv,run.log}（批量逐件）、search_sample*.log、linarith/subpos 探针 |
| `work/` | 全部车道脚本 + 290 发射源（out140/）+ Wkg140Asm.lean + WkgFGDefs.lean |
| `SHA256SUMS` | 以上全部 |

**主仓不落 290 叶生成物**（2.0 GB 源/批量 olean）——它们是 case 级产品，
fleet 批再定落库形态；本车道 patch 只落可复用工具链。

## 5. 纪律遵守

- 车道全程 ≤1 lean（批量脚本串行 + guard_wait；其他 lane 并发时自动让槽）；
  主仓 tracked 零改动（见 §6 注记）；禁 `lake build`/auto_gate/地图仪器 ✓。
- certtm 全程 hold（纯区间/jet kit）✓。永不设超时：批量/搜索均无时间上限，
  唯一停止动作是 case-7 搜索的**资源护栏停**（判词已定、继续只增计数，DELIVERY §1.6）。
- 池复制式克隆（0 symlink 实测）；patch 带 `@@` 头、双侧 `a/ b/` ✓。

## 6. 注记

1. 主仓 `git status` 有**非本车道**的 tracked 编辑：`NLI6/Jet6.lean`（import 改
   `Kepler.Text.TaylorSecond.Wt0W.Wt0MatanData`）+ `lean/Wt0MatanData.lean` staged
   删除——为编排者/其他车道的在飞 re-pin，本车道未触碰，收工不还原。
2. compile_all.csv 的 rss 列单位为 MiB（标注 bug，CALIBRATION §6.3 已记）。
3. 本文件随批量/装配进度刷新；终态时补 §2 的批量终态计数与 `case140_disj`
   的 `#print axioms` 输出。
