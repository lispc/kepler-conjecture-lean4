# DELIVERY.md — mv2-onebox-pilot-w1（2026-11-30 收线）

车道：`mv2-onebox-pilot-w1`（用户 2026-11-30 批「hol-search 的 order-2 均值形式一箱试点：发」）。
工具链 Lean **4.36.0**（Mathlib 同 436 Text 锥口径）；工作区 `/tmp/mv2-onebox-pilot-w1/`；
**主仓 tracked 零改动**（收工 `git status --porcelain` = 空）；不落库不 push。

---

## 0. §7.2 口径（开工即钉）

| 项 | 内容 |
|---|---|
| 原命题 | ① C549：`dihatn_x x1..x6 − 1.893 < 0` 于 `[4,6.3504]⁶`（HOL ineq `5490182221`，Xconvert 后 cert 行 ineqs.txt:8583）。② WKGUESB 最宽 prep cell（case 140，5 析取合取体，ineq.hl:281-300）。 |
| 当前方法 | HOL `m_taylor` 均值形式（点值+点梯度 @中心 + 全盒二阶导 21 通道 + HOL `eval_m_taylor_error` 三角误差项），我方载体 = 库内 `Kepler.Text.TaylorSecond`（HOL2Jet6/QInterval/UnaryBox/errq6/VBq6/PBq6/pos_of_slack6）+ 快照 `QitnpeaTaylor6.lean`（Fin-6 `taylor6_upper/lower`）。 |
| HOL 原版证明对象 | azure 生产：`verify_ineq0` 验证时重跑搜索（`informal_search.hl` construct_certificate），判叶 = `eval_m_taylor_upper_bound < 0`（M10）+ 最宽维中点二分（M19）；**try_mono = failwith（mono 从不触发）**；f0 直评通道对非多项式 = dummy。证书树 = 二分 glue + taylor pass 叶。 |
| HOL 证书单位/终止参数 | 单位 = taylor pass cell；终止 = max_depth 200 / max_width 1e-10 / pp=6（batch2/urban 实跑）。 |
| 我方终止参数 | 同 M10/M19 语义；深度帽 64（预算）；通道 = 2^-256 精确有理（roundOut 网格）。 |

## 1. 闸 1 — C549（判：一箱 NO-GO（数学）+ 1,753 叶闭合 + 角叶内核 PASS）

### 1.1 一箱 = 数学不可能（这是本试点最重要的负结果，带精确数）
- U = f_hi(c) + Σwᵢ|∂ᵢf(c)| + ½err ≥ −0.662040582659 + 0.428191832458 + 0.9088 = **+0.675 > 0**
  （err 用**真** Hessian 全盒范围，无任何膨胀；对角项单项 0.339 > 剩余预算 0.2338）。
  真 sup = −4.8277e−4（角 (6.3504,4,4,6.3504,4,4)，margin 仅 4.83e−4）。
  证据：`work/feas_c549.py` + `work/crosscheck.py`（sympy 符号 Hessian × mpmath FD 交叉验证）、
  `logs/feas_summary.json`。
- 我方 kit DAG 通道一箱实测：构建期败（sqrt 输入通道跨负 / atn |arg|≤1）。
- **对卡的两处勘误（回写建议给 pq / 卡）**：
  1. `CARD_C549_KCBLRQC.md` D1「HOL = 1 cell、0 次二分、整域一次闭合」与该卡 ERRATA
     「实测 cell 数 = 1」**均不成立**：`azure/ineqs.txt` 行 = prep 子例注册表（非搜索证书）；
     azure 验证时重跑搜索（`m_verifier_main.hl:460-478`），真实叶数未在日志打印（UNRESOLVED）。
     FormVerifier.tex:412 的「4」确为 pp 列（原卡此点勘误维持）。
  2. 消除列「投影 1–10³ 叶」实测 **1,753**（我方 kit 通道、深度帽 64）：略超 10³；
     但相对我方旧 G3 管线 212,798 叶 = **121.4×**；≤3× 闸相对 HOL 不可判（HOL 数未知）。

### 1.2 忠实搜索（M10+M19 + kit 通道，精确有理）
- 全盒闭合 **1,753 叶**（深 34；叶上界 [−0.689, −9.897e−5]；`logs/c549_leaves.json`）。
- 角叶（含 sup 点）：x∈[6.313675,6.3504]×[4,4.036725]²×[6.313675,6.3504]×[4,4.07345]²，upper −9.897e−5。

### 1.3 角叶内核证书（GATE 1 内核件：PASS）
- `certs/C549CornerLeaf.lean`（36,893 行 / 92 节点；emit_leaf_v2 Emitter 复用，车道侧驱动
  `work/emit_c549_corner.py`；**未改任何库内文件 ⇒ 无 patch**）。
- 编译（4.36.0 直调 lean；Kepler 依赖 = 主 `.lake` 当前 oleans **复制式**入岛（321 个），
  Mathlib 只读借用 436 池 `/tmp/shard-precompile-436-w2/island/build/lib`（LEAN_PATH 次位）；
  guard 全场 ≤3 lean / <24 GB / p<2）：
  - `#print axioms c549_corner_leaf_pass` = **`[propext, Classical.choice, Quot.sound]`**；
    rc=0；0 error；零 `sorryAx`/`native_decide`/新 axiom。
  - 叶编译 **75.88 s 墙钟 / 485.75 CPU·s / RSS 7.42 GB**（kit/taylor6 前置编译另计
    8.3/7.3 s，为一次性资产）。
- vs HOL（单位不同，如实标注 STRUCTURAL-DIFF）：azure 同 case 433.85 s（pp=6，含搜索整树）
  / pp=4 文档 1,726 s。我方 75.9 s = 单叶（搜索已完成）；不可同单位相除。

## 2. 闸 2 — WKGUESB case-140（判：PAUSE_COST（当前表示/当前预算），非数学判定）

- 盒解析（构造链 35 层逐字执行）：x1,x4∈[7.513370,8]、x2∈[4.0401,5.19525]、
  x3∈[5.1752,6.3504]、x5∈[4,6.3504]、x6∈[4,5.1752]。`logs/wkguesb_case140.log`。
- 根盒 5 析取实测：sqrt 析取 4 条上界全正（0.0139/0.2934/0.2891/0.0881）⇒ 不可判；
  **f_gamma 构建期败**：kit `atnUnaryBox` 的 |arg|≤1 前提在**膨胀通道** [−3.543, 4.071] 上失守
  （真 arg 域 |·| ≤ 0.88 —— 这是**我方一元盒表示限制**，非数学真值问题；azure 的 atn 界无此限制）。
- 忠实搜索（帽 64，预算内 ~20 min 后主动止损）：主区闭合，**停止时 3,125 个子盒达帽未闭**
  （集中在 x2≈x3 对角区：sqrt_x2−sqrt_x3 通道在 x2/x3 宽 ~5.6e−4 仍分不开符号；
  首轮观察到的「22 个」是 stdout 截断假象，实数见 `logs/wkguesb_case140.log`；
  azure 同位置靠深二分，其 urban 全轮均值 1.64 h/cell 与此一致）。
- **不外推**：不说「路线不可行」；缺口三件（kit atn 无 |t|>1 变体 / sqrt-sub 对角通道紧化 /
  更深预算）都是明确的工程消除项；与卡 `CARD_WKGUESB.md` 消除列（per-cell 余项紧化 +
  matan/trans rung 收紧）一致。
- 未做 Lean 发射（WKGUESB DAG ~5× 大于 C549，预算内未及；不预支）。

## 3. 闸 3 — 主仓零改动
`git status --porcelain` = 空（开工/收工双查）。`.lake`/`.lake-432` 只读；436 池只读借用；
岛内 Kepler oleans 为复制式（`cp -R`，无 symlink，`find -type l | wc -l` = 0）。

## 4. 资产与复用清单（全部既有，零新公理）
- 库内（4.36 Text 锥，直接 import）：`Kepler/Text/TaylorSecond/{Basic,Coordinate,QInterval,Arithmetic,InvSqrt,Bounds}.lean`。
- 快照复用（车道副本入岛编译）：`qitnpea-hol2-lean-leaf-w1/lean/QitnpeaTaylor6.lean`（389 行）、
  `lean/scripts/qitnpeaemit/kit/QitnpeaKit6.lean`（1,311 行冻结件）。
- 工具复用：`lean/scripts/qitnpeaemit/{expr.py,jet6_v2.py,emit_leaf_v2.py}`（语义镜像/发射器，未改）。
- 车道新文件（均在快照 `work/`）：`feas_c549.py`、`crosscheck.py`、`search_c549.py`、
  `emit_c549_corner.py`、`search_wkguesb.py`、`build_island.sh`。

## 5. 数字出处与复现
- 一箱预算：`python3 work/feas_c549.py`（mpmath 50dps + Fraction 精确）。
- 1,753 叶搜索：`python3 work/search_c549.py`（~164 s，12 核单进程）。
- 叶发射：`python3 work/emit_c549_corner.py`；编译：`bash work/build_island.sh`。
- WKGUESB：`python3 work/search_wkguesb.py`（解析 case-140 链 + 5 析取搜索）。
- azure 证据：`azure/results/output/batch2-delta/out-2/out/1/3030/2/3059/stdout:825-833`
  （case 3058 = prep-5490182221，Theorem + Time 433.854212）；机制 file:line 见 GATE.md。

## 6. UNRESOLVED / 移交项
1. HOL azure 的 C549/WKGUESB **真实运行叶数**（info_print_level 低未打印）——若外部可取
   对数则卡 D1 的倍率可升级 exact。
2. kit `atnUnaryBox` 的 |t|>1 变体（atan 全域 C²，二阶界需另证；本车道未做，非本批范围）。
3. WKGUESB case-140 对角区深二分完整闭合（预算超限未续；帽 64 下 22 盒未闭）。
4. pq/卡回写（编排者动作）：CARD_C549 D1 勘误（1-cell 误读）；C549 族叶数投影
   1–10³ → 实测 1,753（kit 通道口径）；本交付的 121.4×（vs 旧 G3）数字只引用不抄。
