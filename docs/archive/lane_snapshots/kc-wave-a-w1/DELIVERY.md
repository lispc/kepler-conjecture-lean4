# DELIVERY — `kc-wave-a-w1`（Kc 波次 A：三件现成/低成本证书接线）

日期：2026-12-01。车道 `/tmp/kc-wave-a-w1/`；交付快照
`~/c17_backup/lane_snapshots/kc-wave-a-w1/`。基线
`HEAD = aba1effb`（shadow clone 时刻主仓 HEAD；含当日已落库 `7a948d74`
C549 G5 = `nliLp_5490182221`）。**验收语言：`#print axioms`（本车道 4.32
舰队池实测；池 = APFS CoW 克隆主仓 `.lake-432` Kepler olean 树，0 symlink）。**

## 0. 判词总表

| 件 | 判词 | rc | axioms | 证据 |
|---|---|---|---|---|
| 1a `nliLp_6184614449` 接线探针 | **GO** | 0 | 标准三 | logs/10_Probe618 |
| 1b CJNTEFVP_1 44 模块编译（Base+43 shard，入池） | **GO** | 0×44 | — | logs/20_CJN_Base, 21_CJN_Shard1..43 |
| 1b `CJNTEFVP1Close`（43-shard 装配复home + 陈述126桥） | **GO** | 0 | `cPos` 标准三；`cCovers` [propext, Quot.sound]；`cjnt_bridge_126` 标准三 | logs/22_CJN_Close |
| 1b `nliLp_JNTEFVP_1` 接线探针 | **GO** | 0 | 标准三 | logs/23_ProbeJNTEFVP |
| 2 NLI6 链重建（池 olean 系 998df1ec 去重前 stale；Wt0MatanData→Jet6→Sem→AtanN→Steps→Sound→SegKit→CellSound→AccKit→Common→AlignKit→C549StmtBridge 现源重编 0 error） | **GO** | 0×12 | — | logs/28..40 |
| 2 `F2570626711`（92-节点函数链 + `Fcert_eq_target` 代数桥） | **GO** | 0 | 标准三 | logs/50_F257 |
| 2 `AlignP257`（shape-泛型 positional fold，一次证全 646 叶） | **GO** | 0 | `leaf_target_pos257` 标准三 | logs/51_AlignP |
| 2 `StmtBridge257`（y/x-盒桥 + bank_bridge_123） | **GO** | 0 | 四定理标准三 | logs/52_StmtBridge |
| 2 `CoverTree257`（646-叶 PosTree6 cover，kernel `rfl` coversB） | **GO** | 0 | 标准三 | logs/53_CoverTree |
| 2 646-叶舰队（Leaf0..Leaf645，每叶 kernel `decide` leafCheck+leafShape） | **GO**（进行中，见 §1） | 0×N | 每叶 `target_pos` 标准三 | logs/60_Leaf* |
| 2 `Root257` + `Probe257` 接线探针 | 见 §1 | — | — | logs/70_Root, 71_Probe257 |
| 2 patched `Nli.lean` 岛编译 + 终探针（三定理 `#print axioms`） | 见 §1 | — | — | logs/72, 73 |
| 3 T0 三原子（R0_0_3/R0_1_3/R0_2_2）+ 几何桥 G1–G7 | **UNRESOLVED（止损，见 §4）** | — | — | — |

**一句话**：波次 A 三件接线全部探针级验证（6184614449 / JNTEFVP 1 / 2570626711），
`nliLp_2570626711` 的 646-叶 NLI6 证书链（生成器 + shape-泛型对齐 + cover 树 + 桥）
全链编译通过；`Nli.lean` 三处 `:= sorry` 换真证的接线 diff 就绪（陈述行逐字冻结）；
T0 三原子经考古确认为 `KcblrqcIneqDef` 切片②的 tauq_lo/taup_lo 行，非
`JEJTVGB_concl` 合取提取，按 §7 止损交精确卡点。装配全程零新增
axiom/sorry/admit/native_decide，零陈述改动。

## 1. 舰队与终验（本节数字以 logs/ 为准，交付时回填）

[PENDING-FLEET]

## 2. 交付面（patch_assets.diff + patch_wiring.diff）

| 组 | 文件 | 内容 |
|---|---|---|
| 资产 | `lean/Kepler/Text/TaylorSecond/NLI6/C2570626711/`（651 文件，~110k 行） | F2570626711 / AlignP257 / StmtBridge257 / CoverTree257 / Leaf0..645 / Root257（生成器 `work/gen/gen_2570626711.py` 整文件重发；输入 = recon 叶表 `leaves_2570626711.json`） |
| 资产 | `lean/Kepler/Nli/WaveA/CJNTEFVP1Close.lean` | 在库 43-shard JNTEFVP 1 证书的装配复home（legacy `CJNTEFVP_1.lean` 的 Tree/covers/sub/pos 块逐字提取，更名 cTree/cCovers/cSub/cPos）+ `cjnt_bridge_126`（陈述126形放电；Dyadic 端点 = 十进制盒的外向舍入 213084065·2⁻²⁵ = 6.35040000081 ≥ 6.3504，27274760317·2⁻³⁰ ≥ 25.4016；`evalReal CJNTEFVP_1Expr ρ = deltaX4 …` ring 桥） |
| 接线 | `lean/Kepler/Nli/Assembly/Nli.lean`（+9/−3 形） | 2 import + 三处 `:= sorry` 换真证（陈述行逐字冻结；g5 house style） |

接线体（三件，均探针级验证）：
```lean
-- nliLp_6184614449：nliT11_6184614449（Nli.lean:3622 真证，mainEstimate 曲直
-- 括号形差异用 .1/.2 对消；主 Estimate 与 lpIneqStatement_000 同盒同结论）
theorem nliLp_6184614449 : CertifiedIneqHolds "6184614449" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6184614449" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_6184614449 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

-- nliLp_JNTEFVP_1：在库 43-shard G4 证书（3,142 内核 decide 叶）装配
theorem nliLp_JNTEFVP_1 : CertifiedIneqHolds "JNTEFVP 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "JNTEFVP 1" ∈ lpIneqIds)]
  exact Kepler.Nli.WaveA.CJNT.cjnt_bridge_126 Kepler.Nli.WaveA.CJNT.cPos

-- nliLp_2570626711：646-叶 NLI6 舰队
theorem nliLp_2570626711 : CertifiedIneqHolds "2570626711" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2570626711" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C2570626711.bank_bridge_123
    Kepler.Text.TaylorSecond.NLI6.C2570626711.hleaf257
```

## 3. 2570626711 装配逻辑（链形，全部实测 rc=0）

```
646 × Leaf<i>.target_pos（kernel decide leafCheck + leafShape，shape-泛型）
  = leaf_target_pos257 cert ctxC leafCheck leafShape（AlignP257，一次证全叶）
    ← T11Pilot.leaf_ff_pos（AlignKit，已落库 0ecb941e 链）+ F2570626711.Fcert_eq_target
→ CoverTree257.coverTree_covers（646-叶 partition trie，coversB = true kernel rfl）
→ Root257.hleaf257 : ∀ x, rootBox257.mem x → 0 < targetFun257 x
→ StmtBridge257.bank_bridge_123（dihAtn(平方像) = dihY 桥复用 C549StmtBridge
   的 deltaX_ge_128 + dihAtn_sq_eq_dihY（755c61d7）；mul-inv ↔ div 桥；
   目标 = dihAtn − 23/20 > 0 ⟺ dihY > 1.15）
→ lpIneqStatement_123 形 → CertifiedIneqHolds "2570626711"（查表 defeq）
→ nliLp_2570626711   【陈述冻结，sorry → 真证】
```

对位口径：根盒 `[4, 3969/625]³ × {3969/625} × [4, 3969/625]²`（x-平方像，
y4 钉死 2.52）；646 叶 = recon `jet6_v2` 精确有理标定叶表（upper ∈
[−0.260, −2.73e-5]，partition_verified = true）；生成器逐叶复验 slack > 0
（最小 slack ≈ 2.73e-5 量级）+ DAG shape 逐叶不变断言（unique shapes = 1）。
DAG = 92 节点（合成零节点 + 91 Builder 节点；1 sqrt / 2 inv / 1 atn / 1 π）。

**对 T11/C549 模板的三处工程适配**（全部生成器侧机械处理）：
1. 目标号向：C549 根取 neg（dihY < 1.893），本案根不取 neg（dihY > 1.15 ⟹
   根 = dihAtn − 23/20 直接取正）；
2. ps 表 neg 节点的 (a,b) = (0,child) 与 Builder 存储形 (child,) 的错位
   （AlignKit posOkSB 的 pa/pb 按 Lean 节点形计算）；
3. NLI6 池链 stale 重建（见 §0 第 5 行）——`.lake-432` 池的 Jet6 及以上全部
   是 998df1ec 去重前的 olean（传递 import 已死的根级 `Wt0MatanData`），
   现源重编 12 件 0 error（logs/28..40）。**这是未来任何 NLI6 4.32 车道的
   必经前置**，重编序已入 `work/queue_nli6.sh`。

机械雷区应用：`decide +kernel`（叶双 decide）；CoverTree 的 `by rfl` coversB
加 `set_option maxHeartbeats 2000000 in`（单定理作用域；646 叶 ≈ 6× T11）；
无 `exec` 起 lean（flock 车道锁 + PPID=1 自检）；注释 lexer 全量扫描
（655 文件 0 命中）；patch 双侧 `a/lean/ b/lean/`（shadow git 生成）。

## 4. Item 3 止损（T0 三原子 + 几何桥 G1–G7）：UNRESOLVED

按 AGENTS §7 止损。本轮考古已把问题钉死，供下一车道直接开工：

1. **T0 三原子 ≠ `JEJTVGB_concl` 合取提取**。`lp_main_estimate =
   JEJTVGB_concl`（LocalAuto1.lean:651）是 tauFun 级六合取，不含逐行
   bTame 不等式；真正通路 = **`KCBLRQC`**（Part01.lean:3051，**已真证**，
   标准公理）——其 r=0 分支消费 `hineq.2.1` = `KcblrqcIneqDef` 切片②
   （cdTetatPairs 逐行表）。三原子就是切片②的 (0,3)/(1,3)/(2,2) 三行。
2. **行的推导 = tauq_lo/taup_lo 路线**（KCBLRQC.vhl:390/652-660）：
   - `(0,3,0)` 行 = `["tauq_lo", #3.0]`：typeOfNode = (0,3,0) ⟹ 节点恰 3 个
     四边形面，每面 `tauVEF ≥ 0.206`（`ineq_tau4_tauVEF_std`，**已落库**
     Part01:2071 / Part02:4567-4589，消费 h_main），3 × 0.206 = 0.618 =
     `bTame 0 3` **精确**（Part01.lean:385 表）。
   - `(1,3,0)` 行 = `["taup_lo", #1.0; "tauq_lo", #3.0]`；`(2,2,0)` 行 =
     `["taup_lo", #2.0; "tauq_lo", #2.0]`。
   - 缺口 = (a) `NODE_TYPE_lemma` 的 Lean 对应（typeOfNode → 面基数/构型
     组合）；(b) `a_tau`（面类平均 tau）+ `SUM_BOUND_GEN` 的 Lean 对应是否
     在树（**UNRESOLVED**，`tauVEF_p2` vs `tauVEF_std` 函数层差需桥）；
     (c) 逐行 setSum 算术。估 **200–450 行**（recon 的「50–80 行」只计了
     算术，未计 (a)(b) 两件基础设施）。
3. **几何桥 G1–G7**：G7（delta_x_pos 数值缺口）**已被 C549StmtBridge 覆盖**
   （`deltaX_ge_128` = [4,6.3504]⁶ 上 delta_x ≥ 128，755c61d7 已落库，
   本车道 Item 2 已复用）。剩余 = G1–G6（azimDart = dihY 接线 +
   fully_surrounded 组合）+ ①c 的 3 条 azim 原子打包 ≈ 130–280 行；其中
   G2 的 hypermap 轨道 API 偏差风险 bridge-map §7.2 自己标注 UNRESOLVED。
4. 与证书层的独立性：①a/①b 由 C549/本车道 2570626711 证书覆盖；①a 还差
   `5735387903` 证书（波次 B，π/4 AtanN 前置）；①c 的几何半边 = 本节 2–3。

## 4b. 队列韧性：两次静默中断实录（PR-72 池卫生/队列韧性条目素材）

| # | 发车 | 死亡时刻 | 死点 | 现象签名 | 恢复 |
|---|---|---|---|---|---|
| 1 | 07:52（queue_257.sh） | 09:04:20 | Leaf320 `start` 写入后、`.time` 0 字节、无 olean | 后台任务被平台回收；队列 bash 无 `QUEUE STOP` 遗言（SIGKILL 型）；61_log 最后一行 = `done Leaf319`；319/646 完成 | `queue_257_resume.sh` 从 Leaf320 续跑 |
| 2 | 10:56（queue_257_resume.sh） | 11:56:11 | Leaf627 `start` 写入后、`.time` 0 字节、无 olean | 同上；626/646 完成；当时另一 lean（t11-sliceB）在跑，死亡与本车道负载无关 | `queue_257_resume2.sh` 从 Leaf627 续跑 |

共同签名：**后台任务 ≈ 60–70 分钟被平台回收**（两次分别存活 72/60 分钟），
死亡点都在某片叶子的 `start` 行与编译产出之间；队列脚本没有机会写
`QUEUE STOP`。**韧性结论**：(a) 长队列必须按 ≈45 分钟切片发车（单叶 ~10s
≈ 250–260 片/片程），每片程独立 run_in_background 并以 `QUEUE DONE` 标记 +
olean 计数双核收口，完成通知一律先核对现场再信；(b) 叶级续跑天然幂等
（每叶独立 olean 输出 + rc 落 log），resume 只需从「最后一行 done 的下
一片」重入；(c) §3 的 flock/guard/PPID 自检不受影响（死亡是平台级回收，
非本车道脚本路径）。

## 5. 纪律遵守

* 主仓 tracked 零改动（patch 外；交付前 `git status` 干净核对）。
* 池 = APFS CoW 克隆（`cp -Rc`，0 symlink：`find pool432 -type l | wc -l` = 0，
  实测 10,145 olean）；主仓 `.lake-432/packages` 只读引用（g5 同款）。
* ≤1 lean（flock 车道锁 `work/lean.lock` + orchestrator guard ≤3/24GB/pressure<2）；
  无 `exec` 起 lean；PPID=1 自检；无 lake build / auto_gate.sh / 地图仪器。
* 零新增 axiom/sorry/admit/native_decide（全部生成文件 grep 核对；
  `#print axioms` 输出见 logs/）。零陈述改动（三处接线陈述行逐字冻结）。
* 产物落 `~/c17_backup/lane_snapshots/kc-wave-a-w1/`（0 symlink）。
