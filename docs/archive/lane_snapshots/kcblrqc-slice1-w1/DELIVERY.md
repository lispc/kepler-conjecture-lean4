# DELIVERY — kcblrqc-slice1-w1（2026-11-30）

## 判词：**UNRESOLVED — 停手（按任务书「做法§3」STOP 条款执行）**

目标原子 `nliKcblrqcAzimNontri`（registry id `2570626711`，
`lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean:50-54`，基线 `088cc10c`）
**不能由幸存 legacy 证书闭合**。主仓 tracked 零改动（无 patch；`:= sorry` 维持原状，
无假闭合、无新增 axiom/sorry/admit/native_decide、无陈述改动）。

侦察快照：本目录。对表结论与全部数值证据如下。

---

## 1. legacy 证书侦察（提供了什么）

资产 = `lean/legacy/Kepler/Interval/Cases/C2570626711p200.lean`（组装件）+
`lean/Kepler/Interval/Cases/C2570626711p200/`（Base + Shard1..23，主位）+
`lean/legacy/Kepler/Interval/Cases/C2570626711p200Fill.lean`（FillParams 驱动，锥外 IO 工具）。

组装件导出（`_pos`）：

```lean
theorem C2570626711p200_pos (ρ : Fin 6 → ℝ) (hρ : boxMem C2570626711p200Box ρ) :
    0 < (C2570626711p200Expr).evalReal ρ
```

- 表达式头节点 = `.sub X (.div 23 20)`，即 **`dih_y(y1..y6) − 1.15 > 0`** 的编码；
  ite 树 = atn2 三支（`|−X4| − S < 0` / `0−(−X4) < 0` / `−X4 < 0`），与 QITNPEA 先例
  （`A2QITNPEAGlue.lean`）同一 emit_lean.py 形态 ⇒ **证书语义与机器 ineq
  `2570626711`（`dih_y > 1.15`，ineq.hl:1811-1827）逐点对得上**：同 id、同不等号、
  同常数 23/20=1.15、同 6 变量 y-空间。
- 证书来源：commit `0588df21f`（2026-09-14，G4 FillParams 工具链端到端小样验证）。
  commit message 原文：**「端到端（案例 2570626711，sqrt:4 / atan:7 /
  全量 1,880,802 叶——只做小样）」**。

## 2. 对表结论：**对不上（两处独立硬差异）**

### 差异 1（证书侧，决定性）：p200 = 279 叶「小样」，只覆盖全案盒的一个角盒

| 维 | p200 证书盒（Base.lean:27） | 全案盒（ineq.hl:1812-1826，h0=1.26；`cases/2570626711.json` box 字段同） |
|---|---|---|
| y1,y2,y3 | [21088289427·2⁻³³, 2705829397·2⁻³⁰] = [**2.4550000004**, 2.5200000005] | [2.0, 2.52] |
| y4 | [676457349·2⁻²⁸, 2705829397·2⁻³⁰] = [2.5199999996, 2.5200000005] | [2·h0, 2·h0] = {2.52}（钉死维，此维**恰好吻合**） |
| y5,y6 | [10264971839·2⁻³², 2705829397·2⁻³⁰] = [**2.3900000004**, 2.5200000005] | [2.0, 2.52] |

- 全量 bb_arb 覆盖 = **1,880,802 叶**（`pipeline/interval/out/bbarb_results3.txt:6`
  「`2570626711 rc=0 leaves=1880802 nodes=3761603`」；更早一次 `rc=2` 失败在
  bbarb_results2.txt:4）；**入库的只有 279 叶小样**（首 200 叶最小网格盒 → 盒内扩到
  279 叶重建树），其余 ~1,880,523 叶从未发射成 Lean 模块。
- 原子陈述量化一切 `Contravening V` 的 dart：y1∈[2,2.455) / y5∈[2,2.39) 等取值
  对 contravening dart 完全合法（下界 2），全部落在证书盒外 ⇒ 证书零覆盖。
- 无单调性救援：在库单调性只有 y4 方向（HOL `DIH_X_MONO_LT_4`，Inequalities.hl
  证明体内），y1..y3/y5/y6 方向无任何在库单调引理可把 [2,·] 归约到角盒。
- **连带**：连更便宜的 bank 级闭合也不行——registry 侧
  `nliLp_2570626711 : CertifiedIneqHolds "2570626711"`（Nli.lean:3785，
  `lpIneqStatement_123` = LpIneqProps.lean:1429-1437，全案盒 `dihY > 1.15`）
  同样被子盒覆盖缺口卡死。

### 差异 2（陈述侧，独立决定性）：冻结前台体是几何层陈述，几何桥四件全缺

原子陈述（= `KcblrqcIneqDef` 切片①c，Part01.lean:491-492 逐字）在
`Contravening V` + `hypermapOfFanTl … face` + `azimDart` 层，不在实变量 bank 层。
HOL 闭合链四件，**Lean 树全零命中**（rg 全库核查，含 `lean/Kepler` 全部非 legacy）：

| HOL 件 | 作用 | Lean 现状 |
|---|---|---|
| `CONTRAVENING_AZIM_DART_EQ_DIH_Y`（tame_lemmas-compiled.hl:903 消费） | `azimDart (v,w) = dihY ‖v‖ ‖w‖ ‖w'‖ dist(w,w') dist(v,w') dist(v,w)`，`w' = sigma_fan 0 V w v` | **无**。`azimDart`↔`dihY` 共现仅 LocalAuto2.lean:1611（`azimInFan_p2` 桥 sorry 件，非 dih 形）；其余 dihY 用点全为实变量代数（LocalAuto\* 对称引理）与 bank 陈述 |
| `contravening_non_triangular_face_dist`（同文件 :916 消费） | 六长度盒界 + `3 < face card ⇒ dist(w,w') ≥ 2.52` | **无** |
| `fully_surrounded_delta_pos`（同文件 :914 消费） | surrounded ⇒ `0 < delta_y` | **无** |
| `DIH_Y_INEQ` 包装（Inequalities.hl:647-700+） | delta 情形分派 + y4 单调抬升（`DIH_X_MONO_LT_4`）把钉死 2.52 切片 bound 抬到 y4∈[2.52,5.04] | **无** |

「与其它已闭 nli 件同管线」（证书→checker→kernel）的样板 = QITNPEA/TskXLLIPLS：
那些的粘合目标都是**实变量 bank 陈述**（显式盒界 + dihY 实不等式）；本原子冻结
陈述没有 bank 中间层。补桥 = sigma_fan / azim / Cayley-Menger 级几何形式化
（多条车道工作量），不是「接线+粘合」。

## 3. 若将来要闭，两条现实路径（均超出本车道权限，供排产）

1. **全量重发**：bb_arb 全量 1.88M 叶结果 rc=0 在档（bbarb_results3.txt:6），
   但叶数据文件未在库（pipeline/interval/out 无该 cert 叶 JSON）；重跑/发射 +
   kernel 验证为农场级预算（对齐 RECON §2.2 G1 口径 1.36M 叶 ≈ 10,800 CPU·h 级，
   本案 1.88M 叶同量级 [EST]，未实测）；仍需差异 2 的四件几何桥。
2. **区域结构化**：证明证书角盒之外 `evalReal > 0`（如 ite 平凡支
   `|−X4| ≥ S` / `X4 < 0` 支、delta ≤ 0 支的分支恒值论证）+ 角盒挂现有 23 shard
   —— 这本身 = HOL `DIH_Y_INEQ` 内层区域刻画的新数学（deltaX4/deltaX 区域
   分派），同样要先补差异 2 的几何桥。**不允许**为绕开覆盖缺口新造
   native_decide axiom（§2 禁造边）。

## 4. 冻结与红线自查

- 陈述冻结：主仓 `git diff 088cc10c HEAD -- lean/` = 0 行；目标文件
  md5 `70aa2c1210da6a78dd9a7862dc8fff7f`（= 车道 src 副本逐字节一致）。
- 删除面 = 真证面：本车道删除面为空（未删任何 sorry）；不存在假关闭。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；零 `lake build`；
  池全复制式（`rsync -a`，排除主池 `shadow/` 4 条外指 symlink；
  `find pool dep -type l | wc -l` = 0）；≤1 lean；`orch_guard.sh` GUARD_LEAN_MAX=1
  全程生效（compile_run.out 可见 wait→go 轨迹）；编译脚本无 `exec`。
- 文档勘误建议（编排者落账）：`NliKcblrqcSplit.lean:33-34` 接口预留注记
  「证书幸存 legacy 位 C2570626711p200，接线+粘合」**不成立**——幸存的是 279 叶
  小样（角子盒），非全案覆盖；同波应修 pq / campaign 相应行。

## 5. 交付物清单

- `patch.diff`：**无**（零改动停手；见 GATE.md 闸4）。
- `DELIVERY.md`（本文件）、`GATE.md`、`SHA256SUMS`、`logs/`（基线编译日志、
  axioms 探针、7 份带出处证据件、池复制与编译会话转录）。
- 车道工作区：`/tmp/kcblrqc-slice1-w1/`（pool 15 GB 副本可随时清理）。
