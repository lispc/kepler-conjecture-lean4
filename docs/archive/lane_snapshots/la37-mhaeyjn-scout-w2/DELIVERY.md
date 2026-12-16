# la37-mhaeyjn-scout-w2 — 侦察交付（只读车道）

快照：`~/repos/kepler-conjecture-lean4` @ `main`，**HEAD = `e4dc047c`**，
SF-99 已**落库**为 `fe6ec9c2`（"Deformation/deformation_p2 Icc→Ioo + zlz_azim_p14 闭"），
侦察期间工作区由「5 M + 1 ??」变为**全净**（`git status --short` 0 行）。
关键：内容与行号与侦察开始时**逐字一致**（`MHAEYJN_*` 仍在 4139/4177，`SUB_LUNAR` 2250，
`XRECQNS_UPDATE_p37` 3372），本交付所有行号可直接用。
（侦察开始时该 patch 未提交，`git diff --stat` = 5 files, **12 insertions / 12 deletions，
所有 hunk 头 old/new 行数相等 ⟹ 净行数 0**；提交后同样净 0。两种状态下都**没有行号漂移**。）

---

## 0. 一段话结论

`MHAEYJN_p37` 本身只是「两个 ε 取 min」的 25 行装配（LA37:2250 的 `SUB_LUNAR_DEFORM_LEMMA_p37`
已净证、LA37:4139 的 `MHAEYJN_CONVEX_LOCAL_FAN_p37` 是唯一缺口），**风险 LOW、可立即落地**；
真正的全部工作量在 `MHAEYJN_CONVEX_LOCAL_FAN_p37` 的 `ConvexLocalFan` 第二合取
`∀ x ∈ FF, azimInFan x E ≤ π ∧ V ⊆ wedgeInFanGe x E` 的形状转移上（**无孪生、无现成件**，
HOL `lunar_deform.hl:3644-4130` ≈ 490 行），按本报告的「单动点分解」预计 **560–820 行新代码、
风险 HIGH**。三个已确认事实改变任务书的分支图：(1) **G2 `DIJ_AFF_GE_PARTITION` 已闭**
（`LocalAuto6.lean:721`，证明体完整、区间内 `sorry` 计数 0、下一 decl 在 804，且 LA37 import 了 LA6），
但它走的是 HOL 的「ρ 轨道簿记」路线，本报告推荐的分解**不消费**它，只作备用；
(2) **G1 的现成件在 LocalAuto14，而 LA37 不能 import LA14（LA14:67 import 了 LA37，成环）**，
所以 `deformation_rho_node1_equivariant1_p14` / `real_interval_contains_0_ball_p14` 必须在本文件
重证（各 6 / 15 行，物料都在 LA37 内）；(3) **G4 `MINIMIZE_OVER_MEMBERS` 已有公开净证**
`LocalAuto17.lean:2291`，在 LA37 的 import 闭包里，直接可用。

---

## 1. 两件总账

| 目标 | 位置（当前工作区） | 现 body | 预计新增行 | 风险 | 公理面（闭后） |
|---|---|---|---|---|---|
| `MHAEYJN_CONVEX_LOCAL_FAN_p37` | `lean/Kepler/Text/LocalAuto37.lean:4139`（stmt 4139-4149，`sorry` 在 4150） | `sorry` | **560–820**（+ 私有 helper ~90） | **HIGH** | 需复测；设计上 `[propext, Classical.choice, Quot.sound]` |
| `MHAEYJN_p37` | 同文件 `:4177`（`sorry` 在 4178） | `sorry` | **22–30** | **LOW** | 同上（只会继承前件的 standard three） |

闭后链路零额外成本：`LocalConcl.lean:5046-5066` 的
`theorem MHAEYJN_discharged : <registry 逐字体> := MHAEYJN_p37`
（Prop 体与 `MHAEYJN_prop_p37` :4156 逐字一致，`_haff` 同为 `Icc a b`）——不需要动 LocalConcl，
只需在收尾 wave 里 `#print axioms MHAEYJN_p37` 复测。

---

## 2. 依赖图

```
MHAEYJN_p37                                    [LA37:4177]  ~25 行
├─ obtain ha hb := _hd.1          -- Deformation = 0 ∈ Ioo a b  (SF-99 后)
├─ MHAEYJN_CONVEX_LOCAL_FAN_p37  [LA37:4139]   <-- 唯一真缺口
└─ SUB_LUNAR_DEFORM_LEMMA_p37    [LA37:2250]   <-- 已净证，直调
    (needs _hV/_hE/_hu0/_hcu/_ha/_hb 六个"管线"前提，见 workorder B-3)

MHAEYJN_CONVEX_LOCAL_FAN_p37                  [LA37:4139]
├─ A0 前置解包（无新行，~12 行）
│    hV := ...; hEsub := ...; hedge := la37g5_hedge h2reg; hlf2 := w5cB5_to_localFan_p2
├─ A1  G4：窗口 min 合成                              ~55 行   [MINIMIZE_OVER_MEMBERS_p17 LA17:2291]
│    ├─ XRECQNS_UPDATE_p37        [LA37:3372]  LocalFan 转移（|t|<e，无需 Icc）
│    ├─ 逐 dart 的 azim≤π 窗（A3 产出）
│    └─ 逐 dart 的 wedge 窗（A4 产出）
├─ A2  G1：ρ/ivs 像映射（LA14 不可达，重证）           ~35 行
│    ├─ LOCAL_FAN_RHO_NODE_PROS2_p37  [LA37:4112]  (x, rhoNode1 FF x) ∈ FF
│    ├─ IVS_RHO_NODE_V_IN_FF_p37      [LA37:3729]  (ivsRhoNode1 FF v, v) ∈ FF
│    ├─ DETER_RHO_NODE (LA5, 公开)     + w5cB5_to_localFan_p2 [LA37:704]
│    └─ rfl 级：rhoNode1_p2 ≡ rhoNode1（delta，需现场验）
├─ A3  G3a：if 守卫 + registry↔p2/p3 桥                ~75 行
│    ├─ CONT_ATREAL_INJ_PRESERVED_p37 [LA37:3470]（r=0，hinj 由 f·0=id 得）
│    ├─ INJ_IMP_BIJ_IMAGE_p37         [LA37:2385]
│    ├─ w5cB10_EE_image               [LA37:2550]（private，同文件可用）
│    ├─ wedgeInFanGe_eq_wedgeInFanGe_p3 [AzimBridge:484]
│    ├─ WEDGE_IN_FAN_RHOND_IVS_RHOND / AZIM_IN_FAN_RHOND_IVS_RHOND [LA6:3479 / 3463]（_p2）
│    └─ CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS_p37 [LA37:3684]（rfl 级）
├─ A4  G3b/G3c：wedge 包含（**真巨人**）               ~330–560 行
│    ├─ 单动点结构：只有 u 动，其余点被 _hpin 钉死
│    ├─ w5cB3_affineSpan_triple_repr  [LA37:1239]  u_t = c1•v + c2•u
│    ├─ w5cB3_affGt_window(_all)      [LA37:1283 / 1441]  u_t ∈ affGt {0,v} {u}
│    ├─ HKIRPEP_ALT_p37               [LA37:916]   i,j,弧=affGt∩V,π-顶点
│    ├─ LUNAR_IMP_IN_TWO_HAFLS_PLANE_p37 [LA37:953]
│    ├─ AZIM_PI_LEMMA_p37             [LA37:1091]
│    ├─ IN_CONV0_IMP_AFF_EQ1_p37      [LA37:1009]
│    ├─ AZIM_PI_WEDGE_GE_CROSS_DOT / AZIM_PI_CONVEX_WEDGE [LA5:6053 / 6140]
│    └─ WEDGE_GE_AZIM_LE [LA5:3075]、WEDGE_GE_EQ_AFF_GE [LA5:2024]
└─ A5 ConvexLocalFan 对装配                            ~30 行
     (备用 G2：DIJ_AFF_GE_PARTITION [LA6:721] —— 已闭，本路线不用)
```

---

## 3. 分支判定（G1–G4）

| 支 | 内容 | 状态 | 判定 |
|---|---|---|---|
| **G1** | ρ/ivs 像映射 `f (rhoNode1 FF v) t = rhoNode1 FF_t (f v t)` | **LA14 有净证但不可达**（LA14:3598/3612；LA14 import LA37 成环） | 在 LA37 内重证 **6+6 行**，物料齐（`LOCAL_FAN_RHO_NODE_PROS2_p37`、`IVS_RHO_NODE_V_IN_FF_p37`、`DETER_RHO_NODE`）。**不是障碍** |
| **G2** | `DIJ_AFF_GE_PARTITION` | **已闭**：`LocalAuto6.lean:721`，体完整，区间 (721,804) `sorry` 计数 = 0；LA6 在 LA37 import 列表内 | 可消费、无需再动。**但**它服务于 HOL 的轨道簿记路线；本报告推荐路线不消费（备胎） |
| **G3** | `V_t ⊆ wedgeInFanGe d_t E_t` 包含 | **无孪生、无现成件**；HOL 490 行 | **主战场**。拆 G3a（守卫/桥，75 行）+ G3b（动点不在定义三元组内，~200–330）+ G3c（动点∈{v,ρv,ιv} 边界支，~130–230） |
| **G4** | `MINIMIZE_OVER_MEMBERS` 移植 | **已闭**：`LocalAuto17.lean:2291`，公开，在 import 闭包里 | 直接消费。**无需移植**（任务书此项可划掉） |

---

## 4. 与重型车道 `la37-mhaeyjn-w1` 的交接要点

1. **先做 `MHAEYJN_p37`，再做 `MHAEYJN_CONVEX_LOCAL_FAN_p37`？不行** —— `MHAEYJN_p37` 需要
   `MHAEYJN_CONVEX_LOCAL_FAN_p37` 作前提。但可以把 `MHAEYJN_p37` 的 25 行**先写死**
   （`have` 一个 `sorry` 占位不行；正确做法：先把 A0/A1 的窗口合成抽成私有件
   `mhaeyn_window`，最后两件各 3 行）。见 workorder。
2. **不要 import LocalAuto14**（成环，LA14:67）。所有 LA14 件一律在本文件私有重证。
3. **不要动 `_hpin`/`_haff` 的 `Icc a b`**（任务书已明令）。所有窗口收缩一律走
   `min (min (-a) b) e` 模式（照抄 `w5cB3_lunar_window` LA37:1474 的写法），
   一次收缩、处处 `t ∈ Icc a b`。
4. **不要在 `ConvexLocalFan` 上 `unfold`/`rw [ConvexLocalFan]` 后对整块 `simp`** ——
   `wedgeInFanGe` 含 `if 1 < (ee …).ncard`，`decide`/`simp` 会炸心跳。分支显式 case。
5. **`_haff` 是 G3 的唯一几何约束**：SF-99 后 `a<0<b`，负侧也在 `Icc a b` 内了，
   所以 `_haff` 双侧可用 —— 这是陈述恢复真值的**唯一原因**；G3 的证明必须到处用它
   （经 `w5cB3_affGt_window`）。任何"只对 t>0 用 `_haff`"的写法都是 SF-99 前的旧思路。
6. **验收**：两件闭后跑 `#print axioms MHAEYJN_p37`，期望恰
   `[propext, Classical.choice, Quot.sound]`；`MHAEYJN_discharged`（LocalConcl:5050-5066）
   自动随动，无需改 LocalConcl。建议收尾 wave 在 LocalConcl 追加一条 capstone 复测。

---

## 5. 产物

- `DELIVERY.md`（本文件）
- `workorder.md` — 线级工单（A0–A5、B-1–B-4，每步：目标 / 可用假设 / tactic 骨架 / 失败点 / 行数）
- `inventory.tsv` — 22 件弹药的 file:line / 签名要点 / 公理面 / 可否直接消费
- `logs/` — 关键 grep 与阅读记录（`grep_log.md`、`hol_read_log.md`、`import_cycle.md`）
