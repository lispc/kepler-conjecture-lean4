# DELIVERY — `pa22-poly-w4`（#14 `POLYHEDRON_FACET_SUM_4Pi` 闭 + #13 侦察）

基线 HEAD `92654182`（开工时的 clone）；交付时主仓 HEAD 已前移到 `fc41f981`
（其他车道落库）。`git diff 92654182 fc41f981 -- lean/Kepler/Text/PackingAuto22.lean`
为空（PA22 逐字节未变），patch 对交付时工作树 `git apply --check` PASS。

工作副本 = `git show 92654182:lean/Kepler/Text/PackingAuto22.lean` 复制到
`lean/.lake/pa22poly4/PackingAuto22.lean`（`.lake/` 已 gitignore）。主仓 tracked
零改动；工作树其它车道 dirty 面（`NliBanks3/4.lean`、`NliHminus.lean` 等）
未碰、未 `git add`/`stash`/`checkout`。只用了独立 `nice -n 19 lake env lean <单文件>`。

## 0. 验收（本车道实测，原始输出见 `Evidence.md` / `logs/`）

| 项 | 结果 |
|---|---|
| 单文件 `lake env lean` | **RC=0，0 error** |
| `declaration uses sorry` | **10 → 9（净 −1，新增 0）** |
| `POLYHEDRON_FACET_SUM_4Pi` `#print axioms` | **`[propext, Classical.choice, Quot.sound]`** |
| 墙钟 | **2:27.88**（user 416.52s / sys 17.28s） |
| patch | 1 file changed，**+32 / −9**，单 hunk；`git apply --check` PASS |

## 1. W4-a DONE：#14 `POLYHEDRON_FACET_SUM_4Pi`（PA22:15415）

陈述逐字不动（三行 statement 与基线逐字节相同，脚本比对 OK），只把
`:= by … sorry` 换成装配证明。路线与 HOL `counting_spheres.hl:6252` 逐句对应：

1. `fanOfPolyhedronP22`（`POLYHEDRON_FAN`）+ `conformingFanOfPolyhedronP22`
   （#5 `POLYHEDRON_CONFORMING_FAN`）⇒ `SUM_SOL_IN_FACE_SET_EQ_4PI`：
   面集上的 `sol ∘ dartsetLeadsIntoFan` 和 = `4π`。
2. `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET` 把面集和搬到
   yfan 拓扑分量上（`∑ᶠ U ∈ topologicalComponentYfan, sol 0 U = 4π`）。
3. `edgesP22_eq_edgesP7` 对齐后 `AMHFNXP_BIJ` 给出
   `Set.BijOn fchanged {c | FacetOf c P} (topologicalComponentYfan 0 …)`；
   用 `finsum_mem_eq_of_bijOn` 按 `fchanged` 重指标回 facet 集
   （= HOL `SURJ_IMAGE` + `SUM_IMAGE` + `AMHFNXP_BIJ` 的双射分支）。
4. `FINITE_POLYHEDRON_FACETS hp` 给 facet 集有限，
   `finsum_mem_eq_finite_toFinset_sum` 把 `setSum` 与 `finsum` 对齐，收口。

**不吃 #8 反向**：`BIJ_DART_POLYEDGE` / `BIJ_EDGES_DART_FACE` 未动，`edges f1`
反向包含缺口与本件无关。无新增 `axiom`/`sorry`/`admit`/`native_decide`，
无新增 import（全部件在 PA22 现有闭包内）。

## 2. sorry 逐行（编译器口径 = 声明起始行）

改前（HEAD `92654182`，10 条）：
`insert_v`@2072、`vol_solid_triangle_ortho`@6769、`BIJ_EDGES_DART_FACE`@13543、
`BIJ_DART_POLYEDGE`@13977、`polyhedron_edge_sum`@14059、
`EXISTS_M_POLYHEDRON`@14329、`PACK_INEQ_DEF_A_797`@15059、
`YSSKQOY_VECTOR2`@15066、`YSSKQOY_VECTOR2_ALT`@15073、
`POLYHEDRON_FACET_SUM_4Pi`@**15415**。

改后（9 条）：2072 / 6769 / 13543 / 13977 / 14059 / 14329 / 15059 / 15066 /
15073。其余 9 条行号不变（本笔改动在其后）。**`DF_SORRY_NET = −1`。**

（裸 `sorry` token 行：改前 2081 / 6775 / 13550 / 13982 / 14066 / 14346 /
15063 / 15070 / 15080 / 15420，改后 9 条同前九。）

## 3. W4-b #13 侦察（只读，未动手证）

> 口径说明：本工单把 #13 记为 `YSSKQOY_VECTOR2`；W3 `DELIVERY.md` §6 的旧编号
> 把 `YSSKQOY_VECTOR2` 记作 #12、`_ALT` 记作 #13。以下一律用名字，避免混号。

### 3.1 精确陈述（PA22 逐字）

`YSSKQOY_VECTOR2`（PA22:15066，HOL counting_spheres.hl:6599）：
```lean
theorem YSSKQOY_VECTOR2 (v0 w : V3) (hv0 : v0 ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hwv0 : w ≠ v0) (hd : 2 * h0 ≤ dist w v0) (hpa : packIneqDefAP22)
    (hv0n : ‖v0‖ = 2) :
    0.797 + acs (‖w‖ / 4) - Real.pi / 6 ≤ arcV 0 v0 w
```

`YSSKQOY_VECTOR2_ALT`（PA22:15073，HOL :6624）：
```lean
theorem YSSKQOY_VECTOR2_ALT (V : Set V3) (v w v0 : V3) (theta : V3 → ℝ)
    (hV : V ⊆ ballAnnulus) (hP : Packing V)
    (hv : v ∈ V) (hw : w ∈ V) (hv0 : v0 ∈ V) (hvw : v ≠ w)
    (hfar : ∀ w ∈ V, w ≠ v0 → 2 * h0 ≤ dist w v0)
    (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2)
    (htheta : (fun v => if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) = theta) :
    theta v + theta w ≤ arcV 0 v w
```

### 3.2 前置现状（逐件）

| 前置 | 现状 | 说明 |
|---|---|---|
| `PACK_INEQ_DEF_A_797`（PA22:15059） | **在树 / 仍 `sorry`** | `YSSKQOY_VECTOR2` 的**唯一**证明输入（HOL 证明就是 `MATCH_MP_TAC PACK_INEQ_DEF_A_797`）。无任何 Lean 证明项消费它（OFF-PATH，仅证明策略依赖） |
| `packIneqDefAP22`（PA22:398） | 在树 / **已真化** | `UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank`（DEF-FIX 已落，不再是 `True`） |
| `arclength22`（PA22:184） | 在树 / **已真化** | `:= arcLengthICD`（DEF-FIX 已落，不再是 `0`） |
| `WAZLDCD_bank`（PA22:375） | 在树 / def | 盒 `x1∈[4,2.52²], x2=4, x3=(2h0)², x4=x5=x6=1` 正是 `PACK_INEQ_DEF_A_797` 在 `dist=2h0` 的实例 |
| `YSSKQOY_VECTOR`（PA22:15016） | 在树 / **已证** | ALT 的「都不等于 v0」分支用；`#print axioms` 标准三（本波复测） |
| `ckq_in_ball_annulus`（PA22:409） | 在树 / 已证 | 给 `2≤‖·‖≤2h0`、`·≠0` |
| `arcV`（LuneVolume.lean:30） | 在树 / def | `arcV 0 v w = arccos((v·w)/(‖v‖‖w‖))`，`simp [arcV]` 即得（PA22:15036 同款） |
| `arcV` 对称 | **只有 private 副本** | `p15_arcV_sym`（PackingAuto15）/ `p6_arcV_comm`（PackingAuto6）/ `w3sg_arcV_sym`（LocalAuto33）均 private，需就地重证（~3 行） |
| HOL `ACS_ARCLENGTH`（trig1.hl:562） | **不在树** | `0<a → 0<b → 0≤c → c≤a+b → a≤b+c → b≤c+a → arclength a b c = acs((a²+b²-c²)/(2ab))`。PA22 闭包内无 `arcLengthICD` 的 arccos 桥；最近的是 `p38_atn2_arccos`（LocalAuto38.lean:827 / LocalAuto38Bridge.lean:116，private 且不在 PA22 闭包） |
| HOL `arcVarc`（trig1.hl:608） | **不在树** | `arcV u v w = arclength (dist u v) (dist u w) (dist v w)`；需由 `ACS_ARCLENGTH` + 点积/范数恒等式自建 |
| `Real.arccos_le_arccos`/`arccos_lt_arccos` | Mathlib | ✓ |
| `h0 = 1.26`（PackingAuto2:463） | 在树 / def | `2 ≤ 2*h0`、`h0 < 2.52` 均 `norm_num` |

**结论**：`YSSKQOY_VECTOR2` 不是「等一个 §4 式数学缺口」；它等的是
`PACK_INEQ_DEF_A_797`，而 `_797` 支线唯一真正的缺失件是 **`ACS_ARCLENGTH`
（`arclength ↔ acs`）桥**——这是全树没有的，`PACK_INEQ_DEF_A_797` 与
`YSSKQOY_VECTOR2` 都要吃它。

### 3.3 最小施工序与估行数

按依赖从底到顶（即工单所写「#13 → #12 → #11」的逆序施工）：

| 序 | 件 | 内容 | 估行 |
|---|---|---|---|
| #11 | 新 private `p22w4_arcLengthICD_eq_acs` | 移植 HOL `ACS_ARCLENGTH`：`arcLengthICD a b c = acs ((a*a+b*b-c*c)/(2*a*b))`。核 = 就地重证 `p38_atn2_arccos`（`π/2 + atn2 s (-t) = arccos(t/√(s²+t²))`，~12 行）+ `upsX (a*a) (b*b) (c*c) + (a*a+b*b-c*c)^2 = (2*a*b)^2`（`ring`）+ `Real.sqrt_sq` | **35–55** |
| #12 | `PACK_INEQ_DEF_A_797` | `hpa.2.1`（`WAZLDCD_bank`）取 `x1=‖v‖², x2=4, x3=(2h0)²`（由 `hv`、`hv0`、`h0=1.26` 满足盒）得 `… < arclength22 ‖v‖ 2 (2h0)`；再用 #11 把两侧写成 `acs`，`Real.arccos_le_arccos` + `2h0 ≤ dist v v0` 与三角不等式把 `2h0` 换成 `dist v v0` | **90–150** |
| #13 | `YSSKQOY_VECTOR2` | 先用 #11 得 `arcVarc`（`arcV 0 v0 w = arclength22 ‖v0‖ ‖w‖ (dist v0 w)`，~30–40 行，需 `dist v0 w = dist w v0` 与三角不等式），再 `PACK_INEQ_DEF_A_797 w v0`，`lt_le` 收口 | **45–70** |
| （余量） | `YSSKQOY_VECTOR2_ALT` | HOL 四分支：`v=v0` / `w=v0` → VECTOR2（+ `arcV` 对称）；`v=w=v0` 由 `hvw` 排除；都不等于 v0 → `YSSKQOY_VECTOR` + `Packing` 的 `dist≥2` | **40–70** |

合计 **#11→#12→#13 ≈ 170–275 行**；加 `_ALT` ≈ **210–345 行**。
`#13` 本身（在 #11/#12 落地后）不需要新数学，只有装配与三角不等式。

## 4. 柱③ 还差什么（一句话）

#14 已除；`DLWCHEM_full`/`XULJEPR_full` 现仍带 `sorryAx`，剩余债务 =
**#9 `polyhedron_edge_sum`（卡 #8 反向：3-多面体一条棱至多属 2 个 facet，全树无此件）
+ #10 `EXISTS_M_POLYHEDRON`（~350–500 行）+ #13 链 `_797`/YSSKQOY（~210–345 行）**；
`insert_v`/`vol_solid_triangle_ortho` 不在柱③路径上。

`existsM_polyhedron_sums`（PA22:15643）逐项消费：`EXISTS_M_POLYHEDRON`（:15663）、
`polyhedron_edge_sum`（:15669）、`POLYHEDRON_FACET_SUM_4Pi`（:15702，本波已闭）；
`XULJEPR_full` 另消费 `YSSKQOY_VECTOR2_ALT`（:15782）。

## 5. 产物

`$S = ~/c17_backup/lane_snapshots/pa22-poly-w4/`
- `patch.diff`（单 hunk，`git apply --check` PASS；正文 +32/−9）
- `DELIVERY.md`、`Evidence.md`
- `logs/`：`final_PackingAuto22.log`（全文件编译）、
  `axioms_POLYHEDRON_FACET_SUM_4Pi.log`、`axioms_pillar3.log`、
  `AxCheck.lean` / `AxCheck2.lean` / `Probe.lean`

未附 `gate-PackingAuto22-w4.md`：本笔是纯证明体填充（零定义/陈述改动），
无 DEF-FIX 章程需求；围栏即 `patch.diff` 的唯一 hunk。
