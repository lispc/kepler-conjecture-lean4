# DELIVERY — `pa22-poly-w5`（`_797` 支线三件 + `_ALT`）

基线 HEAD `7dac72ab`（PA22 此时 9 条 `sorry`，#14 已闭）。工作副本 =
`git show HEAD:lean/Kepler/Text/PackingAuto22.lean` 放在
`lean/.lake/pa22poly5/PackingAuto22.lean`（`.lake/` 已 gitignore）。主仓
tracked 零改动；其它车道 dirty 面（`?? Gamma4Env*` 等）未碰、未
`git add`/`stash`/`checkout`。只用了独立 `nice -n 19 lake env lean <单文件>`，
全程串行（并发 1）。

## 0. 验收（本车道实测，原始输出见 `Evidence.md` / `logs/`）

| 项 | 结果 |
|---|---|
| 单文件 `lake env lean` | **RC=0，0 error** |
| `declaration uses sorry` | **9 → 6（净 −3，新增 0）** |
| `PACK_INEQ_DEF_A_797` axioms | **`[propext, Classical.choice, Quot.sound]`** |
| `YSSKQOY_VECTOR2` axioms | **`[propext, Classical.choice, Quot.sound]`** |
| `YSSKQOY_VECTOR2_ALT` axioms | **`[propext, Classical.choice, Quot.sound]`** |
| 墙钟 | **111.33s**（user 407.16s / sys 13.42s） |
| patch | 1 file changed，**+329 / −3**，2 hunks；`git apply --check` PASS；`patch -p1` 逐字节复现工作文件 |

四件全部 DONE：**#11 DONE / #12 DONE / #13 DONE / #13b（`_ALT`）DONE**。
`_797` 支线（#11→#12→#13→`_ALT`）整体收官。

## 1. 逐件施工

### #11 `arcLengthICD = acs` 桥（HOL `ACS_ARCLENGTH`，trig1.hl:562）

全树无此件；`p38_atn2_arccos`（LocalAuto38.lean:827）是 private 且不在
PA22 闭包 ⇒ 就地私有重证。新增私有 kit 在 PA22 工作副本 **15058–15283
（226 行）**，插在 `PACK_INEQ_DEF_A_797` 之前：

| 件 | 行 | 内容 |
|---|---|---|
| `private p22w5_atn2_arccos` | 15070 | 私有重证 `π/2 + atn2 s (−t) = arccos (t/√(s²+t²))`（`0≤s`、`0<s²+t²`）；四分支分析与 `p38_atn2_arccos` 逐字对应 |
| `private p22w5_arcLengthICD_eq_acs` | 15180 | **#11 本体**：`arcLengthICD a b c = acs ((a²+b²−c²)/(2ab))`，假设逐字 = HOL `0<a → 0<b → 0≤c → c≤a+b → a≤b+c → b≤c+a` |
| `private p22w5_arcLengthICD_comm` | 15220 | `arcLengthICD a b c = arcLengthICD b a c`（#13 用） |
| `private p22w5_cos_law` | 15228 | `2(x⬝y) = ‖x‖²+‖y‖²−dist²`（#13/`_ALT` 用） |
| `private p22w5_arcV_eq_arclength22` | 15237 | **HOL `arcVarc`（trig1.hl:608）原点实例**：`arcV 0 v w = arclength22 ‖v‖ ‖w‖ (dist v w)` |
| `private p22w5_arcV_comm` | 15277 | `arcV 0 a b = arcV 0 b a`（经 arclength 形式 + `dist_comm`） |

桥的核心恒等式（全部 `ring` 可验）：
`upsX (a²) (b²) (c²) = (c−(a−b))(c+(a−b))((a+b)−c)((a+b)+c)`（非负由三条三角
不等式给出）；`upsX (a²,b²,c²) + (a²+b²−c²)² = (2ab)²` ⇒ `√(s²+t²)=2ab`；
`acs` 的被角 = `(c²−a²−b²)/√(upsX+t²) = −(a²+b²−c²)/(2ab)`。

### #12 `PACK_INEQ_DEF_A_797`（PA22 工作副本:15285，HOL counting_spheres.hl:6540）

`hpa.2.1` 即 `WAZLDCD_bank`，取 `x1=‖v‖², x2=4, x3=(2h0)², x4=x5=x6=1`
（盒条件由 `hv : 2≤‖v‖ ∧ ‖v‖≤2h0`、`h0=1.26`、`‖v0‖=2` 逐条满足）：

1. 得 `0.797 + acs(‖v‖/4) − π/6 < arclength22 ‖v‖ 2 (2h0)`（`√(‖v‖²)=‖v‖`、
   `√4=2`、`√((2h0)²)=2h0`）。
2. `hmono : arclength22 ‖v‖ 2 (2h0) ≤ arclength22 ‖v‖ 2 (dist v v0)`：
   两侧各过 **#11 桥** 化成 `acs`，`Real.arccos_le_arccos` + `(2h0)² ≤ dist²`
   （由 `hd : 2h0 ≤ dist`）在同一正分母 `2‖v‖·2` 上比分子。
3. `linarith` 收口。三角不等式三项（`dist ≤ ‖v‖+2`、`‖v‖ ≤ 2+dist`、
   `2 ≤ dist+‖v‖`）供桥的假设。

### #13 `YSSKQOY_VECTOR2`（PA22 工作副本:15347，HOL :6599）

HOL 证明就是 `MATCH_MP_TAC PACK_INEQ_DEF_A_797` 的实例：以 `(w, v0)` 调 #12
（`hw : w ∈ ballAnnulus` 经 `ckq_in_ball_annulus` 拆出 `2≤‖w‖≤2h0`），再用
**#11b `arcVarc` 桥** `arcV 0 v0 w = arclength22 ‖v0‖ ‖w‖ (dist v0 w)` 与
`arclength22 ‖w‖ 2 (dist w v0) = arclength22 ‖v0‖ ‖w‖ (dist v0 w)`
（`‖v0‖=2` + `dist_comm` + `arcLengthICD` 前两参交换），`lt_le` 收口。

### #13b `YSSKQOY_VECTOR2_ALT`（PA22 工作副本:15366，HOL :6624）

按 HOL 四分支：`v=v0 ∧ w=v0` 由 `hvw` 排除；`v=v0` → #13（`hfar` 给
`2h0 ≤ dist w v0`）；`w=v0` → #13 + `p22w5_arcV_comm`；`v≠v0 ∧ w≠v0` →
`YSSKQOY_VECTOR`（`Packing.dist_ge_two` 给 `2 ≤ dist v w`，`theta` 在该两点
等于 `acs(‖·‖/4) − π/6`，由 `htheta` 化简）。`theta` 的定义式只在
`v`/`w` 两点使用，不做整函数替换。

## 2. sorry 逐行（编译器口径 = 声明起始行）

改前（HEAD `7dac72ab`，9 条）：
`insert_v`@2072、`vol_solid_triangle_ortho`@6769、`BIJ_EDGES_DART_FACE`@13543、
`BIJ_DART_POLYEDGE`@13977、`polyhedron_edge_sum`@14059、
`EXISTS_M_POLYHEDRON`@14329、`PACK_INEQ_DEF_A_797`@**15059**、
`YSSKQOY_VECTOR2`@**15066**、`YSSKQOY_VECTOR2_ALT`@**15073**。

改后（6 条）：2072 / 6769 / 13543 / 13977 / 14059 / 14329 —— 末三件
（15059 / 15066 / 15073）全部闭，其余 6 条行号不变（本笔改动在其后）。
**`DF_SORRY_NET = −3`，新增 0。** 裸 `sorry` token：改前 9
（含 `insert_v` 的 `sorry -- DEF-FIX` @2081），改后 6。

`#11` 不消耗任何 `sorry`（新增私有件，不占 `sorry`）；净减全部来自 #12/#13/#13b。

## 3. 陈述冻结与禁造边

- 三件陈述逐字节不动（脚本抽取 `theorem NAME` 到 `:= by` 行，base vs work
  全等：`PACK_INEQ_DEF_A_797` 4 行、`YSSKQOY_VECTOR2` 4 行、
  `YSSKQOY_VECTOR2_ALT` 7 行）；只换 `:= by … sorry` → 证明体。
- 新增行零 `sorry`/`axiom`/`admit`/`native_decide`；新增 0 个 import
  （全部件在 PA22 现有闭包内）。
- patch 仅 2 hunks：`@@ -15052,22 +15052,315 @@`（kit + #12 + #13）、
  `@@ -15077,7 +15370,40 @@`（`_ALT`）；3 条删除行就是三个 `sorry`。

## 4. 纪律

- 只跑独立 `nice -n 19 lake env lean <单文件>`（全文件 3 次：109.03s 基线 /
  110.14s 中间态 / 111.33s 交付字节）；未跑 `lake build` / `auto_gate.sh` /
  地图仪器；未 `git commit`/`add`/`stash`/`checkout`。
- 快速迭代用 `import PackingAuto22` 的 probe（每次 5.2–5.3s），不重复全文件编译；
  最终交付数字全部来自对交付字节的全文件编译 + 其 olean 的 `#print axioms`。
- 工作副本在 `lean/.lake/pa22poly5/`（gitignore），主仓 tracked 零改动
  （`git status --porcelain -- lean/Kepler/Text/PackingAuto22.lean` 空）。

## 5. 柱③ 还差什么（一句话）

`_797`/YSSKQOY 链（#11/#12/#13/`_ALT`）与 #14 已全闭；柱③剩余债务只有
**#10 `EXISTS_M_POLYHEDRON` + #9 `polyhedron_edge_sum`（仍卡 #8 反向：3-多面体
一条棱至多属 2 个 facet）**——两者都被 `existsM_polyhedron_sums` 消费，因此
`DLWCHEM_full`/`XULJEPR_full` 仍带 `sorryAx`；`insert_v`/`vol_solid_triangle_ortho`
不在柱③路径上（XULJEPR 的 `YSSKQOY_VECTOR2_ALT` 出口本波已真化）。

## 6. 产物

`$S = ~/c17_backup/lane_snapshots/pa22-poly-w5/`
- `patch.diff`（`git apply --check` PASS；`patch -p1` 应用后与工作文件逐字节相同）
- `DELIVERY.md`、`Evidence.md`
- `logs/`：`final_PackingAuto22.log`（交付字节全文件编译）、`axioms.log`、
  `AxCheck.lean`、开发期 probe 日志（`probeA1`=#11、`probeB3`=三件、
  `probeC3`=`_ALT`、`probeAx`=probe 的 axioms）

未附 `gate-PackingAuto22-w5.md`：本笔是纯证明体填充 + 新增私有引理，
零定义/陈述/import 改动；围栏即 `patch.diff` 的两个 hunk。
