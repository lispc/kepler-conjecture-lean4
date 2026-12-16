# DELIVERY — lp-u1-geoport-w1（CK1 收线，2026-12-08）

判词：**CK1-GO**（checkpoint 1 = iso 抽取 + P 构造 + MainSat：全绿）。
总判词：**GEO-PORT-CONDITIONAL**（CK1 闭合；CK1d 新义务已定位待施工；
CK2/CK3 = 225 族供给未启动；终态 LpGeoCoreX 装配待 CK1d/CK2/CK3）。

## 1. 交付物

- `patch.diff`：纯加性 4 新模块，`git apply --check` PASS（对本仓 HEAD；
  车道开工 HEAD b1c1b6dd6，收线时 HEAD 已被在飞车道推进至 7a00abd5d——
  本 patch 只加新文件，与任何 HEAD 兼容）：
  - `lean/Kepler/Text/LP/GeoCore/LpCond.lean`（1,369 行）= legacy
    `LpSemantics.lean` 逐字拷贝换 namespace（`Kepler.Text.LP.GeoCore.Cond`），
    供 `contraveningLpCond`（十一合取 `lp_cond` 见证）；六探针标准三。
  - `lean/Kepler/Text/LP/GeoCore/LpIsoBridge.lean`（157 行）= CK1b：
    `FanHypermapIsoList`（Assembly 形）→ `contraveningLpCond` 两前提的
    iso 抽取桥 `isoCommOfFanIso` + 装配完成形
    `contraveningLpCondOfFanIso`；四探针标准三。
  - `lean/Kepler/Text/LP/GeoCore/LpGeoPoint.lean`（407 行）= CK1c：
    `lp_ineqs_defs.hl:8-31` 全量量定义 Lean 镜像（abs 包裹保真）+ X 点
    `lpGeoPoint`（dart 量在 g d、节点量在 h x、面量在 g-运输面）+
    `nonnegX_lpGeoPoint`（定义性）+ **`mainSatX_of_contravening`**
    （HOL `lnsum_ineq` vhl:376 的完整移植：scriptL > 12 经 h 双射搬运到
    `LnSumX ⟨L⟩`）；11 探针标准三。
  - `lean/Kepler/Text/LP/GeoCore/LpGeoWitness.lean`（68 行）= CK1 装配：
    `geoMainWitnessX_of_fanIso`（Contravening + FanHypermapIsoList + 双
    goodness ⟹ ∃P, NonnegX ∧ MainSatX）+ `LpGeoCoreX_mainHalf`
    （`LpBridgeFix.LpGeoCoreX` 去掉 ModelSatX 合取项的诚实端点；hnodesAll
    作显式假设 = CK1d 义务）；双探针标准三。
- `work/lean/` = 车道工作树原样；`logs/` = 编译日志 + 探针源。

## 2. 编译证据（全部标准三、零 sorryAx）

- 池：`/tmp/lp-u1-geoport-w1/pool`（主池 `.lake/build/lib/lean` 23 GB
  APFS clone 复制式拷贝 + 4 新 olean）；编译 = 岛协议
  `LEAN_PATH="<pool>:$LP" lean -o … <file>`（cwd = 车道镜像根；
  `lake env lean -o` 对 /tmp 输入报 root 限制，见雷区登记候选）。
- 上游探针（AxiomProbe1.lean）：`contravening_lp_fan`/`LpFan`/y 界全套/
  `ys_eq`/`scriptL`/`sum_tauVEF_upper_bound` 全部 `[propext,
  Classical.choice, Quot.sound]`——TameLp 的 `contravening_lp_fan` 真证
  （`contravening_lp_fan_of_fan` 路线），ContraFan 骨架公理不进公理面。
- 四模块探针见各文件底部 `#print axioms`（logs/*_build.log）。
- 联合探针：LpGeoWitness **import LpBridgeFix**（与消费端同编译）rc=0。
- 零删除/零改动：主仓 tracked 文件零触碰（git status 对比开工快照）；
  新模块 grep 无 `sorry`/`admit`/`native_decide`/`axiom` 命令。

## 3. S0 HOL 考古（供给清单，决定性结论）

1. **几何供给 = 注册表 + 深件两层**：`lp_head_ineqs.hl`（~90 头族，每族
   一条 `Lp_ineqs_proofs` 引理：`azim_lo` vhl:1123、`ln_lo` vhl:1052、
   `y1_lo` vhl:1156、`azim_sum` vhl:1397、`sol_sum3` vhl:1475、`RHA/RHB/
   RHBLO/RHBHI` vhl:1346-1370、`yy1..15`、`edge_sym` vhl:1090 等）；
   `lp_body_ineqs.hl`（`ineq0..120` 体族 = `Lp_ineqs` y 空间算术不等式
   （= Lean `LpIneqs` 127 条假设）经 `eq_ths`（`azim_fan_eq_dih_y`
   vhl:1663、`rhazim_fan_eq_rhazim` vhl:1670、`dart3_azim2/3_fan_eq_dih2/3_y`、
   `dart3_sol/tau_fan_eq_sol/taum`、`y4'_eq_y4` vhl:1187、`dart4_tau_fan_eq_tauq`）
   在 fan y 值上实例化。**体族供给 = LpIneqs 实例化 + eq_ths 改写**，
   无需重做任何非线性证明。
2. **主行 = `lnsum_ineq`**（vhl:376-383，20 行证明）：`Σ ln_list h =
   scriptL V`（`ln_list h = ln_fan ∘ h` + `BIJ_SUM bij_h`）+ contravening
   第三合取项。CK1c 已完整移植。
3. **量定义表 = `lp_ineqs_defs.hl:8-31`**（yn=norm、ln=lmfun(norm/2)、
   rho/rhazim/sol/tau 全 abs 包裹、azim2/3 = azim∘(f/inv f)、rhazim2/3 =
   rhazim∘(f/inv f)、y4'=dist(SND,invF.FST)）；`const1` = sol_y(2⁶)/π
   （sphere.hl:197）。CK1c 已全量镜像（abs 包裹保留 ⇒ 非负定义性）。
4. **装配路径**（prove_flyspeck_lp.hl）：`contravening_lp_cond_alt`
   （:612）出 `lp_cond`+`lp_tau` → `lp_cond_trans1` 沿 split 传播 →
   `prove_flyspeck_lp_step1`（:287）逐终端消费。

## 4. S1 复用对表（关键项）

| 件 | 位置 | 状态 |
|---|---|---|
| `contraveningLpCond` 链 | legacy LpSemantics（唯一部分 ~1,370 行） | 拷贝入 LpCond（legacy 无 olean 不可 import） |
| `contravening_lp_fan` | TameLp Part01:801（真证） | 直接用 |
| y 界全套（y1_lo..y9_hi_std2） | TameLp Part02 §9d（:363-445） | 直接用（探针零 sorry） |
| `ys_eq`/`ys_eq_alt` | TameLp Part02:453/:475 | 直接用 |
| `DIHV_EQ_DIH_Y_4PT_B` | LocalAuto38Bridge（:610 形） | 公开可用；azimDart↔dihV 桥在 TameLp Part01:1829 但 **private**，CK2 需就地重证（~30 行） |
| `mSat_of_semOf`（79 族一箭） | LpSemFamX.lean:540 | 直接用 |
| `rowValidOfDatXR`（147 族 ℝ 版） | LpSemR.lean:211 | 直接用 |
| `ModelSatX`/`famIndicesX`/`MainSatX` | LpFamIdx.lean:180/:120/:173 | 直接用 |
| y 空间函数库 | SphereKit（dihY:107/solY:113/taum:175）+ IneqClosureDefs（dih2Y:523/dih3Y:527/rhazim:764/tauq:877） | 直接用 |
| `LpIneqs` 127 条 | Kepler.Assembly（LpIneqProps 转写） | 假设（LP117 债务），体族供给的实例化源 |
| scriptL/lmfun/sol0/h0 | TameLp Part01:294 / PackingAuto2:508/:463/:502 | 直接用 |

## 5. 新发现（scope 快照未列的硬义务）

**`GoodListNodesTl`（HOL `good_list_nodes`，tame_defs2.hl:38-40）的
archive 级供给全树缺位**。`contraveningLpCond`（= HOL `contravening_lp_cond`）
显式消费它（nodeSet = nodesOfListSet），节点计数链（`lpNodeListCardEq`）
经它把 `nodeSet(list).ncard = elementsOfList.ncard` 接进 h 双射的构造。
archive 数据（TriData 等）只验了 `goodListB`（GoodListAll 分片）；
`good_list_nodes` 不是 GoodList 的推论（需 node 轨道跨面覆盖 = FST 滤集），
必须按 GoodListAll 先例补 **nodesB Bool 校验件 + 分片定理 + 总件**
（`nodesCheck` 声明 + soundness 定理 `nodesCheck L = true →
∀ hL, GoodListNodesTl L hL` + 分片 decide；LpCond 内 `lpNListFst` 型
FST-保恒等可复用其证明模板）。CK1d 未施工——这是终态装配（Assembly:222
1 行）前的必要件。

## 6. checkpoint 判词与剩余工作

- **GEO-CK1-GO**：LpCond/LpIsoBridge/LpGeoPoint/LpGeoWitness 四件全绿
  （rc=0、标准三、零 sorry、纯加性、联合编译 LpBridgeFix 通过）。
- **GEO-CK1d（新，待工单确认）**：nodesB 校验件 + 分片；设计已写入 §5。
- **GEO-CK2**：79 in-Fam 族供给（`ModelSatX` 的 inl 臂）：P 上逐族
  `semOfX`（头族：TameLp y 界/azim 界直接改写；sum 族：`azim_sum`/
  `sol_sum`/`tau_sum` vhl:1397-1520 移植——需面轨道求和搬运）。
- **GEO-CK3**：146 .dat-only 族（105 ineq* = LpIneqs 实例化 + eq_ths；
  41 个非 ineq = 定义族/`yy`/`RHB*`/`crossdiag`/`perimZ` 等 vhl2 件）。
- **终态**：`lpGeoCoreX_holds : LpGeoCoreX`（CK1+CK1d+CK2+CK3 全链）→
  编排者落 Assembly.lean:222 一行。

## 7. UNRESOLVED

- U1：`sol_sum3..6`/`tau_sum3..6` 的面轨道求和搬运（fan face ↔ 图面 i）
  在 CK2 的形态——`lpFanFace`（代表 dart 运输）已定义但"well-defined
  （面独立于代表 dart）"引理未证，属 CK2 首件。
- U2：`azimDart ↔ dihY` 公开桥（TameLp private）重证行数实测（估 ~30 行）。
- U3：nodesB 校验件 Bool 化形态（orbit↔FST 分区判等）与分片 decide 成本
  （tameArchiveLists 规模 ≤ 千级、GoodListAll 先例可行）。
- 本道全程 1 lean 进程、无并发、主仓零改动；禁令（lake build/auto_gate/
  地图仪器）未触碰。

## 8. 复现

```sh
cd ~/repos/kepler-conjecture-lean4/lean
LP=$(lake env printenv LEAN_PATH)
cd /tmp/lp-u1-geoport-w1/work/lean
LEAN_PATH="/tmp/lp-u1-geoport-w1/pool:$LP" nice -n 19 lean \
  Kepler/Text/LP/GeoCore/LpGeoWitness.lean   # rc=0 + 2 探针标准三
```
（池若不在，按 DELIVERY §2 重建：`cp -Rc .lake/build/lib/lean/. <pool>/`
+ 逐模块 `-o` 重建 LpCond → LpIsoBridge → LpGeoPoint → LpGeoWitness。）
