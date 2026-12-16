# DELIVERY — 车道 `la34-w10`（LA34：`LUNAR×3` 路 A 施工）

- 日期：2026-11-05 · 工作区：`/tmp/la34-w10/` · 产物：`~/c17_backup/lane_snapshots/la34-w10/`
- 基线：**开工 `git rev-parse HEAD` = `3403d7237fb804ce049a23d0bc90cef7a3565434`**（当时 `git status` 显示
  `LocalAuto34.lean` 无改动 ⇒ 工作树 = HEAD 版本）；收工 HEAD 已推进到
  `f86aaac79ba5709789690245c0d2a47f005aaf12`，`git show HEAD:lean/Kepler/Text/LocalAuto34.lean | cmp - base.lean`
  静默 ⇒ kit base 在新 HEAD 上仍成立。
- base sha256 `dc14a17f…ceda7f81`；Work.lean sha256 `45e5d684…44e28189`；kit.diff sha256 `262cbe82…17099f96f`。
- kit：`kit.diff`（285 行，**+244 / −3**，5 hunks）apply-check PASS：干净 base 上 `patch -p1` 后与 `Work.lean`
  逐字节一致（`cmp` 静默）。
- 纪律：零主仓 tracked/untracked 改动（全程只读，`git status --porcelain lean/Kepler/Text/LocalAuto34.lean` 为空）；
  只用 standalone `nice -n 19 lake env lean`（并发 1，共 8 次）；零 `lake build` / `auto_gate.sh` / 官方地图仪器；
  零新 sorry、零 sorry 搬移、零陈述修正；import 只**新增** 1 行（路 A 授权面）。

## 0. 一句话结论

**路 A 成立且 LUNAR×3 全闭**：LA5 `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（及其 `OZQVSFF` 链）公理面恰
`[propext, Classical.choice, Quot.sound]` ⇒ 加 `import Kepler.Text.CircularSolKit`（实测无环）+ 拷贝
`kcs_clf2` 桥（3 条 private，~60 行）+ 1 条共享 core（~110 行）+ 3 段各 ~17–20 行证明；
LA34 own-sorry **8 → 5**（余 CONVEX×2 + TAUSTAR×2 + IMJXPHR）；三件 `#print axioms` 均恰标准三。

## 1. 路 A 公理面复核（原文，`logs/probe_ax.log`）

```
'Kepler.Text.LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.OZQVSFF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.FAN_SUB_NOT_EQ_COLL_IN_CONV0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CVLF_LF_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.circularAzimInFanPi_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.circularSolEq2Pi_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（`kcs_clf2` 为 private，`#print axioms Kepler.Text.kcs_clf2` 报 unknown identifier——桥只能拷贝不能 import；
桥体 axioms 由本车道 copy 版本的 `#print axioms` 复核，见 §2 末。）

**判定**：LA5 全文件零 `sorry` 行（唯一 `sorry` 字样在 67 行 docstring），`LUNAR_IMP…` 的
OZQVSFF 链完整、无 sorryAx ⇒ **路 A 干净可消费**。w9 对 LA5 docstring “OZQVSFF still carries its
placeholder body” 的担心是过时注释（实测 `OZQVSFF` axioms 恰标准三）。

## 2. 闭件表

| # | 件（LA34） | 证明一句 | axioms |
|---:|---|---|---|
| 1 | `DEFORMATION_LUNAR_AFFINE_HULL_p34` | `HYPER_MM_COLLINEAR` 给 x1/x2/x6>0 与 `¬Collinear{0,v1,v2}`；`V3_DEFOR_IN_AFF_GT` 给 `v3DeforV4 t ∈ affGt{0}{w(l+1),w(l+k-1)}`；LUNAR 给 `rhoNode1 v2 = w(l+1)`、`ivsRhoNode1 v2 = w(l+k-1)` 均 ∈ `aff{v2,v,w1}`，配合 `0 ∈ conv0{v,w1} ⊆ aff{v,w1}`；链 `affGt ⊆ aff{0,w(l+1),w(l+k-1)} ⊆ aff{v2,v,w1} ⊆ aff{0,v,w1,v2}` | 恰标准三 |
| 2 | `DEFORMATION_LUNAR_AFFINE_HULL_V1_p34` | 同上（与 #1 共用 core；V1 的 `hFF` 是自反等式、未消费） | 恰标准三 |
| 3 | `DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34` | 同上，仅 `hpair` 换成 `{v1,w(l+1)}={w(l+1),w(l+k-1)}`（此时 `v1=w(l+k-1)`，`ivsRhoNode1` 槽） | 恰标准三 |

原文（`logs/ax.log`）：
```
'Kepler.Text.DEFORMATION_LUNAR_AFFINE_HULL_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_LUNAR_AFFINE_HULL_V1_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Kepler.Text.w10_lunar_hull_core_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Kepler.Text.w10_clf2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

新增面（全部是新增行）：`import Kepler.Text.CircularSolKit`（1 行）+ `w10_hedge` / `w10_ffSubDart` /
`w10_clf2`（~60 行，`CircularSolKit` 私有件的逐字拷贝）+ `w10_lunar_hull_core_p34`（~110 行共享 core）
+ 三件证明（~17–20 行/件）。**每条新件 axioms 恰标准三**（core/clf2 见上；hedge/ffSubDart 为纯项构造）。

## 3. kit 删除面核对（逐行；base 行号 = `3403d723` 的 `lean/Kepler/Text/LocalAuto34.lean`）

恰 **3 行**，全部为被闭件的 `sorry` 行，无其他删除：

```
base:4954  -  sorry   (DEFORMATION_LUNAR_AFFINE_HULL_p34)
base:4972  -  sorry   (DEFORMATION_LUNAR_AFFINE_HULL_V1_p34)
base:7046  -  sorry   (DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34)
```

5 个 hunk 对应：@85 加 import；@4934–4940 前插桥+core（+187 净）；@4951 替换 V1 前件 sorry；
@4969 替换 V1 sorry；@7043 替换 TWO_CASES sorry。**除上述 3 行外全部是新增行；三件陈述逐字未动
（含非 twin 件里那个 `FF''` autoImplicit 死 binder）**。Work.lean 终态：RC=0、0 error、恰 5 条
`declaration uses sorry`（= CONVEX×2 + TAUSTAR×2 + IMJXPHR，位置 5223/5607/7313/7390/7399）。

## 4. CONVEX×2 侦察工单（更新 w9 的“三重阻塞”）

对象：`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34`（Work.lean 5202）、
`…_V1_TWO_CASES_p34`（Work.lean 7292）；HOL 本体 5535–5801（267 行）/ 9171–9395（225 行）。

**阻塞状态复核（本轮全部实测）**：

1. **JKQEWGV2/JKQEWGV3 —— 可用（w9 阻塞 (1) 解除）**：LA1 `JKQEWGV2_concl`(2203)/`JKQEWGV3_concl`(2209)
   仍为 `sorry`（不可消费）；唯一已证替代在 LA23：`JKQEWGV2_p23`(4759)、`JKQEWGV3_p23`(5165)，
   `#print axioms` 均恰标准三（`logs/probe_convex.log`）。LA1 版结论/形状与 `_p23` 一致
   （`JKQEWGV3_p23` 直接是 LA1 `Lunar`/`interiorAngle1` 词汇）。
2. **WW_DEFOR_DEFORMATION —— 可 import（w9 阻塞 (2) 不成立）**：w9 记“LA31 成环、只能本地拷贝”。
   本轮用 transitive import DAG 检查（`logs/dag.py`）：`Kepler.Text.LocalAuto31` 的 108 个模块闭包
   **不含** LocalAuto34 / LocalAuto28 / LocalConcl；`Kepler.Text.LocalAuto23` 同理（83 个模块闭包）。
   并以真实编译验证：同时 `import Kepler.Text.LocalAuto31` 与 `import Kepler.Text.LocalAuto34` 通过
   （`logs/probe_convex.log`，RC=0）。⇒ 直接 `import Kepler.Text.LocalAuto31` 即可，**省 ~60–80 行本地拷贝**。
   `WW_DEFOR_DEFORMATION_p31 : Deformation (wwDefor_p31 w) V (-e1) e1`（LA1 `Deformation` 词汇，与 LA34 同）。
3. **LUNAR_V1 —— 已闭（w9 阻塞 (3) 解除）**：即本车道 §2 的 3 件，axioms 标准三。

**依赖表（HOL 消费 → Lean 现名 → 本轮 axioms 实测）**：

| HOL 依赖 | Lean 现状 | axioms |
|---|---|---|
| `JKQEWGV2` | LA23:4759 `JKQEWGV2_p23` | 标准三 |
| `JKQEWGV3` | LA23:5165 `JKQEWGV3_p23` | 标准三 |
| `WW_DEFOR_DEFORMATION` | LA31:120 `WW_DEFOR_DEFORMATION_p31`（+`wwDefor_p31` 96 / `wwDefor_apply_p31` 100） | 标准三 |
| `CIZMRRH` | LA3 `CIZMRRH` | 标准三 |
| `CVLF_LF_F` / `LOCAL_FAN_IN_FF_NOT_COLLINEAR` / `LUNAR_COMM` | LA5（CircularSolKit 已带入，**本车道 import 后已就位**） | 标准三 |
| `DEFORMATION_LUNAR_AFFINE_HULL_V1(_TWO_CASES)` | 本车道已闭 | 标准三 |
| `V3_DEFOR_DEFORMATION` / `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION` / `UPS_X_POS_SEG` / `DEFORMATION_SMALL_INTERVAL` / `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1` | LA34 全已闭 | 标准三 |
| `NORM_POS_COLLINEAR` / `EQ_W_L_IN_BBS` | LA34 已闭 | 标准三 |
| `XRECQNS` | LA17 `XRECQNS_p17`（LA34 已 import） | 标准三 |

**结论**：三重阻塞**全部解除**，CONVEX×2 已降级为“纯 HOL 移植”，不再是依赖/公理面问题。
剩余工作量 = HOL 267 / 225 行的 Lean 移植（HOL 里 13 处 `POP_ASSUM`/`REPLICATE_TAC` 位置化假设重排
须显式重建），**估 300–450 行/件，建议一次车道两件齐做（骨架同构）**。

**施工要点（给下一车道）**：
- 新 import 恰 2 条：`Kepler.Text.LocalAuto23`、`Kepler.Text.LocalAuto31`（LA5 已在 CircularSolKit 闭包内）。
- `¬Circular` 来源：`hmw : w ∈ MMsV39 s` → `BBprimeV39`（含 `taustarV39 s w < 0`）→ `JKQEWGV2_p23`；
  `MMsV39 → BBsV39` 抽取模板见 `HYPER_MM_COLLINEAR_p34`（6 行）。
- `JKQEWGV2_p23` 的 E 写作 `(fun i => {vv i, vv (i+1)}) '' Set.univ`，与 `Set.range …` rfl 等价。
- LA5 的 `CVLF_LF_F`/`LOCAL_FAN_IN_FF_NOT_COLLINEAR` 是 p2 词汇：`w10_clf2` 桥本车道已就位（同文件可用）。
- 结论是 LA1 `ConvexLocalFan`，与 `BBS_IMP_CONVEX_LOCAL_FAN_p34` 同词汇，无换算。
- 开工先复跑 3 条 `#print axioms`（JKQEWGV2_p23/JKQEWGV3_p23/WW_DEFOR_DEFORMATION_p31），任一带 sorryAx 立即止损。

## 5. 预算自报

- 工具调用 ~60 / 上限 120；墙钟 ~18 min（02:45 → 03:03）/ 上限 3 h。
- standalone `lake env lean` 共 **8** 次（全部 `nice -n 19`，自有并发 1）：
  probe_ax（1）；probe2（2：首轮 `V3` 命名空间/`E` 类型两处笔误，二轮 RC=0）；Work r1（1，3 处错：
  `hpair` 重写方向用了 `←`、`affineSpan_mono` 当 `S_SUBSET_IMP_AFF_S_TOO` 用，见 `logs/r1.log`）；
  Work r2（1，RC=0，恰 5 条 sorry warning）；WorkAx axioms（1，RC=0）；probe_convex（1，RC=0）；
  交付件终编 `$SNAP/Work.lean`（1，RC=0，`logs/final.log`）。
- 主仓 tracked/untracked 零改动；`LocalAuto34.lean` 在主仓始终为 HEAD 字节。

## 6. 风险 / 诚实边界

1. **kit base 口径**：开工 HEAD `3403d723`（LA34 工作树干净），收工 `f86aaac7`；收工 `git show HEAD:…LocalAuto34.lean`
   与 base 逐字节一致，`kit.diff` 在 HEAD 版本上重新 apply-check 亦 PASS（`HEAD_APPLY_CMP_OK`）。
   若主控再动 LocalAuto34，需重跑 apply-check。
2. **新增 import 会改变 LA34 的依赖闭包**（LA34 → CircularSolKit → LA5/LA9 → LA2/LA3/…）。
   本轮实测无环（DAG 脚本 + 双 import 编译），但此后任何车道若让该闭包反向 import LA34
   或 LocalConcl/LA28，会立刻成环——合入前建议在集成侧做一次全图 DAG 复核。
3. **V1/TWO_CASES 的区间口径**：HOL 的 `real_interval (--e,e)` 是开区间，LA34 冻结点是闭 `Icc (-e) e`。
   本车道用 `e := e₀/2` 消化（严格 `(-e₀,e₀)` ⟹ 闭 `[-e₀/2,e₀/2]`），陈述未动。
4. **`FF''` 是非 twin 陈述里的 autoImplicit 死 binder**，与该件证明无关，逐字保留未动。
5. **公理面是 standalone kernel `#print axioms`**，不是 `lake build`；本车道不对 e2e / K_REACH / ORPHANS 承诺。
6. **LA5 docstring 过时**：其 `LUNAR_IMP…` 注释称 OZQVSFF 仍带 placeholder，实测公理面干净；
   下一条消费 LA5 的车道可放心，但本轮未改 LA5（不在本车道写权范围）。
7. **CONVEX 估算仍是估算**：依赖面已全部实证（clean + importable），但 HOL 位置化 tactic 的 Lean
   重建量是最大不确定项，300–450 行/件属区间估计。
