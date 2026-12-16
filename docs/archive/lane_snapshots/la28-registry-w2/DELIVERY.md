# DELIVERY — 车道 `la28-registry-w2`（LA28 registry 收割 5 件）

- 日期：2026-11-05 · 工作区：`/tmp/la28-registry-w2/` · 产物：`~/c17_backup/lane_snapshots/la28-registry-w2/`
- 基线：`162bd61e`（`LA36 kernel w1` 收工 HEAD）；收工 HEAD `7ee332ff`（他道 LA36 w2，未触碰 `LocalAuto28`）。主仓 `lean/Kepler/Text/LocalAuto28.lean`
  sha256 = `4fca3b9602581737a90f0ad8a006dbdd1053c6671937d6471997641694e1ec0c`，6967 行，8 条 own-sorry；
  `git show 162bd61e:lean/Kepler/Text/LocalAuto28.lean` 与本车道 `base_LocalAuto28.lean` **逐字节相同**。
- 纪律：只在 `/tmp/la28-registry-w2/Work.lean` 编辑；主仓 tracked 零改动。全程只用 standalone
  `nice -n 19 lake env lean`（单文件，自有并发 1）。零 `lake build` / `auto_gate.sh` / 官方地图仪器。
  零 `axiom`/`admit`/`native_decide`/新 `sorry`；零陈述改动。

## 0. 一句话结论

**本波 4/5 真闭，1 件 PARTIAL（`NUXCOEAv2_p28`）**。LA28 own-sorry **8 → 4**
（口径见 §3）。四件闭件全部 `#print axioms` = `[propext, Classical.choice, Quot.sound]`：

1. `IMJXPHRv2_p28` —— 一行装配（`IMJXPHR_p34` + `ZLZTHIC_p14` + `MHAEYJN_p37`）。
2. `ODXLSTCv2_p28` —— 一行装配（`w13_ODXLSTCv2_parametric_from_p31` + `ODXLSTCv2_p31`）；
   为此新增 1 行 `import Kepler.Text.OdxlstcBridge`（无环，见 §6）。
3. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28` —— **135 行**，按 LA34
   `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34` 同构移植 + v4→v5 换形变；MHAEYJN 墙倒后
   `hm` 不再需要 premise-free 化，Lunar 支直接吃 `MHAEYJN_p37`。
4. `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` —— **136 行**，TW 镜像（同构，换
   `_TWO_CASES` 角度/`affineSpan` 助手）。

`NUXCOEAv2_p28` **不是一行**：它是 `NUXCOEA_p28` 去掉 `ZLZTHIC`/`MHAEYJN` 前件后的同一声明
（本波已机器验证「`NUXCOEAv2` 蕴含 `NUXCOEA`」，§4），因此它的真闭与 `NUXCOEA_p28` 的 =2 半边巨人
**等价**。经 `NUXCOEA_p28` 的一行装配会带 `sorryAx`（`NUXCOEA_p28` 仍是 sorry），按铁律**不予交付**，
如实标 PARTIAL。

## 1. 逐件结果

行号均为 `Work.lean`（= 打完 patch 后的 `LocalAuto28.lean`）行号。

| # | 件 | 声明行 | 证明行 | 行数变化 | 结论 |
|---|---|---|---|---|---|
| 1 | `IMJXPHRv2_p28` | 7220 | 7235–7236 | +2 / −1 | **CLOSED** |
| 2 | `ODXLSTCv2_p28` | 7240 | 7250–7251 | +2 / −1 | **CLOSED** |
| 3 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28` | 4185 | 4211–4345 | +135 / −1 | **CLOSED** |
| 4 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` | 6802 | 6828–6963 | +136 / −1 | **CLOSED** |
| 5 | `NUXCOEAv2_p28` | 7201 | —（保持 `sorry`: 7216） | 0 | **PARTIAL**（见 §4） |

另有 1 条新 private 助手 `w2_hedge`（4168–4180，+13 行 + 1 空行），与 1 行 import（第 66 行）。

### 1.1 两件一行装配（逐字）

`IMJXPHRv2_p28`（`Work.lean:7235`）：

```lean
  exact IMJXPHR_p34 ZLZTHIC_p14 MHAEYJN_p37 s k w l hk hs hmw haz hk3 hnc haff hdiag1
    (Ne.symm hnorm) hdiag2 hJ hlunar
```

`ODXLSTCv2_p28`（`Work.lean:7250`）：

```lean
  exact w13_ODXLSTCv2_parametric_from_p31 ODXLSTCv2_p31 ZLZTHIC_p14 MHAEYJN_p37
    s k w l hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar
```

两处 `MHAEYJN_prop_p37` 直接当 `MHAEYJN_prop_p28`/`_p34_bridge` 用：`rfl` 级 defeq，已编译通过。
`ZLZTHIC_p14` 经 LA28 既有 import 闭包可见（LA28→LA34→LA18→LA27→LA14），未新增 LA14 import。

### 1.2 `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28`（135 行）证明骨架

与 LA34 `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34`（320 行）**同构**，但全部换到
`v3DeforV5_p28` 参数化（LA28 已自带 `DEFORMATION_*_MK_p28` 全套），因此比 LA34 短：

1. `MMS_IMP_BBS_p28` → `hBB`；从 `MMsV39` 解出 `taustarV39 s w < 0`。
2. `JKQEWGV2_p23` 排除 circular（`taustar < 0` 下 `Circular` 不可能）。
3. `BBS_IMP_CONVEX_LOCAL_FAN_p34` 给出 `ConvexLocalFan V E FF`（`V/E/FF` = `range w` / 边集 / dart 集）。
4. 取 `hreg`（每顶点 `(ee u E).ncard = 2`）→ 新助手 `w2_hedge` 给出「无孤立点」→
   `localFan_p3.of_LocalFan_noIso` → `CIZMRRH` 三分（generic / circular / lunar）。
5. 形变窗与角度窗（全部 LA28 已证，std-3）：
   `V3_DEFOR_DEFORMATION_V5_p28`、`DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_LE_PI_AT_ALL_MK_p28`、
   `DEFORMATION_LUNAR_AFFINE_HULL_MK_p28`；`w5cD_hyperMM_collinear_TWO_CASES_p28` 给 `0 < x1,x2,x5`
   与非共线。
6. 三分三支：
   - generic → `ZLZTHIC_p14`（`ZLZTHIC_prop_p28` 同型）；
   - circular → `absurd`（与 2 矛盾）；
   - lunar → `MHAEYJN_p37`（取 `u = v2 = w l`，`LUNAR_COMM` 做对称性；`hfix` 由
     `v3DeforV4_p28` 的 `if_neg` 直接得）。
7. 收尾 `rw [V/E/F_DEFORMATION_V3_DEFOR_V5_p28, ← hV, ← hE, ← hFF]` 把 image 形对回 `range` 形。

`V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` 是逐行镜像，只换
`..._AT_ALL_MK_TWO_CASES_p28` / `..._LUNAR_AFFINE_HULL_MK_TWO_CASES_p28` / `HYPER_MM_COLLINEAR_p34`
（后者在 TW 侧 `hl1 : w (l+1) = v1` 即其原生 SUB/SUC 形状，无需转置）。

> 注：两件的 `hnorm2 : ‖v2‖ = 2` 均**未被引用**：`Work.lean` 因此新增 **2 条**
> `Variable name 'hnorm2' is not explicitly referenced` 警告（基线因这两处是 `sorry` 体而无此警告）。
> 陈述一字未改；只是这条假设在本移植路径上不需要。

### 1.3 为什么 `ODXLSTCv2_p28` 需要新 import

`ODXLSTCv2_p28` 的前提集比 `IMJXPHR` 少（无 `haz/hnc/haff/hdiag2`，只有 `hlt`），不能由
`IMJXPHR_p34` 直接推；HOL/LA31 的路线是 `ODXLSTCv2_p31`（LA31，std-3，独立 `wwDefor` 车道）。
桥文件 `Kepler.Text.OdxlstcBridge` 提供 p31→p34 的三条类型转换，故新增
`import Kepler.Text.OdxlstcBridge`（第 66 行，+1 行）。**无环实测**：桥闭包 93 模块，不含
`LocalAuto28`/`LocalAuto34`（本波重跑静态闭包脚本确认）。

## 2. 公理面（`#print axioms` 原文）

`logs/work_axioms.log`：

```
'Kepler.Text.IMJXPHRv2_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ODXLSTCv2_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
```

上游前件实测（同日志）：

```
'Kepler.Text.MHAEYJN_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ZLZTHIC_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.IMJXPHR_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ODXLSTCv2_p31' depends on axioms: [propext, Classical.choice, Quot.sound]
```

仍开（本波未动，如实记录）：

```
'Kepler.Text.NUXCOEA_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.NUXCOEAv2_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_SUB_MK_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

四件闭件的 `#check` 签名原文见 `logs/work_axioms.log:1103/1118/1130/…`（陈述与基线逐字相同，
patch 的删除面只有 4 行 `  sorry`，见 §6）。

## 3. LA28 own-sorry before / after

| 口径 | before（`162bd61e`） | after（`Work.lean`） |
|---|---|---|
| `^\s+sorry\s*$`（own-sorry 行） | **8** | **4** |
| 裸 `grep -c sorry`（含注释/文档串） | **14** | **10** |

after 的 4 条 own-sorry 行：`2901`（`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`，冻结 MIS-PORT）、
`5800`（`V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`，冻结 MIS-PORT）、
`7197`（`NUXCOEA_p28`）、`7216`（`NUXCOEAv2_p28`）。

整文件编译：**RC=0，0 error，4 条 `declaration uses 'sorry'`**（`logs/work_compile.log`）。
警告谱与基线**逐项同数**（20×`ha`、20×simp-unused、12×`hV`…），唯一差异：
`declaration uses 'sorry'` 8→4，以及新增 **2 条** `hnorm2` unused-variable 警告（见 §1.2 注）。
本波未引入任何其他新警告类别。

## 4. `NUXCOEAv2_p28` 为什么是 PARTIAL（不是一行）

上一波工单把 `NUXCOEAv2_p28` 写成「一行：`exact NUXCOEA_p28 …`」。这只在 `NUXCOEA_p28`
**已闭**时成立。本波 `NUXCOEA_p28` 仍是 sorry（工单明确不做：=2 半边巨人），因此那条一行装配会
把 `sorryAx` 带进 `NUXCOEAv2_p28`——按铁律属造边，**未采用**。

并且这不是"绕路"问题，而是**同一义务**：`NUXCOEAv2` 的陈述就是 `NUXCOEA` 去掉
`ZLZTHIC`/`MHAEYJN` 两个前件。本波机器验证了蕴含方向（`logs/probe_reduction.log`，RC=0）：

```lean
theorem w2_v2_implies_nuxcoea
    (h : <NUXCOEAv2 的完整 Π-型（无 zlzthic/mhaeyjn 前件）>) :
    <NUXCOEA 的完整 Π-型（有前件）> :=
  fun s k w l j _hz _hm hk hk3 hs hmw haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hlunar =>
    h s k w l j hk hk3 hs hmw haz hnc haff hj haj hbj hdiag1 hdiag2 hJ hlunar
```

`#print axioms w2_v2_implies_nuxcoea` = `[propext, choice, Quot.sound]`（纯 λ，不消费 sorry）。
即：**任何 `NUXCOEAv2_p28` 的证明都是 `NUXCOEA_p28` 的证明**；反过来 `NUXCOEA_p28` 一闭，
`NUXCOEAv2_p28` 才是一行。两者应同批（`la28-nuxcoea`）立项。

## 5. 剩余 3 条的定性判断

| 件 | 定性 | 是否 GIANT | 证伪风险 |
|---|---|---|---|
| `NUXCOEA_p28` | parametric（`hz`/`hm`），≠2 半边一行，**=2 半边**需 `v3DeforV5` 形变 + BBs 逐项装配 + `BBindexV39` 真子集计数反证 `MMs` 的 BBindex 最小性 | **是**（上一波估 900–1100 行；本波已把其中「parametric 凸性窗」两件（MK/MK_TW，约 270 行）提前做掉，剩余约 580–750 行：两支 BBs 装配 ~2×200 + BBindex ~2×90 + 收尾） | **低**（HOL 有完整证明 `NUXCOEA.hl:6469–7714`；无陈述性疑点） |
| `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` | 冻结 **KNOWN MIS-PORT**（陈述用入边 `epPair` 在不动点 `w(l+k−1)`，真值应为 `w(l+k−2)`） | 否（若改陈述，~几十行） | **高（陈述级）**：按现陈述**不可证**，除非改陈述；本波按工单保持冻结 |
| `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28` | 冻结 **KNOWN MIS-PORT**（HOL 用出边 `rhoNode1`，port 用入边） | 否 | **高（陈述级）**：同上，逐字不可证 |

定性补充：
- `NUXCOEA_p28` 的 =2 半边**已经不再需要新证 parametric MK**（本波 MK/MK_TW 即为该窗口，
  只是陈述里 `hnorm2` 前提对 MK 路径无用）。这把它从「巨人」降到「大件」，但仍是单车道工程。
- 两条 MIS-PORT 是**陈述移植错误**，不是证明缺口：任何"证出来"的尝试必然失败或需改陈述。建议在
  对表里继续标 MIS-PORT（冻结），不要派证明车道。

## 6. 变更清单（`patch.diff`，相对 `162bd61e`）

只含 `lean/Kepler/Text/LocalAuto28.lean`。diffstat：**+290 / −4**。删除面 = **恰好 4 行
`  sorry`**（无注释/声明/import 删除）：

```
@@ -65,6 +65,7 @@        +1    0     import Kepler.Text.OdxlstcBridge
@@ -4164,6 +4165,20 @@    +14   0     private theorem w2_hedge（新助手）
@@ -4193,…  +4208,…        +135  -1     V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28
@@ -6676,…  +6825,…        +136  -1     V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28
@@ -6948,…  +7232,…        +2    -1     IMJXPHRv2_p28
@@ -6962,…  +7247,…        +2    -1     ODXLSTCv2_p28
```

`git apply --check /tmp/la28-registry-w2/patch.diff` 在主仓 `162bd61e` 上 **RC=0**（工作树上的
`LocalAuto28.lean` 未被本车道触碰，sha 仍为 `4fca3b96…`）。

新增行中零 `axiom` / `admit` / `native_decide` / `sorry`（机器 grep 确认）。

## 7. 复现命令

```bash
cd ~/repos/kepler-conjecture-lean4/lean
nice -n 19 lake env lean /tmp/la28-registry-w2/Work.lean          # RC=0, 4× sorry
nice -n 19 lake env lean /tmp/la28-registry-w2/Work_axioms.lean   # RC=0 + #print axioms
nice -n 19 lake env lean /tmp/la28-registry-w2/probe/probe_mk.lean        # RC=0
nice -n 19 lake env lean /tmp/la28-registry-w2/probe/probe_mk_tw.lean     # RC=0
nice -n 19 lake env lean /tmp/la28-registry-w2/probe/probe_reduction.lean # RC=0
```

## 8. 风险 / 诚实边界

1. **PARTIAL 是结论不是遗漏**：`NUXCOEAv2_p28` 与 `NUXCOEA_p28` 等价（§4 机器验证），本波按工单
   不做 `NUXCOEA_p28`，故 `NUXCOEAv2_p28` 无法真闭。任何"经 sorry 的一行"都被拒绝。
2. **新增 1 行 import 是实质变更**：LA28 的依赖闭包从 93 扩到含 LA31 系（桥闭包）。
   无环已实测；若评审不接受扩依赖，可改为在 LA28 内重走 LA31 的 `wwDefor` 路线——那是另一个
   大件，不建议。
3. **`hnorm2` 未被使用**：MK/MK_TW 的陈述都带 `‖v2‖ = 2`，本波证明路径不需要它（LA34 的 V1
   用的是相反前提 `¬(2 = ‖v2‖)`，且只在 `DEFORMATION_LUNAR_AFFINE_HULL_V1_p34` 用一次；LA28 的
   `_MK_p28` 版本已无范数前提）。陈述未改，故保留该假设不动。
4. **公理面口径**：只承诺 standalone kernel `#print axioms`；不承诺 e2e / K_REACH / ORPHANS。
5. **环境热**：本波期间他道在跑 `lake build Kepler.Text.Hypermap Kepler.Text.PackingConcl`
   （`LocalAuto20/24/29` olean 被反复重写），出现过两次 `object file … does not exist` 的瞬时失败；
   重试即 RC=0。本车道未写主仓 `.lake`。
6. **主仓状态 / HEAD 漂移**：开工 `162bd61e`，收工 `7ee332ff`（他道 LA36 kernel w2 落库）。
   `LocalAuto28.lean` 全程未变（两处 HEAD 的 sha 均 `4fca3b96…`）；`patch.diff` 在 `162bd61e`
   与 `7ee332ff` 上 `git apply --check` 均 **RC=0**。收工 `git status --porcelain` = 空。
7. 本波**未跑**任何官方 map / 全库仪器 / `auto_gate.sh` / `lake build`。

## 9. 产物清单

```
~/c17_backup/lane_snapshots/la28-registry-w2/
├── DELIVERY.md                  （本文件）
├── Evidence.md                  （命令、哈希、行锚、闭包、探针清单）
├── patch.diff                   （+290/−4，仅 LocalAuto28.lean；git apply --check RC=0）
├── Work.lean                    （打完 patch 的工作副本，7253 行，4 条 own-sorry）
├── base_LocalAuto28.lean        （sha256 4fca3b96…，= 162bd61e 版）
├── Work_axioms.lean             （Work + #check/#print axioms 尾巴）
└── logs/
    ├── work_compile.log         （整文件 RC=0，4 条 sorry 声明）
    ├── work_axioms.log          （整文件 RC=0 + 逐件 axioms 原文）
    ├── probe_mk.log             （MK 证明孪生探针 RC=0）
    ├── probe_mk_tw.log          （TW 证明孪生探针 RC=0）
    ├── probe_reduction.log      （NUXCOEAv2 ⇒ NUXCOEA 机器验证 RC=0）
    └──（探针源码在 ../probe/，同时拷入 logs/）
```
