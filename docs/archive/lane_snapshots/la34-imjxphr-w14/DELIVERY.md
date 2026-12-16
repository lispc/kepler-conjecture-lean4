# DELIVERY — 车道 `la34-imjxphr-w14`（LA34 最后一根 `IMJXPHR_p34`）

- 日期：2026-11-05 · 工作区：`/tmp/la34-imjxphr-w14/` · 产物：`~/c17_backup/lane_snapshots/la34-imjxphr-w14/`
- 基线：**开工 HEAD `c86acf41`**；飞行中 HEAD 推进为
  `c86acf41 → b863b706 → e4dc047c`。**收工 HEAD `e4dc047c`**（含 SF-99 根修 `fe6ec9c2`：
  `Deformation`/`deformation_p2` `Icc→Ioo`）。
- 收工复核：`git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 的 sha256 =
  `5fe53ec05eca169b0f7cc94e6f39fc7e985c8f97f679fe63cda65e534482b2c2` = `base_LocalAuto34.lean`
  = 本车道施工 base；`git status --porcelain` = **空**。**`APPLY_CMP_OK`**（见 §5）。
- 纪律：只用 standalone `nice -n 19 lake env lean`（自有并发 ≤ 2）；零 `lake build` /
  `auto_gate.sh` / 官方地图仪器；零新 sorry、零 sorry 搬移、陈述逐字冻结。

## 0. 一句话结论

**`IMJXPHR_p34` 已闭合，LA34 own-sorry 1 → 0**；`#print axioms` 恰
`[propext, Classical.choice, Quot.sound]`。同时交付独立桥模块
`Kepler/Text/OdxlstcBridge.lean`（5 条定理，standalone RC=0，全 std-3，无环）。
关键发现：**最终证明走 HOL 的两条对称形变分支，不需要消费参数版 `ODXLSTCv2`**
（LA34 的 `DEFORMATION_DIST_LE_*` 与 `TAUSTAR_V3_DEFOR*` 的假设已弱到只要求
「被移动点的另一邻边严格」，两条分支各自独立即可）。按工单仍加了
`import Kepler.Text.OdxlstcBridge`，但该 import 在最终证明中未被消费，可随时删去。

## 1. 桥模块 `Kepler/Text/OdxlstcBridge.lean`

- 内容：`probe_bridge.lean`（la34-odxlstc-w13）整理落库，5 条定理：
  `w13_zlzthic_p34_of_p31` / `w13_zlzthic_p31_of_p34` /
  `w13_mhaeyjn_p34_of_p31` / `w13_mhaeyjn_p31_of_p34` /
  `w13_ODXLSTCv2_parametric_from_p31`。
- import 最小化：**只** `import Kepler.Text.LocalAuto31`（LA31 已 own-sorry 0、std-3）。
- 无环论证（静态闭包实测）：LA31 的源码 import 闭包 **111 模块**，不含
  `LocalAuto34` / `LocalAuto28`；桥闭包 = `{OdxlstcBridge} ∪ LA31-closure`。
  因此 `LocalAuto34 → OdxlstcBridge → LocalAuto31 → [LocalAuto18 → …]` 无环
  （LA34 目前的 imports 闭包 87 模块，不含 LA31/LA28/LA34）。
- 形状细节：桥不能 import LA34（否则成环），故把 LA34 的
  `ZLZTHIC_prop_p34`/`MHAEYJN_prop_p34` 逐字镜像为
  `ZLZTHIC_prop_p34_bridge`/`MHAEYJN_prop_p34_bridge`（透明 `def`）。
  **defeq 已实测**：`ProbeBridge.lean` 内
  `example : ZLZTHIC_prop_p34_bridge = ZLZTHIC_prop_p34 := rfl`（两个 Prop 各一条）通过。
- standalone 实测：编译 RC=0（`logs/bridge_compile.log`，空）；5 条 `#print axioms`
  全 `[propext, Classical.choice, Quot.sound]`（`logs/bridge_axioms.log`）。

## 2. `IMJXPHR_p34`（闭件）

- 陈述：逐字冻结（`theorem IMJXPHR_p34 (hz) (hm) : IMJXPHR_concl_p34`，Work:7891），
  base vs Work 逐字节相同。
- HOL 锚：`IMJXPHR.hl:9703–11013`（statement 9682）。
- 证明路线（Work:7891–8375，约 485 行）：

  **共享 kit**：`mms_bbs_p34`（BBs）、`taustar` 最小性（`MMs → BBprime2 → BBprime`）、
  `MMs_periodic_p34`、`w_inj_p34`、`isScsV39` 的 periodic2 / 对称 / `a i i = 0` /
  链式 `a ≤ · ≤ · ≤ b` 拆包、`modFold_p34` 折叠。

  **Branch 1（证第二边 `l+k-1`）**：反设 `a l (l+k-1) < dist`；取
  `v2 := w l`、`v1 := w (l+1)`、`x1/x2/x6`；`HYPER_MM_COLLINEAR_p34` 给非共线与正性；
  四个窗口：annulus（`V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34`）、
  a 界（`DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_p34`，hbound 用 `scsDiag`-hlt + 变邻边 hlt2）、
  b 界（`..._BLL_V3_DEFOR_COM_b_p34`，`ha_lt` = hlt2）、凸性
  （`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34 hz hm`）、以及
  `UPS_X_POS_SEG_p34` 的 norm 守恒窗口。`e1 = min(…)/2` 上验证 `BBsV39`
  （四情形：双动/一动一静（两向）/全静；**固定邻边 `l+1` 的距离由
  `EYYPQDW_NORM_V3_V1_p17` 守恒**，不需严格 a 界）；`TAUSTAR_V3_DEFOR_p34`
  给严格下降，与 `hmin` 矛盾 → 第二边取等。

  **Branch 2（证第一边 `l+1`）**：对称，`v1 := w (l+k-1)`，用
  `..._A_COM_SUC_TWO_CASES_p34` / `..._BLL_..._TWO_CASES_b_p34` /
  `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34 hz hm` /
  `TAUSTAR_V3_DEFOR_TWO_CASES_p34`；固定邻边 `l+k-1` 距离守恒。

  与 HOL 的偏差：HOL 开头一次 `MP_TAC ODXLSTCv2` 先把假设栈压成
  「相邻边取等」分支；本 port 的两条形变分支所需的假设已被 Lean 侧引理弱化
  （A 窗口排除固定邻边、BLL 只要另一邻边严格），故两条分支各自独立、直接证出两个等式。
- 编译：`logs/work_final.log`，**RC=0、0 error、0 `declaration uses 'sorry'`**
  （`Work.lean` 8376 行；`grep '^\s*sorry\s*$'` = 0）。
- 公理面：`logs/imjxphr_axioms.log`
  ```
  'Kepler.Text.IMJXPHR_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- 关于 import：Work 里确有 `import Kepler.Text.OdxlstcBridge`（工单要求），但证明体
  未调用任何 `w13_*` 定理。若集成侧在意 LA34 的闭包成本（+111 模块，全 std-3、无环），
  删掉该行即可，证明自足。

## 3. LA34 own-sorry 读数与删除面

- own-sorry：**1 → 0**（`IMJXPHR_p34` 的 `sorry` 被 485 行证明替换）。
  文件内 3 处 `sorry` 字符串全在注释（:59 `DISCHARGES` 旧注、:74 FILL LOG、:7888 定理
  docstring 旧口径 — 后者已改为准确的参数版说明）。
- `kit.diff`（26 775 B，2 hunk）：删除面 **3 行** = 定理 docstring 的 2 行旧口径注释
  + `IMJXPHR_p34` 的 `sorry` 行；新增 488 行（1 行 import + 4 行新注释 + 483 行证明）。
  未删任何陈述行、未改 import 结构（只加 1 行）、未碰其它声明。
- 陈述冻结：`IMJXPHR_p34` 的签名行 base vs Work 逐字节相同（diff 中为 context 行）。

## 4. registry 消解工单（只工单，未施工）

**形态差异**：

| 层 | 名字 | 位置 | 形态 | 现状 |
|---|---|---|---|---|
| LA1 registry | `IMJXPHRv2_concl` | `LocalAuto1.lean:2928` | premise-free，**参数顺序** `isScsV39 → MMs → azim → k = s.k → 3<k → …`，`norm (w l) ≠ 2` | sorry（LA1 是 LA34 的上游，不能消费 LA34） |
| LA28 twin | `IMJXPHRv2_p28` | `LocalAuto28.lean:6936` | premise-free，**顺序与 LA34 完全一致**（`s.k = k → isScsV39 → …`），`‖w l‖ ≠ 2` | sorry；LA28 **import 了 LA34**（:65），可直接消费 |
| LA34 参数版 | `IMJXPHR_p34` | `LocalAuto34.lean:7891` | `ZLZTHIC_prop_p34 → MHAEYJN_prop_p34 → …` | **本轮闭，std-3** |

**工单（按依赖排序）**：

1. **前置**：拿到 `ZLZTHIC_prop_p34` / `MHAEYJN_prop_p34` 的**真证**——LA14 的
   `ZLZTHIC_p14`（SF-99 后余 5 个 sorry）与 LA37 的 `MHAEYJN_p37` /
   `MHAEYJN_CONVEX_LOCAL_FAN_p37`（余 2）。本车道不触碰。
2. **LA28 `IMJXPHRv2_p28`**：一行消费（形状已对齐，仅 hnorm 方向）：
   `exact IMJXPHR_p34 hz hm s k w l hk hs hmw haz hk3 hnc haff hdiag1 (Ne.symm hnorm) hdiag2 hJ hlunar`。
3. **LA28 `ODXLSTCv2_p28`**：用桥的装配定理
   `exact w13_ODXLSTCv2_parametric_from_p31 ODXLSTCv2_p31 hz hm s k w l hs hmw hk hk3 hdiag1 (Ne.symm hnorm) hlt hJ hlunar`
   （LA31 的 `ODXLSTCv2_p31` 与桥的 5 条定理均经 LA34 的 import 传递可见；全 std-3）。
4. **LA1 registry**：`IMJXPHRv2_concl` 内容与 LA34 一致但①参数顺序不同
   （`isScsV39` 在 `s.k = k` 之前、`k = s.k` 方向相反）、②`norm (w l) ≠ 2` 方向不同；
   且 LA1 → LA34 方向不可 import。消解路径二选一：
   a. 走 `LocalConcl` 的 shim（`IMJXPHRv2_discharged` 消费 LA28 的 premise-free twin，
      落 1–3 后自动干净）；
   b. 集成侧裁决把 registry 的消解点下移/改接（推荐 a；与 `ODXLSTCv2_concl` 同构）。
   **不要**再用「`IMJXPHR_p34` 直接消解 LA1 registry」的旧口径（本轮已把 LA34 文件内
   该 docstring 改正）。

## 5. kit / apply-check

- `base_LocalAuto34.lean` sha256 = `5fe53ec0…` = 收工 HEAD `e4dc047c` 的 LA34
  （= 开工 HEAD `c86acf41` 的 LA34 `1971170…` + SF-99 根修 `fe6ec9c2` 的 2 行
  `DEFORMATION_SMALL_INTERVAL` 修正；该修正**不属于本车道**）。
- `Work.lean` sha256 = `ed511a7f…`；`patch base_LocalAuto34.lean < kit.diff` → `cmp Work.lean`
  **`APPLY_CMP_OK`**（字节级）。
- 新模块 `OdxlstcBridge.lean` sha256 = `19b21acc…`；独立落库，无删除面。
- 主仓零改动：`git status --porcelain` = 空（唯一的构建副产物是
  `.lake/build/lib/lean/Kepler/Text/OdxlstcBridge.olean`，gitignore 内，供本地复核；
  lake build 会覆盖/重建它）。
- 若 HEAD 在集成前再推进：只需重跑 `git show HEAD:…LocalAuto34.lean | sha256sum`
  与 base 比对；本 kit 的 2 个 hunk 不依赖 def-fix 以外的任何行。

## 6. 预算自报

- 工具调用：约 **105 / 120**；墙钟约 **1 h**（06:41 开工 → 07:37 收工）。
  其中约 45 min 被 he 车道 `lake build`（重建 `LocalAuto35/24/…` olean）阻塞，
  期间只做静态分析与文档；随后 SF-99 根修落库（`fe6ec9c2`）又触发一次重建。
- standalone `lake env lean`：**约 14 次**（bridge 编译 3、bridge 探针 3、
  Work/LA34 整文件 7、axioms 1），全部 `nice -n 19`、自有并发 ≤ 2。
- 零 `lake build`、零 `auto_gate.sh`、零官方地图仪器。

## 7. 风险 / 诚实边界

1. **两条分支的假设弱化**是本轮的核心判断：`DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC`
   排除固定邻边、`BLL_..._COM` 只要求另一邻边严格。若日后这两个引理的假设被收紧
   （回到 HOL 的「全非 l 索引严格」），本证明需回退到「消费参数版 ODXLSTCv2」的路线
   （桥模块已备好）。
2. **norm 守恒分支**（`EYYPQDW_NORM_V3_V1_p17` + `UPS_X_POS_SEG_p34`）在 BBs 证明里
   被显式使用；它保证固定邻边距离不变，是本路线成立的关键。
3. **import 未消费**：见 §2 末。留下它是按工单；删掉它是性能选择。
4. **公理面口径**：只承诺 standalone kernel `#print axioms`；不承诺 e2e / K_REACH / ORPHANS。
5. **LA1 registry 未动**：LA34 参数版闭合 ≠ LA1 premise-free registry 闭合（仍需
   LA14/LA37）。见 §4。
6. **def-fix 时点**：本轮 base 是 SF-99 根修后的 HEAD `e4dc047c`；若集成基于
   `c86acf41` 的 LA34，需先落 `fe6ec9c2`（否则 2 行 `DEFORMATION_SMALL_INTERVAL`
   与新 `Deformation` 不符，任何 kit 都编不过）。

## 8. 产物清单

```
~/c17_backup/lane_snapshots/la34-imjxphr-w14/
├── DELIVERY.md                  （本文件）
├── Evidence.md                  （命令、哈希、行锚、axioms 原文、闭包/apply-check 实测）
├── OdxlstcBridge.lean           （新模块，5 定理，5897 B）
├── Work.lean                    （= base + import + IMJXPHR 证明；8376 行，0 own-sorry）
├── base_LocalAuto34.lean        （收工 HEAD e4dc047c 的 LA34，sha256 5fe53ec0…）
├── kit.diff                     （26 775 B，2 hunk；删除面 3 行）
└── logs/
    ├── work_final.log           （整文件 RC=0，0 error，0 sorry declaration）
    ├── imjxphr_axioms.log       （IMJXPHR_p34 恰 std-3）
    ├── bridge_compile.log       （桥 RC=0）
    ├── bridge_axioms.log        （5 条桥定理全 std-3）
    ├── try1–try4.log            （迭代；try1 含 def-fix 前的 14 error，try4 RC=0）
    ├── work_oleon.log / work_final.log
    ├── probe_bridge.lean        （defeq + axioms 探针）
    ├── probe_imjxphr_axioms.lean
    └── proof_tail.lean          （证明体文本，供 diff 复核）
```
