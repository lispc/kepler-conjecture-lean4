# DELIVERY — 车道 `la34-taUSTAR-w12`（LA34：`TAUSTAR × 2` 闭件）

- 日期：2026-11-05 · 工作区：`/tmp/la34-taUSTAR-w12/` · 产物：`~/c17_backup/lane_snapshots/la34-taUSTAR-w12/`
- 基线：**开工 HEAD `f51ed20bc18dc51c6aa050540cb0047eb82d4e26`**；收工时 HEAD 已推进到
  **`e954eb1c486ea208537587c9fb3e6a1d44adfa56`**。收工复核：
  `git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 的 sha256 = `3be6f572…e7acc25a9` = `base.lean`，
  **kit base 在收工 HEAD 上仍逐字节成立**；`patch -p0` 后与 `Work.lean` 逐字节一致（`APPLY_CMP_OK`）。
- base sha256 `3be6f5722b8f555bafd7abc0e1ae0f869462edb1ac5a017cce27b06e7acc25a9`；
  Work.lean sha256 `1971170056ace2065627060e71003f72555ee4a775d714710d0e5b1217143102`；
  kit.diff sha256 `896b437829b5ca377639085d06f34b5cf667896ff2d7bd7527ccbd2f6bef8c5a`。
- kit：`kit.diff`（253 行，**+224 / −2**，3 hunks）。
- 纪律：零主仓 tracked/untracked 改动（施工全程只写 `/tmp` 与快照目录；收工 `git status --porcelain`
  仅见**他车道**的 `M lean/Kepler/Text/LocalAuto6.lean`，与本车道无关，`LocalAuto34.lean` 干净）；
  只用 standalone `nice -n 19 lake env lean`（自有并发 1）；零 `lake build` / `auto_gate.sh` /
  官方地图仪器；**零新 sorry、零 sorry 搬移、零陈述修正**；import 只**新增** 1 行。

## 0. 一句话结论

**`TAUSTAR × 2` 全闭**：`TAUSTAR_V3_DEFOR_p34` 与 `TAUSTAR_V3_DEFOR_TWO_CASES_p34` 两件证明落地，
`#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`；LA34 own-sorry **3 → 1**
（余 `IMJXPHR_p34`）。新增 import 恰 1 条 `Kepler.Text.LocalAuto35`（无环，DAG + 实编译双证）。

## 1. 闭件表

| # | 件（LA34） | HOL 锚 | 证明一句 | axioms |
|---:|---|---|---|---|
| 1 | `TAUSTAR_V3_DEFOR_p34`（Work.lean:5938） | IMJXPHR.hl:6140（本体 6140–6298；statement 6119） | 与 #2 共用 `w12_taustar_core_p34`：取 `e = min(min eA eR) e1 / 2`；`INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` 给内角逐点恒定 `eA`，`RHO_FUN_DEFORMATION_V3_DEFOR_p34` 给 `v2` 处 `rhoFun∘norm` 收缩 `eR`；把 `tauFun` 用 `SUM_AZIM_EQ_ANGLE_LE4_p35` 换成 `i<k` 顶点和，`Finset.sum_range_succ'` 拆出 `i=0` 项（严格变小：`rho' < rho` 且 `0 < interiorAngle1`，后者由 `LocalFan → localFan_p2` 桥 + `INTERIOR_ANGLE1_POS`），尾项（`1≤i<k`）逐项相等（变形不动 `w (i+l%k) ≠ w l` 的点，`w_inj_p34`；角度由 `INTERIOR_ANGLE_SAME` 同一 `eA`）；`CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34` 消去 `ncard`，`DSV_V3_DEFOR_EQ_p34` 消去 `dsv` | 恰标准三 |
| 2 | `TAUSTAR_V3_DEFOR_TWO_CASES_p34`（Work.lean:7865） | IMJXPHR.hl:9527（statement 9504） | 同构，唯一差别是喂 `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34`（`w (l+k-1) = v1` 槽）给同一 core；其余 8 个消费件与 #1 完全相同 | 恰标准三 |

原文（`logs/ax.log`）：
```
'Kepler.Text.TAUSTAR_V3_DEFOR_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TAUSTAR_V3_DEFOR_TWO_CASES_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Kepler.Text.w12_taustar_core_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**共用 core**（Work.lean:5753，`private theorem w12_taustar_core_p34`）：把两件 HOL 证明中
“`e2` 取小 + `taustar` 展开 + `tau_fun` 逐项比较”的公共段抽成一个定理，参数是
`hang : ∃ eA>0, ∀ t∈(0,eA) ∀ i, interiorAngle1(deformed)^i = interiorAngle1(original)^i`
（由两个 `INTERIOR_ANGLE_SAME_*` 分别供给）。两件的陈述与 HOL 的 ε 选择完全一致，未做语义简化。
与 w11 的 DELIVERY §4 估计一致：机械层（taustar 展开 / Finset 重排 / `REAL_LT_RMUL`↔`mul_lt_mul_of_pos_right`）
全部按预期落地；两件合计新增 **~210 行**（core ~180 + 两个入口各 ~14）。

**关键坑（供后续车道）**：`INTERIOR_ANGLE_SAME_*_p34` 的结论里基点是 `w (l % k)`（**`k`**，不是
`s.k`）；本件 `SUM_AZIM_EQ_ANGLE_LE4_p35` 的和式里是 `w (l % s.k)`。两者只在 `hkk : s.k = k` 下相等，
**不可 defeq 互通**；直接让 Lean 统一会在 `whnf` 上烧满 5M heartbeats 超时。core 内用
`hlmod : l % s.k = l % k` 在需要处显式改写（`hAng0`/`hAngj`/`hposk`），一次性解决。

## 2. import 决策与无环论证

**决策：直接 `import Kepler.Text.LocalAuto35`**（紧跟 `import Kepler.Text.LocalAuto23` 之后，+1 行）。
w11 交班的先验在本轮成立：`LocalAuto35.olean` 存在（66,191,144 B，04:09 重建）。

- 本车道实际消费的 LA35 件**只有 1 条**：`SUM_AZIM_EQ_ANGLE_LE4_p35`（LA35:18316，体 45 行，clean）。
  `VV_SUC_EQ_RHO_NODE_PRIME_p35`（LA35:18295，体 20 行）虽实测标准三，但**未消费**——LA34 自带的
  `private w9_rhoOrbit_p34`（以及 `INTERIOR_ANGLE_SAME_*` 内部）已经提供了同一条 `rhoNode1` 轨道恒等式。
- `#print axioms`（`logs/probe_la35.log`）：
  ```
  'Kepler.Text.VV_SUC_EQ_RHO_NODE_PRIME_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.SUM_AZIM_EQ_ANGLE_LE4_p35' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **无环（双证）**：
  1. import DAG（`logs/dag.log`，`dag.py` 扫全仓 18978 个 .lean）：`Kepler.Text.LocalAuto35` 传递闭包
     **84** 个模块，**不含** `LocalAuto34`；LA34 原闭包 **85**，不含 LA35。⇒ `LA34 → LA35` 不成环。
  2. 真实编译：`Work.lean`（= LA34 源码 + 新 import + 两件证明）`lake env lean` RC=0、0 error
     （`logs/work_r6.log`），即双 import 在真实环境成立。
- `LocalAuto35` 的 import 面仅 `Polytope / LocalAuto1 / LocalAuto3 / LocalAuto4 / LocalAuto23 /
  PackingAuto2 / Mathlib`（`grep '^import'`），无 LA34 / LA28 / LocalConcl 反向边。
- 备选的本地移植（`SUM_AZIM_EQ_ANGLE_LE4_p35` + `vvOrbit/vvInangleEq/setSum_Iio/setSum_FF/sum_shift`
  共 6 件、~200–300 行）**未采用**：import 路线已可编译且 axioms 面干净。

## 3. kit 删除面核对（逐行）

```
base:5747  -  sorry   (TAUSTAR_V3_DEFOR_p34)
base:7659  -  sorry   (TAUSTAR_V3_DEFOR_TWO_CASES_p34)
```
恰 **2 行**，全部为被闭件的 `sorry` 行；**无其他删除**，无过时注释删除。3 个 hunk：
`@87` 加 import（+1）；`@5740` 插 core（+191）并替换 TAUSTAR_V3_DEFOR 的 sorry（−1/+15）；
`@7656` 替换 TWO_CASES 的 sorry（−1/+15）。两件陈述**逐字未动**：
`logs/freeze_check.log` 对两件从 `theorem` 到 `:= by` 做 byte 比对，均 True（58 B / 78 B）；
全文件 `theorem ` 计数 base=123、Work=123。

Work.lean 终态：RC=0、**0 error**、恰 **1** 条 `declaration uses sorry`
（= `IMJXPHR_p34`，定理行 7888 / sorry 行 7890；`logs/work_r6.log`）。
`grep '^\s*sorry\s*$'` 3 → 1，无任何新增。

## 4. IMJXPHR_p34 侦察（只给工单，未施工）

**对象**：`IMJXPHR_p34 (hz : ZLZTHIC_prop_p34) (hm : MHAEYJN_prop_p34) : IMJXPHR_concl_p34`
（Work.lean:7888；HOL 本体 IMJXPHR.hl:9703–11013，约 1310 行；statement 9682）。
结论是两条棱长取等：`s.a l (l+1) = dist (w l) (w (l+1))` 与
`s.a l (l + (k-1)) = dist (w l) (w (l + (k-1)))`。

**HOL 依赖（本轮实测）**：

| HOL 依赖 | Lean 现名 | 位置 | 状态 |
|---|---|---|---|
| `ODXLSTCv2` | `ODXLSTCv2_p28` | LA28:6955 | **SORRY**，且 LA28 **import 本文件** ⇒ 成环，本车道不可消费 |
| `TAUSTAR_V3_DEFOR` | `TAUSTAR_V3_DEFOR_p34` | LA34:5938 | **本轮闭件，标准三** |
| `TAUSTAR_V3_DEFOR_TWO_CASES` | `…_TWO_CASES_p34` | LA34:7865 | **本轮闭件，标准三** |
| `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1(_TWO_CASES)` | `…_p34` / `…_TWO_CASES_p34` | LA34:5195 / 7432 | clean |
| `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION` | `…_p34` | LA34:1127 | clean |
| `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC(_TWO_CASES)` | `…_p34` | LA34:1409 / 5853 | clean |
| `DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM(_TWO_CASES)` | `…_p34` | LA34:2412 / 6245 | clean |
| `UPS_X_POS_SEG` | `UPS_X_POS_SEG_p34` | LA34:1033 | clean |
| `NORM_POS_COLLINEAR` | `NORM_POS_COLLINEAR_p34` | LA34:1183 | clean |
| `CVLF_LF_F` / `LOCAL_FAN_IN_FF_NOT_COLLINEAR` | 同名 | LA5:6740 / LA5:868 | clean |
| `JKQEWGV2` | `JKQEWGV2_p23` | LA23:4759 | clean |
| `VV_INJ` | `VV_INJ_p31`（或 LA34 内 `w_inj_p34`） | LA31:308 | clean；LA31 现可 import（LA35 olean 已存在） |
| `EQ_W_L_IN_BBS` | `EQ_W_L_IN_BBS_p34` | LA34:5750 | clean |
| `EYYPQDW_NORM_V3_V1` | `EYYPQDW_NORM_V3_V1_p17` | LA17:534 | clean |

**结论与工单**：

1. **硬阻塞 = `ODXLSTCv2`**（HOL NUXCOEA.hl:7723 / ODXLSTC.hl:1695 的 `False` 形 no-go）。
   Lean 唯一副本 `LocalAuto28.ODXLSTCv2_p28` 仍是 sorry，且 LA28 在 LA34 的**上游**（LA28 → LA34），
   LA34 内不能 import。三条路线：
   a. **在 LA34 之下**（如 LA23/LA35 或新低层模块）把 `ODXLSTCv2` 证 clean，LA34 import 之；
      HOL 本体依赖 `ww_defor` / `TAUSTAR_WW_DEFOR` 栈（LA31/LA35/LA18），自身即一个大车道（估 500+ 行）。
   b. 复刻一份 LA34 本地版 `ODXLSTCv2`（同样要上述 ww_defor 栈；LA31 现已可 import，但 LA31 本身
      108 模块闭包、需复核其 axioms 面）。
   c. 评估 **绕开**：HOL 在 IMJXPHR 开头一次性消费 `ODXLSTCv2`，其作用是把假设栈里
      “diag 上界 / norm≠2 / 对角 a<dist / hJ / ¬Lunar” 收缩成矛盾分支，让主证明只需处理
      “相邻棱取等” 情形；若主证明（10324 起的 TAUSTAR + 变形 BBs 闭包段）逻辑上不消费其结论，
      可用 `CIZMRRH`/`JKQEWGV2` 直接重做分支划分。需一次专门的可行性 pass（估 2–3 次探测）。
2. 主证明段（HOL 10324–11013）：`TAUSTAR×2` 取严格下降的变形时间 + `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1`
   保证凸局部扇，然后把变形序列逐条验证为 `BBs`（scs_a 两个方向 ~500 行 HOL，含 `VV_INJ`、周期重排、
   `EYYPQDW_NORM_V3_V1` 的 `x6` 二次型），最后用 `a ≤ dist` 与取等二分收口。
   估 Lean **400–600 行**（若 ODXLSTCv2 走 (a)/(b) 再叠加子车道）。
3. 注：LA1 的 registry `IMJXPHRv2_concl`（LocalAuto1:2927）也是 sorry；即使本件闭合，
   受 import 方向限制（LA1 ← LA34 反向）也不能在 LA1 内消费，需集成侧统一迁移。

## 5. 预算自报

- 工具调用 ~58 / 上限 120；墙钟 ~75 min（04:29 → 05:14）/ 上限 3 h。
- standalone `lake env lean` 共 **~18** 次（全部 `nice -n 19`，自有并发 1；含重复探测）：
  小 probe 9（probe_la35 ×1、probe_names ×1、probe_names2 ×1、probe_nat ×2、
  probe_timeout ×1、probe_timeout2/3/4 各 ×1）；整文件 Work/Ax 编译 8（base ×1、r1–r6、Ax ×1）。
- **r1–r3 的 5M-heartbeat 超时**根因已定位为 `l % k` vs `l % s.k` 的不可 defeq 统一，
  不是性能问题；修复后整文件编译 **57 s**（`work_r6.log`）。

## 6. 风险 / 诚实边界

1. **kit base 口径**：开工 `f51ed20b`，收工 `e954eb1c`；两次 `git show HEAD:…LocalAuto34.lean`
   与 base 逐字节一致，`kit.diff` 在收工 HEAD 版上重新 `patch -p0` + `cmp` PASS。若主控再动
   LocalAuto34，需重跑 apply-check。
2. **LA35 olean 在飞**：本车道验证依赖 04:09 的 `LocalAuto35.olean`（66 MB）。若 LA35 源再被改动而
   olean 未重建，import 会失败；集成侧应重跑 `logs/work_r6.log` 口径的编译。
3. **新增 import 改变 LA34 闭包**（LA34 → LA35 → 84 模块）。DAG 实测无环；此后任何让 LA35 闭包
   反向 import LA34/LocalConcl/LA28 的改动会立即成环。
4. **证明结构对 HOL 的忠实度**：core 用“逐项比较 + i=0 严格/尾项相等”的算术，与 HOL 的
   `SUM_ADD_SPLIT`（HOL 把 `sum 0..k-1` 拆成 `i=0` 与 `1..k-1`）+ `REAL_LT_RMUL` + `SUM_EQ` 同构；
   没有引入新的语义假设。`hn2`（`¬(2 = ‖w l‖)`）在本证明中未消费（HOL 的该槽只服务
   `WW_DEFOR`/ball-annulus 支，本路线不需要），保留为陈述冻结的一部分。
5. **`hpos` 的词汇桥**：`INTERIOR_ANGLE1_POS` 在 LA5 的 `localFan_p2` 词汇下；本件用
   `BBS_IMP_CONVEX_LOCAL_FAN_p34 → LocalFan → (w10_hedge + hno_of_no_isolated) →
   localFan_p2` 桥接（与 w11 CONVEX 件同一 recipe），`interiorAngle1_p2` 与 `interiorAngle1`
   为 rfl 级 defeq。若日后合并 p2/p3 词汇，此处可简化。
6. **公理面是 standalone kernel `#print axioms`**，不是 `lake build`；本车道不对 e2e / K_REACH /
   ORPHANS 承诺。

## 7. 产物清单

```
~/c17_backup/lane_snapshots/la34-taUSTAR-w12/
├── DELIVERY.md          （本文件）
├── Evidence.md          （证据与命令）
├── Work.lean            （闭件后的整文件；7892 行；1 sorry = IMJXPHR）
├── kit.diff             （253 行，+224/−2，3 hunks）
└── logs/
    ├── probe_la35.log   （_p35 两件 axioms + #check）
    ├── dag.log          （LA35/LA34 闭包，无环）
    ├── base_compile.log （base 59 s，RC=0，3 sorry）
    ├── work_r1..r6.log  （6 轮整文件编译；r6 RC=0、1 sorry）
    ├── final_work.log   （对交付快照 Work.lean 的收工复验：RC=0、0 error、1 sorry）
    ├── ax.log           （标准三）
    ├── freeze_check.log （陈述逐字冻结）
    └── apply_check.log  （APPLY_CMP_OK at HEAD e954eb1c）
```
