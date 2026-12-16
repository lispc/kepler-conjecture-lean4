# DELIVERY — 车道 `la28-registry-w1`（LA28 registry 塔收割 / 止损）

- 日期：2026-11-05 · 工作区：`/tmp/la28-registry-w1/` · 产物：`~/c17_backup/lane_snapshots/la28-registry-w1/`
- 基线：工单写 `da88b3ca`；**实际开工 HEAD `2effe8ad`**（`da88b3ca` 之上只有 `docs/priority-queue.md` 对表提交）。
  飞行中他道落库 `39806dcc`（PA22）+ `59a85e2f`（LA37 B14 私有地基，+118/−0，两目标仍 OPEN）+ 对表 `48144ea3`；
  **收工 HEAD `48144ea3`**。全程 `LocalAuto28.lean` 无人改动（HEAD 版 sha256 = 本车道 base）。
- 收工复核：`git show 48144ea3:lean/Kepler/Text/LocalAuto28.lean` sha256 =
  `4fca3b9602581737a90f0ad8a006dbdd1053c6671937d6471997641694e1ec0c` = `base_LocalAuto28.lean` = `Work.lean`；
  主仓 `git status --porcelain` = **空**。`kit.diff` = **0 字节**（空 diff），`git apply --check` 平凡通过。
- 纪律：只用 standalone `nice -n 19 lake env lean`（自有并发 1）；零 `lake build` / `auto_gate.sh` /
  官方地图仪器；零新 sorry、零 sorry 搬移、零陈述改动；主仓零 tracked/untracked 改动。

## 0. 一句话结论

**本轮 0 件闭合，LA28 own-sorry 8 → 8（止损，零代码改动）**。原因不是接线问题，而是**唯一的墙是 LA37
的 `MHAEYJN` 真证**（`MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_p37`，LA37:4387/4425，两处 `sorry`，
`#print axioms` 均含 `sorryAx`）。本轮把 LA28 剩余 8 条的依赖面全部机器化核实并压到最小：

- `ZLZTHIC` 侧**已完全就位**：LA14 `ZLZTHIC_p14` 恰是 LA28/LA34 的合取窗形状（`rfl` 级 defeq），
  且经 LA28 既有 import 闭包（LA28→LA34→LA18→LA27→LA14）**已可见，零新增 import**；公理面恰标准三。
- `IMJXPHRv2_p28` / `ODXLSTCv2_p28` / `NUXCOEAv2_p28` 三条 premise-free 件在**给定 `MHAEYJN_prop_p28`
  作为假设**时均为**一行**（已用探针 RC=0 机器验证；`‖w l‖ ≠ 2` 的 `Ne.symm` 小坑确认）。
  即：LA37 MHAEYJN 一落库，这三条各一行即闭。
- `NUXCOEA_p28` 是 8 条里**唯一 parametric** 的（`hz`/`hm` 为假设），但**不是一行装配**：≠2 半边是
  IMJXPHR 一行；=2 半边要 `v3_defor_v5` 形变 + `V3_DEFOR_CONVEX_LOCAL_FAN_MK(_TWO_CASES)` 的
  **parametric 版**（文件内没有，冻结件 premise-free 且 sorry）+ BBs 逐项装配 + `BBindexV39` 真子集计数
  反证 `MMs` 的 BBindex 最小性（HOL `NUXCOEA.hl:6624–7714`，约 1090 行）。Lean 侧估 **900–1100 行**，
  超出本车道 3h/120 调用预算，按工单「2 次实质尝试」纪律止损（未动 Work）。
- 两条 KNOWN MIS-PORT 维持 w8 冻结判定（陈述不可证，不动）。
- import 环检查（静态闭包实测）：LA31 闭包 92 模块**不含** LA28/LA34；桥闭包 93 模块**不含** LA28/LA34；
  LA14 闭包 78 模块**不含** LA28/LA34 → 若下一波需要，`import Kepler.Text.OdxlstcBridge` 与
  `import Kepler.Text.LocalAuto14` 对 LA28 均**无环**（本轮未加）。

## 1. 机器验证的「一行距离」（探针 RC=0）

探针：`logs/probe_registry.lean`（RC=0，`logs/probe_registry.log`）。以下全部通过：

```lean
-- 形状/defeq（rfl）
example : ZLZTHIC_prop_p28 = ZLZTHIC_prop_p34 := rfl
example : MHAEYJN_prop_p28 = MHAEYJN_prop_p34 := rfl
example : v3DeforV4_p28 = v3DeforV4_p34 := rfl
-- LA14 的闭件恰是 p28/p34 的形状（无桥、无转换）
example : ZLZTHIC_prop_p28 := ZLZTHIC_p14
example : ZLZTHIC_prop_p34 := ZLZTHIC_p14
```

**`IMJXPHRv2_p28`（一行，缺 `hm`）**——`probe_imjxphr_of_mhaeyjn`（RC=0）：

```lean
exact IMJXPHR_p34 ZLZTHIC_p14 hm s k w l hk hs hmw haz hk3 hnc haff hdiag1
  (Ne.symm hnorm) hdiag2 hJ hlunar
```

**`ODXLSTCv2_p28`（一行，缺 `hm`；需加桥 import）**——`probe_odxlstc_of_mhaeyjn`（RC=0）：

```lean
exact w13_ODXLSTCv2_parametric_from_p31 ODXLSTCv2_p31 ZLZTHIC_p14 hm
  s k w l hs hmw hk hk3 hdiag1 hnorm hlt hJ hlunar
```

**`NUXCOEAv2_p28`（m1a「单一前置」：一行，缺 `hz`+`hm`）**——`probe_nuxcoea_v2_of_nuxcoea`（RC=0）：

```lean
exact NUXCOEA_p28 s k w l j hz hm hk hk3 hs hmw haz hnc haff hj haj hbj
  hdiag1 hdiag2 hJ hlunar
```

三者的 `hm` 一旦由 LA37 `MHAEYJN_p37` 提供即可直接代入（`MHAEYJN_prop_p37` 与 `MHAEYJN_prop_p28`
经 `rfl` 实测同一定义体：`example : MHAEYJN_prop_p37 = MHAEYJN_prop_p28 := rfl`）。

**`NUXCOEA_p28` 的可做半边（探针 RC=0，`logs/probe_nuxcoea_gap.lean`）**：

- `probe_nuxcoea_ne_two`：在 `‖w l‖ ≠ 2` 下，`NUXCOEA` 的合取结论 = `IMJXPHR_p34` 一行；
- `probe_a_eq_succ_of_haj`：若 `j % k = (l+1) % k`，则 `s.a l (l+1) = dist …` **由 `haj` 直接可得**
  （`CHANGE_W_IN_BBS_MOD_IS_SCS_p28` + `CHANGE_A_SCS_MODR_p28` + `a` 对称性 + `dist_comm`）；
- `probe_a_eq_pred_of_haj`：若 `(j+1) % k = l % k`，则 `s.a l (l+k−1) = dist …` **由 `haj` 直接可得**。

因此 `NUXCOEA_p28` 的 =2 半边**每条支只剩一条边**需要形变反证（不是两条）——但那条边的反证仍是 §3 的
MK + BBs + BBindex 全链。

## 2. 逐件状态（8 条 own-sorry）

| # | 件（行） | 形态 | 状态 | 缺口 / 一行化路径 |
|---|---|---|---|---|
| 1 | `V3_DEFOR_EQ_IN_FF_SUB_MK_p28` (:2886, sorry :2900) | premise-free | **冻结 mis-port** | 陈述用入边 `epPair` 在不动点 `w(l+k−1)`，真值应为 `w(l+k−2)`（w8 判定，维持） |
| 2 | `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28` (:5637, sorry :5651) | premise-free | **冻结 mis-port** | HOL 用出边 `rhoNode1`，port 用入边；逐字不可证（w8 判定，维持） |
| 3 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28` (:4170, sorry :4196) | premise-free | **阻塞 MHAEYJN** | HOL `NUXCOEA.hl:3091–3270`（180 行）是 `mk_imp(ZLZTHIC, mk_imp(MHAEYJN, _))`；`hz` 已备，`hm` 缺。落库后按 LA34 `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34`（:5215，320 行，std-3）同构移植（v4→v5；V1 的 `hn2` 只在 `DEFORMATION_LUNAR_AFFINE_HULL_V1_p34` 用一次，MK 侧换成无范数前提的 `DEFORMATION_LUNAR_AFFINE_HULL_MK_p28`（:4045），故 MK 证明不需要 `hnorm2`） |
| 4 | `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28` (:6653, sorry :6679) | premise-free | **阻塞 MHAEYJN** | 同上，TW 镜像（HOL `:6046–…`；LA34 `..._V1_TWO_CASES_p34` :7640 std-3 可作模板） |
| 5 | `NUXCOEA_p28` (:6897, sorry :6913) | **parametric**（`hz`/`hm`） | **可推进但非一行** | ≠2：`IMJXPHR_p34` 一行；=2：见 §3（估 900–1100 行）。本轮止损 |
| 6 | `NUXCOEAv2_p28` (:6917, sorry :6932) | premise-free | **阻塞 MHAEYJN** | 一行 `NUXCOEA_p28 … ZLZTHIC_p14 hm …`（探针 RC=0） |
| 7 | `IMJXPHRv2_p28` (:6936, sorry :6951) | premise-free | **阻塞 MHAEYJN** | 一行 `IMJXPHR_p34 ZLZTHIC_p14 hm … (Ne.symm hnorm) …`（探针 RC=0） |
| 8 | `ODXLSTCv2_p28` (:6955, sorry :6965) | premise-free | **阻塞 MHAEYJN** | 一行桥装配（探针 RC=0）；需 `import Kepler.Text.OdxlstcBridge`（无环，§4） |

阻塞面精确到 LA37 两处（收工 HEAD `48144ea3`）：

```
lean/Kepler/Text/LocalAuto37.lean:4387  theorem MHAEYJN_CONVEX_LOCAL_FAN_p37 …   sorry :4398
lean/Kepler/Text/LocalAuto37.lean:4425  theorem MHAEYJN_p37 : MHAEYJN_prop_p37  sorry :4426
```

`#print axioms`（`logs/probe_blockers.log` 原文）：
`MHAEYJN_CONVEX_LOCAL_FAN_p37` / `MHAEYJN_p37` = `[propext, sorryAx, choice, Quot.sound]`。
8 条 LA28 目标同样全含 `sorryAx`（原文见 `Evidence.md` §5）。

## 3. `NUXCOEA_p28` 为什么不是一行（止损依据）

HOL 证明 `NUXCOEA.hl:6469–7714` 的结构（按 `hj` 两个析取 × `2 = ‖w l‖` 分支）：

1. **≠2 半边**：`MP_TAC IMJXPHR` + `NORM_LE_2_IN_MMS` → 直接得到两个等式。Lean 侧即
   `IMJXPHR_p34` 一行（已验证形状）。
2. **=2 半边**（HOL `6624–7218` MK 支 / `7221–7708` TW 支）：`hj` 给出**一条**边的 a-等式
   （`haj` + `Periodic2 s.a` + `w` 周期，一行可得）；**另一条**边必须用 `v3_defor_v5` 形变反证：
   - 凸性窗：`V3_DEFOR_CONVEX_LOCAL_FAN_MK(_TWO_CASES)`（`NUXCOEA.hl:3091/6046`）。LA28 的冻结件
     premise-free（`hnorm2 : ‖v2‖ = 2`）且 **sorry**，不能消费；parametric 版文件内**不存在**。
     必须在 LA28 内新证（HOL 180 行；参照 LA34 `V1_p34` 320 行 Lean，v4→v5 换形变）。
   - BBs 装配：`BBsV39` 含 `ConvexLocalFan` 支（LocalAuto1:416），所以凸性窗是硬前置；
     其余距离/球壳/azim/IAS/CARD/DSV 项可由 LA28 已证 MK 族引理逐项拼（LA34 IMJXPHR 两支
     ~485 行可作模板）。
   - 终局：`TAUSTAR_V3_DEFOR_MK(_TWO_CASES)_p28`（已证）给 `taustar` **相等**（不是严格下降），
     因此不能像 IMJXPHR 那样撞 taustar 最小性；HOL 走 `BBindex_v39` 的 `CARD_PSUBSET`
     真子集计数（紧边集收缩）反证 `MMs` 的 `BBindex = BBindex_min`（`NUXCOEA.hl:6955–7085`）。
     这是 Lean 侧完全新写的组合计数，两支各 ~80–100 行。
3. 合计新增：parametric MK + MK_TW ≈ 2×300 行，两支 BBs 装配 ≈ 2×200 行，BBindex ≈ 2×90 行，
   加收尾 ≈ **900–1100 行**。按车道 3h/120 调用预算与「每件 ≤2 次实质尝试」纪律，本轮**未动笔**，
   如实止损；下一波（LA37 MHAEYJN 落库后）可先闭 §2 的三条一行件，再单开 `la28-nuxcoea` 车道。

## 4. import 环检查（静态闭包实测）

脚本：`Evidence.md` §3（遍历 `Kepler/**/*.lean` 的 `^import Kepler.` 边，BFS 传递闭包）。

| 模块 | 闭包模块数 | 含 LA28 | 含 LA34 | 含 LA31 | 含 LA14 | 含桥 |
|---|---|---|---|---|---|---|
| `LocalAuto28` | 93 | ✔ | ✔ | ✘ | ✔（LA28→LA34→LA18→LA27→LA14） | ✘ |
| `LocalAuto34` | 92 | ✘ | ✔ | ✘ | ✔ | ✘ |
| `LocalAuto14` | 78 | ✘ | ✘ | ✘ | ✔ | ✘ |
| `LocalAuto31` | 92 | ✘ | ✘ | ✔ | ✔ | ✘ |
| `OdxlstcBridge` | 93 | ✘ | ✘ | ✔ | ✔ | ✔ |

结论：
- `LA28 + import Kepler.Text.OdxlstcBridge` **无环**（桥→LA31→…，闭包不含 LA28/LA34）。
- `LA28 + import Kepler.Text.LocalAuto14` **无环**（LA14 闭包 78，不含 LA28/LA34）；且实测
  `ZLZTHIC_p14` 经现有闭包已可见（探针 `probe_blockers` 只 `import Kepler.Text.LocalAuto28` 即通过），
  **该 import 非必需**。
- 本轮**未新增任何 import**（零 diff）；以上仅为下一波预核。

## 5. kit / apply-check

- `Work.lean` = `base_LocalAuto28.lean` = 收工 HEAD 的 `LocalAuto28.lean`（sha256 `4fca3b96…`，
  6967 行，8 条 own-sorry），**逐字节相同**；`kit.diff` **0 字节**。
- `git apply --check --allow-empty kit.diff` 在 `48144ea3`（亦在 `da88b3ca`/`2effe8ad`）上 **RC=0**；
  裸 `git apply --check` 对 0 字节输入返回 `error: No valid patches in input (allow with "--allow-empty")`（预期）。
- 删除面 = **∅**：未删 sorry、未删/改注释、未改陈述、未改 import。
- 主仓 `git status --porcelain` = 空；无 `.lake` 写入（只读 olean）。

## 6. 预算自报

- 工具调用：约 **65 / 120**；墙钟约 **15 min**（09:17 开工 → 09:30 收工）。
- standalone `lake env lean`：**4 次**（base 整文件 1 次 21 s、探针 3 次各 ~4 s），全部 `nice -n 19`、并发 1。
- 零 `lake build`、零 `auto_gate.sh`、零官方地图仪器。

## 7. 风险 / 诚实边界

1. **零闭件是本轮结论，不是遗漏**：LA28 剩余 8 条中 5 条（3/4/6/7/8）的唯一缺口是 LA37 `MHAEYJN`
   （两处 sorry，实测 `sorryAx`）；2 条是已冻结的 mis-port；1 条（`NUXCOEA_p28`）虽 parametric，
   但 =2 半边是 ~1000 行新证。若评审认为应强行推进 `NUXCOEA`，建议单开车道并预置
   `la28-nuxcoea` 工单（§3 已给拆解）。
2. **`MHAEYJN` 落库后的最短路径**（下一波直接照抄）：
   - `IMJXPHRv2_p28` ← `IMJXPHR_p34 ZLZTHIC_p14 MHAEYJN_p37 …`（`Ne.symm`）；
   - `NUXCOEAv2_p28` ← `NUXCOEA_p28 … ZLZTHIC_p14 MHAEYJN_p37 …`；
   - `ODXLSTCv2_p28` ← 加 `import Kepler.Text.OdxlstcBridge`，一行桥装配；
   - `V3_DEFOR_CONVEX_LOCAL_FAN_MK(_TWO_CASES)_p28` ← 按 HOL 180 行 / LA34 `V1_p34` 模板移植
     （此时 `hm` 可直接传入，无需 premise-free 化）。
3. **`MHAEYJN_prop_p37` 与 `MHAEYJN_prop_p28` 是同一 Prop**（`rfl` 实测），LA37 落库无需转换。
4. **`ZLZTHIC_p14` 的可见性依赖传递 import**（LA28→LA34→LA18→LA27→LA14）。若未来 import 结构
   收紧（例如 LA34 去掉 LA18），需显式补 `import Kepler.Text.LocalAuto14`（无环，已核）。
5. **公理面口径**：只承诺 standalone kernel `#print axioms`；不承诺 e2e / K_REACH / ORPHANS。
6. **HEAD 飞行**：开工 `2effe8ad`（工单写 `da88b3ca`）→ 收工 `48144ea3`；`LocalAuto28` 全程未变，
   base 与收工 HEAD 逐字节相同。
7. **文件头注释过时（未改，留待闭件波）**：`LocalAuto28.lean:32–34` 称
   `NUXCOEA/NUXCOEAv2/IMJXPHRv2/ODXLSTCv2` 四件都是 `mk_imp(ZLZTHIC, mk_imp(MHAEYJN, _))`；
   实际只有 `NUXCOEA_p28` 是 parametric，其余三件 premise-free（§2）。本轮零闭件故不动注释。

## 8. 产物清单

```
~/c17_backup/lane_snapshots/la28-registry-w1/
├── DELIVERY.md                 （本文件）
├── Evidence.md                 （命令、哈希、闭包、axioms 原文、行锚、工单）
├── Work.lean                   （= base = 收工 HEAD 的 LocalAuto28.lean，byte-identical）
├── base_LocalAuto28.lean       （sha256 4fca3b96…）
├── kit.diff                    （0 字节，空 diff）
└── logs/
    ├── base_compile.log        （整文件 RC=0，8 条 sorry 声明，21 s）
    ├── probe_registry.lean     （defeq / 一行装配 / 上游 axioms）
    ├── probe_registry.log      （RC=0）
    ├── probe_blockers.lean     （LA28 闭包内 ZLZTHIC 可见性 / MHAEYJN defeq / 8 条 axioms）
    ├── probe_blockers.log      （RC=0）
    ├── probe_nuxcoea_gap.lean  （≠2 半边 = IMJXPHR 一行；=2 半边 haj 免证一条边）
    └── probe_nuxcoea_gap.log   （RC=0）
```
