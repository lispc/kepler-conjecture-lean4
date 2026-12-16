# DELIVERY — 车道 `la28-nuxcoea-w1`（NUXCOEA 的 =2 半边 + NUXCOEAv2）

- 日期：2026-11-05 · 工作区：`/tmp/la28-nuxcoea-w1/` · 产物：`~/c17_backup/lane_snapshots/la28-nuxcoea-w1/`
- 基线：`b6063c90`（工单给定）；开工/收工主仓 `lean/Kepler/Text/LocalAuto28.lean`
  sha256 = `908e30b42fc8e5be33cbfb4b2656ff56a95f69afc562395be295b7655919c7ff`（= `git show b6063c90:…`
  = `git show 38d1d5b5:…`，两条 HEAD 上同一份）。飞行中他道把 HEAD 推到 `38d1d5b5`，**未触碰 LA28**。
- 纪律：只在 `/tmp/la28-nuxcoea-w1/Work.lean` 编辑；主仓 tracked 零改动（`git status --porcelain` 空）。
  全程只用 standalone `nice -n 19 lake env lean`；零 `lake build` / `auto_gate.sh` / 官方地图仪器。
  零 `axiom`/`admit`/`native_decide`/新 `sorry`；零陈述改动（§5 机器 `cmp`）。

## 0. 一句话结论

**两件全闭**：`NUXCOEA_p28`（=2 半边真证：两支 826 行 + 4 条助手 + 8 行总装；diff hunk +829）与 `NUXCOEAv2_p28`（2 行）。
LA28 own-sorry **4 → 2**（两个口径见 §3），剩下的恰好是两条冻结 KNOWN MIS-PORT。
`#print axioms` 两件均为 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。

**LA28 可宣布「除 2 条冻结外全清」**：`grep -E '^\s+sorry\s*$'` 在 Work.lean 只剩 `2901`、`5800`
（`V3_DEFOR_EQ_IN_FF_SUB_MK_p28` / `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`），
两件陈述与基线逐字相同（§5），`#print axioms` 仍含 `sorryAx`（§2）。

## 1. 逐件结果

行号为 `Work.lean`（= 打完 patch 后的 `LocalAuto28.lean`，8053 行）。

| # | 件 | 声明行 | 证明行 | 新增行 | 结论 | axioms |
|---|---|---|---|---|---|---|
| 1 | `NUXCOEA_p28` | 8010 | 8026–8033 | +8 / −1 | **CLOSED** | std-3 |
| 2 | `NUXCOEAv2_p28` | 8037 | 8052–8053 | +2 / −1 | **CLOSED** | std-3 |
| — | `private w1minNum_spec` | 7178 | 7179–7182 | +5 | 新助手 | — |
| — | `private w1bbindexMin_le` | 7184 | 7185–7188 | +5 | 新助手 | — |
| — | `private w1_mod_succ` | 7190 | 7190–7192 | +3 | 新助手 | — |
| — | `private w1_mod_succ'` | 7194 | 7194–7195 | +2 | 新助手 | — |
| — | `private w1_nuxcoea_case1`（MK 支） | 7199 | 7219–7592 | +396 | 分件 | — |
| — | `private w1_nuxcoea_case2`（TW 支） | 7596 | 7616–8005 | +412 | 分件 | — |

diffstat：**+839 / −2**（删除面 = 恰好 2 行 `  sorry`，无注释/声明/import 删除）。

### 1.1 `NUXCOEA_p28` 证明骨架

```
by_cases h2 : ‖w l‖ = 2
· rcases hj with hj | hj
  · exact w1_nuxcoea_case1 …            -- j ≡ l+1：MK 支
  · exact w1_nuxcoea_case2 …            -- (j+1) ≡ l：TWO_CASES 支
· exact IMJXPHR_p34 hz hm … (Ne.symm h2) …   -- ≠2 半边（原有）
```

`hz`/`hm` 这次是**真正被消费**（传给 `IMJXPHR_p34`，`ZLZTHIC_prop_p28`/`MHAEYJN_prop_p28`
与 p34 版 `rfl` 同型，w1 已机器验证），因此没有新增 unused-variable 警告。

### 1.2 两支的共同结构（HOL `NUXCOEA.hl:6624–7218` / `7221–7708` 的 Lean 版）

`haj` 先给出**一条边**的等式（纯 mod 折叠，无新证）：

- 支 1（`j % k = (l+1) % k`）：`s.a l (l+1) = dist (w l) (w (l+1))`；
- 支 2（`(j+1) % k = l % k`）：`s.a l (l+k−1) = dist (w l) (w (l+k−1))`
  （`EQ_SUC_K_SUB3_p28` 把 `j` 折到 `l+k−1`，再 `hsym` 对称）。

**另一条边**用 `by_contra` + `v3DeforV5` 形变 + **BBindex 最小性**反证：

1. 取 `v2 = w l`、`v1 = w (l+k−1)`（支 1）或 `w (l+1)`（支 2），`x1/x2/x5`；
2. 五个窗口：`DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28`（**唯一**用到 `‖v2‖ = 2` 的地方）、
   `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1(_TWO_CASES)_p28`（`haj` 边）、
   `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK(_TWO_CASES)_p28`（其余邻居，含 `hdiag2` 的 diag 支）、
   `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK(_TWO_CASES)_p28`（b 上界）、
   `V3_DEFOR_CONVEX_LOCAL_FAN_MK(_TWO_CASES)_p28`（凸性，w2 已闭）；
   **支 2 额外**一个 `EXISTS_SMALL_LE_CONST_ADD_p28` 窗口（负设边 `l+1` 是固定邻居边，
   AA 的 `hi` 排除 `i ≡ l`，必须单独用连续性保号）；
3. `e1 = min(五个窗口)/2` 上真证 `BBsV39 s (fun i => v3DeforV5 …)`：
   四条 `BBs` 子句逐条装配（annulus / periodic / a-b 界 4-case / `ConvexLocalFan`）；
4. `TAUSTAR_V3_DEFOR_MK(_TWO_CASES)_p28` 给 `taustar` **相等**（不是下降），
   故 `t0` 处形变点仍 ∈ `BBprime`（`hmin`/`hneg` 从 `MMsV39` 取出）；
5. **BBindex 计数**（本波唯一完全新写的组合件）：
   紧边集 `T' ⊂ T`（真子集），`l % k`（支 1）或 `(l+k−1) % k`（支 2）∈ `T ∖ T'`，
   `Set.ncard_lt_ncard` ⇒ `BBindex(deformed) < BBindex(w)`；
   与 `w1bbindexMin_le`（`BBindexMin ≤ 任意 BBprime 的 index`）及
   `hidxmin : BBindexV39 s w = BBindexMinV39 s` 矛盾。
6. 支 2 的 `hB` 由 `haj` 直接给出（`l + (k−1) = l + k − 1` 的 `omega` 换算）。

### 1.3 `NUXCOEAv2_p28`（2 行）

```
exact NUXCOEA_p28 s k w l j ZLZTHIC_p14 MHAEYJN_p37 hk hk3 hs hmw haz hnc haff hj haj
  hbj hdiag1 hdiag2 hJ hlunar
```

与上一波 `probe_nuxcoea_v2_of_nuxcoea` 的机器验证完全一致（`NUXCOEAv2` 型 ⇒ `NUXCOEA` 型）。
现在 `NUXCOEA_p28` 无 `sorryAx`，因此这条一行装配是**真闭**，不再是 PARTIAL。

## 2. 公理面（`#print axioms` 原文，`logs/work_axioms.log`）

```
'Kepler.Text.NUXCOEA_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NUXCOEAv2_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TAUSTAR_V3_DEFOR_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.IMJXPHR_p34' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ZLZTHIC_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MHAEYJN_p37' depends on axioms: [propext, Classical.choice, Quot.sound]
```

仍开（冻结件，本波未动，如实记录）：

```
'Kepler.Text.V3_DEFOR_EQ_IN_FF_SUB_MK_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

聚合核对（整份日志 18 条 `#print axioms`）：

```
16 × [propext, Classical.choice, Quot.sound]
 2 × [propext, sorryAx, Classical.choice, Quot.sound]   ← 恰好两条冻结件
```

## 3. LA28 own-sorry before / after

| 口径 | before（`b6063c90`） | after（`Work.lean`） |
|---|---|---|
| `^\s+sorry\s*$`（own-sorry 行） | **4** | **2** |
| 裸 `grep -c sorry`（含注释/文档串） | **10** | **8** |

after 的 2 条 own-sorry 行：`2901`（`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`，冻结 MIS-PORT）、
`5800`（`V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`，冻结 MIS-PORT）。

整文件编译：**RC=0，0 error，2 条 `declaration uses 'sorry'`**（`logs/work_compile.log`，1100 行）。
警告谱与基线**逐项对照**（归一化多重集 diff）：**唯一差异**是
`declaration uses 'sorry'` 4 → 2；**零新增警告类别、零新增 unused-variable**。

## 4. 冻结件回归确认（两条 KNOWN MIS-PORT）

| 检查 | 结果 |
|---|---|
| 声明行仍在 `2901` / `5800` 处 `sorry` | ✔（`grep -E '^\s+sorry\s*$'` 恰为这两行） |
| 陈述切片与 base 逐字节相同 | ✔ `cmp` IDENTICAL（14 / 14 行，`logs/stmt_*_FROZEN{1,2}.txt`） |
| `#print axioms` 仍含 `sorryAx` | ✔（§2） |
| 本波 patch 未触及这两处 | ✔ 删除面仅 2 行 `  sorry`（属 `NUXCOEA_p28`/`NUXCOEAv2_p28`） |

## 5. 陈述未动（机器 `cmp`）

对 `base_LocalAuto28.lean` 与 `Work.lean` 各切四段「声明头 → `:= by`」，逐字节比较：

```
NUXCOEA:    IDENTICAL (16 lines)
NUXCOEAv2:  IDENTICAL (15 lines)
FROZEN1:    IDENTICAL (14 lines)
FROZEN2:    IDENTICAL (14 lines)
```

## 6. 变更清单（`patch.diff`，相对 `b6063c90`）

只含 `lean/Kepler/Text/LocalAuto28.lean`。diffstat：**+839 / −2**。

```
@@ -7174,7 +7174,836 @@   +829   0    w1 助手 4 条 + case1/case2 两支
@@ -7194,7 +8023,14 @@    +8   -1    NUXCOEA_p28 证明体
@@ -7213,7 +8049,8 @@     +2   -1    NUXCOEAv2_p28 证明体
```

- `git apply --check /tmp/la28-nuxcoea-w1/patch.diff` 在 `b6063c90` 与收工 `38d1d5b5` 上均 **RC=0**。
- 新增行中 `grep -cE '\b(axiom|admit|native_decide|sorry)\b'` = **0**。
- 删除面 = **恰好 2 行 `  sorry`**，无注释/声明/import 删除；**未新增 import**。

## 7. 复现命令

```bash
cd ~/repos/kepler-conjecture-lean4/lean
nice -n 19 lake env lean /tmp/la28-nuxcoea-w1/Work.lean          # RC=0, 2× sorry
nice -n 19 lake env lean /tmp/la28-nuxcoea-w1/Work_axioms.lean   # RC=0 + #print axioms
nice -n 19 lake env lean /tmp/la28-nuxcoea-w1/logs/probe_mk.lean # RC=0（MK 支孪生）
nice -n 19 lake env lean /tmp/la28-nuxcoea-w1/logs/probe_tw.lean # RC=0（TW 支孪生）
```

## 8. 风险 / 诚实边界

1. **`NUXCOEA_p28` 的 =2 半边不是「一行」而是 826 行（两支合计）+ 8 行总装**：`haj` 只白送一条边；另一条边必须走
   `v3DeforV5` 形变 + `BBs` 装配 + `BBindex` 真子集计数。本波按「两支 BBs 装配 + 计数 + 总装」
   分件完成，两支各 ~400 行（含 4-case 的 a/b 界装配）。
2. **两支都用了 `EXISTS_SMALL_LE_CONST_ADD` 的「负设边保号」窗口**：`TAUSTAR_V3_DEFOR_MK*` 给的是
   `taustar` **相等**而非下降，因此不能像 `IMJXPHR` 那样撞 taustar 最小性；唯一可用的终局是
   `BBindex` 严格下降 vs `MMs` 的 `BBindex = BBindexMin`。这正是 HOL `NUXCOEA.hl:6955–7085` 的路线。
3. **`hnorm2` 这次被真正使用**：`DEFORMATION_MK_DEFOR_IN_BALL_ANNULUS_p28` 需要 `‖v2‖ = 2`
   （=2 半边的定义），这也是为什么 =2/≠2 必须在 `NUXCOEA_p28` 顶层分叉。
4. **`BBindex` 最小性的 spec 是本地重建的**：`la1minNum_spec`/`la1bbindexMin_le` 在 LA1 是
   `private`，跨文件不可见；本波加了 2 条 `private` 同构助手（`w1minNum_spec`/`w1bbindexMin_le`），
   零新公理（`#print axioms` 已覆盖到 `NUXCOEA_p28`）。
5. **主仓 HEAD 漂移**：开工 `b6063c90` → 收工 `38d1d5b5`；`LocalAuto28.lean` 全程
   sha256 `908e30b4…` 未变，`patch.diff` 在两个 HEAD 上 `git apply --check` 均 RC=0。
6. **公理面口径**：只承诺 standalone kernel `#print axioms`；不承诺 e2e / K_REACH / ORPHANS。
7. 本波**未跑**任何官方 map / 全库仪器 / `auto_gate.sh` / `lake build`。

## 9. 产物清单

```
~/c17_backup/lane_snapshots/la28-nuxcoea-w1/
├── DELIVERY.md                  （本文件）
├── Evidence.md                  （命令、哈希、行锚、warning 谱、探针清单）
├── patch.diff                   （+839/−2，仅 LocalAuto28.lean；apply --check RC=0）
├── Work.lean                    （工作副本，8053 行，2 条 own-sorry）
├── Work_axioms.lean             （Work + #print axioms/#check 尾巴）
├── base_LocalAuto28.lean        （sha256 908e30b4…，= b6063c90 版）
└── logs/
    ├── base_compile.log         （基线整文件 RC=0，4 条 sorry）
    ├── work_compile.log         （Work 整文件 RC=0，2 条 sorry）
    ├── work_axioms.log          （整文件 RC=0 + 18 条 axioms + 4 条 #check）
    ├── probe_mk.lean/.log       （MK 支孪生，RC=0）
    ├── probe_tw.lean/.log       （TW 支孪生，RC=0）
    └── stmt_{base_LocalAuto28,Work}_{NUXCOEA,NUXCOEAv2,FROZEN1,FROZEN2}.txt
```
