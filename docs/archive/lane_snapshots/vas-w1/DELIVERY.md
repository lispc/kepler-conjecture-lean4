# vas-w1 交付 — VASYYAU wave 1（TUAPYYU 链）

- 车道：`vas-w1`；主仓 HEAD `6bad5c20`；工作目录 `/tmp/vas-w1/`；交付 `$S=~/c17_backup/lane_snapshots/vas-w1/`
- 目标：`LocalAuto1.lean:4882` `TUAPYYU_concl := sorry`（HOL appendix.hl:1465 / VASYYAU.hl:524-535, 640-651）
- **一句话结论：冻结目标（LA1 无条件陈述）不可闭，有两条独立理由（陈述比 HOL 强 + LA1 架构在链底）；但把 TUAPYYU 链上三个真实环节证成（干净），交付新 kit 文件 `lean/Kepler/Text/VasTuaKit.lean`（149 行，3 件，`#print axioms` 全标准三）。**

## 0. 本波真正买到的东西

1. **`TUAPYYU1`（HOL 104 行）真证**：`TUAPYYU1_vaskit : NEHXMWH1_concl_p25 → NEHXMWH_concl_p25 → TUAPYYU_concl_p25`。这是 TUAPYYU 的核心 implication，全部前置在 HEAD 已干净。
2. **`WGDHPPI`（11 行）真证**：`WGDHPPI_vaskit`，用已证 `GSXRFWM_p33` + `AURSIPD_p18`（不再走 LA1 的 HOLD(b) re-export）。
3. **`SCS_STR_CASES_4`（71 行）真证**：`SCS_STR_CASES_4_vaskit`，把 LA25 版本里经 `WGDHPPI_p25` 的 vet 换成本波干净件。
4. **依赖表**（§2）：TUAPYYU 的真实依赖面 = 3 个可闭小件 + 2 个 JOTSWIX 巨件（508/525 行），外加两个结构性裁定（§3/§4）。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `$S/patch.diff` | 新增 `lean/Kepler/Text/VasTuaKit.lean`（149 行，1 file changed, 149 insertions），对 HEAD `git apply --check` **PASS**（RC=0） |
| `$S/VasTuaKit.lean` | 同上文件全文（便于复核；与 patch 的 blob `c1122c11…` 一致） |
| `$S/DELIVERY.md` / `$S/Evidence.md` | 本文件 / 探针与命令原文 |
| `$S/logs/` | 4 次探针 + kit 岛编日志；探针源码（ProbeA/B、KitProbe/KitProbe2） |

## 2. 依赖表（TUAPYYU 的真实依赖面）

| 环节 | HOL 位置（行数） | Lean 对应 @HEAD | HEAD 状态（探针） | 本波 |
|---|---|---|---|---|
| `TUAPYYU`（目标） | VASYYAU.hl:524-535 concl（12）+ :640-651 proof（12） | `LocalAuto1.lean:4882` `TUAPYYU_concl` | `sorryAx` | **不可闭（§3/§4）** |
| `TUAPYYU1` | VASYYAU.hl:536-639（**104**） | `LocalAuto25.lean:2244` `TUAPYYU1_p25` | `sorryAx`（LA25 NEEDS 注释：内角→azim 套件 + 两个 JOTSWIX 插件） | **kit 真证** `TUAPYYU1_vaskit` |
| `WGDHPPI` | VASYYAU.hl:100-110（**11**） | `LocalAuto1.lean:4857` `WGDHPPI_concl`；`LocalAuto25.lean:1796` `WGDHPPI_p25`（re-export） | 两者均 `sorryAx` | **kit 真证** `WGDHPPI_vaskit` |
| `SCS_STR_CASES_4` | VASYYAU.hl:427-497（**71**） | `LocalAuto25.lean:2170` `SCS_STR_CASES_4_p25` | 有真证明体，但因消费 `WGDHPPI_p25` 而带 `sorryAx` | **kit 真证** `SCS_STR_CASES_4_vaskit`（去污版） |
| `NEHXMWH` | JOTSWIX.hl:1171-1678（**508**） | `LocalAuto23.lean:524` `NEHXMWH_p23`（concl 形同 LA25:2199 `NEHXMWH_concl_p25`） | `sorryAx` | 未动（jotswix 巨件） |
| `BZQNDMN` | JOTSWIX.hl:1679-2203（**525**） | `LocalAuto23.lean:538` `BZQNDMN_p23`（concl 形同 LA25:2206 `NEHXMWH1_concl_p25`） | `sorryAx` | 未动（jotswix 巨件） |

**kit 的其余依赖在 HEAD 全部标准三**（逐条探针原文见 `Evidence.md` §2.2）：
`GSXRFWM_p33`/`GSXRFWM1_p33`/`SCS_B_LE_CSTAB_p33`（LA33）、`AURSIPD_p18`（LA18）、
`MMS_IMP_BBS_p28`、`BB_RHO_NODE_IVS_p26`（LA26）、`BBS_IMP_CONVEX_LOCAL_FAN_p34`（LA34）、
`IN_V_IMP_AZIM_LESS_PI`（LA9）、`w15_clf2`（LA14，公开的 V39→p2 桥）、`periodic_mod_eq_p23`（LA23）、
`NOT_MOD_4_CASES_p25`/`_3`（LA25）、`JKQEWGV2_p23`、`SCS_DIAG_A_LE_DIST_p27`。

## 3. 裁定一：LA1 的 `TUAPYYU_concl` 陈述比 HOL 强（SF 候选）

- `appendix.hl:1465-1471` 的 `TUAPYYU_concl` 是 **无 `main_nonlinear_terminal_v11`** 的显示形：
  `!s v p. is_scs_v39 s /\ ... /\ ~scs_is_str s v p /\ ~scs_is_str s v (p+1) ==> dist = a \/ dist = b`。
  它只是术语绑定（statement bank），HOL 中**没有任何证明**，MIQMCSN 的消费点用的是另一个定理。
- `VASYYAU.hl:524-535` 的同名 `TUAPYYU_concl` 带 `main_nonlinear_terminal_v11 ==> `；
  `VASYYAU.hl:640-651` 的 `let TUAPYYU = prove(TUAPYYU_concl, ...)` 证的是**条件版**，
  且其证明正是 `TUAPYYU1 + Jotswix.NEHXMWH + Jotswix.BZQNDMN`（三者全部条件于 `h`）。
- HOL 侧所有 `MP_TAC TUAPYYU` 的消费点（`MIQMCSN.hl:1953`（EXTREMAL_SCS_4M6 内）、`:2208`、`:2211`、
  `:2721`、`:2736`、`:2742`、`:2745`）都在 `main_nonlinear_terminal_v11 ==> ...` 的证明体内。
- Lean 侧同族五件的陈述已经不一致：`YEBWJNG_concl`（LA1:4870）、`WKZZEEH_concl`（:4895）、
  `PWEIWBZ_concl`（:4908）、`VASYYAU_concl`（:4920）都带 `(h : main_nonlinear_terminal_v11)`，
  只有 `TUAPYYU_concl`（:4882）没有——因为它抄的是 `appendix.hl:1465` 的显示形。
- **SF 建议（本波不动陈述，走 SF 通道）**：把 `LocalAuto1.TUAPYYU_concl` 改为
  `theorem TUAPYYU_concl (h : main_nonlinear_terminal_v11) : ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), ...`
  与四个兄弟一致；同时把 `LocalAuto25.TUAPYYU_concl_p25` 的 docstring 由「VASYYAU.hl:498-640 block」
  对齐到 `VASYYAU.hl:524`。**理由**：无条件形无任何 HOL 证明，且会让 LA1 的 twin 永远无法在
  不引入 `nliMainNonlinearTerminalV11`（Assembly:1910 仍是 `sorry`）的前提下闭合。

## 4. 裁定二：LA1 本体不可放证明体（架构）

- `LocalAuto1.lean` 的 import 闭包只有 `Geom.{Aff,Coplanar,LuneVolume}`、`Text.{Fan,PackingAuto2,PackingAuto18,SphereKit,Statement}`、Mathlib（:69-77）。
- 本链所需 kit 全部在 LA1 **下游**：LA9（`IN_V_IMP_AZIM_LESS_PI`）、LA14（`w15_clf2`）、LA18（`AURSIPD`）、
  LA23（`NEHXMWH`/`BZQNDMN`/`periodic_mod_eq`）、LA25（`TUAPYYU1`/`SCS_STR_CASES_4`）、LA26、LA33、LA34。
- 因此「把证明体放 LA1 本体」必然触发 import 方向反转（LA1 → 下游），等于重排整座 Text 塔；
  这不是 lane patch，且与「零新 import」硬规则冲突。LA25 自己的文件头也写明同一结论：
  *"LA25 imports LA1, so the LA1 twin cannot cite any of this kit — the arrow direction blocks an LA1-side assembly"*。
- **可行出口**（下波/编排者裁定）：
  (a) LA1 twin 保留为文档化 HOLD，证明放在下游 kit（本波做法）；
  (b) 新文件 import LA1+kit，在 LocalConcl 风格下暴露 `TUAPYYU_discharged`（替换现在 LA25 的
      `fun _ => TUAPYYU_concl` 循环）；
  (c) 若坚持 LA1 本体消 `sorry`，只能把依赖链整体上移进 LA1 闭包——不建议。

## 5. 剩余缺口（精确）与下波工单

**条件版 TUAPYYU 的缺口 = 两个 JOTSWIX 巨件**（本波已把其余全部打通）：
- `NEHXMWH_p23`（LA23:521-534；HOL JOTSWIX.hl:1171-1678，508 行）：`BBprime2`/`unadorned_MMs` 下降 +
  局部扇 + tau/taum 套件 + 终端 registry `5541487347`；
- `BZQNDMN_p23`（LA23:536-548；HOL JOTSWIX.hl:1679-2203，525 行）：同一套件（`p+3` 变体）。
- 注意 LA23 的 `TAUM_EXTREMAL_p23` / `taum_attains_inf_p23` 也仍是 `sorryAx`（探针原文见 Evidence §2.1），
  它们是 JOTSWIX 前序，需一并侦察。
- 二者落地后，条件版 TUAPYYU 就是两行（已验证 `TUAPYYU1_vaskit` 的参数顺序与之 defeq 匹配）：
  `TUAPYYU1_vaskit BZQNDMN_p23 NEHXMWH_p23 h s v p his hb hk hv hdiag hval hstr1 hstr2`
  （`NEHXMWH1_concl_p25` = `p+3` 排除 = BZQNDMN；`NEHXMWH_concl_p25` = `p+2` 排除 = NEHXMWH）。

**PWEIWBZ（本波明确不动）**：HOL :1126-2366（约 1240 行），其证明第一步就 `MP_TAC YEBWJNG`
（LA1:4870 仍是 `sorry`）并消费 TUAPYYU/TUAPYYU_IMP_CASES；在 TUAPYYU 条件版未闭前没有可独立成立的前段。
`TUAPYYU_IMP_CASES_p25`（LA25，本地有真证明）经 `TUAPYYU_p25` 带 `sorryAx`，下波应随 TUAPYYU 一起放行。

**下波顺序**：
1. 侦察 JOTSWIX 前序（`TAUM_EXTREMAL`/`taum_attains_inf`/`unadorned_MMs`/registry `5541487347` 的 Lean 状态）；
2. 攻 `NEHXMWH`（508 行，先做 `p+2` 变体）→ `BZQNDMN`（525 行）；
3. 两件落地后接条件版 TUAPYYU（2 行）+ 把 LA25 的 `TUAPYYU_p25`/`TUAPYYU1_p25` 从 re-export/sorry 换成真证
   （若给 LA25 加 LA33/LA18/LA26/LA34/LA14 的 import 不可接受，就走 §4(b) 的 `_discharged` 出口）；
4. 再开 PWEIWBZ 三拆批（:1126-2366 / 3 ≈ 410 行/批），但先解 YEBWJNG。

## 6. 验收证据（摘要；原文见 Evidence.md）

- kit 岛编：`nice -n 19 lake env lean /tmp/vas-w1/VasTuaKit.lean` → **RC=0，0 error，0 warning**（3.75 s / 5.67 GB peak）。
- 三件 `#print axioms`（逐字）：
  - `'Kepler.Text.WGDHPPI_vaskit' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Kepler.Text.SCS_STR_CASES_4_vaskit' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Kepler.Text.TUAPYYU1_vaskit' depends on axioms: [propext, Classical.choice, Quot.sound]`
- 冻结目标 `'Kepler.Text.TUAPYYU_concl' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`（未动）。
- `patch.diff`：`git apply --check` RC=0；`--stat` = `1 file changed, 149 insertions(+)`。
- 主仓：本波**零改动**（未改任何 tracked 文件、未留未跟踪文件）。过程中工作区曾短暂出现 3 个**外部**
  dirty tracked 文件（`docs/trust-base.md`、`docs/trust-base.tsv`、`scripts/trust_manifest.py`，mtime 01:45–01:47），
  非本波产物、未触碰；最终检查时 `git status --porcelain` 已回到 **0 行**。

## 7. 预算自报

- 工具调用约 95 次（预算 ≤180）；墙钟约 110 min（预算 ≤4h）。
- 岛编 7 次（严格单进程串行）：ProbeA、ProbeB、kit×3（含最终计时）、KitProbe、KitProbe2；全部 RC=0。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；未新增 `axiom`/`sorry`/`admit`/`native_decide`；
  kit 内无禁词（`grep -n "sorry\|axiom\|admit\|native_decide"` 零命中）。
- 纯新增 diff（零删除）⇒ 闸 rule 5 可走 NOTES-LANE 豁免；新文件需 `git add -N` 后再跑闸。
