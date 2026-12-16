# DELIVERY — ocbicby6t4-w1（OCBICBY 最后两支 6T1 / 4T3）

基线：主仓 `23d95994`（worktree `/tmp/ocbicby6t4-w1`）。单车道、零主仓 tracked 改动、
零 commit/push、零 `lake build`/`auto_gate`/地图仪器。单 lean 并发 ≤1（`nice -n 19`）。

## 0. 判词

- **4T3 全链闭环**（GO → 完成）：数值核 wrapper 银行 5 件 + `taud_x_taum_x` 孪生
  + 装配 + 产品，全部**真证、探针恰标准三**。
  `empty_4T3_p22'` / `OCBICBY_4T3_p22'` 在案 ⇒ **14 支产品齐 13 支**
  （LA22 11 + Close 5T1 + Close 4T3'）。
- **6T1 PARTIAL**：`hnum` 已归约/证掉（经 LA19 `terminal_hex_taum_p19`），
  剩 **两条**精确输入：`ht4nn`（LP 箱）+ `hE`（Euler-`A` 非负）。
  条件件 `empty_6T1_p22_of_ht4nn` / `OCBICBY_6T1_p22_of_ht4nn` 已证、标准三。
- Phase 5（`OCBICBY_p22` 总装配）**未做**：6T1 非无条件，按工单 §Phase 5
  「仅当 14/14」不补 `OCBICBY_p22` 的 `sorry`（删除面 0）。

## 1. 交付内容（Close 单文件纯新增 +1415/−0，21 条新声明）

落点：`lean/Kepler/Text/LocalAuto22Close.lean`（已 import LA22 + LA19；
LA22 不依赖 LA19 ⇒ 无环；**未动 LA22/LA38**，编排者只需闸 Close 单模块）。

### Phase 1 —— `taud_x_taum_x` 孪生

| 件 | 行 | 说明 |
|---|---|---|
| `unit6'` | 366 | HOL `unit6`（nonlin_def.hl:38）= 常量 1 的真体；LA38 的 `unit6P38` 桩原样不动 |
| `taud_x_taud_c` | 371 | HOL `taud_x_taud`：`yOfX taudX = taud`（`0≤y1..y3`） |
| `taud_x_taum_x'` | 382 | HOL terminal.hl:3764；陈述与 LA38:4729 **逐字同**（名字加 `'`） |

路线：`y_i := √x_i` → `OWZLKVY4_p19`（LA19:707，**已证**）+ 两条 `y_of_x` 桥 +
开方盒运输。**零 stub 消费、零 registry 新 id。**

### Phase 2 —— `quad_4680581274` wrapper 银行孪生（4T3 数值核）

| 件 | 行 | HOL 出处 | 与 LA38 同名件的差异 |
|---|---|---|---|
| `cayleyR_conic_c` | 463 | collect_geom.hl `LTCTBAN`=LEMMA50 | 新件（LEMMA50 未移植） |
| `cayleyR_disc_c` | 473 | `GJWYYPS`=LEMMA51 | 新件 |
| `cayleyR_t11_eq_cayleyR` | 482 | — | `LocalAuto1.cayleyR_t11` ≡ `IneqClosureDefs.cayleyR` |
| `abc_of_quadratic_cayleyR_c` | 489 | terminal.hl:3518 | `cayleytrP38`桩→真体 `cayleytr_t11` |
| `quad_cross_diag2_x_bound_c` | 504 | terminal.hl:3551 | 同上 |
| `quad_4680581274_delta_issue'` | 545 | terminal.hl:3639 | `unit6P38`桩→`unit6'`(=1) |
| `quad_4680581274_delta_y_issue'` | 686 | terminal.hl:3712 | **LA38 缺件**（树内首次移植）；`tauqP38`桩→真体 `tauq`、`enclosedP38` 真体 |
| `quad_4680581274_a'` | 794 | terminal.hl:3791 | `unit6P38`→`unit6'` |
| `quad_4680581274_y'` | 925 | terminal.hl:3854 | `tauqP38`→`tauq` |
| `quad_4680581274_derived'` | 1067 | terminal.hl:3886 | `tauqP38`→`tauq` |

关键点：
- **零 stub 消费**：`unit6'`（真体 1）、`tauq`（`IneqClosureDefs:876` 真体）、
  `cayleytr_t11`（LA1:1256 真体）；`taudXP38`/`taumXP38`/`enclosedP38`/
  `quadCrossDiag2XP38`/`cayleyRP38` 均为已落 DEF-FIX 的**真体**（探针验证）。
- **零新 registry id**：只消费既有 6 条 `4680581274 *` + `4559601669` 等。
- x→y 传输（HOL `Optimize.X_OF_Y_TAC` 的人工版）：x=y² 代入 + 逐槽恒等式
  （`deltaY/delta4Y` 的 def、`enclosedP38∘sq = quadCrossDiag2XP38`、
  `taum_taum_x`）。

### Phase 3 —— `empty_4T3` 装配 + 产品

| 件 | 行 | 说明 |
|---|---|---|
| `emptykit_apos_4T3_c` / `emptykit_hinj4_c` / `emptykit_hsep4_c` | 1221/1231/1243 | LA22 同名 `private` 件的**逐字复制**（private 不可跨模块） |
| `quad_box_out_c` | 1256 | `quad_4680581274_derived'` 的 `ineqP38` 盒消耗器（20 分支） |
| `emptykit_azim_4T3_c` | 1298 | LA22 `emptykit_azim_4T3_pre` 全归约 + `hnum` 的两支 closer（i=0/1 relabel + `vv_enclosed4`/`enclosed_sym`/`tau3_taum_40`/`tau3_sym`） |
| `empty_4T3_p22'` | 1584 | HOL `empty_4T3` 的**首个树内声明**（LA22 只有两块 PARTIAL 半件，`empty_4T3` 本体此前不存在）；`terminal_quad_lemma 0.513` |
| `OCBICBY_4T3_p22'` | 1591 | `scsArrowV39 {scs4T3} ∅`（`OCBICBY_4T2_p22` 模板） |

**推翻 quad4t3-w1 DELIVERY §3 的 BLOCKED 判词**：该判词写于 2026-11-14 03:53；
当日晚 `vv_enclosed4`/`enclosed_sym`/`enclosed_sym2`/`taum_x_sym` 已真证
（本车道探针复核标准三），4T3 闭包只剩 wrapper 银行，已全部补齐。

### Phase 4 —— 6T1 条件装配 + LP 义务

| 件 | 行 | 说明 |
|---|---|---|
| `hex_tower_hnum_p22` | 1620 | 桥的 `hnum`（0.712 塔）归约到 `hE`：LA19 已证 `terminal_hex_taum_p19` + 3×`DELTA_Y_POS_4POINTS` + 6T1 scs kit + registry `6459846571`（对角上界） |
| `empty_6T1_p22_of_ht4nn` | 1733 | `ht4nn + hE ⇒ 0 ≤ taustarV39 scs6T1 vv`（= 桥 + 上面 hnum） |
| `OCBICBY_6T1_p22_of_ht4nn` | 1744 | 同输入的 6T1 产品 |

残余两条（详见 `LP-OBLIGATION-6T1.md`）：
1. **`ht4nn`**：`∀ y1 y2 y3 y5 ∈ [2,2h0]³×[3.01,3.915], 0 ≤ taum y1 y2 y3 2 y5 2`
   （箱 min ≈1.07；109 条 registry 全扫无正向覆盖，唯一形状匹配的
   `6762190381` 是 `deltaY<200` 析取；HOL 侧亦用 `REAL_ARITH` 原子约定跳过）。
   禁新 registry id ⇒ 需编排者/用户裁决。
2. **`hE`**：`0 ≤ yOfX eulerAx_p19 …`（偶三元 Euler-`A`）。完整数学证明已在
   LP 档（扇角序：`E/(y1y2y3) = 2cos(s/2)[cos(d/2)+cos(s/2)] ≥ 0`，
   `s=α+β≤π`）。缺 `azim ↔ dot` 桥，估 150–300 行；**不是**数据缺口
   （箱 + Gram-PSD 不够，实测可行点 min ≈ −5.55）。

## 2. 验证（全部本车道亲跑；error 计数与 axioms 双检）

### 直编（Close 单文件，`nice -n 19`，单进程，岛协议路径）

```
LEAN_PATH=<pool>:<主仓 pools 全绝对路径> \
  nice -n 19 lean -R /tmp/ocbicby6t4-w1/lean \
    -o /tmp/ocbicby6t4-w1/pool/Kepler/Text/LocalAuto22Close.olean \
    Kepler/Text/LocalAuto22Close.lean
```
- **RC = 0，error 计数 = 0**（`logs/build_final.log`；多次中间轮同）。
- 残余 warning 仅既有 `sorry`（Close:1603 `empty_6T1_p22`、Close:1806
  `OCBICBY_p22`）与 `push_neg` 弃用提示——**新件零 warning**。
- 文件 `sorry` 计数 = 2（基线同）；**删除面 0**、**新增 sorry/axiom/
  native_decide 0**。

### 探针（`#print axioms`，17 条新件全查）

`logs/probe_final.log`：**17/17 恰 `[propext, Classical.choice, Quot.sound]`**
（非标准三行数 = 0）：

`taud_x_taud_c`、`taud_x_taum_x'`、`cayleyR_conic_c`、`cayleyR_disc_c`、
`cayleyR_t11_eq_cayleyR`、`abc_of_quadratic_cayleyR_c`、
`quad_cross_diag2_x_bound_c`、`quad_4680581274_delta_issue'`、
`quad_4680581274_delta_y_issue'`、`quad_4680581274_a'`、
`quad_4680581274_y'`、`quad_4680581274_derived'`、`empty_4T3_p22'`、
`OCBICBY_4T3_p22'`、`hex_tower_hnum_p22`、`empty_6T1_p22_of_ht4nn`、
`OCBICBY_6T1_p22_of_ht4nn`。

### 消费面复核（既有件探针）

`terminal_hex_taum_p19`、`OWZLKVY4_p19`、`taum_taum_x`、`vv_enclosed4`、
`enclosed_sym`、`enclosed_sym2`、`taum_x_sym`、`quadCrossDiag2XP38`、
`taudXP38`、`taumXP38`、`enclosedP38`、`tauq`、`cayleytr_t11`、
`delta_delta_x`、`tau3_sym`、`tau3_taum_40`、`DELTA_Y_POS_4POINTS`、
`quadratic_square_root_upper_bound`、`LEMMA_4680581274_delta_issue_ups`
—— 全部标准三（`logs/probe0.log`）。

### patch

`patch.diff`（+1415/−0，Close 单文件）；**`git apply --check` @ 主仓
`23d95994` PASS**；`diff --git` 头双侧 `a/lean/… b/lean/…`（§7.1-26 核过）。

## 3. 给编排者的落库与后续

1. `git apply patch.diff` → 闸 Close 单模块（`lake build Kepler.Text.LocalAuto22Close`
   或岛协议直编）+ 亲跑
   `#print axioms Kepler.Text.empty_4T3_p22'` / `OCBICBY_4T3_p22'` /
   `empty_6T1_p22_of_ht4nn`（期望标准三）。
2. 树内**没有** LA22 `empty_4T3`（本车道侦察：`rg "theorem empty_4T3"` 全树
   仅命中本件）；LA38 五件 `sorry` 与 LA22 两块 PARTIAL 半件**原样保留**
   （删除面 0）。4T3 这一支从 0 直接落成产品 `OCBICBY_4T3_p22'`
   （`empty_*` sorry 面本来就是 0，无需替换）。
3. 6T1：`ht4nn` 需一条新 LP 证书（registry 新 id，需用户裁决）；`hE` 可按
   `LP-OBLIGATION-6T1.md` §O2 的证明照搬（150–300 行几何件）。
4. Phase 5：`OCBICBY_p22` 已有 13 条无条件产品 + 6T1 条件件；`OCBICBY_p22`
   本身仍 `sorry`（未补，删除面 0）。

## 4. 纪律自查

- 主仓 tracked 零改动（worktree 内单文件）；零 commit/push。
- 未跑 `lake build`/`auto_gate`/地图仪器/root 探针。
- 单 lean 并发 ≤1（全程 `nice -n 19`、串行）；未写主仓 `.lake`（oleans 只进
  `/tmp` 影子池，硬链接农场）。
- 零新增 `axiom`/`admit`/`native_decide`/`sorry`；既有陈述零改动；
  `tauqP38`/`unit6P38`/`solXP38`/`rhazimP38`/`eulerAXP38`/`cayleytrP38`
  **零消费**；零 registry 新 id；零 DEF-FIX。
- 8 条管线（4T3）单件最大 ~150 行，低于 450 行止损线。

## 5. 机械雷区实录（供后续车道）

1. `2` 与 `2.0`/`4` 与 `4.0` 在本树**不是 defeq**（`OfNat` vs `OfScientific`），
   注册表实参必须用注册表原文数字面量（或 `by linarith` 桥）。
2. `ineqP38` 是**析取**、`ineqP19` 是**蕴含链**——两者消耗/产生模式相反；
   `simp only [ineqP38]` 后末支仍需 `Or.inr×N` 注入（深度 = 槽数×2）。
3. `simp only [ineqP38]` / `rw` 收口 `2 ≤ 2` 这类闭式不等式时 `rw` 自身会
   `rfl` 关目标——后续 `; norm_num` 会报 "No goals"。
4. `vv_enclosed4 vv i` 的槽序（y1,y5,y6,y4,y2,y3,y7,y8,y9）与
   `quad_4680581274_derived'` 的盒（y8=2, y9=3.01）在 i=0/i=1 上分别差
   一个 `dist_comm`/`enclosed_sym`——取 i 时先对齐槽的**数值角色**再补 comm。
5. `enclosed_sym` 的 `y2↔y3,y5↔y6,y8↔y9` 是**打包**换位；只差 y8/y9 时必须
   连 y2/y3、y5/y6 一起动。
6. 大项 `set_option maxRecDepth 65536 in` 用于 `enclosed`/`cayleyR` 的 defeq
   （`rfl`/`.trans` 会触界）。
