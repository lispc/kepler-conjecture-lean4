# DELIVERY — hexsym-w1（二面角对称 kit：hex 塔顶 blocker 清除）

车道：`hexsym-w1`。基线 HEAD：**`1115058e`**（hex51-w2 塔基波落库后；开工前
`git log --oneline -3 -- lean/Kepler/Text/LocalAuto19.lean` 核面）。
工单：hex 塔顶唯一硬骨头——`taum_sym_cases2_p19`（LA19 对称 kit）+ 余量件
`r755_ikj_p19`/`r755_jik_p19`（r755 槽旋转传输件）。

## 0. 判词

**FULLWIN（工单 1+2 全清）**。hex51-w2 判词点名的「sphere.hl 二面角对称 kit」
独立 blocker 已拆除：`taum_sym_cases2_p19` 真证（LA38 `taum_sym2` 同路线在
LA19 侧落地，无需 import LA38），两件 r755 传输件随之全部真证。
LA19 sorry-decl **净 −3**（删除面 = 恰 3 条目标 sorry + 5 行 NEEDS docstring，
零陈述改动、零新增 axiom/sorry/native_decide）。13/13 新声明探针恰标准三。

- **塔顶 `terminal_hex_taum`：树内无声明**（rg 全树零命中），按工单口径本波
  只交 1+2，塔顶待立（见 §6 后续面）。
- 净 **+165/−15**（预算 ≤350 ✓）；lean 调用 ~12 次（预算 ≤150 ✓）。

## 1. 本波改动（`lean/Kepler/Text/LocalAuto19.lean`，单文件）

| 声明 | 位置（新） | 内容 |
|---|---|---|
| `dihY_swap23_p19` | :2174 | HOL `dih_y_sym` 路线：dihY 在 (2 3)(5 6) 下不变。证明逐字 PA25 `dihY_sym23P25` 模板（`show dihXf …; unfold dihXf; rw [hD2, hD4]`），hD2/hD4 为内联 have（不依赖前向定义的 `deltaX_swap_p19`） |
| `taum_sym_cases2_p19` | :2194 | 原 :2169 sorry→真证。LA38 `taum_sym2` 同款：e1/e2/e3 三条 `dihY_swap23_p19` 实例 + `simp only [taum, solY, lnazim, e1, e2, e3] <;> ring` 四支 |
| `deltaX_sym13_p19` | :2400 | CM 行列式在单纯形顶点对换 v1↔v3 下的不变量：δX (1 3)(4 6) 环恒等式，`unfold deltaX; ring` |
| `taum_sym_ikj_p19` / `taum_sym_jik_p19` | :2405/:2411 | kit 第 2/4 析取的具名投影（两个传输件的 taum 槽消耗点） |
| `r755D234/D126/D135_shuffle_jik_p19` ×3 | :2464-2491 | jik 共轭 σ=(y3,y2,y1,y6,y5,y4) 的 D 槽传输：σ 把 234↔126 面角色互换（`edge2_flatD_sym_p19`/`edge2_flatD_x1_sym_cases.2.2`/`mu_y_sym_p19`/`deltaX_sym13_p19`），135 面自对称 |
| `r755C234/C126/C135_shuffle_jik_p19` ×3 | :2493-2517 | jik C 槽传输：δY 共轭经 `delta_y_sym_cases2_p19` 第 3/2/1 析取 + 字面量 2/2.52 实例 |
| `r755_ikj_p19` | :2522 | 原 sorry→真证。源 (i,k,j) 在 ρ=(y1,y3,y2,y4,y6,y5) 实例化 → 9 连 rw 传送到目标 (i,j,k) → `show`+`rw [r755Body_p19]` 暴露目标体 → rcases 8 支注入（首支 `Or.inl (by linarith)` 吃 AC 差） |
| `r755_jik_p19` | :2552 | 原 sorry→真证。同路线在 σ=(y3,y2,y1,y6,y5,y4)，jik shuffle 六件 |
| ENCODING NOTES 头注 | :70-76 | 「unported on this side: sorry + NEEDS」注记改写为 discharged 记录 |

ikj 向 6 个 shuffle 为 hex51-w2 前已存在的存量件（本波未动）。

## 2. 验证（原始输出见 logs/）

- 直编 `lake env lean /tmp/hexsym-w1/LocalAuto19.lean`：**RC=0，error 0**
  （logs/compile7.out；全程 7 轮，RC 轨迹 1→1→1→1→1→0→0）。
- 拼接探针（`probe_final.lean` = 成品 + 尾 13 行 `#print axioms`，主文件尾零
  `#print`；logs/probe_final.out 原文）：
  ```
  'Kepler.Text.dihY_swap23_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.taum_sym_cases2_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.taum_sym_ikj_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.taum_sym_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.deltaX_sym13_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755D234_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755D126_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755D135_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755C234_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755C126_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755C135_shuffle_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755_ikj_p19' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.r755_jik_p19' depends on axioms: [propext, choice, Quot.sound]
  ```
  13/13 恰标准三、零 sorryAx。
- `git apply --check -p1` **PASS**（对基线 `1115058e`）；净 **+165/−15**。
- sorry 面：start 副本 12 处 sorry（含 1 条双 case 内联）→ 成品 9 处；删除 = 恰
  3 条目标 sorry + 5 行 NEEDS docstring，无多删。

## 3. 依赖图

```
SphereKit(dihY/dihXf/deltaX/deltaX4/solY/lnazim/taum/ly/const1)
  ├─ dihY_swap23_p19 ──┐
  ├─ (deltaX_swap_p19 已存 :2362 形)  [dihY_swap23 内联 hD2 未用它（前向序）]
  └─ deltaX_sym13_p19 ─┤
                       ▼
        taum_sym_cases2_p19 (e1/e2/e3 + simp only + ring)
           ├─ taum_sym_ikj_p19 ──┐
           └─ taum_sym_jik_p19 ──┤
                                ▼
  存量 ikj shuffle ×6 ──────→ r755_ikj_p19 (i k j → i j k, ρ=(y1,y3,y2,y4,y6,y5))
  新 jik shuffle ×6 ────────→ r755_jik_p19 (j i k → i j k, σ=(y3,y2,y1,y6,y5,y4))
  存量 sym 件：delta_y_sym_cases2_p19 / edge2_flatD_sym_p19 /
    edge2_flatD_x1_sym_cases_p19 / eulerA_x_sym_cases_p19 / mu_y_sym_p19
```

HOL 对照：kit = pent_hex.hl:2414 `taum_sym_cases2`（`MESON[Terminal.taum_sym2]`，
terminal.hl:684，展开 taum 成 rhazim 族后靠 `dih_y_sym` 两式）；
r755_ikj/jik = pent_hex.hl:2840/:2878（`INTRO_TAC` 源 DB 条目在置换参数下实例化
+ 五个 sym-cases 重写 + `REAL_ADD_AC`）。jik 的 HOL 调用约定（i>j 等）在
Lean 侧不需要——jik 传输对**全参数** i j k 逐项成立（σ 共轭把源第 1/2 槽与目标
第 2/1 槽同指标对接，135 槽自对称），编译器已仲裁。

## 4. 逐件路线

- **taum kit**：HOL 原版展开 rhazim 后系数 `ly` 随行交换——树内 `taum` 的
  SphereKit 体（`solY*(1+const1) − const1*(lnazim 三轮换)`）下，S3 置换只
  置换三个 `ly i * dihY i…` 项，而每个被置换的 dihY 经 swap23 回到原位
  （LA38 的观察）。e1/e2/e3 只作用于「具名本定理局部常量」的具体 dihY 实例，
  simp 无循环风险（LA38 编译先例同款）。第 3 析取（轮换）零 e 需求，纯置换。
- **jik shuffle**：σ=(y3,y2,y1,y6,y5,y4) 的 δ 槽几何=顶点对换 v1↔v3 =
  δX (13)(46)（`deltaX_sym13_p19`）；edge2 槽走 `edge2_flatD_sym`（x2↔x3，
  字面 4 4 参数——**不是** sym_cases 的 (2*2)(2*2) 形，首编译轮此处撞墙，
  见 §5.3）；mu 槽 `mu_y_sym_p19`。
- **传输件**：`hsrc` 在置换参数下喂入（箱约束逐变量对称，h1..h6 按置换序喂
  入），9 连 `rw … at h` 把源体各槽传送到目标形；目标侧 `show r755Body_p19 …`
  （defeq 剥 `ineqP19 []` 壳）+ `rw [r755Body_p19]` 展开；rcases 8 支按 C 槽
  换序注入（ikj：源 [C234i, C135k, C126j]；jik：源 [C126j, C234i, C135k]）。

## 5. 雷区备忘（本车道实烧）

1. **`rcases h with h|…` 只分裂假设、不分裂目标**——8 支的目标全程是整个析取；
   首支必须 `exact Or.inl (by linarith)`（目标 = 主析取的 AC 镜像，linarith 单
   吃；裸 `linarith` 会对整串析取懵掉报 "failed to find a contradiction"）。
2. **`rw [def]` 展开的目标外面若还套 `ineqP19 []` 壳**，linarith/Or 注入够不到
   析取内部（compile2 撞墙）；解法：`show r755Body_p19 …`（defeq 剥壳）+ 单独
   `rw [r755Body_p19]`。不要用 `simp only [r755Body_p19, ineqP19]`——simp 会
   顺手把加法树展平、把 `0.712` 印成 `89/125`（OfScientific vs 分数形，非
   defeq），后续按源码形写的 rw 模式全落空。
3. **jik D234/D135 的 flatTerm2 槽参数字面是 `4 4`**（r755D*_p19 的
   `flatTerm2_*_x_p19 0 4 4`），不是 sym_cases 的 `(2*2)(2*2)` 形——rw 模式
   按实际 def 参数写；交换用 `edge2_flatD_sym_p19`（swap 前两槽），不用
   `edge2_flatD_x1_sym_cases`。
4. rw 错误信息里的 "target expression" 印法（展平/分数形）与 context 印法
   （树形/小数形）**不一致**——排查"pattern not found"时以 `#print <def>.eq_1`
   为准（`r755Body_p19.eq_1` 实测 = 树形 0.712）。
5. `first | rw[A,B] | rw[A]` 的 A-部在 i=3/≥4 支先改一半再回退，触发
   "tactic does nothing / never executed" linter 警告——与既有 ikj C-shuffle
   同款（:2449 先例），RC 不受影响；不必加 `| rfl`（i=1 支 simp 已自关）。
6. 复验 kit 语句时手展 δ 槽要小心 `delta135x_p19` 末槽是**常数 s6**
   （HOL `delta_135_x = delta_x x1 x2s x3 x4s x5 x6s`，sphere.hl:852 逐字），
   几何上 δ135 的变量槽是 x5——手验 jik 自对称时曾因此误判一次（以编译为准）。

## 6. 后续面（塔顶）

- `terminal_hex_taum`（HOL pent_hex.hl:3180）：树内无声明。构造型 =
  `terminal_hex_135_reduction_p19`（hex51-w2 已绿）∘ r755 束
  `get_ineq5(i,j,k)`。本波把该束的最后两个传输 blocker（ikj/jik）清零，
  塔顶装配的下一棒 = 按 HOL :3180 立声明 + 把 125 条 get_ineq5 实例经
  get_ineq2/3/4/5 链（全 TRUTH/已证/假设级 DB）组装。新声明需走正常落库通道。
- pent 塔四子件 + `terminal_pent_taum`（LA19:1859-1935 等 7 处 sorry 存量）
  与 hex 塔顶无依赖，仍按 hex51-w2 §0.3 排队。

## 7. 产物清单

- `patch.diff`（LA19 +165/−15，`git apply --check -p1` PASS @ 1115058e）
- `LocalAuto19.lean`（成品）、`b/LocalAuto19.lean.start`（起点副本）、
  `probe_final.lean`（探针）、`probe_linarith*.lean`/`probe_ring*.lean`/
  `probe_eq.lean`（中间侦察探针）
- `logs/`（compile1-7 各轮、probe_final.out 及探针输出）
- 工作区 `/tmp/hexsym-w1/`
