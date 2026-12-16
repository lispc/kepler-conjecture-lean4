# EULER 窄任务 4 交付：PA21 `mi_gamma3f_gamma3f_x_div_sqrtdelta`

## 1. 结论

- 目标 **全证**（不是部分交付）。`lean/Kepler/Text/PackingAuto21.lean` 的
  `mi_gamma3f_gamma3f_x_div_sqrtdelta` 原有 `sorry` 已替换为完整证明；
  目标陈述逐字未动（签名/前提前后已用脚本比对原主仓文件，`IDENTICAL STATEMENT: True`）。
- 路线：**直接装配**（不是 WEAK/WEAK2）。树内确实不存在
  `gamma3f_gamma3f_x_div_sqrtdelta_WEAK*`（只有注释/docstring），因此按任务
  预案展开 `gamma3f` 与 `gamma3fXDivSqrtdelta` 的定义做代数装配。
- 无环：`P21EulerScratch.lean` import `PackingAuto21`，故把其已证桥接件按
  §0' 私有桥复制体例复制进 PA21（`p21e_*` → `mi_p21e_*`，全部 `private`），
  未改 `P21EulerScratch`，未新增模块，未制造 import 环。

## 2. 证明路线（装配骨架）

记 `D := deltaX 2 2 2 (y4*y4) (y5*y5) (y6*y6)`。

1. `gamma3f y4 y5 y6 √2 lmfun` 展开为 `vol3r - vol3f`（`vol3f` 展开为
   `(2*mm1/pi)*(solY ... ) - (8*mm2/pi)*(lmfun(y/2)*dihY ...)`）。
2. `vol3r y4 y5 y6 √2 = volXf 2 2 2 (y4²)(y5²)(y6²)`（`√2*√2=2`），
   即 `sqrt D / 12`。
3. 三个 `solY` 用槽对称 `mi_euler4_solX_cycle` 变成
   `solX (y5²) 2 (y4²) 2 (y6²) 2` / `solX (y6²) 2 (y5²) 2 (y4²) 2` /
   `solX (y4²) 2 (y6²) 2 (y5²) 2`（与 RHS 的 `mk456 (rotate5/6/4 solE)` 模式一致）。
4. 三个 `dihY` 用 `mi_euler4_dihXf_sym2` 变成
   `dihXf (y4²) 2 (y6²) 2 (y5²) 2` 等（与 RHS 的 `rotate4/5/6 dihE` 一致）。
5. 私有桥 `mi_p21e_sol_bridge` / `mi_p21e_dih_bridge`（由绿版 master
   `P21EulerScratch.lean:672/:792` 复制）给出
   `solY y1 y2 √2√2√2 y3 = sqrt(deltaX 2 2 2 y1² y2² y3²) * solEulerXDivSqrtdelta (y1²)(y2²) 2 2 2 (y3²)`
   与
   `dihY y4 y5 √2√2√2 y6 = sqrt(deltaX 2 2 2 y4² y5² y6²) * dihXDivSqrtdeltaPosbranch (y4²) 2 (y6²) 2 (y5²) 2`；
   对 y4/y5/y6 的三个循环置换各实例化一次，`eta_y` 循环界用 `mi_eta_y_sym` 两次换位得到。
6. 桥给的 `solE` 模式是 `(y1²,y2²,2,2,2,y3²)`，RHS 是
   `(y2²,2,y1²,2,y3²,2)`；新增纯代数 `mi_solE_swap` 证明二者相等
   （`deltaX` 与 let-`a` 均相同）。三个循环的 `deltaX 2 2 2` 用
   `simp only [deltaX]; ring` 归一到 `D`。
7. `lmfun(y/2) = lfun(y/2)*h0cut y` 用 PA21 既有 `mi_lmfun_h0cut`；
   `√(y²)=y`（`y≥2`）把 `lfun (√(y4*y4)*0.5)*h0cut y4` 归一到
   `lfun (y4/2)*h0cut y4`。
8. 新增 `mi_gamma3fXDivSqrtdelta_unfold` 显式展开 RHS 的
   `constant6/scalar6/mk456/rotate/uni` 胶水；最终 `ring` 收口
   `sqrtD * bracket = gamma3fXDivSqrtdelta ... * sqrtD`。

## 3. 复制件清单（PA21 内新私有声明，共 27 个）

桥接 kit（逐字来自绿版 master，`p21e_` → `mi_p21e_`，全部 `private`）：
`mi_p21eJ`, `mi_p21eJ_mul`, `mi_p21eJ_inj`, `mi_p21eJ_injEq`,
`mi_p21e_atn2`, `mi_p21e_matan`, `mi_p21e_dihsym`,
`mi_p21e_expI`, `mi_p21e_expI'`, `mi_p21e_expIpi`, `mi_p21e_expIc`,
`mi_p21e_T`, `mi_p21e_dih_atn`, `mi_p21e_g2`, `mi_p21e_g3`,
`mi_p21e_euler`, `mi_p21e_delta222_pos`, `mi_p21e_tri`,
`mi_p21e_solE`, `mi_p21e_soltrig`, `mi_p21e_dihalg`,
`mi_p21e_sol_bridge`, `mi_p21e_dih_bridge`。

新增装配辅助（本任务在 PA21 内新写）：
`mi_solE_swap`, `mi_gamma3fXDivSqrtdelta_unfold`,
`mi_euler4_dihXf_sym2`, `mi_euler4_solX_cycle`。
（后两个与本文件后文既有的 `mi_dihXf_sym2`/`mi_solX_cycle` 语句相同，
因为既有声明在目标之后、目标不能前向引用，故在目标前放本地副本。）

所有插入声明包在 `section P21Euler4Kit ... end P21Euler4Kit` 内，
节内 `set_option maxHeartbeats 50000000` / `maxRecDepth 20000`
（master 的 `mi_p21e_euler` 在 5M 下会超时；节结束自动回退，不影响文件其余部分）。

## 4. 构建日志

均在 /tmp/p4euler3/lean 单发串行、无 -j/-K：

| 命令 | 结果 | 墙钟 | user | 日志 |
|---|---|---|---|---|
| `lake build Kepler.Text.DevEulerKit`（开发期） | exit 0 | 8:26.15 | 498.51s | `/tmp/p4euler3/devkit_build.log` |
| `lake build Kepler.Text.DevEulerGoal`（开发期） | exit 0 | 7.22s | 5.19s | `/tmp/p4euler3/goalbuild.log` |
| `lake build Kepler.Text.PackingAuto21` | exit 0 | **10:12.05** | 658.63s | `/tmp/p4euler3/pa21_build1.log` |
| `lake build Kepler.Text.PackingAuto25` | exit 0 | 20.64s | 97.99s | `/tmp/p4euler3/pa25_build1.log` |
| `lake build Kepler.Text.PackingConcl` | exit 0 | 6.04s | 5.02s | `/tmp/p4euler3/concl_build1.log` |

PA25 仅有一条它自身的既有 `sorry` 警告（`PackingAuto25.lean:8638`），与本任务无关。

## 5. 探针

`#print axioms Kepler.Text.mi_gamma3f_gamma3f_x_div_sqrtdelta`：

```
'Kepler.Text.mi_gamma3f_gamma3f_x_div_sqrtdelta' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

标准三，**零 sorryAx**。另：`grep '^  sorry$'` 在 PA21 全文只剩 `TSKAJXY_034`
（新行号 4168）一处，原目标的 `sorry` 已消失。

## 6. 新雷区 #300-#319

- **#300** `P21EulerScratch` import PA21，PA21 反向 import 必成环；桥接件只能复制/下沉，不能共享上游模块（共享模块还会撞 PA21 内 `mi_*` 名）。
- **#301** master 的 `p21e_split_both`/`p21e_sq_eq`/`p21e_smul_dotP`/`p21e_rcone_gt_scale` 与 PA21 既有同名 private 声明冲突；复制时必须整体改名（本次 `p21e_`→`mi_p21e_`）。
- **#302** `p21e_euler` 证明体在 PA21 默认 5M heartbeats 下不够；需 50M + `maxRecDepth 20000`，用 `section` 局部设置，避免污染整文件。
- **#303** `unfold solEulerXDivSqrtdelta` 后仍留下 `have a := ...`；不先 `dsimp only` 做 zeta 归约，`rw` 的匹配会失败/重写不进去。
- **#304** `solEulerXDivSqrtdelta (y1²)(y2²) 2 2 2 (y3²)` 中不存在 `√(y3*y3)`（`y3²` 只作为 `x6` 进入 `a`），多写的 `rw [Real.sqrt_sq ...]` 会“找不到模式”而报错。
- **#305** `gamma3fXDivSqrtdelta` 的 `mk456 (rotate5/6/4 solE)` 展开是 `(y5²,2,y4²,2,y6²,2)` 型交错模式，不是桥的 `(y1²,y2²,2,2,2,y3²)`；必须补 `mi_solE_swap`，否则 `solX` 项对不上。
- **#306** `deltaX 2 2 2 a b c` 对 `(a,b,c)` 循环对称；三个循环桥实例的 `deltaX` 可用 `simp only [deltaX]; ring` 归一到同一个 `D`。
- **#307** 目标前不能引用 PA21 后文的 `mi_solX_cycle`/`mi_dihXf_sym2`（声明在 Item 9 之后）；需在目标前放同语句本地 private 副本（`mi_euler4_*`）。
- **#308** `mi_lmfun_h0cut` 给的是 `lmfun (y/2) = lfun (y/2) * h0cut y`；RHS 是 `lfun (√(y4*y4)*0.5) * h0cut y4`，还要 `√(y²)=y` 与 `z*0.5=z/2` 两步归一。
- **#309** `vol3r y4 y5 y6 √2` 与 `volXf 2 2 2 (y4²)(y5²)(y6²)` 只在 `√2*√2=2` 后相等；先 `show volY ...` 再 `unfold volY; rw [hs2]` 最稳。
- **#310** `gamma3fXDivSqrtdelta` 的 `1/12 - (scalar6 A c1 - scalar6 B c2)` 结合性要看清：展开后是 `1/12 - A*c1 + B*c2`（不是减 `B*c2`）。
- **#311** 展开 `scalar6/uni/mk456/compose6/rotate*` 必须同时 `simp only` 上 `Pi.add_apply/Pi.mul_apply/Pi.sub_apply`，否则函数级运算不落到点值。
- **#312** 收尾不要直接对原式 `ring`：先 `rw [mi_gamma3fXDivSqrtdelta_unfold]` 再 `rw [hs4,hs5,hs6]`，最后 `ring`；直接 `ring` 会被 `matan`/`solE` 原子挡住。
- **#313** 最后一个 `ring` 可能打印 `Try this: [apply] ring_nf` 的 info（仍成功闭合）；不是错误，日志里出现可忽略。
- **#314** 开发期把 kit 放在 `DevEulerKit`、目标证明放 `DevEulerGoal`，避免每次改目标都重编 800+ 行 kit；kit 一次 8m26s，goal 迭代每次约 5s。
- **#315** `lake env lean` 对 DevEulerGoal 不写 olean 也能查错；要 olean（供下一个 import）时用 `lake build <Module>`。
- **#316** `√8 = 2√2` 在 PA21 已有 `mi_sqrt8_eq`，不要重复证明；把目标假设 `y ≤ 2√2` 转成桥所需的 `y ≤ √8` 直接 `rw [mi_sqrt8_eq]`。
- **#317** `mi_eta_y_sym` 只给 swap12/swap13 两个合取；要 3-循环 `eta_y y5 y6 y4`/`eta_y y6 y4 y5` 需两次换位（照抄 master 的 `heta231/312` 写法）。
- **#318** 树内没有 `gamma3f_gamma3f_x_div_sqrtdelta_WEAK/WEAK2` 的声明（grep 只有注释），不要再按名字找；直接装配是唯一可行路线。
- **#319** 桥的 `sqrt` 因子是 `deltaX 2 2 2 (y1²)(y2²)(y3²)`（顶点 1 三边 √2 的标号），与 `solE` 的 `(y1²,y2²,2,2,2,y3²)` 不是同一表达式；两者靠 `deltaX` 对称 + `mi_solE_swap` 的 `a` 相等来对齐，不要试图把 `sqrt` 直接改写成 `deltaX` 的其他模式。

## 7. PA21 剩余源件交接

- 全文仅剩一个活动 `sorry`：`TSKAJXY_034`（HOL TSKAJXY2.hl:92-722，0/3/4 胞巨案；新行号 4168），本次未动。
- 其余 Item 1-13 的 PA21 源件均保持原样（`mi_gamma3fXDivSqrtdelta_arg3`、`mi_gamma3fYDivSqrtdelta_arg3`、`mi_gamma3f_sym`、`mi_gamma3_x_gamma3f` 等未改）。
- 模块头 docstring 第 94 行“REMAINING sorry (2 sites)”是历史计数，现实际 1 site；未改该注释以免扩大 diff。
- PA25 / PackingConcl 构建通过；PA25 的 `PackingAuto25.lean:8638` sorry 为既有债，与本任务无关。

## 8. 文件与快照

- 交付源文件：`~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto21.lean`
- 快照：`~/c17_backup/lane_snapshots/euler4/PackingAuto21.lean.green`
  （开发中间态 `PackingAuto21.lean.wip1` 亦保留）
- 本目录另有 `PROGRESS.md` 时间线。
