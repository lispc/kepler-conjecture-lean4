# DELIVERY — cell3-wt1-tower-build-w2（wt1 二阶塔路线 A′ 第二阶段）

日期：2026-11-20（车道墙钟 ≈ 2.5 h：21:09 起，23:40 收）
工作区 `/tmp/cell3-wt1-tower-build-w2/`；快照
`~/c17_backup/lane_snapshots/cell3-wt1-tower-build-w2/`。
主仓 tracked 零改动（HEAD `4e8ad3cf`；未跟踪 `IysL23*` 是他车道，未动）。
本车道 `patch.diff`（纯新增 2 文件）对主仓 `git apply --check` RC=0（未 apply）。

## 0. 一句话判词

**未验收；`nliCell3QZECFICwt1` 未闭，SORRIED 49 不变。** 本车道交付两件
**真证资产**（车道内 RC=0 / error 0 / 逐声明公理审计恰标准三）：
① 一阶段遗留的 6 个 `-1<t`/`-1<g` 可微域假设已从盒界消去（含无假设版
D1/D2）；② 塔折叠的**全部逻辑**已落库为定理：`bank_QZECFICwt1` 现在恰好
归约到 **P1（`w1F2 ≤ 0` 于盒）+ 三条棱事实 E00/E01/E11**（`hP1` 与三条棱
为显式假设，无 sorry）。P1 证书层与棱证书未完成——本报告 §4/`WIP_NOTES.md`
给出实测的可行性与三条负结果，供续派车道直接消费。

## 1. 交付文件与状态（车道内自检，非验收）

| 文件 | 行数 | 声明数 | 编译（岛池） | 公理审计（独立探针） |
|---|---|---|---|---|
| `lean/Kepler/Text/Wt1TowerDomain.lean` | 443 | 21 | RC=0，error 0（8.32 s / 5.90 GB） | 21/21 标准三 |
| `lean/Kepler/Text/Wt1TowerTower.lean` | 163 | 5 | RC=0，error 0（3.87 s / 5.73 GB） | 5/5 标准三 |

- `patch.diff`：618 行，`a/lean/... b/lean/...` 双侧头，两个新文件；
  主仓 `git apply --check` RC=0。`sha256(patch.diff)` =
  `ba84637448cda18e1b679d59327f9cf65f7910b53cac0ba7a5ce59579ca9e655`。
  源件 sha256：Domain `5a300014…77da68`、Tower `cfdfa5e6…740cd4`。
- **WIP（不进 patch、未验证、勿消费）**：`wip/Wt1TowerMatan.lean.wip`
  ——matan 值括号 kit 的第一版（P11/P13 arctan 级数界等），当前 31 条
  编译 error；踩坑清单见 `WIP_NOTES.md` §6。
- 审计：`probe/audit_domain.lean`（21 名）、`probe/audit_tower.lean`（5 名），
  均 RC=0；`depends on axioms` 行**全部**恰
  `[propext, Classical.choice, Quot.sound]`，非标准条目 0、`sorryAx` 0。
  日志 `logs/audit_{domain,tower}.log`。
- 零新增 `axiom`/`sorry`/`admit`/`native_decide`。

## 2. `Wt1TowerDomain`（第一闸：消 6 个域假设）

一阶段 `Wt1TowerDeriv` 的 D1/D2 显式携带 6 个非零假设 + 6 个
`-1<t_A/B/C` / `-1<g_A/B/C` 可微域假设。本文件：

1. **六个非零假设**：由盒上正性引理 `w1aA_pos` 等直接消去（`ne_of_gt`）。
2. **`-1 < t_j`**：`t = Δ/(4a²)`，`-1 < t ↔ 0 < 4a² + Δ`；证明
   `a_j ≥ 12.5`（每项分别下界：`√2·1.4·2·y`、`y·a²/2 ≥ 6.06`、
   `√2(…)/2 ≥ 0`、`a·y²/2 ≥ 4.9`）与 `Δ ≥ -600`
   （二次项 `≥ -296.6`、三次项 `≥ -259.2`、混合项 `≥ 0`），
   得 `4a² + Δ ≥ 625 - 600 = 25 > 0`（最紧的 B 槽；A/C 槽余量更大）。
3. **`-1 < g_j`**：`g = 4y²Δ/d4²`，`-1 < g ↔ 0 < d4² + 4y²Δ`；关键是一个
   **精确因式分解**（本车道实测发现）：
   ```
   d4_A² + 4y5²Δ = y5² · (y5²-8) · (y4-y5-y6)(y4-y5+y6)(y4+y5-y6)(y4+y5+y6)
   d4_B² + 4y6²Δ = y6² · (y6²-8) · （同一四次因子）
   d4_C² + 4y4²Δ = y4² · (y4²-8) · （同一四次因子）
   ```
   盒上符号 `(+)(-)(-)(+)(+)(+) > 0`（`y² ≤ 7.03 < 8`、`y4 < y5+y6`、
   `y4+y6 > y5`、`y4+y5 > y6`），一次证明三槽通用。
4. **无假设版**：`w1aF_hasDerivAt_y5_box` / `…hasDerivAt2_y5_box`
   （有理盒 `[2.4635,2.6508]×[2,2.46352]²`）与
   `…_hminus`（真实 `2*hminus` 盒，经 `nb17_two_hminus_bounds` 与
   `2*hplus = 2.6508` 转换）。**这是 P1 的参数范围入口。**

## 3. `Wt1TowerTower`（塔折叠逻辑，全真证）

- `w1aF_concaveOn_y5`：`hP1` + 无假设 D1/D2 + `concaveOn_of_hasDerivAt2_nonpos`
  ⇒ `s ↦ w1aF y4 s y6` 在 `Icc 2 (2*hminus)` 上凹。
- `w1aF_concaveOn_y6`：经 `nb21_w1aF_symm`（`ConcaveOn.congr`，只在
  `Icc` 上用 EqOn，避免全局要求 `0 ≤ s`）从 y5 凹性免费得到——**P2 免费确认**。
- `w1aF_ge_edges`：两次 `ConcaveOn.min_le_of_mem_Icc` + 嵌套 `min` 组合：
  `w1aF y4 y5 y6 ≥ min{四棱}`。
- `w1aF_pos_core`：三条独立棱事实（E10 由对称性给出）⇒ `0 < w1aF` 于盒。
- `bank_QZECFICwt1_from_tower`：消费 `bank_QZECFICwt1_of_core` ⇒
  **`bank_QZECFICwt1` 的剩余义务恰为**
  ```
  hP1  : ∀ y4 y5 y6, 2*hminus ≤ y4 → y4 ≤ 2*hplus → 2 ≤ y5 → y5 ≤ 2*hminus
                    → 2 ≤ y6 → y6 ≤ 2*hminus → w1F2 y4 y5 y6 ≤ 0
  hE00 : ∀ y4, 2*hminus ≤ y4 → y4 ≤ 2*hplus → 0 < w1aF y4 2 2
  hE01 : ∀ y4, … → 0 < w1aF y4 2 (2*hminus)
  hE11 : ∀ y4, … → 0 < w1aF y4 (2*hminus) (2*hminus)
  ```
  四个假设与「无假设、无 sorry」的定理一一对应，接续车道只需证这四件。

## 4. P1/棱：实测可行性与负结果（`WIP_NOTES.md` 详述）

- **P1 的好消息（数字化）**：把 6 槽（SE×3、D5chain、D6w、DIHAD）按
  「独立原子区间 × 单调 matan 区间」聚合，**整盒**最坏界 `+0.0077 > 0`
  （失败），但把每个折点片切成 `2×2×2` 子盒后最坏界 `−0.0170 < 0`
  （`N=3`：`−0.0243`；`N=4`：`−0.0282`）。即：**16 个子盒的独立原子
  区间证书足以收口 P1**（前提：原子区间要证到采样值 ±20–30% 以内；
  实验中 D4 项按 `DIHCDD ≥ 0 ⇒ 贡献 ≤ 0` 处理）。
- **负结果 1（nlinarith 不可用）**：直接对单个原子的 20 次分子偏导
  多项式（94 项、√2 系数）在盒上 call `nlinarith` **失败**
  （`probe/mono_test.lean` + `logs/mono_test.log`）。原子 mono/区间证书
  必须走**生成的区间算术链**（Float/有理端点 + `mul_le_mul` 组合），
  不能指望 `nlinarith` 一把梭。
- **负结果 2（D4 槽内禀抵消 ~60×）**：D4 槽的三阶偏导逐项区间可达
  `[−270, +407]` 而合值只有 `[−2.27, −0.08]`（`l3_terms.py`），
  粗糙区间无法定号；D4 的 `DIHCDD > 0`（采样 `[0.059, 0.72]`）
  必须用「槽级 corner-mono + 角点精确值」或另找直接论证。
- **SE 槽可去超越**：`R := (2/5)A − (1/3)B + C`（matan 的三阶 Taylor
  替代）在盒上 `[0.01365, 0.03579]`，与真 SE1 槽 `[0.0137, 0.0364]`
  差 ≤1e-4；Kit 已有 `|matan t − (1−t/3+t²/5)| ≤ (4/21)|t|³`，
  SE 下界可完全化为**有理函数 R 的界**（不需 matan 值括号）。
- **棱**：E00/E01/E11 的 1D 分析需要 `∂w1aF/∂y4` 链（不存在；y4 方向
  与 y5 链结构不同：`lf4/h0cut` 随 y4 变、折点在 2.52），或
  「点值 + Taylor/B&B」路线（F 在棱上 ~1e-4–1e-2，内禀抵消使朴素
  区间算术失效，需精确点值 + 导数界）。

## 5. 环境与池

- 岛池：`rsync -a` 复制主仓 `.lake/build/lib/lean/Kepler/`（5.1 GB），
  删池内唯一自指环 `Kepler/LP/W6Align/W6Align` 后 `find -type l | wc -l = 0`；
  主仓 `.lake` 只读。
- 编译：`$LANE/orch_compile_root.sh $LANE/src/lean <SRC> [OUT]`
  （同 guard/3 槽信号量 + `-R`；PR-44 口径）。单 lean、并发 ≤1（本车道）。
- 主仓 `git apply --check patch.diff` RC=0（23:36 对 HEAD `4e8ad3cf`）。

## 6. 验收口径（重述）

**本交付未验收。** 需编排者：① 模块级 `lake build
Kepler.Text.Wt1Tower{Domain,Tower}`（或岛协议 `lean -o` + `LEAN_PATH` 探针）；
② 亲跑独立探针 `#print axioms`（`probe/audit_*.lean` 可直接复用，
注意 import 面按最新叶闭包）；③ error 计数 0 与 axioms 双检。车道日志
只作参考，不作验收。**目标未闭：SORRIED 49 不变。**
