# DELIVERY — lane `wt1-matanD-mono-w1`（wt1 负支 Lean 小件，2026-11-25）

**交付：1 个纯新增文件** `lean/Kepler/Text/TaylorSecond/MatanDMonoNegKit.lean`（514 行），
补齐 wt1 负支（204 整段负叶）/ 跨零叶（51）槽层所需的 **`matanD` 全局严格单调性 +
`matanD` 点括线 + mD/mDD 端点槽组装 + 消费形状**。主仓 tracked 零改动（`git status
--porcelain` 空，基线 HEAD `2f917c55`）；无 `axiom` / `sorry` / `admit` /
`native_decide` 新增；未改既有定义（无需 DEF-FIX / SF 通道）。

工作目录 `/tmp/wt1-matanD-mono-w1/`；快照
`~/c17_backup/lane_snapshots/wt1-matanD-mono-w1/`。

---

## 0. 验收摘要（一句话）

| 项 | 结果 |
|---|---|
| 独立编译（单文件、`nice -n 19`、3 槽之一、无 `lake build`） | **RC=0**，`error` 计数 **0**，**0 `sorry`/`sorryAx`**，4.45 s / 峰值 RSS 5.74 GB |
| `#print axioms`（文件尾 24 条审计） | 22 定理/定义 **全部恰** `[propext, Classical.choice, Quot.sound]`；2 个纯 `def`（`lkBMDslot` / `lkBMDDslot`）"does not depend on any axioms" |
| Python 精确自检（`fractions.Fraction`，`python3 -I`） | **checks=1004 failures=0**（端点括线包含性 + 9 个真实负槽 + 3 个真实跨零槽 + 5 个加宽压力槽 + 全局单调/正性网格 + 检查器自校验） |
| patch 三相 | `@@ -0,0 +1,514 @@`；主仓 `git apply --check` **PASS**；scratch 仓 apply 后 `wc -l` = **514**（非零） |

---

## 1. 文件与件数

```
lean/Kepler/Text/TaylorSecond/MatanDMonoNegKit.lean   514 行（纯新增，无删除）
```

声明清单（20 定理 + 4 定义 = 24 条，全部进 `#print axioms` 审计）：

| § | 名称 | 作用 |
|---|---|---|
| 1 | `lkB_arctan_gt_matanDD_bound` | `s(3+5s²)/(3(1+s²)²) < arctan s`（`s>0`）；差函数导数 `8s⁴/(3(1+s²)³)>0` |
| 2 | `lkB_matanDD_pos` | **`0 < matanDD t`（`t > -1`，全域）**：负支用已落库 `lkB_matanDD_zero_le_of_neg`（`2/5 ≤ ·`），`0` 用 `matanDD_zero`，正支用 §1 经闭式 `matanDD t = (3(1+t)²·matan t − (3+5t))/(4t²(1+t)²)` |
| 3 | `lkB_matanD_strictMonoOn` | **`StrictMonoOn matanD (Set.Ioi (-1))`（全局，非仅负支）**：`deriv matanD = matanDD > 0`（§2）+ `0` 处连续性 = 已落库 `matanD_hasDerivAt_zero` |
| 3 | `lkB_matanD_monotoneOn`、`lkB_matanD_lt_zero_neg`、`lkB_matanD_gt_zero_pos` | 槽面消费形态 + 跨零值 `matanD t < -1/3`（`t<0`）/ `-1/3 < matanD t`（`t>0`） |
| 4 | `lkBMDpt`（def）+ `lkB_matanD_pt` | 分支无关 `matanD` **点括线**：`-1 < tI`、`tI ≠ 0`，入参是同点 `matan` 点括线；`(2·tI)⁻¹` 的符号由 `tI ≠ 0` 分派（`Or.inl`/`Or.inr`） |
| 4 | `lkB_matanD_zero_mem` | `matanD 0 = -1/3` 精确点括线 `QInterval.const (-1/3)` |
| 4 | `lkBMDneg`（def）+ `lkBMDneg_mem` | 负支一步式：与 `lkB_matan_neg_pt` **同接口**（`ql² ≤ -tI ≤ qh²`）→ `matanD` 点括线，端点全有理 |
| 5 | `lkBMDslot`（def）+ `lkB_matanD_transport` / `lkB_matanD_slot` / `lkB_matanD_slot_neg` | mD **槽组装**（增序配对 `⟨MDl.lo, MDh.hi⟩`）；覆盖负支/跨零/正支 |
| 5 | `lkB_matanD_slot_from_matan` | 发射器一步式：两端 `matan` 点括线 → mD 槽 |
| 5 | `lkB_matanD_slot_zero_hi` / `_zero_lo` | 在 `0` 切分的槽（上/下边 = 精确 `-1/3`） |
| 6 | `lkBMDDslot`（def）+ `lkB_mDD_slot` / `lkB_matanDD_slot_neg` / `lkB_matanDD_slot_cross` | mDD 槽**复用已落库** `lkB_matanDD_slot`（`AntitoneOn matanDD (Ioi (-1))` + `matanDD 0 = 2/5`），仅做消费形状/命名对齐；无新 `matanDD` 单调性内容 |
| 7 | `lkB_mD_vf` / `lkB_mDD_vf` | 正支模板 `LeafGenKit.g_mD_vf` / `g_mDD_vf` 的**负支镜像**（同参序，`0 < TI.lo` 换成 `(-1:ℚ) < TI.lo`） |

---

## 2. 验收证据（原样）

### 2.1 编译（`logs/c03.log`，RC=0）

命令（`scripts/compile_one.sh`：PPID 孤儿自检 + `/tmp/lean_slot{1,2,3}.d` 三槽信号量 +
`lean 进程数 ≤3 ∧ lean 总 RSS ≤24 GB ∧ pressure <2` 硬闸 + `memlim --rss-gb 12`，
**无 `lake build`、无 `exec`**）：

```
nice -n 19 memlim.sh --rss-gb 12 -- /usr/bin/time -l \
  ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean -R /tmp/wt1-matanD-mono-w1/lean \
  -o /tmp/wt1-matanD-mono-w1/build/lib/lean/Kepler/Text/TaylorSecond/MatanDMonoNegKit.olean \
  /tmp/wt1-matanD-mono-w1/lean/Kepler/Text/TaylorSecond/MatanDMonoNegKit.lean
```

`RC=0`；`grep -cE "error"` = **0**；`grep -c sorryAx` = **0**；
`4.45 real 3.64 user 1.85 sys`；`5744197632 maximum resident set size`（5.74 GB）。

### 2.2 `#print axioms`（文件尾，原样 24 行）

```
'Kepler.Text.TaylorSecond.lkB_arctan_gt_matanDD_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_lt_zero_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_gt_zero_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBMDneg_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_slot_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_slot_from_matan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_slot_zero_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanD_slot_zero_lo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_mDD_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_matanDD_slot_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_mD_vf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkB_mDD_vf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBMDpt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.lkBMDslot' does not depend on any axioms
'Kepler.Text.TaylorSecond.lkBMDDslot' does not depend on any axioms
'Kepler.Text.TaylorSecond.lkBMDneg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 Python 精确自检（`logs/check_numeric_full.log`，`checks=1004 failures=0`）

检查器 `scripts/check_numeric.py`：全 `Fraction` 精确有理，`python3 -I` 运行，输入
`wt1-subdiv-study-w1/out/neg_slots.tsv`（255 非正叶的 tA/tB/tC 真实槽，612 唯一负槽 +
153 唯一跨零槽）。真实性证明：负/跨零槽用**带严格尾界的级数括线**（artanh 几何尾界 +
Leibniz 单侧括号 + `π/4` 平移 + `π/2−arctan(1/s)` 回退，π 用 59 位有理括号），不用 mpmath、
不用浮点做判定。

```
# real leaf t-slots: 612 unique negative, 153 unique cross-zero
## A/B: real negative slots (mD from endpoint point brackets + monotonicity)
  neg 15866/RRRRR/neg/B                  t=[-0.00592824,-0.00338808] mD width 1.026e-03 slack 4.265e-05 | mDD width 2.209e-03 slack 9.170e-05
  neg 15866/RRRRR/neg/C                  t=[-0.00305534,-0.00158977] mD width 5.892e-04 slack 2.451e-05 | mDD width 1.265e-03 slack 5.261e-05
  neg 15866/RRLRRRLR/neg/B               t=[-0.00249325,-0.00100244] mD width 5.986e-04 slack 2.490e-05 | mDD width 1.285e-03 slack 5.341e-05
  neg 15866/RRRRR/neg/A                  t=[-0.00210421,-0.000999729] mD width 4.433e-04 slack 1.845e-05 | mDD width 9.513e-04 slack 3.957e-05
  neg 15866/RRLRLRRRR/neg/B              t=[-0.00181399,-0.000650042] mD width 4.668e-04 slack 1.943e-05 | mDD width 1.002e-03 slack 4.166e-05
  neg 15866/RRLRLRRRR/neg/A              t=[-0.00152124,-0.000742333] mD width 3.123e-04 slack 1.300e-05 | mDD width 6.700e-04 slack 2.788e-05
  neg 15866/RRLRLRRRR/neg/B              t=[-0.00123957,-0.0005073] mD width 2.935e-04 slack 1.222e-05 | mDD width 6.294e-04 slack 2.620e-05
  neg 15866/RRRRLLR/neg/A                t=[-0.000841754,-0.000345815] mD width 1.986e-04 slack 8.272e-06 | mDD width 4.259e-04 slack 1.773e-05
  neg 15866/RRLRRRLR/neg/A               t=[-7.51688e-05,-1.87681e-05] mD width 2.256e-05 slack 9.401e-07 | mDD width 4.835e-05 slack 2.014e-06
## A/B: real zero-crossing slots (split at 0 for the mD edge values)
  cross 15866/RRRLRRL/cross/B            t=[-0.00322288,+5.26757e-05] mD width 1.315e-03 slack 5.459e-05 | mDD width 2.822e-03 slack 1.170e-04
  cross 15873/RRRRL/cross/B              t=[-0.00123302,+0.00205197] mD width 1.313e-03 slack 5.452e-05 | mDD width 2.812e-03 slack 1.166e-04
  cross 15867/RRRRRL/cross/C             t=[-1.43993e-05,+0.00147077] mD width 5.931e-04 slack 2.468e-05 | mDD width 1.270e-03 slack 5.280e-05
## C: synthetic stress slots (wider than every real leaf t-slot)
  stress [-3/4,-1/2]                     t=[-0.75,-0.5] mD width 9.078e-01 slack 1.852e-02 | mDD width 5.626e+00 slack 7.848e-02
  stress [-1/2,-1/4]                     t=[-0.5,-0.25] mD width 2.843e-01 slack 7.812e-03 | mDD width 1.001e+00 slack 2.227e-02
  stress [-1/4,-1/16]                    t=[-0.25,-0.0625] mD width 1.093e-01 slack 3.620e-03 | mDD width 2.796e-01 slack 8.292e-03
  stress [-1/16,1/16]                    t=[-0.0625,+0.0625] mD width 5.022e-02 slack 1.839e-03 | mDD width 1.080e-01 slack 3.725e-03
  stress [-1/64,1/4]                     t=[-0.015625,+0.25] mD width 8.510e-02 slack 2.766e-03 | mDD width 1.662e-01 slack 4.797e-03
## D: global monotonicity / positivity sanity on a dense grid (-1, 2)
## E: checker self-validation (nested refinement: enc9 ⊇ enc40)
## F: the Lean arctan bound (lkB_arctan_gt_matanDD_bound)
## G: positive-branch closed form of Lean `hform` (matanDD_pos)

checks=1004 failures=0
```

说明：`slack` = 网格内点（排除两端）到槽边界的精确最小余量。端点余量恒 0 是**构造性**的
（端点括线就是把同一条 `matan` 括线代入 `lkBMDpt`，故与真值括线的端点表达式逐字相同），
并非"贴边"。`width` 就是 `matanD`/`matanDD` 在该槽上的真实变化量（例如
`t=[-0.005928,-0.003388]` 上 `matanD ≈ -1/3 + 2t/5` 变化 1.03e-3），说明端点路线本身紧。

---

## 3. 发射器接法（负支/跨零叶，模板只换引理名）

设叶片 `t` 槽 `TI`（`(-1:ℚ) < TI.lo ≤ TI.hi`）。

**m 值槽**（不变，已落库）：`lkB_matan_transport` / `lkB_matan_neg_slot`
（`MatanNegKit`）或 `lkB_matan_cross`（跨零）。

**mD 槽**：两端各出一个 `matan` 点括线，然后
```lean
-- 负端点：lkB_matan_neg_pt 的 ql/qh 接口一步到 matanD 点括线
lkBMDneg_mem tI ql qh htm1 ht0 hq0 horder hq1 hql2 hqh2
-- 通用端点（含正支）：lkB_matanD_pt TI.lo Vl (lkBMDpt Vl TI.lo) hm hl0 hVl rfl
-- 槽组装（负支/跨零/正支通用；模板位 = g_mD_vf）
lkB_mD_vf TI MDl MDh hm horder hMDl hMDh                        -- 或 lkB_matanD_slot_neg（附 hz）
-- 只有端点 matan 括线时的一步式：
lkB_matanD_slot_from_matan TI Vl Vh hm horder hl0 hh0 hVl hVh
-- 在 0 处切分（上/下边 = -1/3）：
lkB_matanD_slot_zero_hi TI Vl hm horder hhi hl0 hVl
lkB_matanD_slot_zero_lo TI Vh hlo horder hh0 hVh
```

**mDD 槽**（**零新内容**，直接复用已落库）：
```lean
lkB_mDD_vf TI Dl Dh hm horder hDl hDh                            -- = 模板位 g_mDD_vf
-- 或端点 matan 括线一步式（已落库 MatanDDNegTransport）：
lkB_matanDD_slot_from_matan TI Vl Vh hm horder hl0 hh0 hVl hVh
-- 或端点 matanD 括线一步式（已落库）：
lkB_matanDD_slot_from_matanD TI MDl MDh hm horder hl0 hh0 hMDl hMDh
-- 在 0 处切分（已落库）：lkB_matanDD_slot_zero_hi / _zero_lo
```

**关键口径**：`lkB_matanD_ops_neg` / `lkB_matanDD_ops_neg`（槽级因子区间）
**不要再用**于这 255 叶（实测 0/204；宽度 450–1.8e5 vs 真值 0.40–0.45）——本文件的
`lkB_mD_vf` / `lkB_mDD_vf` 就是替换位。

---

## 4. 任务映射（工单 1–6）

1. **matanD 严格增**：✅ **做成了全局** `StrictMonoOn matanD (Set.Ioi (-1))`
   （不是负支分段）。`matanDD > 0` 全域证出（§2），`0` 处连续性借
   `matanD_hasDerivAt_zero`，无需另做极限。分段/跨零版本因此**不需要**。
2. **matanD 点括线**：✅ `lkB_matanD_pt`（分支无关，`-1 < tI`、`tI ≠ 0`，输出
   `QInterval` 形式与 `LeafKit.matanDD_pt_mem` 同构）；`tI = 0` 走
   `lkB_matanD_zero_mem = const (-1/3)`；负支另有 `lkBMDneg` / `lkBMDneg_mem`
   一步式（`lkB_matan_neg_pt` 同接口）。
3. **mD 槽组装**：✅ `lkB_matanD_slot_neg`（含 `hz : TI.hi ≤ 0`；因全局单调，
   该假设仅作面标注）+ 通用 `lkB_matanD_slot` / `lkB_matanD_transport` /
   `lkB_matanD_slot_from_matan`。
4. **mDD 槽（负支/跨零）**：✅ 直接复用已落库 `lkB_matanDD_slot_from_matan` /
   `_from_matanD` / `lkB_matanDD_slot`（前置与端点路线一致，**无需**另证）；
   仅补了命名/形状对齐 `lkB_mDD_slot` / `lkB_matanDD_slot_neg` /
   `lkB_matanDD_slot_cross`（`hz`/`hzlo`/`hzhi` 同属面标注，不参与证明）。
5. **消费形状**：✅ `lkB_mD_vf` / `lkB_mDD_vf`（`LeafGenKit.g_mD_vf` / `g_mDD_vf`
   的同参序负支镜像，发射器换名即可）。**不落库消费方**（本文件只到 kit 层）。
6. **验收**：✅ 见 §2（RC=0 / 0 error / 0 sorryAx / 24 条公理审计 / 1004 项精确自检）。

---

## 5. 口径与注意

- **`V` 的出处是入参**（`hV : V.mem (matan tI)`），本文件不对级数阶 `N` 做任何假设。
  真实叶 `t` 槽实测 `|t| ≤ 5.93e-3`（`u = √(-t) ≤ 7.70e-2`），落在已落库
  `lkB_matan_neg_pt`（N=5）的精度舒适区（其注释的 `u ≲ 0.25`）；细分研究用的是
  `N=17`，两者都满足本文件前置。若后续 `N` 再变，本文件零改动。
- **既有文件零改动**：未触碰 `MatanNegKit` / `MatanDDNegTransport` / `LeafKit` /
  `LeafGenKit` / `QInterval` / `Wt1TowerKit`；无定义改动，故无 DEF-FIX / SF 事项。
- **禁造边**：`#print axioms` 里无 `sorryAx` / `native_decide` / 自定义 `axiom`；
  文件尾审计即证据。`lkB_matanDD_zero_le_of_neg`、`lkB_matanDD_slot`、
  `nb12w_matan_bracket3`、`matanD_hasDerivAt_zero` 等全部是**引用**已落库结果。
- **未做的事**：`lkB_matanD_ops_neg` 的替换落库（属发射车道）；`wtspec` / 生成器
  改动（非本车道）；255 叶的批量发射（编排者调度）。
- 资源：单文件编译 4.45 s / 5.74 GB 峰值 RSS（低于 memlim 12 GB 与总闸 24 GB）；
  无 `lake build`、无地图仪器、并发 1。

---

## 6. 复跑

```bash
# 编译（单文件 + 三槽信号量 + PPID 自检 + memlim）
bash /tmp/wt1-matanD-mono-w1/scripts/compile_one.sh \
  Kepler/Text/TaylorSecond/MatanDMonoNegKit.lean c03

# 精确自检（1004 项；输入 = 细分研究的真实 t 槽表）
python3 -I /tmp/wt1-matanD-mono-w1/scripts/check_numeric.py \
  ~/c17_backup/lane_snapshots/wt1-subdiv-study-w1/out/neg_slots.tsv \
  /tmp/wt1-matanD-mono-w1/logs/check_numeric.txt

# patch 三相
cd ~/repos/kepler-conjecture-lean4 && git apply --check \
  /tmp/wt1-matanD-mono-w1/patch.diff
```

落库（编排者）：`git apply patch.diff` → 闸（模块 build + 岛协议 + 编排者亲跑
`#print axioms`；本文件已自带 24 条审计）→ 一笔 commit。
