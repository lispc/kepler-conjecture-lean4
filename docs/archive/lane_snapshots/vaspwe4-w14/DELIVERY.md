# DELIVERY — vaspwe4-w14（VASYYAU 闸族 V14：`LEMMA_PWE4_p23`）

## 0. 判词

**PASS（目标件真证；VASYYAU 簇闭环）**。`lean/Kepler/Text/LocalAuto23Vas.lean` 中
`LEMMA_PWE4_p23`（HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:3648-3922`，
275 行）的 `sorry` 已真证：

```
'Kepler.Text.LEMMA_PWE4_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 岛编：RC=0，`error` 计数 **0**，`declaration uses sorry` **1 → 0**
  （全文件 `^\s*sorry\s*$` 计数 = 0）。本模块 **14 条公开声明全部零 sorryAx**。
- 探针：目标件标准三；**全部 14 名 axioms 逐一 = 标准三**（见 Evidence E3）。
  与 HEAD 基线逐行 diff：**仅 PWE4 一行变化**（去掉 `sorryAx`），其余 13 行逐字节相同。
- patch：单文件 **+308 / −1**（`patch.diff`，sha1 `c564cd8c…`），单 hunk
  `@@ -3832,6 +3832,313 @@`；干净 HEAD worktree（`b87f947a`）`git apply --check -p1` **RC=0**；
  主仓新 HEAD `128dea1a`（docs-only，未碰本文件）上亦 **RC=0**。
- 陈述逐字未动（14 行 statement 与 HEAD `diff` 为空，Evidence E5）。
- 删除面**恰 = `LEMMA_PWE4_p23` 一条 `sorry`**（HEAD 行 3835）；其余 13 条声明一字未动
  （1..3834 行与 HEAD 逐字节相同）。
- 未新增 `axiom` / `sorry` / `admit` / `native_decide`（新增行 grep 零命中）；
  未新增任何 `theorem`/`def` 声明（308 行全为 PWE4 证明体）。

## 1. HOL ↔ Lean 对照

HOL 段：`JOTSWIX.hl:3648-3922`（`LEMMA_PWE4`）。证明骨架与 V13 `PWE3`（:3370-3647）
同族，**hypothesis 组合为镜像**（`a(p+3)p = 2` 与 `a p (p+1) = 2*h0` 互换，
`hd1/hd2` 的边互换）。逐步骤对照：

| HOL 步 | HOL 行 | Lean 对应 |
|---|---|---|
| `LEMMA_PWE4` 陈述 | 3648-3677 | `LEMMA_PWE4_p23`（陈述与 HEAD 逐字同） |
| `COMMENT "edge lengths"`：`b(p+3,p+4)=2h0 ∧ b(p,p+1)=cstab ∧ b(p+2,p+3)≤cstab` | 3724-3740 | 新私有 `hb31 : s.b (p+3) p = 2*h0`（`ha30 = 2` + `hab (p+3)` + 周期搬迁）与 `hb01 : s.b p (p+1) = cstab`（`ha01 = 2*h0` + `hab p`）；`hd23_le`（`hbnd` + `hbc`） |
| 长对角 case split `#3.55 <= dist(v(p+2),v p)` | 3771 | `by_cases hlong : (3.55:ℝ) ≤ dist (v p) (v (p+2))` |
| `get_main_nonlinear "2073661826"`，六参 `norm(v(p+3)),norm(v(p+2)),norm v p, dist(p+2,p), dist(p+3,p), dist(p+3,p+2)` | 3772 | `h207 := h "2073661826"`；def `mainEstimate_2073661826`（LocalAuto1:1520）。`hdelta4neg`：y5 上界 `2.52` 来自 `b(p+3,p)=2h0`，y6 下界 `2.52` 来自 `hd2`、上界 `3.01` 来自 `hd23_le` |
| `DIHV_EQ_DIH_Y` + `dih_y_sym` + `delta4_y_imp_obtuse` | 3791-3798 | `DIHV_EQ_DIH_Y_4PT_B`（LocalAuto38Bridge:600）+ 私有 `vas10_dihY_swap23`（本文件:2692）+ 私有 `vas10_obtuse_of_delta4`（:2674） |
| 短支：`vv_split_azim_generic` + 两条 `AZIM_DIHV_SAME_STRONG` | 3813-3833 | `vv_split_azim_generic_p22` + `AZIM_DIHV_SAME_STRONG`（同 PWE3） |
| `LINDIH_11` 六参 `norm vp, norm(v(p+1)), norm(v(p+2)), dist(p+1,p+2), dist(p,p+2), dist(p,p+1)` | 3854 | `LINDIH_11_p23`（本文件:3466）；`y4 = 2` 来自 `hd1`（`dist(v(p+2),v(p+1)) = 2`），`y6 = dist(vp,v(p+1)) ∈ [2h0, cstab]` |
| `get_main_nonlinear "5550839403 delta"`，六参 `norm vp, norm(v(p+3)), norm(v(p+2)), cstab, dist(p,p+2), dist(p,p+3)` | 3874 | `h555d := h "5550839403 delta"`；def LocalAuto1:1472 |
| `get_main_nonlinear "5550839403"`（结论 `dihY < 2.0`） | 3884 | `h555 := h "5550839403"`；def LocalAuto1:1478 |
| `dih_y_mono`（y4: `cstab` ↓ `dist(p+3,p+2)`） | 3888 | `dih_y_mono_p22`（LocalAuto22:4554） |
| 尾：`dih_y(B) + dih_y(A) < 3.1 < pi` | 3912-3918 | `linarith [Real.pi_gt_d2]`（2.0 + 1.1 = 3.1 < 3.14） |

### 1.1 与 PWE3 的镜像差异（任务要求突出）

1. **长对角 registry 首位顶点换代**：PWE3 用 `2073661826` 于 `(p+1)`
   （`norm(v(p+1)),norm(v(p+2)),norm v p, dist(p+2,p), dist(p+1,p), dist(p+1,p+2)`）；
   PWE4 同 registry 于 `(p+3)`
   （`norm(v(p+3)),norm(v(p+2)),norm v p, dist(p+2,p), dist(p+3,p), dist(p+3,p+2)`）。
   y5 的 `≤2.52` 上界在 PWE3 来自 `b p (p+1) = 2h0`，在 PWE4 来自
   **`b(p+3,p) = 2h0`**（旧 `hb31c` 的镜像：新私有 `hb31`，由 `ha30 = 2` 反证 `hab` 第二支 +
   `b`/`a` 周期搬迁 `(p+3)+1 ≡ p (mod 4)`）。
2. **短支 A/B 角色互换**：PWE3 的 A 侧（`(p+1)`）用 `5550839403` 双盒（`y4=cstab`）
   + `dih_y_mono`，B 侧（`(p+3)`）用 `LINDIH_11`（`y4=2` 来自 `hd1`）；
   PWE4 反转：**A 侧（`(p+1)`）`LINDIH_11`**（`y4 = dist(p+1,p+2) = 2` 来自 `hd1`），
   **B 侧（`(p+3)`）`5550839403` 双盒 + `dih_y_mono`**（`y4' = cstab ≥ dist(p+3,p+2)`）。
   两侧的 `deltaY > 0` 见证都走 `g482w3_deltaY_pos`（`hncopA`/`hncopB`）。
3. **`y6` 下界来源互换**：PWE3 的 `LINDIH_11` 在 `(p+3)`，`y6 = dist(vp,v(p+3))` 下界
   `2h0` 来自 `ha30 = 2h0`；PWE4 的 `LINDIH_11` 在 `(p+1)`，`y6 = dist(vp,v(p+1))`
   下界 `2h0` 直接来自 `ha01 = 2h0`，上界 `cstab` 来自新推 `hb01`。
4. **`DIHV_EQ` 桥参数**：PWE4 为 `DIHV_EQ_DIH_Y_4PT_B 0 (v(p+3)) (v p) (v(p+2))`，
   随后 `dist_zero_left`×3 + `vas10_dihY_swap23 (‖v(p+3)‖) (‖v p‖) (‖v(p+2)‖)
   (dist(vp,v(p+2))) (dist(v(p+3),v(p+2))) (dist(v(p+3),v p))` + `dist_comm (v p) (v(p+2))`，
   摆成 registry 形状 `dihY A C B D G E`。
5. **新私有 `hncol_p3'`（6 行）**：`g482w3_deltaY_pos` 的入参是集合字面序
   `{0, u1, u2, u3}`，长支需要 `{0, v(p+3), v(p+2), v p}`，而已有 `hncol_p3` 是
   `{0, v(p+3), v p, v(p+2)}`；用集合外延桥接（不改旧件，无新公理）。

## 2. 依赖 axioms（目标件与全体消费件）

`#print axioms Kepler.Text.LEMMA_PWE4_p23`
= **`[propext, Classical.choice, Quot.sound]`**（标准三，零 `sorryAx`）。

`logs/axioms_probe.lean` 一次探全部 **14** 条公开声明，新件输出（`logs/axioms_new.log`）：

```
MOD_4_CASES_p23              [propext, Quot.sound]
PERIODIC_INJ_MOD_p23         [propext, Quot.sound]
ab4_assumption_reduction_p23 [propext, Classical.choice, Quot.sound]
ab4_assumption_reduction2_p23 / _sym_p23 / deform_azim_sum_p23
NEHXMWH_p23 / BZQNDMN_p23 / JOTSWIX_p23
LEMMA_PWE1_p23 / PWE2 / PWE3 / PWE4 / LINDIH_11_p23
                             [propext, Classical.choice, Quot.sound]
```

即 **14/14 标准三，模块零 sorryAx**。与 HEAD 基线（`logs/axioms_head.log`）逐行 diff
= **仅 1 行**：

```
< 'Kepler.Text.LEMMA_PWE4_p23' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
---
> 'Kepler.Text.LEMMA_PWE4_p23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. 行数与构造

- patch：**+308 / −1**（单文件 `lean/Kepler/Text/LocalAuto23Vas.lean`；308 行证明体，
  删除 `sorry` 1 行）。文件 3837 → 4144 行。
- 新证明体：`LocalAuto23Vas.lean:3835-4142`（`have h207` 至 `linarith [Real.pi_gt_d2]`，
  308 行），< 450 行软线。
- 新增声明：**0**（无新 `theorem`/`lemma`/`def`；私有 `hncol_p3'`/`hb31` 等均为 inline `have`）。

## 4. 删除面

恰 1 条：HEAD `LocalAuto23Vas.lean:3835` 的 `LEMMA_PWE4_p23` 的 `sorry`
（patch 唯一 `-` 内容行 = `-  sorry`）。其余 13 条声明及其证明体逐字节未动
（`1..3834` 行与 HEAD diff 为空）。

## 5. 限制与协议

- 单 lean 进程（`orch_guard.sh`：`GUARD_LEAN_MAX=2` / `GUARD_MEM_MAX_GB=20`，
  `guard_wait` 输出 `[guard] go (lean=0 rss=0.0GB p=1)`）；岛编 `-o` 落
  `/tmp/vaspwe4-w14/build/`，主仓 `.lake` 只读、mtime 未变。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；主仓 tracked 零改动
  （`git status --short` = 0 行）。
- 编译：219.33 s real，peak RSS 8,353,562,624 B（8.35 GB），swaps 0；
  warnings 11 条全部为 HEAD 既有类型（`push_neg`×3、`unusedSimpArgs`×4、
  `Set.mem_diff`×4，行号随插入位移；PWE4 的 sorry warning 已消失）。

## 6. UNRESOLVED

无（本件）。附注两条，供编排者落库时核对：

1. 主仓 HEAD 在本车道工作期间由 `b87f947a` 前进到 `128dea1a`
   （docs-only，`git diff b87f947a..128dea1a -- lean/Kepler/Text/LocalAuto23Vas.lean` 为空）；
   patch 以 `b87f947a` 为基线，`git apply --check -p1` 在 `b87f947a` 与 `128dea1a` 上均 RC=0。
2. 收尾复查（04:54）主仓出现 `M lean/Kepler/Text/LocalAuto22.lean`（+331/−0，mtime 04:54），
   **非本车道产物**（本车道全程未写该文件；所有编辑仅落 `/tmp/vaspwe4-w14-wt` 与快照），
   与落库 patch 的单文件面（`lean/Kepler/Text/LocalAuto23Vas.lean`）互不相交。
