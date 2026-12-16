# vasdas-w5 — `deform_azim_sum_p23` 真证

**判词：LANDED-READY（目标件已真证，标准三，零 `sorryAx`）**

- 目标件：`Kepler.Text.deform_azim_sum_p23`（HOL `JOTSWIX.hl:1084-1170`）
- 文件：`lean/Kepler/Text/LocalAuto23Vas.lean`（唯一改动文件）
- 起点：`849bc66d`（worktree `/tmp/vasdas-w5-wt`）；补丁在 `71b141f3d` 上
  `git apply --check -p1` 亦 RC=0（仅 docs 前进，目标文件上下文同）
- patch：`patch.diff`（104 行，`+92 / −1`，单文件）
- 编译：岛编 RC=0，`error` 计数 **0**，除 10 条既有 sorry 外零警告
- 目标件 axioms：`[propext, Classical.choice, Quot.sound]`
- 删除面：恰好 1 行 `-  sorry`；`declaration uses sorry` 11 → 10
- 其余 13 名 axioms：与 HEAD 逐行相同（`diff` 只有目标件那一行）
- 件规模：新增证明 92 行（< 450 止损线）
- 主仓 tracked / `.lake` 零写入（主仓目标 olean mtime 仍 `Nov 13 22:14`，未覆盖）
- 禁项：新增行零 `axiom`/`admit`/`native_decide`/`sorry`；陈述逐字未动
  （`301-321` 行新旧 `diff` 空）
- UNRESOLVED：无

## 1. 验收证据（三件套）

| 项 | 结果 | 日志 |
|---|---|---|
| ① 模块岛编 | `RC=0` / `error: 0` / 无 linter 警告 | `logs/c2.log` |
| ② `#print axioms` 目标件 | `[propext, Classical.choice, Quot.sound]` | `logs/ax_NEW.log` |
| ③ 其余 13 名 axioms 对比 HEAD | **逐行相同**（`diff` 只有目标件那一行） | `logs/ax_HEAD.log` vs `logs/ax_NEW.log`，`logs/ax_diff.log` |

岛编命令（1 lean 进程，`orch_guard.sh` 放行后 `nice -n 19`）：

```
LEAN_PATH="<主仓 .lake/build/lib/lean>:<mathlib/batteries/aesop/Qq/... 各自 .lake/build/lib/lean>"
lean -R /tmp/vasdas-w5-wt/lean -o /tmp/vasdas-w5-wt/lean/Kepler/Text/LocalAuto23Vas.olean \
     /tmp/vasdas-w5-wt/lean/Kepler/Text/LocalAuto23Vas.lean      # RC=0
```

探针走 `/tmp/vasdas-w5/lp` 的 symlink farm（主仓 `.lake` 的 `Kepler/` 全树镜像，仅
`LocalAuto23Vas.olean` 为本车道新产物），不写主仓 `.lake`。

`logs/c2.log`：`error` 计数 0；`declaration uses sorry` = 10（HEAD 11，见
`b/LocalAuto23Vas.start.lean` 的 `^  sorry` 计数 11；与 V4 交付证据的 HEAD 11 条一致）。

### axioms 逐行对比

```
deform_azim_sum_p23               : [propext, sorryAx, Classical.choice, Quot.sound]  →  [propext, Classical.choice, Quot.sound]
MOD_4_CASES_p23                   : [propext, Quot.sound]                              →  不变
ab4_assumption_reduction_p23      : [propext, Classical.choice, Quot.sound]            →  不变
PERIODIC_INJ_MOD_p23              : [propext, Quot.sound]                              →  不变
ab4_assumption_reduction2_p23     : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
ab4_assumption_reduction_sym_p23  : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
NEHXMWH_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
BZQNDMN_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
JOTSWIX_p23                       : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE1_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE2_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LINDIH_11_p23                     : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE3_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
LEMMA_PWE4_p23                    : [propext, sorryAx, Classical.choice, Quot.sound]  →  不变
```

## 2. 陈述未动

`sed -n '301,321p'` 新旧逐字节 `diff` → 空（声明到 `:= by` 的 17 行一行未动）。
`patch.diff` hunk 头 `@@ -319,7 +319,98 @@`（默认 3 行上下文）：唯一删除行是旧第
322 行的 `  sorry`，其余 `-` 行只有 `--- a/...` 文件头；第 1–321 行零改动。
目标件 doc comment 里的 `NEEDS: ...` 历史注记按删除面纪律**未改**（doc-only 刷新可另开一笔）。

## 3. 证明结构（HOL 步 ↔ Lean 步）

HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:1084-1170`；Lean 证明段
`LocalAuto23Vas.lean:322-413`（92 行）。

| HOL 步 | HOL 行 | Lean 对应 |
|---|---|---|
| `REPEAT WEAKER_STRIP_TAC` | 1105 | 定理形参即 hdef/ha4/hc2/hc3/hc4/hsum/hcase |
| `deformation` 展开取 `0 ∈ Ioo`、四点连续、`f vᵢ 0 = vᵢ` | 1106-1113 | `h0mem := hdef.1`；`hcont := hdef.2.1`；`hfix0 := hdef.2.2`；`hct1..4`/`hf1..4` |
| `CONTINUOUS_PRESERVE_COLLINEAR` ×3（`f v2`/`f v3`/`f v4` 对 `f v1`） | 1107-1110, 1114-1115 | `CONTINUOUS_PRESERVE_COLLINEAR (0) (f v1) (f v2/v3/v4) 0 hct1 hcti hnc12/13/14` → `e12/e13/e14` |
| `abs (&0 - r) = abs r` | 1116 | `by rwa [zero_sub, abs_neg]`（在最终窗口内统一换算） |
| `epsilon_triple e' e'' e'''` | 1117 | `epsilon_triple_p21 e12 e13 e14` → `eA`（三个非共线半径合并） |
| `WNWSHJT_ALT v4 v1 v3 f --e e (pi - azim 0 v1 v2 v3)`（左支） | 1123-1132 | `WNWSHJT_ALT_p21 v4 v1 v3 f (-e) e (Real.pi - azim 0 v1 v2 v3) hdef4 hc3 hc4 h134pos hlt` |
| `WNWSHJT_ALT v3 v1 v2 f --e e (pi - azim 0 v1 v3 v4)`（右支） | 1140-1149 | `WNWSHJT_ALT_p21 v3 v1 v2 f (-e) e (Real.pi - azim 0 v1 v3 v4) hdef3 hc2 hc3 h123pos hlt` |
| `epsilon_triple e'''' e''''' e1` | 1152 | `epsilon_pair_p21 eA es` → `eB`（本路线只需两个半径，见「路线差异」） |
| `TYPIFY e'''''' EXISTS_TAC`；逐 `t` 拆非共线三连 | 1153-1160 | `refine ⟨eB, heB, fun t ht => ?_⟩`；`h12/h13/h14 t` |
| `MATCH_MP_TAC Fan.sum3_azim_fan`（`ONCE_REWRITE_TAC[EQ_SYM_EQ]` 后） | 1161-1170 | `(sum3_azim_fan (x := 0) (v := f v1 t) (u := f v2 t) (w1 := f v3 t) (w2 := f v4 t) hxv hnc2t hnc3t hnc4t hsum_t).symm` |
| （HOL 未显式处理 `f v1 t ≠ 0`；Lean `sum3_azim_fan` 需要） | — | `hxv : f v1 t ≠ 0 := fun hzero => hnc2t (collinear3_of_eq ... hzero)` |

**路线差异**（均为等价简化，不改陈述）：

1. HOL 首个 `WNWSHJT_ALT v4 v1 v2 f --e e pi`（1119-1122）只给
   `0 < azim ... ∧ azim ... < pi`，而它进入最终窗口后**未被任何一步消费**（HOL
   `sum3_azim_fan` 的四前提 = 和 < 2π + 三个非共线，无正性前提；见
   `reference/flyspeck/text_formalization/fan/fan.hl:1597-1603`）。Lean 路线省去该
   冗余调用，半径合并从「triple+triple」降为「triple+pair」。
2. Lean `sum3_azim_fan` 比 HOL 多一个 `v ≠ x` 形参 ⇒ 从 `hnc2t` 反推
   `f v1 t ≠ 0`（若 `f v1 t = 0` 则 `{0, f v1 t, f v2 t} = {0, f v2 t}` 共线，
   用 `Kepler.Geom.collinear3_of_eq` 直接得矛盾）。

## 4. 用到的既有件（名字 + 位置 + axioms）

| 件 | 位置 | `#print axioms` |
|---|---|---|
| `CONTINUOUS_PRESERVE_COLLINEAR` | `Kepler/Text/LocalAuto6.lean:6928` | `[propext, Classical.choice, Quot.sound]` |
| `WNWSHJT_ALT_p21` | `Kepler/Text/LocalAuto21.lean:3471` | `[propext, Classical.choice, Quot.sound]` |
| `sum3_azim_fan` | `Kepler/Text/TopologyFan.lean:1137` | `[propext, Classical.choice, Quot.sound]` |
| `deformation_subset_p14` | `Kepler/Text/LocalAuto14.lean:3625`（HOL `deformation_subset`） | `[propext, Classical.choice, Quot.sound]` |
| `epsilon_triple_p21` | `Kepler/Text/LocalAuto21.lean:436` | `[propext, Classical.choice, Quot.sound]` |
| `epsilon_pair_p21` | `Kepler/Text/LocalAuto21.lean:429` | `[propext, Classical.choice, Quot.sound]` |
| `collinear3_of_eq` | `Kepler/Geom/Azim.lean:121` | `[propext, Classical.choice, Quot.sound]` |
| `azim`（def） | `Kepler/Geom/Azim.lean:58` | `[propext, Classical.choice, Quot.sound]` |

`Deformation` 用投影 `hdef.1 / hdef.2.1 / hdef.2.2`（**注意**：`obtain ⟨…⟩ := hdef`
会把 `hdef` 从上下文清除，后续 `deformation_subset_p14 … hdef` 会 unknown identifier；
本车道改用投影保留原假设）。

## 5. 删除面 / 禁项扫描

```
$ git -C /tmp/vasdas-w5-wt diff --numstat
92	1	lean/Kepler/Text/LocalAuto23Vas.lean

$ git diff | grep '^-' | grep -v '^---'
-  sorry

$ git diff | grep '^+' | grep -nE '\b(axiom|admit|native_decide|sorry)\b'
(无输出)
```

## 6. patch 可应用性

```
$ cd /tmp/vasdas-w5-check2 && git apply --check -p1 …/patch.diff   # HEAD = 849bc66d
RC=0
$ cd /tmp/vasdas-w5-check   && git apply --check -p1 …/patch.diff   # 主仓当前 HEAD = 71b141f3d
RC=0
```

## 7. 根面影响

`LocalAuto23Vas` 是 DAG sink：全树 `rg 'import Kepler.Text.LocalAuto23Vas'` 零命中
（除自身），无人 import ⇒ 不在 `Kepler.Final`/`Assembly` 闭包，根面 589 不受影响。

## 8. UNRESOLVED

无。
