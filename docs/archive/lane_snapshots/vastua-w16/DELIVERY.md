# DELIVERY — vastua-w16（VASYYAU V16，`TUAPYYU_kit`）

**判词：PASS**

- 起点 HEAD：`08b1bec4e9cfc4427e86446ac83908461bce2815`（worktree `/tmp/vastua-w16-wt`，detached）
- 产物：`lean/Kepler/Text/VasMasterKit.lean` **+26 / −0**（183 → 209 行），单文件 patch
- patch：`patch.diff`（42 行 unified diff）；在干净 HEAD 08b1bec4 worktree 上
  `git apply --check -p1` RC=0
- 主仓 tracked 文件零改动（`git status --short` 空）

## 1. 交付内容

1. `import Kepler.Text.VasTuaKit`（无环：VasTuaKit 及其依赖闭包不 import 本文件；
   全树 rg 仅本文件注释自指）。
2. `theorem TUAPYYU_kit (h : main_nonlinear_terminal_v11) : …`
   —— HOL `VASYYAU.hl:524-646` 的 `TUAPYYU`（`TUAPYYU_concl` 陈述 + `:640-646` 六行装配）。

## 2. 陈述同形性（与 LA1 `TUAPYYU_concl`）

- 陈述块 `VasMasterKit.lean:190-198` 与 `LocalAuto1.lean:5264-5272`
  **modulo 定理名逐字节相同**（`diff` RC=0；`b/LA1_stmt_norm.txt` vs `b/kit_stmt_norm.txt`，
  `b/stmt_diff.txt` 为空）。
- `#check` 膨胀类型串逐 token 相同（仅定理名不同；见 Evidence.md §3）。
- 探针内以 LA1 原文（去掉 `:= by / sorry`）为 expected type 的
  `example : (∀ (h : main_nonlinear_terminal_v11), ∀ (s : ScsV39) (v : ℕ → V3) (p : ℕ), …) := TUAPYYU_kit`
  类型检查通过（probe.lean:7-19）。
- 无前提重复/量词差异；`h : main_nonlinear_terminal_v11` 前提与量词序与 LA1 一致。
  结论形状 `dist (v p) (v (p+1)) = s.a p (p+1) ∨ dist (v p) (v (p+1)) = s.b p (p+1)`，
  与 HOL :524-533 一致。

## 3. HOL ↔ Lean 对照

| HOL (VASYYAU.hl) | Lean |
|---|---|
| `TUAPYYU_concl` :524-533 | LA1 `TUAPYYU_concl`（:5264）/ LA25 `TUAPYYU_concl_p25`（def） |
| `TUAPYYU1` :536-639 = `mk_imp(NEHXMWH1_concl, mk_imp(NEHXMWH_concl, TUAPYYU_concl))` | `VasTuaKit.TUAPYYU1_vaskit : NEHXMWH1_concl_p25 → NEHXMWH_concl_p25 → TUAPYYU_concl_p25`（已证，标准三） |
| `TUAPYYU` 装配 :640-646（`STRIP_TAC; MP_TAC TUAPYYU1; RESA_TAC; MP_TAC Jotswix.NEHXMWH; MP_TAC Jotswix.BZQNDMN; ASM_REWRITE_TAC`） | `TUAPYYU_kit`：`TUAPYYU1_vaskit hN1 hN2`，其中 `hN1 := BZQNDMN_p23`（`(p+3)` 槽 = `NEHXMWH1`），`hN2 := NEHXMWH_p23`（`(p+2)` 槽 = `NEHXMWH`） |

装配谓词对齐依据（按 def 体核对，非按名字猜）：

- `NEHXMWH1_concl_p25` 的 hang 槽 = `i % 4 ≠ (p + 3) % 4`；`BZQNDMN_p23` 的 hang 槽同为 `(p + 3)`。
- `NEHXMWH_concl_p25` 的 hang 槽 = `i % 4 ≠ (p + 2) % 4`；`NEHXMWH_p23` 的 hang 槽同为 `(p + 2)`。
- 两者其余参数序完全一致：`s FF v p` → `isScsV39 s` → `s.k = 4` → `v ∈ MMsV39 s` →
  `scsBasicV39 s` → `scsGeneric v` → hdg → hang。

## 4. 类型桥（唯一差异）

p25 def 的 `hFF` 槽类型为 `(Set.range fun i => (v i, v (i + 1)) : Set (V3 × V3)) = FF`，
p23 定理的 `hFF` 槽为 `(fun i : ℕ => (v i, v (i + 1))) '' Set.univ = FF`。
桥接 2 处：`by simpa only [Set.image_univ] using hFF`（`Set.image_univ : f '' univ = range f`）。
其余零桥、零 lambda 变形、零陈述改动。

## 5. 依赖 axioms（探针实测，回灌后主 `.lake`）

| 定理 | axioms |
|---|---|
| `Kepler.Text.TUAPYYU_kit` | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.WKZZEEH_kit`（重探，不变） | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.TUAPYYU1_vaskit` | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.NEHXMWH_p23` | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.BZQNDMN_p23` | `[propext, Classical.choice, Quot.sound]` |

零 `sorryAx`；`TUAPYYU_concl`（LA1, sorry 桩）未被证明体引用。

## 6. 编译与验证

- 岛编（worktree `lean/` root，`lake env lean -o … Kepler/Text/VasMasterKit.lean`）：
  **RC=0 / error 0 / warning 0**，4.09 s，peak RSS 5.85 GB（`logs/compile2.log`）。
- 文件内 `rg 'sorry|admit|axiom|native_decide'` 零命中；无 `error`。
- 编译前 `guard_wait`：lean=0 / rss=0.0 GB / pressure=1。
- olean 回灌已做：新 olean（445,072 B）装入主仓
  `.lake/build/lib/lean/Kepler/Text/VasMasterKit.olean`；旧 olean（435,928 B）备份于
  `b/VasMasterKit.olean.orig`。回灌后探针重跑仍标准三（`logs/probe2_mainlake.log`）。

## 7. 禁项自查

- 未新增 `axiom` / `sorry` / `admit` / `native_decide` / 假定理。
- 未改陈述（LA1 原文逐字）；未走 SF/DEF-FIX 通道（无需）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；仅单次 `lake env lean`（1 个 lean 进程）。
- 主仓 tracked 零改动；未 commit/push。

## 8. UNRESOLVED

无。
