# DELIVERY — uagkit-w1（K14 kit：UAGHHBM_p30 的两条 inline `is_scs_v39` 限制事实）

- 车道：`uagkit-w1`；基线 HEAD：`3cb72c17`（主仓 tracked 零改动，未 commit、未装 olean、未跑 `lake build`/`auto_gate`/地图仪器）
- 工单：K14 kit —— 真证 `isScsV39 (restrictionCs1V39 s i j c)` 与 `isScsV39 (restrictionCs2V39 s i j c)`（HOL `UAGHHBM.hl` 体内联子目标，非具名引理；scout 判词见 `docs/archive/scouts/text-closure-matrix-2026-11-12.md` §2.13）
- 产物：`patch.diff`（a/ b/ 同路径，`git apply --check` OK）、`Evidence.md`、`logs/`、`src/LocalAuto30.lean`（落库后应得文件全文）、`probe/LocalAuto30.lean`（探针版，仅多末尾 probe 块）

## 交付内容（单一文件 `lean/Kepler/Text/LocalAuto30.lean`，+378/−7）

插入位置：Section H（master `UAGHHBM_p30`）之前的新小节 “Section G′”，连同 `UAGHHBM_p30` 的 NEEDS 注记改写（原注记称两事实“not present in any importable lane”，已过时）。

2 件主 helper（private）：

1. `isScs_restrictionCs1V39_p30 (s i j c) (hs : isScsV39 s) (hJ : ¬s.J i j) (ham : s.am i j ≤ c) (h2 : c ≤ s.b i j) : isScsV39 (restrictionCs1V39 s i j c)`
2. `isScs_restrictionCs2V39_p30 (s i j c) (hs : isScsV39 s) (hij : i % s.k ≠ j % s.k) (hJ : ¬s.J i j) (h1 : s.a i j ≤ c) (hbm : c ≤ s.bm i j) (hedge : (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k) → 2 < s.a i j ∨ 2 * h0 < s.b i j) : isScsV39 (restrictionCs2V39 s i j c)`

7 条随之解锁的 private 引理：`psort_symm_p30`、`override_symm_p30`、`periodic2_override_p30`、`am_psort_p30`、`bm_psort_p30`、`J_eq_of_psort_p30`、`psort_diag_succ_p30`。

## 假设集选取理由（与 `subdivV39` 四个分支对齐，供本体消费方直接使用）

- cs1 出现在 subdiv 分支 `c < s.bm i j`（此时 `s.am i j < c`）与 `s.bm i j ≤ c < s.b i j`（此时 `s.am i j ≤ s.bm i j ≤ c`）：两分支都有 `s.am i j ≤ c`（→ `ham`）与 `c ≤ s.b i j`（→ `h2`）。`hJ` 用于杀掉 `J`-值合取的 override 分支（psort 等值点上 `s.J x y = s.J i j`，与 `¬s.J i j` 矛盾）。
- cs2 出现在分支 `c ≤ s.am i j`（有 `c ≤ s.bm i j`）与 `s.am i j < c < s.bm i j`（有 `c < s.bm i j`）：两分支都有 `c ≤ s.bm i j`（→ `hbm`）。`hij`+`h1` 供 `2 ≤ c`（复用已绿 `C_LE_2_IS_SCS_p30`）；ncard 合取在唯一被 override 的 psort 命中点上用 `hedge`（该点必为边对，`psort_diag_succ_p30`）。
- 未来本体证 `UAGHHBM_p30` 时，按 `subdivV39` 的 if 链逐分支调用即可，无需另立条件。

## 验证（机器证据，详见 Evidence.md 与 logs/）

- clean 版单文件直编（`lake env lean`，无 `-o` 纯 typecheck）：RC=0，**error 0**，唯一 warning 为在案 `UAGHHBM_p30` 的 `sorry`（本体冻结，未触碰）。
- 探针版（clean + 末尾 `#check`/`#print axioms` 块，同一文件内引用 private 名）：RC=0，两件 axioms 均 = **`[propext, Classical.choice, Quot.sound]`**（pit 14 双检：error 0 + axioms）。
- `git apply --check patch.diff`：OK（+378/−7，仅 LA30 一个文件）。
- 注释深度核查（pit 1）：`/-` 87 = `-/` 87。
- 禁违例自查：无新 `axiom`/`sorry`/`admit`/`native_decide`；陈述为既有定义的直接实例（HOL 原句 inline 子目标，无陈述可改）；未动本体。

## 体量与止损

scout EST kit 120–250 行；实测主 helper 两件约 250 行 + 支撑引理 7 条约 110 行（diff 378 插入行）。未触发 §7 止损（单件 ≪450 行，无结构性卡死；三轮迭代均为常规 elaboration 修正：`obtain` 清除假设、同 if 双写 `rw` 坍缩、calc `.symm` 方向）。

## UNRESOLVED / 后续

- `UAGHHBM_p30` 本体（1,585 HOL / EST 800–1,300）仍 `sorry`，不在本车道范围；现其一层 28 上游全绿 + 2 inline 事实已备，本体仅剩四分支 transfer 组装。
- 本 lane 未跑 `lake build` 模块步与岛协议（§4 禁 `lake build`；单文件直编 + axioms 双检已覆盖本 diff 的验证面），落库闸由编排者执行。
