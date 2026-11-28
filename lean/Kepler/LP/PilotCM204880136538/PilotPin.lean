/-
  Kepler/LP/PilotCM204880136538/PilotPin — lp-pin-1c-w1 单叶 pin pilot
  （DEF-FIX `lp-id-binding` 阶段 1c；章程 docs/def-fix-charters/lp-id-binding/charter.md §5.5）。

  对象：记录 id `"204880136538_t0000"`（`LPIds.lean:223` root 段 chunk 00 首条；
  骨架叶 `LPLeafRoot00.lean:18` 的 `lpT204880136538t0000`）。

  本模块 = 产物模块第 6 件（`def pin`）的手写样板：五元组字段
  `(lp, d, Y, D, G)` 来自同目录 `Data.lean`（socert `--col-major` 产物），
  两个合取项 `check`/`bound` 来自 `Assembly.lean`（`dual_check`/`gamma_lt`，
  SoPlex 精确对偶，AUTO-GENERATED），`graphId`/`ti`/`idCanonical` 是
  `LPSchema.lpRecordId` 的规范钉定（id = `"<graphId>_t<ti:04d>"`）。

  灌装形态（生成器模板）：本文件全部内容可机械发射——前 5 件由 socert 输出，
  `graphId`/`ti` 由记录 id 反解（`f"{hid}_t{ti:04d}"`），`idCanonical` 恒为
  `by decide`，`check := dual_check` / `bound := gamma_lt` 按名转发。
-/
import Kepler.LP.PilotCM204880136538.Assembly
import Kepler.Text.LP.LPSchema

namespace Kepler.LP.PilotCM204880136538

open Kepler.Text.LP

/-- 记录 `"204880136538_t0000"` 的 id 钉定 pin（bound 支）。
`idCanonical` 由内核 `decide` 闭合 `"204880136538_t0000" = lpRecordId
"204880136538" 0`；跨记录借用本 pin 是类型错误（见 `../Negative.lean`）。 -/
def pilotPin : LpTerminalPin "204880136538_t0000" where
  graphId := "204880136538"
  ti := 0
  idCanonical := by decide
  lp := Kepler.LP.PilotCM204880136538.lp
  d := Kepler.LP.PilotCM204880136538.d
  Y := Kepler.LP.PilotCM204880136538.certY
  D := Kepler.LP.PilotCM204880136538.certD
  G := Kepler.LP.PilotCM204880136538.certG
  check := Kepler.LP.PilotCM204880136538.dual_check
  bound := Kepler.LP.PilotCM204880136538.gamma_lt

/-- 钉定形谓词成立（灌装叶的新目标形；`Nonempty` 见证即 `pilotPin`）。 -/
theorem pilotPinned : LpTerminalCertifiedPinned "204880136538_t0000" :=
  ⟨pilotPin⟩

/-- 单行转发到冻结陈述（旧叶目标形；`LpTerminalPin.toCertified` 是唯一的
pin → `LpTerminalCertified` 出口，叶闭合模板即此行）。 -/
theorem pilotCertified : LpTerminalCertified "204880136538_t0000" :=
  LpTerminalPin.toCertified pilotPin

end Kepler.LP.PilotCM204880136538
