/-
  Kepler/Text/LP/LPLeafRoot38 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T54644814609t0000
import Kepler.LP.M05.T145417188652t0000
import Kepler.LP.M05.T173964961969t0000
import Kepler.LP.M05.T20506357733t0000
import Kepler.LP.M05.T182974108931t0000
import Kepler.LP.M05.T85615374398t0000
import Kepler.LP.M05.T6556859463t0000
import Kepler.LP.M05.T227682305943t0000
import Kepler.LP.M05.T214036541082t0000
import Kepler.LP.M05.T117130907077t0000
import Kepler.LP.M05.T23332668924t0000
import Kepler.LP.M05.T6660879636t0000
import Kepler.LP.M05.T55709761055t0000
import Kepler.LP.M05.T193219892735t0000
import Kepler.LP.M05.T145553386177t0000
import Kepler.LP.M05.T166557812890t0000
import Kepler.LP.M05.T177619678483t0000
import Kepler.LP.M05.T135586623546t0000
import Kepler.LP.M05.T107410896242t0000
import Kepler.LP.M05.T242686241773t0000
import Kepler.LP.M05.T92412454462t0000
import Kepler.LP.M05.T199734348500t0000
import Kepler.LP.M05.T143490197689t0000
import Kepler.LP.M05.T209383594074t0000
import Kepler.LP.M05.T155002068139t0000
import Kepler.LP.M05.T78367381235t0000
import Kepler.LP.M05.T56975823616t0000
import Kepler.LP.M05.T57028723029t0000
import Kepler.LP.M05.T210985090668t0000
import Kepler.LP.M05.T117632659557t0000
import Kepler.LP.M05.T56733592193t0000
import Kepler.LP.M05.T28999863259t0000
import Kepler.LP.M05.T136711085642t0000
import Kepler.LP.M05.T128409369750t0000
import Kepler.LP.M05.T149919793346t0000
import Kepler.LP.M05.T3030501949t0000
import Kepler.LP.M05.T75714208327t0000
import Kepler.LP.M05.T235779219111t0000
import Kepler.LP.M05.T95889284337t0000
import Kepler.LP.M05.T32702658769t0000
import Kepler.LP.M05.T228017304880t0000
import Kepler.LP.M05.T224272986357t0000
import Kepler.LP.M05.T62691312697t0000
import Kepler.LP.M05.T224802474400t0000
import Kepler.LP.M05.T239738437746t0000
import Kepler.LP.M05.T31883145405t0000
import Kepler.LP.M05.T132488126545t0000
import Kepler.LP.M05.T162261457607t0000
import Kepler.LP.M05.T124835250377t0000
import Kepler.LP.M05.T165160620342t0000
import Kepler.LP.M05.T116025213862t0000
import Kepler.LP.M05.T111056886154t0000
import Kepler.LP.M05.T197012133789t0000
import Kepler.LP.M05.T209036887210t0000
import Kepler.LP.M05.T247750895701t0000
import Kepler.LP.M05.T188915233230t0000
import Kepler.LP.M05.T162760895482t0000
import Kepler.LP.M05.T129978330174t0000
import Kepler.LP.M05.T159546232469t0000
import Kepler.LP.M05.T86533139103t0000
import Kepler.LP.M05.T195176641874t0000
import Kepler.LP.M05.T217979307841t0000
import Kepler.LP.M05.T31388592646t0000
import Kepler.LP.M05.T147173482061t0000
import Kepler.LP.M05.T146937728227t0000
import Kepler.LP.M05.T233969585353t0000
import Kepler.LP.M05.T63872557861t0000
import Kepler.LP.M05.T188753636831t0000
import Kepler.LP.M05.T42276178345t0000
import Kepler.LP.M05.T238034142249t0000
import Kepler.LP.M05.T2705036527t0000
import Kepler.LP.M05.T72662933693t0000
import Kepler.LP.M05.T78016479029t0000
import Kepler.LP.M05.T227812330244t0000
import Kepler.LP.M05.T172538573929t0000
import Kepler.LP.M05.T40924627347t0000
import Kepler.LP.M05.T2356554318t0000
import Kepler.LP.M05.T232671152481t0000
import Kepler.LP.M05.T52725870980t0000
import Kepler.LP.M05.T251682461858t0000
import Kepler.LP.M05.T211583812249t0000
import Kepler.LP.M05.T10002820534t0000
import Kepler.LP.M05.T817128963t0000
import Kepler.LP.M05.T216007782585t0000
import Kepler.LP.M05.T2383491510t0000
import Kepler.LP.M05.T143047972973t0000
import Kepler.LP.M05.T226236913382t0000
import Kepler.LP.M05.T24381183180t0000
import Kepler.LP.M05.T162370584076t0000
import Kepler.LP.M05.T26556131358t0000
import Kepler.LP.M05.T70531534393t0000
import Kepler.LP.M05.T90648293900t0000
import Kepler.LP.M05.T148949798300t0000
import Kepler.LP.M05.T17011212474t0000
import Kepler.LP.M05.T8394065112t0000
import Kepler.LP.M05.T68155248381t0000
import Kepler.LP.M05.T122504922013t0000
import Kepler.LP.M05.T54632600688t0000
import Kepler.LP.M05.T56186006616t0000
import Kepler.LP.M05.T198697605583t0000
import Kepler.LP.M05.T323400723t0000
import Kepler.LP.M05.T171642662421t0000
import Kepler.LP.M05.T148961099626t0000
import Kepler.LP.M05.T115229583294t0000
import Kepler.LP.M05.T208550746681t0000
import Kepler.LP.M05.T61079000438t0000
import Kepler.LP.M05.T10846680547t0000
import Kepler.LP.M05.T212607117168t0000
import Kepler.LP.M05.T221816709996t0000
import Kepler.LP.M05.T100427111084t0000
import Kepler.LP.M05.T81550260652t0000
import Kepler.LP.M05.T76304261131t0000
import Kepler.LP.M05.T79452732110t0000
import Kepler.LP.M05.T227829465069t0000
import Kepler.LP.M05.T127090896958t0000
import Kepler.LP.M05.T88047847885t0000
import Kepler.LP.M05.T4683587166t0000
import Kepler.LP.M05.T219535987558t0000
import Kepler.LP.M05.T98751935251t0000
import Kepler.LP.M05.T208470656033t0000
import Kepler.LP.M05.T25959815822t0000
import Kepler.LP.M05.T191833227409t0000
import Kepler.LP.M05.T134527239553t0000
import Kepler.LP.M05.T88380276758t0000
import Kepler.LP.M05.T127044442881t0000
import Kepler.LP.M05.T98107109509t0000
import Kepler.LP.M05.T20248709757t0000
import Kepler.LP.M05.T35636814270t0000
import Kepler.LP.M05.T177584985290t0000
import Kepler.LP.M05.T108059394850t0000
import Kepler.LP.M05.T231357042241t0000
import Kepler.LP.M05.T75785570271t0000
import Kepler.LP.M05.T179174470517t0000
import Kepler.LP.M05.T169000513065t0000
import Kepler.LP.M05.T225476832874t0000
import Kepler.LP.M05.T80833969601t0000
import Kepler.LP.M05.T198790714585t0000
import Kepler.LP.M05.T229554917434t0000
import Kepler.LP.M05.T233232842892t0000
import Kepler.LP.M05.T70385155039t0000
import Kepler.LP.M05.T215810610091t0000
import Kepler.LP.M05.T175618380949t0000
import Kepler.LP.M05.T88677961641t0000
import Kepler.LP.M05.T3651202842t0000
import Kepler.LP.M05.T177201482710t0000
import Kepler.LP.M05.T126578552629t0000
import Kepler.LP.M05.T172969858081t0000
import Kepler.LP.M05.T163108821193t0000
import Kepler.LP.M05.T164007532955t0000
import Kepler.LP.M05.T217956294367t0000
import Kepler.LP.M05.T189231089112t0000
import Kepler.LP.M05.T160328650865t0000
import Kepler.LP.M05.T96354247497t0000
import Kepler.LP.M05.T70700603848t0000
import Kepler.LP.M05.T168832349575t0000
import Kepler.LP.M05.T212907258531t0000
import Kepler.LP.M05.T84550876199t0000
import Kepler.LP.M05.T133915305067t0000
import Kepler.LP.M05.T30498404t0000
import Kepler.LP.M05.T15039590081t0000
import Kepler.LP.M05.T133515728644t0000
import Kepler.LP.M05.T246641461506t0000
import Kepler.LP.M05.T224854309773t0000
import Kepler.LP.M05.T93595832142t0000
import Kepler.LP.M05.T230760723573t0000
import Kepler.LP.M05.T89382006373t0000
import Kepler.LP.M05.T138117241568t0000
import Kepler.LP.M05.T107113953868t0000
import Kepler.LP.M05.T131492308683t0000
import Kepler.LP.M05.T192043049535t0000
import Kepler.LP.M05.T235965476516t0000
import Kepler.LP.M05.T104694341617t0000
import Kepler.LP.M05.T243891676576t0000
import Kepler.LP.M05.T41182733788t0000
import Kepler.LP.M05.T10246044053t0000
import Kepler.LP.M05.T104209598666t0000
import Kepler.LP.M05.T110800122723t0000
import Kepler.LP.M05.T39394640476t0000
import Kepler.LP.M05.T201859398368t0000
import Kepler.LP.M05.T147925241225t0000
import Kepler.LP.M05.T118945149316t0000
import Kepler.LP.M05.T198159987037t0000
import Kepler.LP.M05.T30722808739t0000
import Kepler.LP.M05.T27624238792t0000
import Kepler.LP.M05.T28223526122t0000
import Kepler.LP.M05.T42846376926t0000
import Kepler.LP.M05.T232648035471t0000
import Kepler.LP.M05.T41619139148t0000
import Kepler.LP.M05.T38249799452t0000
import Kepler.LP.M05.T90594984026t0000
import Kepler.LP.M05.T209609159556t0000
import Kepler.LP.M05.T197181486803t0000
import Kepler.LP.M05.T159238077222t0000
import Kepler.LP.M05.T220312298058t0000
import Kepler.LP.M05.T243895949547t0000
import Kepler.LP.M05.T26276364168t0000
import Kepler.LP.M05.T53933485544t0000
import Kepler.LP.M05.T236014988796t0000
import Kepler.LP.M05.T172899520497t0000
import Kepler.LP.M05.T135717634341t0000
import Kepler.LP.M05.T224590384835t0000
import Kepler.LP.M05.T67789565639t0000
import Kepler.LP.M05.T180457131601t0000
import Kepler.LP.M05.T93761894974t0000
import Kepler.LP.M05.T221670223483t0000
import Kepler.LP.M05.T36286113131t0000
import Kepler.LP.M05.T231510975111t0000
import Kepler.LP.M05.T12265273447t0000
import Kepler.LP.M05.T170137880086t0000
import Kepler.LP.M05.T99316773820t0000
import Kepler.LP.M05.T34819681519t0000
import Kepler.LP.M05.T71537361147t0000
import Kepler.LP.M05.T58547596549t0000
import Kepler.LP.M05.T109080848406t0000
import Kepler.LP.M05.T214859469089t0000
import Kepler.LP.M05.T212460508254t0000
import Kepler.LP.M05.T6983130559t0000
import Kepler.LP.M05.T90624646525t0000
import Kepler.LP.M05.T68882570793t0000
import Kepler.LP.M05.T49971588273t0000
import Kepler.LP.M05.T41464593112t0000
import Kepler.LP.M05.T97142261053t0000
import Kepler.LP.M05.T194122158305t0000
import Kepler.LP.M05.T206174896006t0000
import Kepler.LP.M05.T142746366627t0000
import Kepler.LP.M05.T191795188516t0000
import Kepler.LP.M05.T5132216150t0000
import Kepler.LP.M05.T65181445023t0000
import Kepler.LP.M05.T150169799123t0000
import Kepler.LP.M05.T32415895839t0000
import Kepler.LP.M05.T145656570104t0000
import Kepler.LP.M05.T58110253360t0000
import Kepler.LP.M05.T168394289703t0000
import Kepler.LP.M05.T82078252633t0000
import Kepler.LP.M05.T110396446472t0000
import Kepler.LP.M05.T4789842121t0000
import Kepler.LP.M05.T21420298263t0000
import Kepler.LP.M05.T38688801566t0000
import Kepler.LP.M05.T163207779878t0000
import Kepler.LP.M05.T175220320724t0000
import Kepler.LP.M05.T176449347648t0000
import Kepler.LP.M05.T94334184103t0000
import Kepler.LP.M05.T98470142871t0000
import Kepler.LP.M05.T246993472805t0000
import Kepler.LP.M05.T165311950686t0000
import Kepler.LP.M05.T61291981881t0000
import Kepler.LP.M05.T99289612837t0000
import Kepler.LP.M05.T130411875925t0000
import Kepler.LP.M05.T217266471922t0000
import Kepler.LP.M05.T148082026335t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `54644814609_t0000`（easy_20#43）
M-05 pin: payload module `Kepler.LP.M05.T54644814609t0000` (packed .dat bound certificate). -/
theorem lpT54644814609t0000 : LpTerminalCertifiedPinned "54644814609_t0000" :=
  ⟨Kepler.LP.M05.T54644814609t0000.pin⟩

/-- `145417188652_t0000`（easy_20#44）
M-05 pin: payload module `Kepler.LP.M05.T145417188652t0000` (packed .dat bound certificate). -/
theorem lpT145417188652t0000 : LpTerminalCertifiedPinned "145417188652_t0000" :=
  ⟨Kepler.LP.M05.T145417188652t0000.pin⟩

/-- `173964961969_t0000`（easy_20#45）
M-05 pin: payload module `Kepler.LP.M05.T173964961969t0000` (packed .dat bound certificate). -/
theorem lpT173964961969t0000 : LpTerminalCertifiedPinned "173964961969_t0000" :=
  ⟨Kepler.LP.M05.T173964961969t0000.pin⟩

/-- `20506357733_t0000`（easy_20#46）
M-05 pin: payload module `Kepler.LP.M05.T20506357733t0000` (packed .dat bound certificate). -/
theorem lpT20506357733t0000 : LpTerminalCertifiedPinned "20506357733_t0000" :=
  ⟨Kepler.LP.M05.T20506357733t0000.pin⟩

/-- `182974108931_t0000`（easy_20#47）
M-05 pin: payload module `Kepler.LP.M05.T182974108931t0000` (packed .dat bound certificate). -/
theorem lpT182974108931t0000 : LpTerminalCertifiedPinned "182974108931_t0000" :=
  ⟨Kepler.LP.M05.T182974108931t0000.pin⟩

/-- `85615374398_t0000`（easy_20#48）
M-05 pin: payload module `Kepler.LP.M05.T85615374398t0000` (packed .dat bound certificate). -/
theorem lpT85615374398t0000 : LpTerminalCertifiedPinned "85615374398_t0000" :=
  ⟨Kepler.LP.M05.T85615374398t0000.pin⟩

/-- `6556859463_t0000`（easy_20#49）
M-05 pin: payload module `Kepler.LP.M05.T6556859463t0000` (packed .dat bound certificate). -/
theorem lpT6556859463t0000 : LpTerminalCertifiedPinned "6556859463_t0000" :=
  ⟨Kepler.LP.M05.T6556859463t0000.pin⟩

/-- `227682305943_t0000`（easy_20#50）
M-05 pin: payload module `Kepler.LP.M05.T227682305943t0000` (packed .dat bound certificate). -/
theorem lpT227682305943t0000 : LpTerminalCertifiedPinned "227682305943_t0000" :=
  ⟨Kepler.LP.M05.T227682305943t0000.pin⟩

/-- `214036541082_t0000`（easy_20#51）
M-05 pin: payload module `Kepler.LP.M05.T214036541082t0000` (packed .dat bound certificate). -/
theorem lpT214036541082t0000 : LpTerminalCertifiedPinned "214036541082_t0000" :=
  ⟨Kepler.LP.M05.T214036541082t0000.pin⟩

/-- `117130907077_t0000`（easy_20#52）
M-05 pin: payload module `Kepler.LP.M05.T117130907077t0000` (packed .dat bound certificate). -/
theorem lpT117130907077t0000 : LpTerminalCertifiedPinned "117130907077_t0000" :=
  ⟨Kepler.LP.M05.T117130907077t0000.pin⟩

/-- `23332668924_t0000`（easy_20#53）
M-05 pin: payload module `Kepler.LP.M05.T23332668924t0000` (packed .dat bound certificate). -/
theorem lpT23332668924t0000 : LpTerminalCertifiedPinned "23332668924_t0000" :=
  ⟨Kepler.LP.M05.T23332668924t0000.pin⟩

/-- `6660879636_t0000`（easy_20#54）
M-05 pin: payload module `Kepler.LP.M05.T6660879636t0000` (packed .dat bound certificate). -/
theorem lpT6660879636t0000 : LpTerminalCertifiedPinned "6660879636_t0000" :=
  ⟨Kepler.LP.M05.T6660879636t0000.pin⟩

/-- `55709761055_t0000`（easy_20#55）
M-05 pin: payload module `Kepler.LP.M05.T55709761055t0000` (packed .dat bound certificate). -/
theorem lpT55709761055t0000 : LpTerminalCertifiedPinned "55709761055_t0000" :=
  ⟨Kepler.LP.M05.T55709761055t0000.pin⟩

/-- `193219892735_t0000`（easy_20#56）
M-05 pin: payload module `Kepler.LP.M05.T193219892735t0000` (packed .dat bound certificate). -/
theorem lpT193219892735t0000 : LpTerminalCertifiedPinned "193219892735_t0000" :=
  ⟨Kepler.LP.M05.T193219892735t0000.pin⟩

/-- `145553386177_t0000`（easy_20#57）
M-05 pin: payload module `Kepler.LP.M05.T145553386177t0000` (packed .dat bound certificate). -/
theorem lpT145553386177t0000 : LpTerminalCertifiedPinned "145553386177_t0000" :=
  ⟨Kepler.LP.M05.T145553386177t0000.pin⟩

/-- `166557812890_t0000`（easy_20#58）
M-05 pin: payload module `Kepler.LP.M05.T166557812890t0000` (packed .dat bound certificate). -/
theorem lpT166557812890t0000 : LpTerminalCertifiedPinned "166557812890_t0000" :=
  ⟨Kepler.LP.M05.T166557812890t0000.pin⟩

/-- `177619678483_t0000`（easy_20#59）
M-05 pin: payload module `Kepler.LP.M05.T177619678483t0000` (packed .dat bound certificate). -/
theorem lpT177619678483t0000 : LpTerminalCertifiedPinned "177619678483_t0000" :=
  ⟨Kepler.LP.M05.T177619678483t0000.pin⟩

/-- `135586623546_t0000`（easy_20#60）
M-05 pin: payload module `Kepler.LP.M05.T135586623546t0000` (packed .dat bound certificate). -/
theorem lpT135586623546t0000 : LpTerminalCertifiedPinned "135586623546_t0000" :=
  ⟨Kepler.LP.M05.T135586623546t0000.pin⟩

/-- `107410896242_t0000`（easy_20#61）
M-05 pin: payload module `Kepler.LP.M05.T107410896242t0000` (packed .dat bound certificate). -/
theorem lpT107410896242t0000 : LpTerminalCertifiedPinned "107410896242_t0000" :=
  ⟨Kepler.LP.M05.T107410896242t0000.pin⟩

/-- `242686241773_t0000`（easy_20#62）
M-05 pin: payload module `Kepler.LP.M05.T242686241773t0000` (packed .dat bound certificate). -/
theorem lpT242686241773t0000 : LpTerminalCertifiedPinned "242686241773_t0000" :=
  ⟨Kepler.LP.M05.T242686241773t0000.pin⟩

/-- `92412454462_t0000`（easy_20#63）
M-05 pin: payload module `Kepler.LP.M05.T92412454462t0000` (packed .dat bound certificate). -/
theorem lpT92412454462t0000 : LpTerminalCertifiedPinned "92412454462_t0000" :=
  ⟨Kepler.LP.M05.T92412454462t0000.pin⟩

/-- `199734348500_t0000`（easy_20#64）
M-05 pin: payload module `Kepler.LP.M05.T199734348500t0000` (packed .dat bound certificate). -/
theorem lpT199734348500t0000 : LpTerminalCertifiedPinned "199734348500_t0000" :=
  ⟨Kepler.LP.M05.T199734348500t0000.pin⟩

/-- `143490197689_t0000`（easy_20#65）
M-05 pin: payload module `Kepler.LP.M05.T143490197689t0000` (packed .dat bound certificate). -/
theorem lpT143490197689t0000 : LpTerminalCertifiedPinned "143490197689_t0000" :=
  ⟨Kepler.LP.M05.T143490197689t0000.pin⟩

/-- `209383594074_t0000`（easy_20#66）
M-05 pin: payload module `Kepler.LP.M05.T209383594074t0000` (packed .dat bound certificate). -/
theorem lpT209383594074t0000 : LpTerminalCertifiedPinned "209383594074_t0000" :=
  ⟨Kepler.LP.M05.T209383594074t0000.pin⟩

/-- `155002068139_t0000`（easy_20#68）
M-05 pin: payload module `Kepler.LP.M05.T155002068139t0000` (packed .dat bound certificate). -/
theorem lpT155002068139t0000 : LpTerminalCertifiedPinned "155002068139_t0000" :=
  ⟨Kepler.LP.M05.T155002068139t0000.pin⟩

/-- `78367381235_t0000`（easy_20#70）
M-05 pin: payload module `Kepler.LP.M05.T78367381235t0000` (packed .dat bound certificate). -/
theorem lpT78367381235t0000 : LpTerminalCertifiedPinned "78367381235_t0000" :=
  ⟨Kepler.LP.M05.T78367381235t0000.pin⟩

/-- `56975823616_t0000`（easy_20#71）
M-05 pin: payload module `Kepler.LP.M05.T56975823616t0000` (packed .dat bound certificate). -/
theorem lpT56975823616t0000 : LpTerminalCertifiedPinned "56975823616_t0000" :=
  ⟨Kepler.LP.M05.T56975823616t0000.pin⟩

/-- `57028723029_t0000`（easy_20#72）
M-05 pin: payload module `Kepler.LP.M05.T57028723029t0000` (packed .dat bound certificate). -/
theorem lpT57028723029t0000 : LpTerminalCertifiedPinned "57028723029_t0000" :=
  ⟨Kepler.LP.M05.T57028723029t0000.pin⟩

/-- `210985090668_t0000`（easy_20#73）
M-05 pin: payload module `Kepler.LP.M05.T210985090668t0000` (packed .dat bound certificate). -/
theorem lpT210985090668t0000 : LpTerminalCertifiedPinned "210985090668_t0000" :=
  ⟨Kepler.LP.M05.T210985090668t0000.pin⟩

/-- `117632659557_t0000`（easy_20#74）
M-05 pin: payload module `Kepler.LP.M05.T117632659557t0000` (packed .dat bound certificate). -/
theorem lpT117632659557t0000 : LpTerminalCertifiedPinned "117632659557_t0000" :=
  ⟨Kepler.LP.M05.T117632659557t0000.pin⟩

/-- `56733592193_t0000`（easy_20#75）
M-05 pin: payload module `Kepler.LP.M05.T56733592193t0000` (packed .dat bound certificate). -/
theorem lpT56733592193t0000 : LpTerminalCertifiedPinned "56733592193_t0000" :=
  ⟨Kepler.LP.M05.T56733592193t0000.pin⟩

/-- `28999863259_t0000`（easy_20#76）
M-05 pin: payload module `Kepler.LP.M05.T28999863259t0000` (packed .dat bound certificate). -/
theorem lpT28999863259t0000 : LpTerminalCertifiedPinned "28999863259_t0000" :=
  ⟨Kepler.LP.M05.T28999863259t0000.pin⟩

/-- `136711085642_t0000`（easy_20#77）
M-05 pin: payload module `Kepler.LP.M05.T136711085642t0000` (packed .dat bound certificate). -/
theorem lpT136711085642t0000 : LpTerminalCertifiedPinned "136711085642_t0000" :=
  ⟨Kepler.LP.M05.T136711085642t0000.pin⟩

/-- `128409369750_t0000`（easy_20#78）
M-05 pin: payload module `Kepler.LP.M05.T128409369750t0000` (packed .dat bound certificate). -/
theorem lpT128409369750t0000 : LpTerminalCertifiedPinned "128409369750_t0000" :=
  ⟨Kepler.LP.M05.T128409369750t0000.pin⟩

/-- `149919793346_t0000`（easy_20#79）
M-05 pin: payload module `Kepler.LP.M05.T149919793346t0000` (packed .dat bound certificate). -/
theorem lpT149919793346t0000 : LpTerminalCertifiedPinned "149919793346_t0000" :=
  ⟨Kepler.LP.M05.T149919793346t0000.pin⟩

/-- `3030501949_t0000`（easy_20#80）
M-05 pin: payload module `Kepler.LP.M05.T3030501949t0000` (packed .dat bound certificate). -/
theorem lpT3030501949t0000 : LpTerminalCertifiedPinned "3030501949_t0000" :=
  ⟨Kepler.LP.M05.T3030501949t0000.pin⟩

/-- `75714208327_t0000`（easy_20#81）
M-05 pin: payload module `Kepler.LP.M05.T75714208327t0000` (packed .dat bound certificate). -/
theorem lpT75714208327t0000 : LpTerminalCertifiedPinned "75714208327_t0000" :=
  ⟨Kepler.LP.M05.T75714208327t0000.pin⟩

/-- `235779219111_t0000`（easy_20#82）
M-05 pin: payload module `Kepler.LP.M05.T235779219111t0000` (packed .dat bound certificate). -/
theorem lpT235779219111t0000 : LpTerminalCertifiedPinned "235779219111_t0000" :=
  ⟨Kepler.LP.M05.T235779219111t0000.pin⟩

/-- `95889284337_t0000`（easy_20#83）
M-05 pin: payload module `Kepler.LP.M05.T95889284337t0000` (packed .dat bound certificate). -/
theorem lpT95889284337t0000 : LpTerminalCertifiedPinned "95889284337_t0000" :=
  ⟨Kepler.LP.M05.T95889284337t0000.pin⟩

/-- `32702658769_t0000`（easy_20#84）
M-05 pin: payload module `Kepler.LP.M05.T32702658769t0000` (packed .dat bound certificate). -/
theorem lpT32702658769t0000 : LpTerminalCertifiedPinned "32702658769_t0000" :=
  ⟨Kepler.LP.M05.T32702658769t0000.pin⟩

/-- `228017304880_t0000`（easy_20#85）
M-05 pin: payload module `Kepler.LP.M05.T228017304880t0000` (packed .dat bound certificate). -/
theorem lpT228017304880t0000 : LpTerminalCertifiedPinned "228017304880_t0000" :=
  ⟨Kepler.LP.M05.T228017304880t0000.pin⟩

/-- `224272986357_t0000`（easy_20#86）
M-05 pin: payload module `Kepler.LP.M05.T224272986357t0000` (packed .dat bound certificate). -/
theorem lpT224272986357t0000 : LpTerminalCertifiedPinned "224272986357_t0000" :=
  ⟨Kepler.LP.M05.T224272986357t0000.pin⟩

/-- `62691312697_t0000`（easy_20#87）
M-05 pin: payload module `Kepler.LP.M05.T62691312697t0000` (packed .dat bound certificate). -/
theorem lpT62691312697t0000 : LpTerminalCertifiedPinned "62691312697_t0000" :=
  ⟨Kepler.LP.M05.T62691312697t0000.pin⟩

/-- `224802474400_t0000`（easy_20#88）
M-05 pin: payload module `Kepler.LP.M05.T224802474400t0000` (packed .dat bound certificate). -/
theorem lpT224802474400t0000 : LpTerminalCertifiedPinned "224802474400_t0000" :=
  ⟨Kepler.LP.M05.T224802474400t0000.pin⟩

/-- `239738437746_t0000`（easy_20#89）
M-05 pin: payload module `Kepler.LP.M05.T239738437746t0000` (packed .dat bound certificate). -/
theorem lpT239738437746t0000 : LpTerminalCertifiedPinned "239738437746_t0000" :=
  ⟨Kepler.LP.M05.T239738437746t0000.pin⟩

/-- `31883145405_t0000`（easy_20#90）
M-05 pin: payload module `Kepler.LP.M05.T31883145405t0000` (packed .dat bound certificate). -/
theorem lpT31883145405t0000 : LpTerminalCertifiedPinned "31883145405_t0000" :=
  ⟨Kepler.LP.M05.T31883145405t0000.pin⟩

/-- `132488126545_t0000`（easy_20#91）
M-05 pin: payload module `Kepler.LP.M05.T132488126545t0000` (packed .dat bound certificate). -/
theorem lpT132488126545t0000 : LpTerminalCertifiedPinned "132488126545_t0000" :=
  ⟨Kepler.LP.M05.T132488126545t0000.pin⟩

/-- `162261457607_t0000`（easy_20#92）
M-05 pin: payload module `Kepler.LP.M05.T162261457607t0000` (packed .dat bound certificate). -/
theorem lpT162261457607t0000 : LpTerminalCertifiedPinned "162261457607_t0000" :=
  ⟨Kepler.LP.M05.T162261457607t0000.pin⟩

/-- `124835250377_t0000`（easy_20#93）
M-05 pin: payload module `Kepler.LP.M05.T124835250377t0000` (packed .dat bound certificate). -/
theorem lpT124835250377t0000 : LpTerminalCertifiedPinned "124835250377_t0000" :=
  ⟨Kepler.LP.M05.T124835250377t0000.pin⟩

/-- `165160620342_t0000`（easy_20#94）
M-05 pin: payload module `Kepler.LP.M05.T165160620342t0000` (packed .dat bound certificate). -/
theorem lpT165160620342t0000 : LpTerminalCertifiedPinned "165160620342_t0000" :=
  ⟨Kepler.LP.M05.T165160620342t0000.pin⟩

/-- `116025213862_t0000`（easy_20#95）
M-05 pin: payload module `Kepler.LP.M05.T116025213862t0000` (packed .dat bound certificate). -/
theorem lpT116025213862t0000 : LpTerminalCertifiedPinned "116025213862_t0000" :=
  ⟨Kepler.LP.M05.T116025213862t0000.pin⟩

/-- `111056886154_t0000`（easy_20#96）
M-05 pin: payload module `Kepler.LP.M05.T111056886154t0000` (packed .dat bound certificate). -/
theorem lpT111056886154t0000 : LpTerminalCertifiedPinned "111056886154_t0000" :=
  ⟨Kepler.LP.M05.T111056886154t0000.pin⟩

/-- `197012133789_t0000`（easy_20#97）
M-05 pin: payload module `Kepler.LP.M05.T197012133789t0000` (packed .dat bound certificate). -/
theorem lpT197012133789t0000 : LpTerminalCertifiedPinned "197012133789_t0000" :=
  ⟨Kepler.LP.M05.T197012133789t0000.pin⟩

/-- `209036887210_t0000`（easy_20#98）
M-05 pin: payload module `Kepler.LP.M05.T209036887210t0000` (packed .dat bound certificate). -/
theorem lpT209036887210t0000 : LpTerminalCertifiedPinned "209036887210_t0000" :=
  ⟨Kepler.LP.M05.T209036887210t0000.pin⟩

/-- `247750895701_t0000`（easy_20#99）
M-05 pin: payload module `Kepler.LP.M05.T247750895701t0000` (packed .dat bound certificate). -/
theorem lpT247750895701t0000 : LpTerminalCertifiedPinned "247750895701_t0000" :=
  ⟨Kepler.LP.M05.T247750895701t0000.pin⟩

/-- `188915233230_t0000`（easy_20#100）
M-05 pin: payload module `Kepler.LP.M05.T188915233230t0000` (packed .dat bound certificate). -/
theorem lpT188915233230t0000 : LpTerminalCertifiedPinned "188915233230_t0000" :=
  ⟨Kepler.LP.M05.T188915233230t0000.pin⟩

/-- `162760895482_t0000`（easy_20#101）
M-05 pin: payload module `Kepler.LP.M05.T162760895482t0000` (packed .dat bound certificate). -/
theorem lpT162760895482t0000 : LpTerminalCertifiedPinned "162760895482_t0000" :=
  ⟨Kepler.LP.M05.T162760895482t0000.pin⟩

/-- `129978330174_t0000`（easy_20#102）
M-05 pin: payload module `Kepler.LP.M05.T129978330174t0000` (packed .dat bound certificate). -/
theorem lpT129978330174t0000 : LpTerminalCertifiedPinned "129978330174_t0000" :=
  ⟨Kepler.LP.M05.T129978330174t0000.pin⟩

/-- `159546232469_t0000`（easy_20#103）
M-05 pin: payload module `Kepler.LP.M05.T159546232469t0000` (packed .dat bound certificate). -/
theorem lpT159546232469t0000 : LpTerminalCertifiedPinned "159546232469_t0000" :=
  ⟨Kepler.LP.M05.T159546232469t0000.pin⟩

/-- `86533139103_t0000`（easy_20#104）
M-05 pin: payload module `Kepler.LP.M05.T86533139103t0000` (packed .dat bound certificate). -/
theorem lpT86533139103t0000 : LpTerminalCertifiedPinned "86533139103_t0000" :=
  ⟨Kepler.LP.M05.T86533139103t0000.pin⟩

/-- `195176641874_t0000`（easy_20#105）
M-05 pin: payload module `Kepler.LP.M05.T195176641874t0000` (packed .dat bound certificate). -/
theorem lpT195176641874t0000 : LpTerminalCertifiedPinned "195176641874_t0000" :=
  ⟨Kepler.LP.M05.T195176641874t0000.pin⟩

/-- `217979307841_t0000`（easy_20#106）
M-05 pin: payload module `Kepler.LP.M05.T217979307841t0000` (packed .dat bound certificate). -/
theorem lpT217979307841t0000 : LpTerminalCertifiedPinned "217979307841_t0000" :=
  ⟨Kepler.LP.M05.T217979307841t0000.pin⟩

/-- `31388592646_t0000`（easy_20#107）
M-05 pin: payload module `Kepler.LP.M05.T31388592646t0000` (packed .dat bound certificate). -/
theorem lpT31388592646t0000 : LpTerminalCertifiedPinned "31388592646_t0000" :=
  ⟨Kepler.LP.M05.T31388592646t0000.pin⟩

/-- `147173482061_t0000`（easy_20#108）
M-05 pin: payload module `Kepler.LP.M05.T147173482061t0000` (packed .dat bound certificate). -/
theorem lpT147173482061t0000 : LpTerminalCertifiedPinned "147173482061_t0000" :=
  ⟨Kepler.LP.M05.T147173482061t0000.pin⟩

/-- `146937728227_t0000`（easy_20#109）
M-05 pin: payload module `Kepler.LP.M05.T146937728227t0000` (packed .dat bound certificate). -/
theorem lpT146937728227t0000 : LpTerminalCertifiedPinned "146937728227_t0000" :=
  ⟨Kepler.LP.M05.T146937728227t0000.pin⟩

/-- `233969585353_t0000`（easy_20#110）
M-05 pin: payload module `Kepler.LP.M05.T233969585353t0000` (packed .dat bound certificate). -/
theorem lpT233969585353t0000 : LpTerminalCertifiedPinned "233969585353_t0000" :=
  ⟨Kepler.LP.M05.T233969585353t0000.pin⟩

/-- `63872557861_t0000`（easy_20#111）
M-05 pin: payload module `Kepler.LP.M05.T63872557861t0000` (packed .dat bound certificate). -/
theorem lpT63872557861t0000 : LpTerminalCertifiedPinned "63872557861_t0000" :=
  ⟨Kepler.LP.M05.T63872557861t0000.pin⟩

/-- `188753636831_t0000`（easy_20#112）
M-05 pin: payload module `Kepler.LP.M05.T188753636831t0000` (packed .dat bound certificate). -/
theorem lpT188753636831t0000 : LpTerminalCertifiedPinned "188753636831_t0000" :=
  ⟨Kepler.LP.M05.T188753636831t0000.pin⟩

/-- `42276178345_t0000`（easy_20#113）
M-05 pin: payload module `Kepler.LP.M05.T42276178345t0000` (packed .dat bound certificate). -/
theorem lpT42276178345t0000 : LpTerminalCertifiedPinned "42276178345_t0000" :=
  ⟨Kepler.LP.M05.T42276178345t0000.pin⟩

/-- `238034142249_t0000`（easy_20#114）
M-05 pin: payload module `Kepler.LP.M05.T238034142249t0000` (packed .dat bound certificate). -/
theorem lpT238034142249t0000 : LpTerminalCertifiedPinned "238034142249_t0000" :=
  ⟨Kepler.LP.M05.T238034142249t0000.pin⟩

/-- `2705036527_t0000`（easy_20#115）
M-05 pin: payload module `Kepler.LP.M05.T2705036527t0000` (packed .dat bound certificate). -/
theorem lpT2705036527t0000 : LpTerminalCertifiedPinned "2705036527_t0000" :=
  ⟨Kepler.LP.M05.T2705036527t0000.pin⟩

/-- `72662933693_t0000`（easy_20#116）
M-05 pin: payload module `Kepler.LP.M05.T72662933693t0000` (packed .dat bound certificate). -/
theorem lpT72662933693t0000 : LpTerminalCertifiedPinned "72662933693_t0000" :=
  ⟨Kepler.LP.M05.T72662933693t0000.pin⟩

/-- `78016479029_t0000`（easy_20#117）
M-05 pin: payload module `Kepler.LP.M05.T78016479029t0000` (packed .dat bound certificate). -/
theorem lpT78016479029t0000 : LpTerminalCertifiedPinned "78016479029_t0000" :=
  ⟨Kepler.LP.M05.T78016479029t0000.pin⟩

/-- `227812330244_t0000`（easy_20#118）
M-05 pin: payload module `Kepler.LP.M05.T227812330244t0000` (packed .dat bound certificate). -/
theorem lpT227812330244t0000 : LpTerminalCertifiedPinned "227812330244_t0000" :=
  ⟨Kepler.LP.M05.T227812330244t0000.pin⟩

/-- `172538573929_t0000`（easy_20#119）
M-05 pin: payload module `Kepler.LP.M05.T172538573929t0000` (packed .dat bound certificate). -/
theorem lpT172538573929t0000 : LpTerminalCertifiedPinned "172538573929_t0000" :=
  ⟨Kepler.LP.M05.T172538573929t0000.pin⟩

/-- `40924627347_t0000`（easy_20#120）
M-05 pin: payload module `Kepler.LP.M05.T40924627347t0000` (packed .dat bound certificate). -/
theorem lpT40924627347t0000 : LpTerminalCertifiedPinned "40924627347_t0000" :=
  ⟨Kepler.LP.M05.T40924627347t0000.pin⟩

/-- `2356554318_t0000`（easy_20#121）
M-05 pin: payload module `Kepler.LP.M05.T2356554318t0000` (packed .dat bound certificate). -/
theorem lpT2356554318t0000 : LpTerminalCertifiedPinned "2356554318_t0000" :=
  ⟨Kepler.LP.M05.T2356554318t0000.pin⟩

/-- `232671152481_t0000`（easy_20#122）
M-05 pin: payload module `Kepler.LP.M05.T232671152481t0000` (packed .dat bound certificate). -/
theorem lpT232671152481t0000 : LpTerminalCertifiedPinned "232671152481_t0000" :=
  ⟨Kepler.LP.M05.T232671152481t0000.pin⟩

/-- `52725870980_t0000`（easy_20#123）
M-05 pin: payload module `Kepler.LP.M05.T52725870980t0000` (packed .dat bound certificate). -/
theorem lpT52725870980t0000 : LpTerminalCertifiedPinned "52725870980_t0000" :=
  ⟨Kepler.LP.M05.T52725870980t0000.pin⟩

/-- `251682461858_t0000`（easy_20#124）
M-05 pin: payload module `Kepler.LP.M05.T251682461858t0000` (packed .dat bound certificate). -/
theorem lpT251682461858t0000 : LpTerminalCertifiedPinned "251682461858_t0000" :=
  ⟨Kepler.LP.M05.T251682461858t0000.pin⟩

/-- `211583812249_t0000`（easy_20#125）
M-05 pin: payload module `Kepler.LP.M05.T211583812249t0000` (packed .dat bound certificate). -/
theorem lpT211583812249t0000 : LpTerminalCertifiedPinned "211583812249_t0000" :=
  ⟨Kepler.LP.M05.T211583812249t0000.pin⟩

/-- `10002820534_t0000`（easy_20#126）
M-05 pin: payload module `Kepler.LP.M05.T10002820534t0000` (packed .dat bound certificate). -/
theorem lpT10002820534t0000 : LpTerminalCertifiedPinned "10002820534_t0000" :=
  ⟨Kepler.LP.M05.T10002820534t0000.pin⟩

/-- `817128963_t0000`（easy_20#127）
M-05 pin: payload module `Kepler.LP.M05.T817128963t0000` (packed .dat bound certificate). -/
theorem lpT817128963t0000 : LpTerminalCertifiedPinned "817128963_t0000" :=
  ⟨Kepler.LP.M05.T817128963t0000.pin⟩

/-- `216007782585_t0000`（easy_20#128）
M-05 pin: payload module `Kepler.LP.M05.T216007782585t0000` (packed .dat bound certificate). -/
theorem lpT216007782585t0000 : LpTerminalCertifiedPinned "216007782585_t0000" :=
  ⟨Kepler.LP.M05.T216007782585t0000.pin⟩

/-- `2383491510_t0000`（easy_20#129）
M-05 pin: payload module `Kepler.LP.M05.T2383491510t0000` (packed .dat bound certificate). -/
theorem lpT2383491510t0000 : LpTerminalCertifiedPinned "2383491510_t0000" :=
  ⟨Kepler.LP.M05.T2383491510t0000.pin⟩

/-- `143047972973_t0000`（easy_20#130）
M-05 pin: payload module `Kepler.LP.M05.T143047972973t0000` (packed .dat bound certificate). -/
theorem lpT143047972973t0000 : LpTerminalCertifiedPinned "143047972973_t0000" :=
  ⟨Kepler.LP.M05.T143047972973t0000.pin⟩

/-- `226236913382_t0000`（easy_20#131）
M-05 pin: payload module `Kepler.LP.M05.T226236913382t0000` (packed .dat bound certificate). -/
theorem lpT226236913382t0000 : LpTerminalCertifiedPinned "226236913382_t0000" :=
  ⟨Kepler.LP.M05.T226236913382t0000.pin⟩

/-- `24381183180_t0000`（easy_20#133）
M-05 pin: payload module `Kepler.LP.M05.T24381183180t0000` (packed .dat bound certificate). -/
theorem lpT24381183180t0000 : LpTerminalCertifiedPinned "24381183180_t0000" :=
  ⟨Kepler.LP.M05.T24381183180t0000.pin⟩

/-- `162370584076_t0000`（easy_20#134）
M-05 pin: payload module `Kepler.LP.M05.T162370584076t0000` (packed .dat bound certificate). -/
theorem lpT162370584076t0000 : LpTerminalCertifiedPinned "162370584076_t0000" :=
  ⟨Kepler.LP.M05.T162370584076t0000.pin⟩

/-- `26556131358_t0000`（easy_20#135）
M-05 pin: payload module `Kepler.LP.M05.T26556131358t0000` (packed .dat bound certificate). -/
theorem lpT26556131358t0000 : LpTerminalCertifiedPinned "26556131358_t0000" :=
  ⟨Kepler.LP.M05.T26556131358t0000.pin⟩

/-- `70531534393_t0000`（easy_20#136）
M-05 pin: payload module `Kepler.LP.M05.T70531534393t0000` (packed .dat bound certificate). -/
theorem lpT70531534393t0000 : LpTerminalCertifiedPinned "70531534393_t0000" :=
  ⟨Kepler.LP.M05.T70531534393t0000.pin⟩

/-- `90648293900_t0000`（easy_20#137）
M-05 pin: payload module `Kepler.LP.M05.T90648293900t0000` (packed .dat bound certificate). -/
theorem lpT90648293900t0000 : LpTerminalCertifiedPinned "90648293900_t0000" :=
  ⟨Kepler.LP.M05.T90648293900t0000.pin⟩

/-- `148949798300_t0000`（easy_20#138）
M-05 pin: payload module `Kepler.LP.M05.T148949798300t0000` (packed .dat bound certificate). -/
theorem lpT148949798300t0000 : LpTerminalCertifiedPinned "148949798300_t0000" :=
  ⟨Kepler.LP.M05.T148949798300t0000.pin⟩

/-- `17011212474_t0000`（easy_20#139）
M-05 pin: payload module `Kepler.LP.M05.T17011212474t0000` (packed .dat bound certificate). -/
theorem lpT17011212474t0000 : LpTerminalCertifiedPinned "17011212474_t0000" :=
  ⟨Kepler.LP.M05.T17011212474t0000.pin⟩

/-- `8394065112_t0000`（easy_20#140）
M-05 pin: payload module `Kepler.LP.M05.T8394065112t0000` (packed .dat bound certificate). -/
theorem lpT8394065112t0000 : LpTerminalCertifiedPinned "8394065112_t0000" :=
  ⟨Kepler.LP.M05.T8394065112t0000.pin⟩

/-- `68155248381_t0000`（easy_20#141）
M-05 pin: payload module `Kepler.LP.M05.T68155248381t0000` (packed .dat bound certificate). -/
theorem lpT68155248381t0000 : LpTerminalCertifiedPinned "68155248381_t0000" :=
  ⟨Kepler.LP.M05.T68155248381t0000.pin⟩

/-- `122504922013_t0000`（easy_20#142）
M-05 pin: payload module `Kepler.LP.M05.T122504922013t0000` (packed .dat bound certificate). -/
theorem lpT122504922013t0000 : LpTerminalCertifiedPinned "122504922013_t0000" :=
  ⟨Kepler.LP.M05.T122504922013t0000.pin⟩

/-- `54632600688_t0000`（easy_20#143）
M-05 pin: payload module `Kepler.LP.M05.T54632600688t0000` (packed .dat bound certificate). -/
theorem lpT54632600688t0000 : LpTerminalCertifiedPinned "54632600688_t0000" :=
  ⟨Kepler.LP.M05.T54632600688t0000.pin⟩

/-- `56186006616_t0000`（easy_20#144）
M-05 pin: payload module `Kepler.LP.M05.T56186006616t0000` (packed .dat bound certificate). -/
theorem lpT56186006616t0000 : LpTerminalCertifiedPinned "56186006616_t0000" :=
  ⟨Kepler.LP.M05.T56186006616t0000.pin⟩

/-- `198697605583_t0000`（easy_20#145）
M-05 pin: payload module `Kepler.LP.M05.T198697605583t0000` (packed .dat bound certificate). -/
theorem lpT198697605583t0000 : LpTerminalCertifiedPinned "198697605583_t0000" :=
  ⟨Kepler.LP.M05.T198697605583t0000.pin⟩

/-- `323400723_t0000`（easy_20#146）
M-05 pin: payload module `Kepler.LP.M05.T323400723t0000` (packed .dat bound certificate). -/
theorem lpT323400723t0000 : LpTerminalCertifiedPinned "323400723_t0000" :=
  ⟨Kepler.LP.M05.T323400723t0000.pin⟩

/-- `171642662421_t0000`（easy_20#147）
M-05 pin: payload module `Kepler.LP.M05.T171642662421t0000` (packed .dat bound certificate). -/
theorem lpT171642662421t0000 : LpTerminalCertifiedPinned "171642662421_t0000" :=
  ⟨Kepler.LP.M05.T171642662421t0000.pin⟩

/-- `148961099626_t0000`（easy_20#148）
M-05 pin: payload module `Kepler.LP.M05.T148961099626t0000` (packed .dat bound certificate). -/
theorem lpT148961099626t0000 : LpTerminalCertifiedPinned "148961099626_t0000" :=
  ⟨Kepler.LP.M05.T148961099626t0000.pin⟩

/-- `115229583294_t0000`（easy_20#149）
M-05 pin: payload module `Kepler.LP.M05.T115229583294t0000` (packed .dat bound certificate). -/
theorem lpT115229583294t0000 : LpTerminalCertifiedPinned "115229583294_t0000" :=
  ⟨Kepler.LP.M05.T115229583294t0000.pin⟩

/-- `208550746681_t0000`（easy_20#150）
M-05 pin: payload module `Kepler.LP.M05.T208550746681t0000` (packed .dat bound certificate). -/
theorem lpT208550746681t0000 : LpTerminalCertifiedPinned "208550746681_t0000" :=
  ⟨Kepler.LP.M05.T208550746681t0000.pin⟩

/-- `61079000438_t0000`（easy_20#151）
M-05 pin: payload module `Kepler.LP.M05.T61079000438t0000` (packed .dat bound certificate). -/
theorem lpT61079000438t0000 : LpTerminalCertifiedPinned "61079000438_t0000" :=
  ⟨Kepler.LP.M05.T61079000438t0000.pin⟩

/-- `10846680547_t0000`（easy_20#152）
M-05 pin: payload module `Kepler.LP.M05.T10846680547t0000` (packed .dat bound certificate). -/
theorem lpT10846680547t0000 : LpTerminalCertifiedPinned "10846680547_t0000" :=
  ⟨Kepler.LP.M05.T10846680547t0000.pin⟩

/-- `212607117168_t0000`（easy_20#153）
M-05 pin: payload module `Kepler.LP.M05.T212607117168t0000` (packed .dat bound certificate). -/
theorem lpT212607117168t0000 : LpTerminalCertifiedPinned "212607117168_t0000" :=
  ⟨Kepler.LP.M05.T212607117168t0000.pin⟩

/-- `221816709996_t0000`（easy_20#154）
M-05 pin: payload module `Kepler.LP.M05.T221816709996t0000` (packed .dat bound certificate). -/
theorem lpT221816709996t0000 : LpTerminalCertifiedPinned "221816709996_t0000" :=
  ⟨Kepler.LP.M05.T221816709996t0000.pin⟩

/-- `100427111084_t0000`（easy_20#155）
M-05 pin: payload module `Kepler.LP.M05.T100427111084t0000` (packed .dat bound certificate). -/
theorem lpT100427111084t0000 : LpTerminalCertifiedPinned "100427111084_t0000" :=
  ⟨Kepler.LP.M05.T100427111084t0000.pin⟩

/-- `81550260652_t0000`（easy_20#156）
M-05 pin: payload module `Kepler.LP.M05.T81550260652t0000` (packed .dat bound certificate). -/
theorem lpT81550260652t0000 : LpTerminalCertifiedPinned "81550260652_t0000" :=
  ⟨Kepler.LP.M05.T81550260652t0000.pin⟩

/-- `76304261131_t0000`（easy_20#157）
M-05 pin: payload module `Kepler.LP.M05.T76304261131t0000` (packed .dat bound certificate). -/
theorem lpT76304261131t0000 : LpTerminalCertifiedPinned "76304261131_t0000" :=
  ⟨Kepler.LP.M05.T76304261131t0000.pin⟩

/-- `79452732110_t0000`（easy_20#158）
M-05 pin: payload module `Kepler.LP.M05.T79452732110t0000` (packed .dat bound certificate). -/
theorem lpT79452732110t0000 : LpTerminalCertifiedPinned "79452732110_t0000" :=
  ⟨Kepler.LP.M05.T79452732110t0000.pin⟩

/-- `227829465069_t0000`（easy_20#159）
M-05 pin: payload module `Kepler.LP.M05.T227829465069t0000` (packed .dat bound certificate). -/
theorem lpT227829465069t0000 : LpTerminalCertifiedPinned "227829465069_t0000" :=
  ⟨Kepler.LP.M05.T227829465069t0000.pin⟩

/-- `127090896958_t0000`（easy_20#160）
M-05 pin: payload module `Kepler.LP.M05.T127090896958t0000` (packed .dat bound certificate). -/
theorem lpT127090896958t0000 : LpTerminalCertifiedPinned "127090896958_t0000" :=
  ⟨Kepler.LP.M05.T127090896958t0000.pin⟩

/-- `88047847885_t0000`（easy_20#161）
M-05 pin: payload module `Kepler.LP.M05.T88047847885t0000` (packed .dat bound certificate). -/
theorem lpT88047847885t0000 : LpTerminalCertifiedPinned "88047847885_t0000" :=
  ⟨Kepler.LP.M05.T88047847885t0000.pin⟩

/-- `4683587166_t0000`（easy_20#162）
M-05 pin: payload module `Kepler.LP.M05.T4683587166t0000` (packed .dat bound certificate). -/
theorem lpT4683587166t0000 : LpTerminalCertifiedPinned "4683587166_t0000" :=
  ⟨Kepler.LP.M05.T4683587166t0000.pin⟩

/-- `219535987558_t0000`（easy_20#163）
M-05 pin: payload module `Kepler.LP.M05.T219535987558t0000` (packed .dat bound certificate). -/
theorem lpT219535987558t0000 : LpTerminalCertifiedPinned "219535987558_t0000" :=
  ⟨Kepler.LP.M05.T219535987558t0000.pin⟩

/-- `98751935251_t0000`（easy_20#164）
M-05 pin: payload module `Kepler.LP.M05.T98751935251t0000` (packed .dat bound certificate). -/
theorem lpT98751935251t0000 : LpTerminalCertifiedPinned "98751935251_t0000" :=
  ⟨Kepler.LP.M05.T98751935251t0000.pin⟩

/-- `208470656033_t0000`（easy_20#165）
M-05 pin: payload module `Kepler.LP.M05.T208470656033t0000` (packed .dat bound certificate). -/
theorem lpT208470656033t0000 : LpTerminalCertifiedPinned "208470656033_t0000" :=
  ⟨Kepler.LP.M05.T208470656033t0000.pin⟩

/-- `25959815822_t0000`（easy_20#166）
M-05 pin: payload module `Kepler.LP.M05.T25959815822t0000` (packed .dat bound certificate). -/
theorem lpT25959815822t0000 : LpTerminalCertifiedPinned "25959815822_t0000" :=
  ⟨Kepler.LP.M05.T25959815822t0000.pin⟩

/-- `191833227409_t0000`（easy_20#167）
M-05 pin: payload module `Kepler.LP.M05.T191833227409t0000` (packed .dat bound certificate). -/
theorem lpT191833227409t0000 : LpTerminalCertifiedPinned "191833227409_t0000" :=
  ⟨Kepler.LP.M05.T191833227409t0000.pin⟩

/-- `134527239553_t0000`（easy_20#168）
M-05 pin: payload module `Kepler.LP.M05.T134527239553t0000` (packed .dat bound certificate). -/
theorem lpT134527239553t0000 : LpTerminalCertifiedPinned "134527239553_t0000" :=
  ⟨Kepler.LP.M05.T134527239553t0000.pin⟩

/-- `88380276758_t0000`（easy_20#169）
M-05 pin: payload module `Kepler.LP.M05.T88380276758t0000` (packed .dat bound certificate). -/
theorem lpT88380276758t0000 : LpTerminalCertifiedPinned "88380276758_t0000" :=
  ⟨Kepler.LP.M05.T88380276758t0000.pin⟩

/-- `127044442881_t0000`（easy_20#170）
M-05 pin: payload module `Kepler.LP.M05.T127044442881t0000` (packed .dat bound certificate). -/
theorem lpT127044442881t0000 : LpTerminalCertifiedPinned "127044442881_t0000" :=
  ⟨Kepler.LP.M05.T127044442881t0000.pin⟩

/-- `98107109509_t0000`（easy_20#171）
M-05 pin: payload module `Kepler.LP.M05.T98107109509t0000` (packed .dat bound certificate). -/
theorem lpT98107109509t0000 : LpTerminalCertifiedPinned "98107109509_t0000" :=
  ⟨Kepler.LP.M05.T98107109509t0000.pin⟩

/-- `20248709757_t0000`（easy_20#172）
M-05 pin: payload module `Kepler.LP.M05.T20248709757t0000` (packed .dat bound certificate). -/
theorem lpT20248709757t0000 : LpTerminalCertifiedPinned "20248709757_t0000" :=
  ⟨Kepler.LP.M05.T20248709757t0000.pin⟩

/-- `35636814270_t0000`（easy_20#173）
M-05 pin: payload module `Kepler.LP.M05.T35636814270t0000` (packed .dat bound certificate). -/
theorem lpT35636814270t0000 : LpTerminalCertifiedPinned "35636814270_t0000" :=
  ⟨Kepler.LP.M05.T35636814270t0000.pin⟩

/-- `177584985290_t0000`（easy_20#174）
M-05 pin: payload module `Kepler.LP.M05.T177584985290t0000` (packed .dat bound certificate). -/
theorem lpT177584985290t0000 : LpTerminalCertifiedPinned "177584985290_t0000" :=
  ⟨Kepler.LP.M05.T177584985290t0000.pin⟩

/-- `108059394850_t0000`（easy_20#175）
M-05 pin: payload module `Kepler.LP.M05.T108059394850t0000` (packed .dat bound certificate). -/
theorem lpT108059394850t0000 : LpTerminalCertifiedPinned "108059394850_t0000" :=
  ⟨Kepler.LP.M05.T108059394850t0000.pin⟩

/-- `231357042241_t0000`（easy_20#176）
M-05 pin: payload module `Kepler.LP.M05.T231357042241t0000` (packed .dat bound certificate). -/
theorem lpT231357042241t0000 : LpTerminalCertifiedPinned "231357042241_t0000" :=
  ⟨Kepler.LP.M05.T231357042241t0000.pin⟩

/-- `75785570271_t0000`（easy_20#177）
M-05 pin: payload module `Kepler.LP.M05.T75785570271t0000` (packed .dat bound certificate). -/
theorem lpT75785570271t0000 : LpTerminalCertifiedPinned "75785570271_t0000" :=
  ⟨Kepler.LP.M05.T75785570271t0000.pin⟩

/-- `179174470517_t0000`（easy_20#178）
M-05 pin: payload module `Kepler.LP.M05.T179174470517t0000` (packed .dat bound certificate). -/
theorem lpT179174470517t0000 : LpTerminalCertifiedPinned "179174470517_t0000" :=
  ⟨Kepler.LP.M05.T179174470517t0000.pin⟩

/-- `169000513065_t0000`（easy_20#179）
M-05 pin: payload module `Kepler.LP.M05.T169000513065t0000` (packed .dat bound certificate). -/
theorem lpT169000513065t0000 : LpTerminalCertifiedPinned "169000513065_t0000" :=
  ⟨Kepler.LP.M05.T169000513065t0000.pin⟩

/-- `225476832874_t0000`（easy_20#180）
M-05 pin: payload module `Kepler.LP.M05.T225476832874t0000` (packed .dat bound certificate). -/
theorem lpT225476832874t0000 : LpTerminalCertifiedPinned "225476832874_t0000" :=
  ⟨Kepler.LP.M05.T225476832874t0000.pin⟩

/-- `80833969601_t0000`（easy_20#181）
M-05 pin: payload module `Kepler.LP.M05.T80833969601t0000` (packed .dat bound certificate). -/
theorem lpT80833969601t0000 : LpTerminalCertifiedPinned "80833969601_t0000" :=
  ⟨Kepler.LP.M05.T80833969601t0000.pin⟩

/-- `198790714585_t0000`（easy_20#183）
M-05 pin: payload module `Kepler.LP.M05.T198790714585t0000` (packed .dat bound certificate). -/
theorem lpT198790714585t0000 : LpTerminalCertifiedPinned "198790714585_t0000" :=
  ⟨Kepler.LP.M05.T198790714585t0000.pin⟩

/-- `229554917434_t0000`（easy_20#184）
M-05 pin: payload module `Kepler.LP.M05.T229554917434t0000` (packed .dat bound certificate). -/
theorem lpT229554917434t0000 : LpTerminalCertifiedPinned "229554917434_t0000" :=
  ⟨Kepler.LP.M05.T229554917434t0000.pin⟩

/-- `233232842892_t0000`（easy_20#185）
M-05 pin: payload module `Kepler.LP.M05.T233232842892t0000` (packed .dat bound certificate). -/
theorem lpT233232842892t0000 : LpTerminalCertifiedPinned "233232842892_t0000" :=
  ⟨Kepler.LP.M05.T233232842892t0000.pin⟩

/-- `70385155039_t0000`（easy_20#186）
M-05 pin: payload module `Kepler.LP.M05.T70385155039t0000` (packed .dat bound certificate). -/
theorem lpT70385155039t0000 : LpTerminalCertifiedPinned "70385155039_t0000" :=
  ⟨Kepler.LP.M05.T70385155039t0000.pin⟩

/-- `215810610091_t0000`（easy_20#187）
M-05 pin: payload module `Kepler.LP.M05.T215810610091t0000` (packed .dat bound certificate). -/
theorem lpT215810610091t0000 : LpTerminalCertifiedPinned "215810610091_t0000" :=
  ⟨Kepler.LP.M05.T215810610091t0000.pin⟩

/-- `175618380949_t0000`（easy_20#188）
M-05 pin: payload module `Kepler.LP.M05.T175618380949t0000` (packed .dat bound certificate). -/
theorem lpT175618380949t0000 : LpTerminalCertifiedPinned "175618380949_t0000" :=
  ⟨Kepler.LP.M05.T175618380949t0000.pin⟩

/-- `88677961641_t0000`（easy_20#189）
M-05 pin: payload module `Kepler.LP.M05.T88677961641t0000` (packed .dat bound certificate). -/
theorem lpT88677961641t0000 : LpTerminalCertifiedPinned "88677961641_t0000" :=
  ⟨Kepler.LP.M05.T88677961641t0000.pin⟩

/-- `3651202842_t0000`（easy_20#190）
M-05 pin: payload module `Kepler.LP.M05.T3651202842t0000` (packed .dat bound certificate). -/
theorem lpT3651202842t0000 : LpTerminalCertifiedPinned "3651202842_t0000" :=
  ⟨Kepler.LP.M05.T3651202842t0000.pin⟩

/-- `177201482710_t0000`（easy_20#191）
M-05 pin: payload module `Kepler.LP.M05.T177201482710t0000` (packed .dat bound certificate). -/
theorem lpT177201482710t0000 : LpTerminalCertifiedPinned "177201482710_t0000" :=
  ⟨Kepler.LP.M05.T177201482710t0000.pin⟩

/-- `126578552629_t0000`（easy_20#192）
M-05 pin: payload module `Kepler.LP.M05.T126578552629t0000` (packed .dat bound certificate). -/
theorem lpT126578552629t0000 : LpTerminalCertifiedPinned "126578552629_t0000" :=
  ⟨Kepler.LP.M05.T126578552629t0000.pin⟩

/-- `172969858081_t0000`（easy_20#193）
M-05 pin: payload module `Kepler.LP.M05.T172969858081t0000` (packed .dat bound certificate). -/
theorem lpT172969858081t0000 : LpTerminalCertifiedPinned "172969858081_t0000" :=
  ⟨Kepler.LP.M05.T172969858081t0000.pin⟩

/-- `163108821193_t0000`（easy_20#194）
M-05 pin: payload module `Kepler.LP.M05.T163108821193t0000` (packed .dat bound certificate). -/
theorem lpT163108821193t0000 : LpTerminalCertifiedPinned "163108821193_t0000" :=
  ⟨Kepler.LP.M05.T163108821193t0000.pin⟩

/-- `164007532955_t0000`（easy_20#195）
M-05 pin: payload module `Kepler.LP.M05.T164007532955t0000` (packed .dat bound certificate). -/
theorem lpT164007532955t0000 : LpTerminalCertifiedPinned "164007532955_t0000" :=
  ⟨Kepler.LP.M05.T164007532955t0000.pin⟩

/-- `217956294367_t0000`（easy_20#196）
M-05 pin: payload module `Kepler.LP.M05.T217956294367t0000` (packed .dat bound certificate). -/
theorem lpT217956294367t0000 : LpTerminalCertifiedPinned "217956294367_t0000" :=
  ⟨Kepler.LP.M05.T217956294367t0000.pin⟩

/-- `189231089112_t0000`（easy_20#197）
M-05 pin: payload module `Kepler.LP.M05.T189231089112t0000` (packed .dat bound certificate). -/
theorem lpT189231089112t0000 : LpTerminalCertifiedPinned "189231089112_t0000" :=
  ⟨Kepler.LP.M05.T189231089112t0000.pin⟩

/-- `160328650865_t0000`（easy_20#198）
M-05 pin: payload module `Kepler.LP.M05.T160328650865t0000` (packed .dat bound certificate). -/
theorem lpT160328650865t0000 : LpTerminalCertifiedPinned "160328650865_t0000" :=
  ⟨Kepler.LP.M05.T160328650865t0000.pin⟩

/-- `96354247497_t0000`（easy_20#199）
M-05 pin: payload module `Kepler.LP.M05.T96354247497t0000` (packed .dat bound certificate). -/
theorem lpT96354247497t0000 : LpTerminalCertifiedPinned "96354247497_t0000" :=
  ⟨Kepler.LP.M05.T96354247497t0000.pin⟩

/-- `70700603848_t0000`（easy_20#200）
M-05 pin: payload module `Kepler.LP.M05.T70700603848t0000` (packed .dat bound certificate). -/
theorem lpT70700603848t0000 : LpTerminalCertifiedPinned "70700603848_t0000" :=
  ⟨Kepler.LP.M05.T70700603848t0000.pin⟩

/-- `168832349575_t0000`（easy_20#201）
M-05 pin: payload module `Kepler.LP.M05.T168832349575t0000` (packed .dat bound certificate). -/
theorem lpT168832349575t0000 : LpTerminalCertifiedPinned "168832349575_t0000" :=
  ⟨Kepler.LP.M05.T168832349575t0000.pin⟩

/-- `212907258531_t0000`（easy_20#202）
M-05 pin: payload module `Kepler.LP.M05.T212907258531t0000` (packed .dat bound certificate). -/
theorem lpT212907258531t0000 : LpTerminalCertifiedPinned "212907258531_t0000" :=
  ⟨Kepler.LP.M05.T212907258531t0000.pin⟩

/-- `84550876199_t0000`（easy_20#203）
M-05 pin: payload module `Kepler.LP.M05.T84550876199t0000` (packed .dat bound certificate). -/
theorem lpT84550876199t0000 : LpTerminalCertifiedPinned "84550876199_t0000" :=
  ⟨Kepler.LP.M05.T84550876199t0000.pin⟩

/-- `133915305067_t0000`（easy_20#204）
M-05 pin: payload module `Kepler.LP.M05.T133915305067t0000` (packed .dat bound certificate). -/
theorem lpT133915305067t0000 : LpTerminalCertifiedPinned "133915305067_t0000" :=
  ⟨Kepler.LP.M05.T133915305067t0000.pin⟩

/-- `30498404_t0000`（easy_20#205）
M-05 pin: payload module `Kepler.LP.M05.T30498404t0000` (packed .dat bound certificate). -/
theorem lpT30498404t0000 : LpTerminalCertifiedPinned "30498404_t0000" :=
  ⟨Kepler.LP.M05.T30498404t0000.pin⟩

/-- `15039590081_t0000`（easy_20#206）
M-05 pin: payload module `Kepler.LP.M05.T15039590081t0000` (packed .dat bound certificate). -/
theorem lpT15039590081t0000 : LpTerminalCertifiedPinned "15039590081_t0000" :=
  ⟨Kepler.LP.M05.T15039590081t0000.pin⟩

/-- `133515728644_t0000`（easy_20#207）
M-05 pin: payload module `Kepler.LP.M05.T133515728644t0000` (packed .dat bound certificate). -/
theorem lpT133515728644t0000 : LpTerminalCertifiedPinned "133515728644_t0000" :=
  ⟨Kepler.LP.M05.T133515728644t0000.pin⟩

/-- `246641461506_t0000`（easy_20#208）
M-05 pin: payload module `Kepler.LP.M05.T246641461506t0000` (packed .dat bound certificate). -/
theorem lpT246641461506t0000 : LpTerminalCertifiedPinned "246641461506_t0000" :=
  ⟨Kepler.LP.M05.T246641461506t0000.pin⟩

/-- `224854309773_t0000`（easy_20#209）
M-05 pin: payload module `Kepler.LP.M05.T224854309773t0000` (packed .dat bound certificate). -/
theorem lpT224854309773t0000 : LpTerminalCertifiedPinned "224854309773_t0000" :=
  ⟨Kepler.LP.M05.T224854309773t0000.pin⟩

/-- `93595832142_t0000`（easy_20#210）
M-05 pin: payload module `Kepler.LP.M05.T93595832142t0000` (packed .dat bound certificate). -/
theorem lpT93595832142t0000 : LpTerminalCertifiedPinned "93595832142_t0000" :=
  ⟨Kepler.LP.M05.T93595832142t0000.pin⟩

/-- `230760723573_t0000`（easy_20#211）
M-05 pin: payload module `Kepler.LP.M05.T230760723573t0000` (packed .dat bound certificate). -/
theorem lpT230760723573t0000 : LpTerminalCertifiedPinned "230760723573_t0000" :=
  ⟨Kepler.LP.M05.T230760723573t0000.pin⟩

/-- `89382006373_t0000`（easy_20#212）
M-05 pin: payload module `Kepler.LP.M05.T89382006373t0000` (packed .dat bound certificate). -/
theorem lpT89382006373t0000 : LpTerminalCertifiedPinned "89382006373_t0000" :=
  ⟨Kepler.LP.M05.T89382006373t0000.pin⟩

/-- `138117241568_t0000`（easy_20#213）
M-05 pin: payload module `Kepler.LP.M05.T138117241568t0000` (packed .dat bound certificate). -/
theorem lpT138117241568t0000 : LpTerminalCertifiedPinned "138117241568_t0000" :=
  ⟨Kepler.LP.M05.T138117241568t0000.pin⟩

/-- `107113953868_t0000`（easy_20#214）
M-05 pin: payload module `Kepler.LP.M05.T107113953868t0000` (packed .dat bound certificate). -/
theorem lpT107113953868t0000 : LpTerminalCertifiedPinned "107113953868_t0000" :=
  ⟨Kepler.LP.M05.T107113953868t0000.pin⟩

/-- `131492308683_t0000`（easy_20#215）
M-05 pin: payload module `Kepler.LP.M05.T131492308683t0000` (packed .dat bound certificate). -/
theorem lpT131492308683t0000 : LpTerminalCertifiedPinned "131492308683_t0000" :=
  ⟨Kepler.LP.M05.T131492308683t0000.pin⟩

/-- `192043049535_t0000`（easy_20#216）
M-05 pin: payload module `Kepler.LP.M05.T192043049535t0000` (packed .dat bound certificate). -/
theorem lpT192043049535t0000 : LpTerminalCertifiedPinned "192043049535_t0000" :=
  ⟨Kepler.LP.M05.T192043049535t0000.pin⟩

/-- `235965476516_t0000`（easy_20#217）
M-05 pin: payload module `Kepler.LP.M05.T235965476516t0000` (packed .dat bound certificate). -/
theorem lpT235965476516t0000 : LpTerminalCertifiedPinned "235965476516_t0000" :=
  ⟨Kepler.LP.M05.T235965476516t0000.pin⟩

/-- `104694341617_t0000`（easy_20#218）
M-05 pin: payload module `Kepler.LP.M05.T104694341617t0000` (packed .dat bound certificate). -/
theorem lpT104694341617t0000 : LpTerminalCertifiedPinned "104694341617_t0000" :=
  ⟨Kepler.LP.M05.T104694341617t0000.pin⟩

/-- `243891676576_t0000`（easy_20#219）
M-05 pin: payload module `Kepler.LP.M05.T243891676576t0000` (packed .dat bound certificate). -/
theorem lpT243891676576t0000 : LpTerminalCertifiedPinned "243891676576_t0000" :=
  ⟨Kepler.LP.M05.T243891676576t0000.pin⟩

/-- `41182733788_t0000`（easy_20#220）
M-05 pin: payload module `Kepler.LP.M05.T41182733788t0000` (packed .dat bound certificate). -/
theorem lpT41182733788t0000 : LpTerminalCertifiedPinned "41182733788_t0000" :=
  ⟨Kepler.LP.M05.T41182733788t0000.pin⟩

/-- `10246044053_t0000`（easy_20#221）
M-05 pin: payload module `Kepler.LP.M05.T10246044053t0000` (packed .dat bound certificate). -/
theorem lpT10246044053t0000 : LpTerminalCertifiedPinned "10246044053_t0000" :=
  ⟨Kepler.LP.M05.T10246044053t0000.pin⟩

/-- `104209598666_t0000`（easy_20#222）
M-05 pin: payload module `Kepler.LP.M05.T104209598666t0000` (packed .dat bound certificate). -/
theorem lpT104209598666t0000 : LpTerminalCertifiedPinned "104209598666_t0000" :=
  ⟨Kepler.LP.M05.T104209598666t0000.pin⟩

/-- `110800122723_t0000`（easy_20#223）
M-05 pin: payload module `Kepler.LP.M05.T110800122723t0000` (packed .dat bound certificate). -/
theorem lpT110800122723t0000 : LpTerminalCertifiedPinned "110800122723_t0000" :=
  ⟨Kepler.LP.M05.T110800122723t0000.pin⟩

/-- `39394640476_t0000`（easy_20#224）
M-05 pin: payload module `Kepler.LP.M05.T39394640476t0000` (packed .dat bound certificate). -/
theorem lpT39394640476t0000 : LpTerminalCertifiedPinned "39394640476_t0000" :=
  ⟨Kepler.LP.M05.T39394640476t0000.pin⟩

/-- `201859398368_t0000`（easy_20#225）
M-05 pin: payload module `Kepler.LP.M05.T201859398368t0000` (packed .dat bound certificate). -/
theorem lpT201859398368t0000 : LpTerminalCertifiedPinned "201859398368_t0000" :=
  ⟨Kepler.LP.M05.T201859398368t0000.pin⟩

/-- `147925241225_t0000`（easy_20#226）
M-05 pin: payload module `Kepler.LP.M05.T147925241225t0000` (packed .dat bound certificate). -/
theorem lpT147925241225t0000 : LpTerminalCertifiedPinned "147925241225_t0000" :=
  ⟨Kepler.LP.M05.T147925241225t0000.pin⟩

/-- `118945149316_t0000`（easy_20#227）
M-05 pin: payload module `Kepler.LP.M05.T118945149316t0000` (packed .dat bound certificate). -/
theorem lpT118945149316t0000 : LpTerminalCertifiedPinned "118945149316_t0000" :=
  ⟨Kepler.LP.M05.T118945149316t0000.pin⟩

/-- `198159987037_t0000`（easy_20#228）
M-05 pin: payload module `Kepler.LP.M05.T198159987037t0000` (packed .dat bound certificate). -/
theorem lpT198159987037t0000 : LpTerminalCertifiedPinned "198159987037_t0000" :=
  ⟨Kepler.LP.M05.T198159987037t0000.pin⟩

/-- `30722808739_t0000`（easy_20#229）
M-05 pin: payload module `Kepler.LP.M05.T30722808739t0000` (packed .dat bound certificate). -/
theorem lpT30722808739t0000 : LpTerminalCertifiedPinned "30722808739_t0000" :=
  ⟨Kepler.LP.M05.T30722808739t0000.pin⟩

/-- `27624238792_t0000`（easy_20#230）
M-05 pin: payload module `Kepler.LP.M05.T27624238792t0000` (packed .dat bound certificate). -/
theorem lpT27624238792t0000 : LpTerminalCertifiedPinned "27624238792_t0000" :=
  ⟨Kepler.LP.M05.T27624238792t0000.pin⟩

/-- `28223526122_t0000`（easy_20#231）
M-05 pin: payload module `Kepler.LP.M05.T28223526122t0000` (packed .dat bound certificate). -/
theorem lpT28223526122t0000 : LpTerminalCertifiedPinned "28223526122_t0000" :=
  ⟨Kepler.LP.M05.T28223526122t0000.pin⟩

/-- `42846376926_t0000`（easy_20#232）
M-05 pin: payload module `Kepler.LP.M05.T42846376926t0000` (packed .dat bound certificate). -/
theorem lpT42846376926t0000 : LpTerminalCertifiedPinned "42846376926_t0000" :=
  ⟨Kepler.LP.M05.T42846376926t0000.pin⟩

/-- `232648035471_t0000`（easy_20#233）
M-05 pin: payload module `Kepler.LP.M05.T232648035471t0000` (packed .dat bound certificate). -/
theorem lpT232648035471t0000 : LpTerminalCertifiedPinned "232648035471_t0000" :=
  ⟨Kepler.LP.M05.T232648035471t0000.pin⟩

/-- `41619139148_t0000`（easy_20#234）
M-05 pin: payload module `Kepler.LP.M05.T41619139148t0000` (packed .dat bound certificate). -/
theorem lpT41619139148t0000 : LpTerminalCertifiedPinned "41619139148_t0000" :=
  ⟨Kepler.LP.M05.T41619139148t0000.pin⟩

/-- `38249799452_t0000`（easy_20#235）
M-05 pin: payload module `Kepler.LP.M05.T38249799452t0000` (packed .dat bound certificate). -/
theorem lpT38249799452t0000 : LpTerminalCertifiedPinned "38249799452_t0000" :=
  ⟨Kepler.LP.M05.T38249799452t0000.pin⟩

/-- `90594984026_t0000`（easy_20#236）
M-05 pin: payload module `Kepler.LP.M05.T90594984026t0000` (packed .dat bound certificate). -/
theorem lpT90594984026t0000 : LpTerminalCertifiedPinned "90594984026_t0000" :=
  ⟨Kepler.LP.M05.T90594984026t0000.pin⟩

/-- `209609159556_t0000`（easy_20#237）
M-05 pin: payload module `Kepler.LP.M05.T209609159556t0000` (packed .dat bound certificate). -/
theorem lpT209609159556t0000 : LpTerminalCertifiedPinned "209609159556_t0000" :=
  ⟨Kepler.LP.M05.T209609159556t0000.pin⟩

/-- `197181486803_t0000`（easy_20#238）
M-05 pin: payload module `Kepler.LP.M05.T197181486803t0000` (packed .dat bound certificate). -/
theorem lpT197181486803t0000 : LpTerminalCertifiedPinned "197181486803_t0000" :=
  ⟨Kepler.LP.M05.T197181486803t0000.pin⟩

/-- `159238077222_t0000`（easy_20#239）
M-05 pin: payload module `Kepler.LP.M05.T159238077222t0000` (packed .dat bound certificate). -/
theorem lpT159238077222t0000 : LpTerminalCertifiedPinned "159238077222_t0000" :=
  ⟨Kepler.LP.M05.T159238077222t0000.pin⟩

/-- `220312298058_t0000`（easy_20#240）
M-05 pin: payload module `Kepler.LP.M05.T220312298058t0000` (packed .dat bound certificate). -/
theorem lpT220312298058t0000 : LpTerminalCertifiedPinned "220312298058_t0000" :=
  ⟨Kepler.LP.M05.T220312298058t0000.pin⟩

/-- `243895949547_t0000`（easy_20#241）
M-05 pin: payload module `Kepler.LP.M05.T243895949547t0000` (packed .dat bound certificate). -/
theorem lpT243895949547t0000 : LpTerminalCertifiedPinned "243895949547_t0000" :=
  ⟨Kepler.LP.M05.T243895949547t0000.pin⟩

/-- `26276364168_t0000`（easy_20#242）
M-05 pin: payload module `Kepler.LP.M05.T26276364168t0000` (packed .dat bound certificate). -/
theorem lpT26276364168t0000 : LpTerminalCertifiedPinned "26276364168_t0000" :=
  ⟨Kepler.LP.M05.T26276364168t0000.pin⟩

/-- `53933485544_t0000`（easy_20#243）
M-05 pin: payload module `Kepler.LP.M05.T53933485544t0000` (packed .dat bound certificate). -/
theorem lpT53933485544t0000 : LpTerminalCertifiedPinned "53933485544_t0000" :=
  ⟨Kepler.LP.M05.T53933485544t0000.pin⟩

/-- `236014988796_t0000`（easy_20#244）
M-05 pin: payload module `Kepler.LP.M05.T236014988796t0000` (packed .dat bound certificate). -/
theorem lpT236014988796t0000 : LpTerminalCertifiedPinned "236014988796_t0000" :=
  ⟨Kepler.LP.M05.T236014988796t0000.pin⟩

/-- `172899520497_t0000`（easy_20#245）
M-05 pin: payload module `Kepler.LP.M05.T172899520497t0000` (packed .dat bound certificate). -/
theorem lpT172899520497t0000 : LpTerminalCertifiedPinned "172899520497_t0000" :=
  ⟨Kepler.LP.M05.T172899520497t0000.pin⟩

/-- `135717634341_t0000`（easy_20#246）
M-05 pin: payload module `Kepler.LP.M05.T135717634341t0000` (packed .dat bound certificate). -/
theorem lpT135717634341t0000 : LpTerminalCertifiedPinned "135717634341_t0000" :=
  ⟨Kepler.LP.M05.T135717634341t0000.pin⟩

/-- `224590384835_t0000`（easy_20#247）
M-05 pin: payload module `Kepler.LP.M05.T224590384835t0000` (packed .dat bound certificate). -/
theorem lpT224590384835t0000 : LpTerminalCertifiedPinned "224590384835_t0000" :=
  ⟨Kepler.LP.M05.T224590384835t0000.pin⟩

/-- `67789565639_t0000`（easy_20#248）
M-05 pin: payload module `Kepler.LP.M05.T67789565639t0000` (packed .dat bound certificate). -/
theorem lpT67789565639t0000 : LpTerminalCertifiedPinned "67789565639_t0000" :=
  ⟨Kepler.LP.M05.T67789565639t0000.pin⟩

/-- `180457131601_t0000`（easy_20#249）
M-05 pin: payload module `Kepler.LP.M05.T180457131601t0000` (packed .dat bound certificate). -/
theorem lpT180457131601t0000 : LpTerminalCertifiedPinned "180457131601_t0000" :=
  ⟨Kepler.LP.M05.T180457131601t0000.pin⟩

/-- `93761894974_t0000`（easy_20#250）
M-05 pin: payload module `Kepler.LP.M05.T93761894974t0000` (packed .dat bound certificate). -/
theorem lpT93761894974t0000 : LpTerminalCertifiedPinned "93761894974_t0000" :=
  ⟨Kepler.LP.M05.T93761894974t0000.pin⟩

/-- `221670223483_t0000`（easy_20#251）
M-05 pin: payload module `Kepler.LP.M05.T221670223483t0000` (packed .dat bound certificate). -/
theorem lpT221670223483t0000 : LpTerminalCertifiedPinned "221670223483_t0000" :=
  ⟨Kepler.LP.M05.T221670223483t0000.pin⟩

/-- `36286113131_t0000`（easy_20#252）
M-05 pin: payload module `Kepler.LP.M05.T36286113131t0000` (packed .dat bound certificate). -/
theorem lpT36286113131t0000 : LpTerminalCertifiedPinned "36286113131_t0000" :=
  ⟨Kepler.LP.M05.T36286113131t0000.pin⟩

/-- `231510975111_t0000`（easy_20#253）
M-05 pin: payload module `Kepler.LP.M05.T231510975111t0000` (packed .dat bound certificate). -/
theorem lpT231510975111t0000 : LpTerminalCertifiedPinned "231510975111_t0000" :=
  ⟨Kepler.LP.M05.T231510975111t0000.pin⟩

/-- `12265273447_t0000`（easy_20#254）
M-05 pin: payload module `Kepler.LP.M05.T12265273447t0000` (packed .dat bound certificate). -/
theorem lpT12265273447t0000 : LpTerminalCertifiedPinned "12265273447_t0000" :=
  ⟨Kepler.LP.M05.T12265273447t0000.pin⟩

/-- `170137880086_t0000`（easy_20#255）
M-05 pin: payload module `Kepler.LP.M05.T170137880086t0000` (packed .dat bound certificate). -/
theorem lpT170137880086t0000 : LpTerminalCertifiedPinned "170137880086_t0000" :=
  ⟨Kepler.LP.M05.T170137880086t0000.pin⟩

/-- `99316773820_t0000`（easy_20#256）
M-05 pin: payload module `Kepler.LP.M05.T99316773820t0000` (packed .dat bound certificate). -/
theorem lpT99316773820t0000 : LpTerminalCertifiedPinned "99316773820_t0000" :=
  ⟨Kepler.LP.M05.T99316773820t0000.pin⟩

/-- `34819681519_t0000`（easy_20#257）
M-05 pin: payload module `Kepler.LP.M05.T34819681519t0000` (packed .dat bound certificate). -/
theorem lpT34819681519t0000 : LpTerminalCertifiedPinned "34819681519_t0000" :=
  ⟨Kepler.LP.M05.T34819681519t0000.pin⟩

/-- `71537361147_t0000`（easy_20#258）
M-05 pin: payload module `Kepler.LP.M05.T71537361147t0000` (packed .dat bound certificate). -/
theorem lpT71537361147t0000 : LpTerminalCertifiedPinned "71537361147_t0000" :=
  ⟨Kepler.LP.M05.T71537361147t0000.pin⟩

/-- `58547596549_t0000`（easy_20#259）
M-05 pin: payload module `Kepler.LP.M05.T58547596549t0000` (packed .dat bound certificate). -/
theorem lpT58547596549t0000 : LpTerminalCertifiedPinned "58547596549_t0000" :=
  ⟨Kepler.LP.M05.T58547596549t0000.pin⟩

/-- `109080848406_t0000`（easy_20#260）
M-05 pin: payload module `Kepler.LP.M05.T109080848406t0000` (packed .dat bound certificate). -/
theorem lpT109080848406t0000 : LpTerminalCertifiedPinned "109080848406_t0000" :=
  ⟨Kepler.LP.M05.T109080848406t0000.pin⟩

/-- `214859469089_t0000`（easy_20#261）
M-05 pin: payload module `Kepler.LP.M05.T214859469089t0000` (packed .dat bound certificate). -/
theorem lpT214859469089t0000 : LpTerminalCertifiedPinned "214859469089_t0000" :=
  ⟨Kepler.LP.M05.T214859469089t0000.pin⟩

/-- `212460508254_t0000`（easy_20#262）
M-05 pin: payload module `Kepler.LP.M05.T212460508254t0000` (packed .dat bound certificate). -/
theorem lpT212460508254t0000 : LpTerminalCertifiedPinned "212460508254_t0000" :=
  ⟨Kepler.LP.M05.T212460508254t0000.pin⟩

/-- `6983130559_t0000`（easy_20#263）
M-05 pin: payload module `Kepler.LP.M05.T6983130559t0000` (packed .dat bound certificate). -/
theorem lpT6983130559t0000 : LpTerminalCertifiedPinned "6983130559_t0000" :=
  ⟨Kepler.LP.M05.T6983130559t0000.pin⟩

/-- `90624646525_t0000`（easy_20#264）
M-05 pin: payload module `Kepler.LP.M05.T90624646525t0000` (packed .dat bound certificate). -/
theorem lpT90624646525t0000 : LpTerminalCertifiedPinned "90624646525_t0000" :=
  ⟨Kepler.LP.M05.T90624646525t0000.pin⟩

/-- `68882570793_t0000`（easy_20#265）
M-05 pin: payload module `Kepler.LP.M05.T68882570793t0000` (packed .dat bound certificate). -/
theorem lpT68882570793t0000 : LpTerminalCertifiedPinned "68882570793_t0000" :=
  ⟨Kepler.LP.M05.T68882570793t0000.pin⟩

/-- `49971588273_t0000`（easy_20#266）
M-05 pin: payload module `Kepler.LP.M05.T49971588273t0000` (packed .dat bound certificate). -/
theorem lpT49971588273t0000 : LpTerminalCertifiedPinned "49971588273_t0000" :=
  ⟨Kepler.LP.M05.T49971588273t0000.pin⟩

/-- `41464593112_t0000`（easy_20#267）
M-05 pin: payload module `Kepler.LP.M05.T41464593112t0000` (packed .dat bound certificate). -/
theorem lpT41464593112t0000 : LpTerminalCertifiedPinned "41464593112_t0000" :=
  ⟨Kepler.LP.M05.T41464593112t0000.pin⟩

/-- `97142261053_t0000`（easy_20#268）
M-05 pin: payload module `Kepler.LP.M05.T97142261053t0000` (packed .dat bound certificate). -/
theorem lpT97142261053t0000 : LpTerminalCertifiedPinned "97142261053_t0000" :=
  ⟨Kepler.LP.M05.T97142261053t0000.pin⟩

/-- `194122158305_t0000`（easy_20#269）
M-05 pin: payload module `Kepler.LP.M05.T194122158305t0000` (packed .dat bound certificate). -/
theorem lpT194122158305t0000 : LpTerminalCertifiedPinned "194122158305_t0000" :=
  ⟨Kepler.LP.M05.T194122158305t0000.pin⟩

/-- `206174896006_t0000`（easy_20#270）
M-05 pin: payload module `Kepler.LP.M05.T206174896006t0000` (packed .dat bound certificate). -/
theorem lpT206174896006t0000 : LpTerminalCertifiedPinned "206174896006_t0000" :=
  ⟨Kepler.LP.M05.T206174896006t0000.pin⟩

/-- `142746366627_t0000`（easy_20#271）
M-05 pin: payload module `Kepler.LP.M05.T142746366627t0000` (packed .dat bound certificate). -/
theorem lpT142746366627t0000 : LpTerminalCertifiedPinned "142746366627_t0000" :=
  ⟨Kepler.LP.M05.T142746366627t0000.pin⟩

/-- `191795188516_t0000`（easy_20#272）
M-05 pin: payload module `Kepler.LP.M05.T191795188516t0000` (packed .dat bound certificate). -/
theorem lpT191795188516t0000 : LpTerminalCertifiedPinned "191795188516_t0000" :=
  ⟨Kepler.LP.M05.T191795188516t0000.pin⟩

/-- `5132216150_t0000`（easy_20#273）
M-05 pin: payload module `Kepler.LP.M05.T5132216150t0000` (packed .dat bound certificate). -/
theorem lpT5132216150t0000 : LpTerminalCertifiedPinned "5132216150_t0000" :=
  ⟨Kepler.LP.M05.T5132216150t0000.pin⟩

/-- `65181445023_t0000`（easy_20#274）
M-05 pin: payload module `Kepler.LP.M05.T65181445023t0000` (packed .dat bound certificate). -/
theorem lpT65181445023t0000 : LpTerminalCertifiedPinned "65181445023_t0000" :=
  ⟨Kepler.LP.M05.T65181445023t0000.pin⟩

/-- `150169799123_t0000`（easy_20#275）
M-05 pin: payload module `Kepler.LP.M05.T150169799123t0000` (packed .dat bound certificate). -/
theorem lpT150169799123t0000 : LpTerminalCertifiedPinned "150169799123_t0000" :=
  ⟨Kepler.LP.M05.T150169799123t0000.pin⟩

/-- `32415895839_t0000`（easy_20#276）
M-05 pin: payload module `Kepler.LP.M05.T32415895839t0000` (packed .dat bound certificate). -/
theorem lpT32415895839t0000 : LpTerminalCertifiedPinned "32415895839_t0000" :=
  ⟨Kepler.LP.M05.T32415895839t0000.pin⟩

/-- `145656570104_t0000`（easy_20#277）
M-05 pin: payload module `Kepler.LP.M05.T145656570104t0000` (packed .dat bound certificate). -/
theorem lpT145656570104t0000 : LpTerminalCertifiedPinned "145656570104_t0000" :=
  ⟨Kepler.LP.M05.T145656570104t0000.pin⟩

/-- `58110253360_t0000`（easy_20#278）
M-05 pin: payload module `Kepler.LP.M05.T58110253360t0000` (packed .dat bound certificate). -/
theorem lpT58110253360t0000 : LpTerminalCertifiedPinned "58110253360_t0000" :=
  ⟨Kepler.LP.M05.T58110253360t0000.pin⟩

/-- `168394289703_t0000`（easy_20#279）
M-05 pin: payload module `Kepler.LP.M05.T168394289703t0000` (packed .dat bound certificate). -/
theorem lpT168394289703t0000 : LpTerminalCertifiedPinned "168394289703_t0000" :=
  ⟨Kepler.LP.M05.T168394289703t0000.pin⟩

/-- `82078252633_t0000`（easy_20#280）
M-05 pin: payload module `Kepler.LP.M05.T82078252633t0000` (packed .dat bound certificate). -/
theorem lpT82078252633t0000 : LpTerminalCertifiedPinned "82078252633_t0000" :=
  ⟨Kepler.LP.M05.T82078252633t0000.pin⟩

/-- `110396446472_t0000`（easy_20#281）
M-05 pin: payload module `Kepler.LP.M05.T110396446472t0000` (packed .dat bound certificate). -/
theorem lpT110396446472t0000 : LpTerminalCertifiedPinned "110396446472_t0000" :=
  ⟨Kepler.LP.M05.T110396446472t0000.pin⟩

/-- `4789842121_t0000`（easy_20#282）
M-05 pin: payload module `Kepler.LP.M05.T4789842121t0000` (packed .dat bound certificate). -/
theorem lpT4789842121t0000 : LpTerminalCertifiedPinned "4789842121_t0000" :=
  ⟨Kepler.LP.M05.T4789842121t0000.pin⟩

/-- `21420298263_t0000`（easy_20#283）
M-05 pin: payload module `Kepler.LP.M05.T21420298263t0000` (packed .dat bound certificate). -/
theorem lpT21420298263t0000 : LpTerminalCertifiedPinned "21420298263_t0000" :=
  ⟨Kepler.LP.M05.T21420298263t0000.pin⟩

/-- `38688801566_t0000`（easy_20#284）
M-05 pin: payload module `Kepler.LP.M05.T38688801566t0000` (packed .dat bound certificate). -/
theorem lpT38688801566t0000 : LpTerminalCertifiedPinned "38688801566_t0000" :=
  ⟨Kepler.LP.M05.T38688801566t0000.pin⟩

/-- `163207779878_t0000`（easy_20#285）
M-05 pin: payload module `Kepler.LP.M05.T163207779878t0000` (packed .dat bound certificate). -/
theorem lpT163207779878t0000 : LpTerminalCertifiedPinned "163207779878_t0000" :=
  ⟨Kepler.LP.M05.T163207779878t0000.pin⟩

/-- `175220320724_t0000`（easy_20#286）
M-05 pin: payload module `Kepler.LP.M05.T175220320724t0000` (packed .dat bound certificate). -/
theorem lpT175220320724t0000 : LpTerminalCertifiedPinned "175220320724_t0000" :=
  ⟨Kepler.LP.M05.T175220320724t0000.pin⟩

/-- `176449347648_t0000`（easy_20#287）
M-05 pin: payload module `Kepler.LP.M05.T176449347648t0000` (packed .dat bound certificate). -/
theorem lpT176449347648t0000 : LpTerminalCertifiedPinned "176449347648_t0000" :=
  ⟨Kepler.LP.M05.T176449347648t0000.pin⟩

/-- `94334184103_t0000`（easy_20#288）
M-05 pin: payload module `Kepler.LP.M05.T94334184103t0000` (packed .dat bound certificate). -/
theorem lpT94334184103t0000 : LpTerminalCertifiedPinned "94334184103_t0000" :=
  ⟨Kepler.LP.M05.T94334184103t0000.pin⟩

/-- `98470142871_t0000`（easy_20#289）
M-05 pin: payload module `Kepler.LP.M05.T98470142871t0000` (packed .dat bound certificate). -/
theorem lpT98470142871t0000 : LpTerminalCertifiedPinned "98470142871_t0000" :=
  ⟨Kepler.LP.M05.T98470142871t0000.pin⟩

/-- `246993472805_t0000`（easy_20#290）
M-05 pin: payload module `Kepler.LP.M05.T246993472805t0000` (packed .dat bound certificate). -/
theorem lpT246993472805t0000 : LpTerminalCertifiedPinned "246993472805_t0000" :=
  ⟨Kepler.LP.M05.T246993472805t0000.pin⟩

/-- `165311950686_t0000`（easy_20#291）
M-05 pin: payload module `Kepler.LP.M05.T165311950686t0000` (packed .dat bound certificate). -/
theorem lpT165311950686t0000 : LpTerminalCertifiedPinned "165311950686_t0000" :=
  ⟨Kepler.LP.M05.T165311950686t0000.pin⟩

/-- `61291981881_t0000`（easy_20#292）
M-05 pin: payload module `Kepler.LP.M05.T61291981881t0000` (packed .dat bound certificate). -/
theorem lpT61291981881t0000 : LpTerminalCertifiedPinned "61291981881_t0000" :=
  ⟨Kepler.LP.M05.T61291981881t0000.pin⟩

/-- `99289612837_t0000`（easy_20#293）
M-05 pin: payload module `Kepler.LP.M05.T99289612837t0000` (packed .dat bound certificate). -/
theorem lpT99289612837t0000 : LpTerminalCertifiedPinned "99289612837_t0000" :=
  ⟨Kepler.LP.M05.T99289612837t0000.pin⟩

/-- `130411875925_t0000`（easy_20#294）
M-05 pin: payload module `Kepler.LP.M05.T130411875925t0000` (packed .dat bound certificate). -/
theorem lpT130411875925t0000 : LpTerminalCertifiedPinned "130411875925_t0000" :=
  ⟨Kepler.LP.M05.T130411875925t0000.pin⟩

/-- `217266471922_t0000`（easy_20#295）
M-05 pin: payload module `Kepler.LP.M05.T217266471922t0000` (packed .dat bound certificate). -/
theorem lpT217266471922t0000 : LpTerminalCertifiedPinned "217266471922_t0000" :=
  ⟨Kepler.LP.M05.T217266471922t0000.pin⟩

/-- `148082026335_t0000`（easy_20#296）
M-05 pin: payload module `Kepler.LP.M05.T148082026335t0000` (packed .dat bound certificate). -/
theorem lpT148082026335t0000 : LpTerminalCertifiedPinned "148082026335_t0000" :=
  ⟨Kepler.LP.M05.T148082026335t0000.pin⟩

theorem lpAllRoot38Pinned : AllLpTerminalCertifiedPinned lpRootIds38 := by
  intro id hid
  simp only [lpRootIds38, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT54644814609t0000
  rcases hid with rfl | hid
  · exact lpT145417188652t0000
  rcases hid with rfl | hid
  · exact lpT173964961969t0000
  rcases hid with rfl | hid
  · exact lpT20506357733t0000
  rcases hid with rfl | hid
  · exact lpT182974108931t0000
  rcases hid with rfl | hid
  · exact lpT85615374398t0000
  rcases hid with rfl | hid
  · exact lpT6556859463t0000
  rcases hid with rfl | hid
  · exact lpT227682305943t0000
  rcases hid with rfl | hid
  · exact lpT214036541082t0000
  rcases hid with rfl | hid
  · exact lpT117130907077t0000
  rcases hid with rfl | hid
  · exact lpT23332668924t0000
  rcases hid with rfl | hid
  · exact lpT6660879636t0000
  rcases hid with rfl | hid
  · exact lpT55709761055t0000
  rcases hid with rfl | hid
  · exact lpT193219892735t0000
  rcases hid with rfl | hid
  · exact lpT145553386177t0000
  rcases hid with rfl | hid
  · exact lpT166557812890t0000
  rcases hid with rfl | hid
  · exact lpT177619678483t0000
  rcases hid with rfl | hid
  · exact lpT135586623546t0000
  rcases hid with rfl | hid
  · exact lpT107410896242t0000
  rcases hid with rfl | hid
  · exact lpT242686241773t0000
  rcases hid with rfl | hid
  · exact lpT92412454462t0000
  rcases hid with rfl | hid
  · exact lpT199734348500t0000
  rcases hid with rfl | hid
  · exact lpT143490197689t0000
  rcases hid with rfl | hid
  · exact lpT209383594074t0000
  rcases hid with rfl | hid
  · exact lpT155002068139t0000
  rcases hid with rfl | hid
  · exact lpT78367381235t0000
  rcases hid with rfl | hid
  · exact lpT56975823616t0000
  rcases hid with rfl | hid
  · exact lpT57028723029t0000
  rcases hid with rfl | hid
  · exact lpT210985090668t0000
  rcases hid with rfl | hid
  · exact lpT117632659557t0000
  rcases hid with rfl | hid
  · exact lpT56733592193t0000
  rcases hid with rfl | hid
  · exact lpT28999863259t0000
  rcases hid with rfl | hid
  · exact lpT136711085642t0000
  rcases hid with rfl | hid
  · exact lpT128409369750t0000
  rcases hid with rfl | hid
  · exact lpT149919793346t0000
  rcases hid with rfl | hid
  · exact lpT3030501949t0000
  rcases hid with rfl | hid
  · exact lpT75714208327t0000
  rcases hid with rfl | hid
  · exact lpT235779219111t0000
  rcases hid with rfl | hid
  · exact lpT95889284337t0000
  rcases hid with rfl | hid
  · exact lpT32702658769t0000
  rcases hid with rfl | hid
  · exact lpT228017304880t0000
  rcases hid with rfl | hid
  · exact lpT224272986357t0000
  rcases hid with rfl | hid
  · exact lpT62691312697t0000
  rcases hid with rfl | hid
  · exact lpT224802474400t0000
  rcases hid with rfl | hid
  · exact lpT239738437746t0000
  rcases hid with rfl | hid
  · exact lpT31883145405t0000
  rcases hid with rfl | hid
  · exact lpT132488126545t0000
  rcases hid with rfl | hid
  · exact lpT162261457607t0000
  rcases hid with rfl | hid
  · exact lpT124835250377t0000
  rcases hid with rfl | hid
  · exact lpT165160620342t0000
  rcases hid with rfl | hid
  · exact lpT116025213862t0000
  rcases hid with rfl | hid
  · exact lpT111056886154t0000
  rcases hid with rfl | hid
  · exact lpT197012133789t0000
  rcases hid with rfl | hid
  · exact lpT209036887210t0000
  rcases hid with rfl | hid
  · exact lpT247750895701t0000
  rcases hid with rfl | hid
  · exact lpT188915233230t0000
  rcases hid with rfl | hid
  · exact lpT162760895482t0000
  rcases hid with rfl | hid
  · exact lpT129978330174t0000
  rcases hid with rfl | hid
  · exact lpT159546232469t0000
  rcases hid with rfl | hid
  · exact lpT86533139103t0000
  rcases hid with rfl | hid
  · exact lpT195176641874t0000
  rcases hid with rfl | hid
  · exact lpT217979307841t0000
  rcases hid with rfl | hid
  · exact lpT31388592646t0000
  rcases hid with rfl | hid
  · exact lpT147173482061t0000
  rcases hid with rfl | hid
  · exact lpT146937728227t0000
  rcases hid with rfl | hid
  · exact lpT233969585353t0000
  rcases hid with rfl | hid
  · exact lpT63872557861t0000
  rcases hid with rfl | hid
  · exact lpT188753636831t0000
  rcases hid with rfl | hid
  · exact lpT42276178345t0000
  rcases hid with rfl | hid
  · exact lpT238034142249t0000
  rcases hid with rfl | hid
  · exact lpT2705036527t0000
  rcases hid with rfl | hid
  · exact lpT72662933693t0000
  rcases hid with rfl | hid
  · exact lpT78016479029t0000
  rcases hid with rfl | hid
  · exact lpT227812330244t0000
  rcases hid with rfl | hid
  · exact lpT172538573929t0000
  rcases hid with rfl | hid
  · exact lpT40924627347t0000
  rcases hid with rfl | hid
  · exact lpT2356554318t0000
  rcases hid with rfl | hid
  · exact lpT232671152481t0000
  rcases hid with rfl | hid
  · exact lpT52725870980t0000
  rcases hid with rfl | hid
  · exact lpT251682461858t0000
  rcases hid with rfl | hid
  · exact lpT211583812249t0000
  rcases hid with rfl | hid
  · exact lpT10002820534t0000
  rcases hid with rfl | hid
  · exact lpT817128963t0000
  rcases hid with rfl | hid
  · exact lpT216007782585t0000
  rcases hid with rfl | hid
  · exact lpT2383491510t0000
  rcases hid with rfl | hid
  · exact lpT143047972973t0000
  rcases hid with rfl | hid
  · exact lpT226236913382t0000
  rcases hid with rfl | hid
  · exact lpT24381183180t0000
  rcases hid with rfl | hid
  · exact lpT162370584076t0000
  rcases hid with rfl | hid
  · exact lpT26556131358t0000
  rcases hid with rfl | hid
  · exact lpT70531534393t0000
  rcases hid with rfl | hid
  · exact lpT90648293900t0000
  rcases hid with rfl | hid
  · exact lpT148949798300t0000
  rcases hid with rfl | hid
  · exact lpT17011212474t0000
  rcases hid with rfl | hid
  · exact lpT8394065112t0000
  rcases hid with rfl | hid
  · exact lpT68155248381t0000
  rcases hid with rfl | hid
  · exact lpT122504922013t0000
  rcases hid with rfl | hid
  · exact lpT54632600688t0000
  rcases hid with rfl | hid
  · exact lpT56186006616t0000
  rcases hid with rfl | hid
  · exact lpT198697605583t0000
  rcases hid with rfl | hid
  · exact lpT323400723t0000
  rcases hid with rfl | hid
  · exact lpT171642662421t0000
  rcases hid with rfl | hid
  · exact lpT148961099626t0000
  rcases hid with rfl | hid
  · exact lpT115229583294t0000
  rcases hid with rfl | hid
  · exact lpT208550746681t0000
  rcases hid with rfl | hid
  · exact lpT61079000438t0000
  rcases hid with rfl | hid
  · exact lpT10846680547t0000
  rcases hid with rfl | hid
  · exact lpT212607117168t0000
  rcases hid with rfl | hid
  · exact lpT221816709996t0000
  rcases hid with rfl | hid
  · exact lpT100427111084t0000
  rcases hid with rfl | hid
  · exact lpT81550260652t0000
  rcases hid with rfl | hid
  · exact lpT76304261131t0000
  rcases hid with rfl | hid
  · exact lpT79452732110t0000
  rcases hid with rfl | hid
  · exact lpT227829465069t0000
  rcases hid with rfl | hid
  · exact lpT127090896958t0000
  rcases hid with rfl | hid
  · exact lpT88047847885t0000
  rcases hid with rfl | hid
  · exact lpT4683587166t0000
  rcases hid with rfl | hid
  · exact lpT219535987558t0000
  rcases hid with rfl | hid
  · exact lpT98751935251t0000
  rcases hid with rfl | hid
  · exact lpT208470656033t0000
  rcases hid with rfl | hid
  · exact lpT25959815822t0000
  rcases hid with rfl | hid
  · exact lpT191833227409t0000
  rcases hid with rfl | hid
  · exact lpT134527239553t0000
  rcases hid with rfl | hid
  · exact lpT88380276758t0000
  rcases hid with rfl | hid
  · exact lpT127044442881t0000
  rcases hid with rfl | hid
  · exact lpT98107109509t0000
  rcases hid with rfl | hid
  · exact lpT20248709757t0000
  rcases hid with rfl | hid
  · exact lpT35636814270t0000
  rcases hid with rfl | hid
  · exact lpT177584985290t0000
  rcases hid with rfl | hid
  · exact lpT108059394850t0000
  rcases hid with rfl | hid
  · exact lpT231357042241t0000
  rcases hid with rfl | hid
  · exact lpT75785570271t0000
  rcases hid with rfl | hid
  · exact lpT179174470517t0000
  rcases hid with rfl | hid
  · exact lpT169000513065t0000
  rcases hid with rfl | hid
  · exact lpT225476832874t0000
  rcases hid with rfl | hid
  · exact lpT80833969601t0000
  rcases hid with rfl | hid
  · exact lpT198790714585t0000
  rcases hid with rfl | hid
  · exact lpT229554917434t0000
  rcases hid with rfl | hid
  · exact lpT233232842892t0000
  rcases hid with rfl | hid
  · exact lpT70385155039t0000
  rcases hid with rfl | hid
  · exact lpT215810610091t0000
  rcases hid with rfl | hid
  · exact lpT175618380949t0000
  rcases hid with rfl | hid
  · exact lpT88677961641t0000
  rcases hid with rfl | hid
  · exact lpT3651202842t0000
  rcases hid with rfl | hid
  · exact lpT177201482710t0000
  rcases hid with rfl | hid
  · exact lpT126578552629t0000
  rcases hid with rfl | hid
  · exact lpT172969858081t0000
  rcases hid with rfl | hid
  · exact lpT163108821193t0000
  rcases hid with rfl | hid
  · exact lpT164007532955t0000
  rcases hid with rfl | hid
  · exact lpT217956294367t0000
  rcases hid with rfl | hid
  · exact lpT189231089112t0000
  rcases hid with rfl | hid
  · exact lpT160328650865t0000
  rcases hid with rfl | hid
  · exact lpT96354247497t0000
  rcases hid with rfl | hid
  · exact lpT70700603848t0000
  rcases hid with rfl | hid
  · exact lpT168832349575t0000
  rcases hid with rfl | hid
  · exact lpT212907258531t0000
  rcases hid with rfl | hid
  · exact lpT84550876199t0000
  rcases hid with rfl | hid
  · exact lpT133915305067t0000
  rcases hid with rfl | hid
  · exact lpT30498404t0000
  rcases hid with rfl | hid
  · exact lpT15039590081t0000
  rcases hid with rfl | hid
  · exact lpT133515728644t0000
  rcases hid with rfl | hid
  · exact lpT246641461506t0000
  rcases hid with rfl | hid
  · exact lpT224854309773t0000
  rcases hid with rfl | hid
  · exact lpT93595832142t0000
  rcases hid with rfl | hid
  · exact lpT230760723573t0000
  rcases hid with rfl | hid
  · exact lpT89382006373t0000
  rcases hid with rfl | hid
  · exact lpT138117241568t0000
  rcases hid with rfl | hid
  · exact lpT107113953868t0000
  rcases hid with rfl | hid
  · exact lpT131492308683t0000
  rcases hid with rfl | hid
  · exact lpT192043049535t0000
  rcases hid with rfl | hid
  · exact lpT235965476516t0000
  rcases hid with rfl | hid
  · exact lpT104694341617t0000
  rcases hid with rfl | hid
  · exact lpT243891676576t0000
  rcases hid with rfl | hid
  · exact lpT41182733788t0000
  rcases hid with rfl | hid
  · exact lpT10246044053t0000
  rcases hid with rfl | hid
  · exact lpT104209598666t0000
  rcases hid with rfl | hid
  · exact lpT110800122723t0000
  rcases hid with rfl | hid
  · exact lpT39394640476t0000
  rcases hid with rfl | hid
  · exact lpT201859398368t0000
  rcases hid with rfl | hid
  · exact lpT147925241225t0000
  rcases hid with rfl | hid
  · exact lpT118945149316t0000
  rcases hid with rfl | hid
  · exact lpT198159987037t0000
  rcases hid with rfl | hid
  · exact lpT30722808739t0000
  rcases hid with rfl | hid
  · exact lpT27624238792t0000
  rcases hid with rfl | hid
  · exact lpT28223526122t0000
  rcases hid with rfl | hid
  · exact lpT42846376926t0000
  rcases hid with rfl | hid
  · exact lpT232648035471t0000
  rcases hid with rfl | hid
  · exact lpT41619139148t0000
  rcases hid with rfl | hid
  · exact lpT38249799452t0000
  rcases hid with rfl | hid
  · exact lpT90594984026t0000
  rcases hid with rfl | hid
  · exact lpT209609159556t0000
  rcases hid with rfl | hid
  · exact lpT197181486803t0000
  rcases hid with rfl | hid
  · exact lpT159238077222t0000
  rcases hid with rfl | hid
  · exact lpT220312298058t0000
  rcases hid with rfl | hid
  · exact lpT243895949547t0000
  rcases hid with rfl | hid
  · exact lpT26276364168t0000
  rcases hid with rfl | hid
  · exact lpT53933485544t0000
  rcases hid with rfl | hid
  · exact lpT236014988796t0000
  rcases hid with rfl | hid
  · exact lpT172899520497t0000
  rcases hid with rfl | hid
  · exact lpT135717634341t0000
  rcases hid with rfl | hid
  · exact lpT224590384835t0000
  rcases hid with rfl | hid
  · exact lpT67789565639t0000
  rcases hid with rfl | hid
  · exact lpT180457131601t0000
  rcases hid with rfl | hid
  · exact lpT93761894974t0000
  rcases hid with rfl | hid
  · exact lpT221670223483t0000
  rcases hid with rfl | hid
  · exact lpT36286113131t0000
  rcases hid with rfl | hid
  · exact lpT231510975111t0000
  rcases hid with rfl | hid
  · exact lpT12265273447t0000
  rcases hid with rfl | hid
  · exact lpT170137880086t0000
  rcases hid with rfl | hid
  · exact lpT99316773820t0000
  rcases hid with rfl | hid
  · exact lpT34819681519t0000
  rcases hid with rfl | hid
  · exact lpT71537361147t0000
  rcases hid with rfl | hid
  · exact lpT58547596549t0000
  rcases hid with rfl | hid
  · exact lpT109080848406t0000
  rcases hid with rfl | hid
  · exact lpT214859469089t0000
  rcases hid with rfl | hid
  · exact lpT212460508254t0000
  rcases hid with rfl | hid
  · exact lpT6983130559t0000
  rcases hid with rfl | hid
  · exact lpT90624646525t0000
  rcases hid with rfl | hid
  · exact lpT68882570793t0000
  rcases hid with rfl | hid
  · exact lpT49971588273t0000
  rcases hid with rfl | hid
  · exact lpT41464593112t0000
  rcases hid with rfl | hid
  · exact lpT97142261053t0000
  rcases hid with rfl | hid
  · exact lpT194122158305t0000
  rcases hid with rfl | hid
  · exact lpT206174896006t0000
  rcases hid with rfl | hid
  · exact lpT142746366627t0000
  rcases hid with rfl | hid
  · exact lpT191795188516t0000
  rcases hid with rfl | hid
  · exact lpT5132216150t0000
  rcases hid with rfl | hid
  · exact lpT65181445023t0000
  rcases hid with rfl | hid
  · exact lpT150169799123t0000
  rcases hid with rfl | hid
  · exact lpT32415895839t0000
  rcases hid with rfl | hid
  · exact lpT145656570104t0000
  rcases hid with rfl | hid
  · exact lpT58110253360t0000
  rcases hid with rfl | hid
  · exact lpT168394289703t0000
  rcases hid with rfl | hid
  · exact lpT82078252633t0000
  rcases hid with rfl | hid
  · exact lpT110396446472t0000
  rcases hid with rfl | hid
  · exact lpT4789842121t0000
  rcases hid with rfl | hid
  · exact lpT21420298263t0000
  rcases hid with rfl | hid
  · exact lpT38688801566t0000
  rcases hid with rfl | hid
  · exact lpT163207779878t0000
  rcases hid with rfl | hid
  · exact lpT175220320724t0000
  rcases hid with rfl | hid
  · exact lpT176449347648t0000
  rcases hid with rfl | hid
  · exact lpT94334184103t0000
  rcases hid with rfl | hid
  · exact lpT98470142871t0000
  rcases hid with rfl | hid
  · exact lpT246993472805t0000
  rcases hid with rfl | hid
  · exact lpT165311950686t0000
  rcases hid with rfl | hid
  · exact lpT61291981881t0000
  rcases hid with rfl | hid
  · exact lpT99289612837t0000
  rcases hid with rfl | hid
  · exact lpT130411875925t0000
  rcases hid with rfl | hid
  · exact lpT217266471922t0000
  rcases hid with rfl | hnil
  · exact lpT148082026335t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot38 : AllLpTerminalCertified lpRootIds38 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot38Pinned

end Kepler.Text.LP
