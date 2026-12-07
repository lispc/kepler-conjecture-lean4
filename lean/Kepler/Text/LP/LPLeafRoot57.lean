/-
  Kepler/Text/LP/LPLeafRoot57 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T14892312122t0000
import Kepler.LP.M05.T228063234308t0000
import Kepler.LP.M05.T29196277198t0000
import Kepler.LP.M05.T66008531752t0000
import Kepler.LP.M05.T92214837984t0000
import Kepler.LP.M05.T69379650779t0000
import Kepler.LP.M05.T39025568352t0000
import Kepler.LP.M05.T36721919125t0000
import Kepler.LP.M05.T69578286845t0000
import Kepler.LP.M05.T55591094155t0000
import Kepler.LP.M05.T26294590131t0000
import Kepler.LP.M05.T52268399091t0000
import Kepler.LP.M05.T51188516311t0000
import Kepler.LP.M05.T202766793965t0000
import Kepler.LP.M05.T124719003298t0000
import Kepler.LP.M05.T223416983821t0000
import Kepler.LP.M05.T81011816985t0000
import Kepler.LP.M05.T118800038267t0000
import Kepler.LP.M05.T159146074878t0000
import Kepler.LP.M05.T104720951411t0000
import Kepler.LP.M05.T73775343845t0000
import Kepler.LP.M05.T184327067027t0000
import Kepler.LP.M05.T75656376129t0000
import Kepler.LP.M05.T223859948563t0000
import Kepler.LP.M05.T123075283871t0000
import Kepler.LP.M05.T67710758691t0000
import Kepler.LP.M05.T81215298635t0000
import Kepler.LP.M05.T29663849506t0000
import Kepler.LP.M05.T116432952489t0000
import Kepler.LP.M05.T104658197059t0000
import Kepler.LP.M05.T20056790668t0000
import Kepler.LP.M05.T246085326492t0000
import Kepler.LP.M05.T2093716137t0000
import Kepler.LP.M05.T5787443546t0000
import Kepler.LP.M05.T170473337360t0000
import Kepler.LP.M05.T176065359323t0000
import Kepler.LP.M05.T11308051601t0000
import Kepler.LP.M05.T127224731780t0000
import Kepler.LP.M05.T17862897153t0000
import Kepler.LP.M05.T200008992567t0000
import Kepler.LP.M05.T93153771484t0000
import Kepler.LP.M05.T201999140038t0000
import Kepler.LP.M05.T164735063380t0000
import Kepler.LP.M05.T77397823440t0000
import Kepler.LP.M05.T150476587242t0000
import Kepler.LP.M05.T123199447806t0000
import Kepler.LP.M05.T22655015524t0000
import Kepler.LP.M05.T107000152307t0000
import Kepler.LP.M05.T45703585805t0000
import Kepler.LP.M05.T19289838397t0000
import Kepler.LP.M05.T182022446205t0000
import Kepler.LP.M05.T140462071094t0000
import Kepler.LP.M05.T91561674428t0000
import Kepler.LP.M05.T118690938988t0000
import Kepler.LP.M05.T221902291842t0000
import Kepler.LP.M05.T198997404862t0000
import Kepler.LP.M05.T62737619803t0000
import Kepler.LP.M05.T115984317784t0000
import Kepler.LP.M05.T112558838286t0000
import Kepler.LP.M05.T90689363261t0000
import Kepler.LP.M05.T187398358692t0000
import Kepler.LP.M05.T4951246974t0000
import Kepler.LP.M05.T216279504554t0000
import Kepler.LP.M05.T94665885248t0000
import Kepler.LP.M05.T131378333114t0000
import Kepler.LP.M05.T193494109642t0000
import Kepler.LP.M05.T147619341891t0000
import Kepler.LP.M05.T206690303648t0000
import Kepler.LP.M05.T33186953647t0000
import Kepler.LP.M05.T56725840122t0000
import Kepler.LP.M05.T23091483236t0000
import Kepler.LP.M05.T141865248609t0000
import Kepler.LP.M05.T109045272027t0000
import Kepler.LP.M05.T106735037808t0000
import Kepler.LP.M05.T169281207866t0000
import Kepler.LP.M05.T187021359747t0000
import Kepler.LP.M05.T205848650335t0000
import Kepler.LP.M05.T121242016422t0000
import Kepler.LP.M05.T239441934028t0000
import Kepler.LP.M05.T72123602371t0000
import Kepler.LP.M05.T218082645751t0000
import Kepler.LP.M05.T135555609232t0000
import Kepler.LP.M05.T204508352194t0000
import Kepler.LP.M05.T239179365207t0000
import Kepler.LP.M05.T92343978023t0000
import Kepler.LP.M05.T129787069341t0000
import Kepler.LP.M05.T4057484715t0000
import Kepler.LP.M05.T140113390779t0000
import Kepler.LP.M05.T127995061326t0000
import Kepler.LP.M05.T8709546369t0000
import Kepler.LP.M05.T48926438912t0000
import Kepler.LP.M05.T173414950162t0000
import Kepler.LP.M05.T71146905831t0000
import Kepler.LP.M05.T209786454881t0000
import Kepler.LP.M05.T219082658528t0000
import Kepler.LP.M05.T42876832954t0000
import Kepler.LP.M05.T156965220315t0000
import Kepler.LP.M05.T28634117774t0000
import Kepler.LP.M05.T241383038524t0000
import Kepler.LP.M05.T214704355540t0000
import Kepler.LP.M05.T138657748105t0000
import Kepler.LP.M05.T118511377431t0000
import Kepler.LP.M05.T101912983442t0000
import Kepler.LP.M05.T138841265027t0000
import Kepler.LP.M05.T244330280266t0000
import Kepler.LP.M05.T62398142797t0000
import Kepler.LP.M05.T222132709628t0000
import Kepler.LP.M05.T174959213116t0000
import Kepler.LP.M05.T77683571926t0000
import Kepler.LP.M05.T148671523651t0000
import Kepler.LP.M05.T187947536470t0000
import Kepler.LP.M05.T197980442642t0000
import Kepler.LP.M05.T135455049784t0000
import Kepler.LP.M05.T180359829024t0000
import Kepler.LP.M05.T86744363595t0000
import Kepler.LP.M05.T224612082242t0000
import Kepler.LP.M05.T98740424100t0000
import Kepler.LP.M05.T10578008822t0000
import Kepler.LP.M05.T216666485109t0000
import Kepler.LP.M05.T161169559728t0000
import Kepler.LP.M05.T136179046638t0000
import Kepler.LP.M05.T241904584176t0000
import Kepler.LP.M05.T86512611121t0000
import Kepler.LP.M05.T251117525334t0000
import Kepler.LP.M05.T18718055411t0000
import Kepler.LP.M05.T68659937007t0000
import Kepler.LP.M05.T6271534347t0000
import Kepler.LP.M05.T251818284756t0000
import Kepler.LP.M05.T98820964802t0000
import Kepler.LP.M05.T176356918188t0000
import Kepler.LP.M05.T79497050630t0000
import Kepler.LP.M05.T163904820802t0000
import Kepler.LP.M05.T59851473924t0000
import Kepler.LP.M05.T159568323880t0000
import Kepler.LP.M05.T182869174189t0000
import Kepler.LP.M05.T77440016408t0000
import Kepler.LP.M05.T152528391216t0000
import Kepler.LP.M05.T31804269737t0000
import Kepler.LP.M05.T76238536391t0000
import Kepler.LP.M05.T110848568511t0000
import Kepler.LP.M05.T99658357366t0000
import Kepler.LP.M05.T108982351410t0000
import Kepler.LP.M05.T132330650453t0000
import Kepler.LP.M05.T204348309853t0000
import Kepler.LP.M05.T124170873977t0000
import Kepler.LP.M05.T72851706693t0000
import Kepler.LP.M05.T67785629530t0000
import Kepler.LP.M05.T115477287462t0000
import Kepler.LP.M05.T44630388250t0000
import Kepler.LP.M05.T27641129332t0000
import Kepler.LP.M05.T229441555212t0000
import Kepler.LP.M05.T71525516086t0000
import Kepler.LP.M05.T97165898404t0000
import Kepler.LP.M05.T215022490880t0000
import Kepler.LP.M05.T105826112752t0000
import Kepler.LP.M05.T138512679985t0000
import Kepler.LP.M05.T193302392829t0000
import Kepler.LP.M05.T238600081631t0000
import Kepler.LP.M05.T160284598697t0000
import Kepler.LP.M05.T156477352261t0000
import Kepler.LP.M05.T79117411898t0000
import Kepler.LP.M05.T154315351983t0000
import Kepler.LP.M05.T7339786430t0000
import Kepler.LP.M05.T97345503304t0000
import Kepler.LP.M05.T89058053036t0000
import Kepler.LP.M05.T27941532140t0000
import Kepler.LP.M05.T90841933813t0000
import Kepler.LP.M05.T189216591632t0000
import Kepler.LP.M05.T87022406576t0000
import Kepler.LP.M05.T103812149526t0000
import Kepler.LP.M05.T192752377214t0000
import Kepler.LP.M05.T22472282539t0000
import Kepler.LP.M05.T209368399550t0000
import Kepler.LP.M05.T3741549839t0000
import Kepler.LP.M05.T167616730055t0000
import Kepler.LP.M05.T87254162513t0000
import Kepler.LP.M05.T221903349656t0000
import Kepler.LP.M05.T19735150082t0000
import Kepler.LP.M05.T259455175t0000
import Kepler.LP.M05.T126195045081t0000
import Kepler.LP.M05.T79366039842t0000
import Kepler.LP.M05.T152322243308t0000
import Kepler.LP.M05.T240120873481t0000
import Kepler.LP.M05.T12117840985t0000
import Kepler.LP.M05.T754827380t0000
import Kepler.LP.M05.T120710770642t0000
import Kepler.LP.M05.T186796445538t0000
import Kepler.LP.M05.T118034631954t0000
import Kepler.LP.M05.T83349636444t0000
import Kepler.LP.M05.T237590409030t0000
import Kepler.LP.M05.T105640100681t0000
import Kepler.LP.M05.T54168958033t0000
import Kepler.LP.M05.T92330799730t0000
import Kepler.LP.M05.T60406962964t0000
import Kepler.LP.M05.T90909149425t0000
import Kepler.LP.M05.T108850415379t0000
import Kepler.LP.M05.T25547211858t0000
import Kepler.LP.M05.T92684155541t0000
import Kepler.LP.M05.T26732895941t0000
import Kepler.LP.M05.T103846987733t0000
import Kepler.LP.M05.T33355259350t0000
import Kepler.LP.M05.T33978766815t0000
import Kepler.LP.M05.T152728676306t0000
import Kepler.LP.M05.T98470796064t0000
import Kepler.LP.M05.T19633701824t0000
import Kepler.LP.M05.T224180334794t0000
import Kepler.LP.M05.T162560607687t0000
import Kepler.LP.M05.T29745285626t0000
import Kepler.LP.M05.T183386281633t0000
import Kepler.LP.M05.T149188154139t0000
import Kepler.LP.M05.T203566053964t0000
import Kepler.LP.M05.T32965240646t0000
import Kepler.LP.M05.T231143328958t0000
import Kepler.LP.M05.T55356378922t0000
import Kepler.LP.M05.T215041750248t0000
import Kepler.LP.M05.T110870759930t0000
import Kepler.LP.M05.T114472792276t0000
import Kepler.LP.M05.T1400163628t0000
import Kepler.LP.M05.T185266201052t0000
import Kepler.LP.M05.T244839825716t0000
import Kepler.LP.M05.T98918745696t0000
import Kepler.LP.M05.T218791573003t0000
import Kepler.LP.M05.T49908173630t0000
import Kepler.LP.M05.T200496343587t0000
import Kepler.LP.M05.T88805898533t0000
import Kepler.LP.M05.T2268601894t0000
import Kepler.LP.M05.T103764247739t0000
import Kepler.LP.M05.T72088703587t0000
import Kepler.LP.M05.T121430453896t0000
import Kepler.LP.M05.T178325959137t0000
import Kepler.LP.M05.T231268811498t0000
import Kepler.LP.M05.T119537477421t0000
import Kepler.LP.M05.T1542628954t0000
import Kepler.LP.M05.T140336835943t0000
import Kepler.LP.M05.T83886534843t0000
import Kepler.LP.M05.T37549012900t0000
import Kepler.LP.M05.T14587315885t0000
import Kepler.LP.M05.T167431759463t0000
import Kepler.LP.M05.T68269362682t0000
import Kepler.LP.M05.T171983287171t0000
import Kepler.LP.M05.T85725619666t0000
import Kepler.LP.M05.T98260542073t0000
import Kepler.LP.M05.T21407096514t0000
import Kepler.LP.M05.T133429688353t0000
import Kepler.LP.M05.T40512197249t0000
import Kepler.LP.M05.T80814375355t0000
import Kepler.LP.M05.T144961996958t0000
import Kepler.LP.M05.T176040357361t0000
import Kepler.LP.M05.T108903137414t0000
import Kepler.LP.M05.T112047188212t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `14892312122_t0000`（easy_4#213）
M-05 pin: payload module `Kepler.LP.M05.T14892312122t0000` (packed .dat bound certificate). -/
theorem lpT14892312122t0000 : LpTerminalCertifiedPinned "14892312122_t0000" :=
  ⟨Kepler.LP.M05.T14892312122t0000.pin⟩

/-- `228063234308_t0000`（easy_4#214）
M-05 pin: payload module `Kepler.LP.M05.T228063234308t0000` (packed .dat bound certificate). -/
theorem lpT228063234308t0000 : LpTerminalCertifiedPinned "228063234308_t0000" :=
  ⟨Kepler.LP.M05.T228063234308t0000.pin⟩

/-- `29196277198_t0000`（easy_4#215）
M-05 pin: payload module `Kepler.LP.M05.T29196277198t0000` (packed .dat bound certificate). -/
theorem lpT29196277198t0000 : LpTerminalCertifiedPinned "29196277198_t0000" :=
  ⟨Kepler.LP.M05.T29196277198t0000.pin⟩

/-- `66008531752_t0000`（easy_4#216）
M-05 pin: payload module `Kepler.LP.M05.T66008531752t0000` (packed .dat bound certificate). -/
theorem lpT66008531752t0000 : LpTerminalCertifiedPinned "66008531752_t0000" :=
  ⟨Kepler.LP.M05.T66008531752t0000.pin⟩

/-- `92214837984_t0000`（easy_4#217）
M-05 pin: payload module `Kepler.LP.M05.T92214837984t0000` (packed .dat bound certificate). -/
theorem lpT92214837984t0000 : LpTerminalCertifiedPinned "92214837984_t0000" :=
  ⟨Kepler.LP.M05.T92214837984t0000.pin⟩

/-- `69379650779_t0000`（easy_4#218）
M-05 pin: payload module `Kepler.LP.M05.T69379650779t0000` (packed .dat bound certificate). -/
theorem lpT69379650779t0000 : LpTerminalCertifiedPinned "69379650779_t0000" :=
  ⟨Kepler.LP.M05.T69379650779t0000.pin⟩

/-- `39025568352_t0000`（easy_4#219）
M-05 pin: payload module `Kepler.LP.M05.T39025568352t0000` (packed .dat bound certificate). -/
theorem lpT39025568352t0000 : LpTerminalCertifiedPinned "39025568352_t0000" :=
  ⟨Kepler.LP.M05.T39025568352t0000.pin⟩

/-- `36721919125_t0000`（easy_4#220）
M-05 pin: payload module `Kepler.LP.M05.T36721919125t0000` (packed .dat bound certificate). -/
theorem lpT36721919125t0000 : LpTerminalCertifiedPinned "36721919125_t0000" :=
  ⟨Kepler.LP.M05.T36721919125t0000.pin⟩

/-- `69578286845_t0000`（easy_4#221）
M-05 pin: payload module `Kepler.LP.M05.T69578286845t0000` (packed .dat bound certificate). -/
theorem lpT69578286845t0000 : LpTerminalCertifiedPinned "69578286845_t0000" :=
  ⟨Kepler.LP.M05.T69578286845t0000.pin⟩

/-- `55591094155_t0000`（easy_4#222）
M-05 pin: payload module `Kepler.LP.M05.T55591094155t0000` (packed .dat bound certificate). -/
theorem lpT55591094155t0000 : LpTerminalCertifiedPinned "55591094155_t0000" :=
  ⟨Kepler.LP.M05.T55591094155t0000.pin⟩

/-- `26294590131_t0000`（easy_4#223）
M-05 pin: payload module `Kepler.LP.M05.T26294590131t0000` (packed .dat bound certificate). -/
theorem lpT26294590131t0000 : LpTerminalCertifiedPinned "26294590131_t0000" :=
  ⟨Kepler.LP.M05.T26294590131t0000.pin⟩

/-- `52268399091_t0000`（easy_4#224）
M-05 pin: payload module `Kepler.LP.M05.T52268399091t0000` (packed .dat bound certificate). -/
theorem lpT52268399091t0000 : LpTerminalCertifiedPinned "52268399091_t0000" :=
  ⟨Kepler.LP.M05.T52268399091t0000.pin⟩

/-- `51188516311_t0000`（easy_4#225）
M-05 pin: payload module `Kepler.LP.M05.T51188516311t0000` (packed .dat bound certificate). -/
theorem lpT51188516311t0000 : LpTerminalCertifiedPinned "51188516311_t0000" :=
  ⟨Kepler.LP.M05.T51188516311t0000.pin⟩

/-- `202766793965_t0000`（easy_4#226）
M-05 pin: payload module `Kepler.LP.M05.T202766793965t0000` (packed .dat bound certificate). -/
theorem lpT202766793965t0000 : LpTerminalCertifiedPinned "202766793965_t0000" :=
  ⟨Kepler.LP.M05.T202766793965t0000.pin⟩

/-- `124719003298_t0000`（easy_4#227）
M-05 pin: payload module `Kepler.LP.M05.T124719003298t0000` (packed .dat bound certificate). -/
theorem lpT124719003298t0000 : LpTerminalCertifiedPinned "124719003298_t0000" :=
  ⟨Kepler.LP.M05.T124719003298t0000.pin⟩

/-- `223416983821_t0000`（easy_4#228）
M-05 pin: payload module `Kepler.LP.M05.T223416983821t0000` (packed .dat bound certificate). -/
theorem lpT223416983821t0000 : LpTerminalCertifiedPinned "223416983821_t0000" :=
  ⟨Kepler.LP.M05.T223416983821t0000.pin⟩

/-- `81011816985_t0000`（easy_4#229）
M-05 pin: payload module `Kepler.LP.M05.T81011816985t0000` (packed .dat bound certificate). -/
theorem lpT81011816985t0000 : LpTerminalCertifiedPinned "81011816985_t0000" :=
  ⟨Kepler.LP.M05.T81011816985t0000.pin⟩

/-- `118800038267_t0000`（easy_4#230）
M-05 pin: payload module `Kepler.LP.M05.T118800038267t0000` (packed .dat bound certificate). -/
theorem lpT118800038267t0000 : LpTerminalCertifiedPinned "118800038267_t0000" :=
  ⟨Kepler.LP.M05.T118800038267t0000.pin⟩

/-- `159146074878_t0000`（easy_4#231）
M-05 pin: payload module `Kepler.LP.M05.T159146074878t0000` (packed .dat bound certificate). -/
theorem lpT159146074878t0000 : LpTerminalCertifiedPinned "159146074878_t0000" :=
  ⟨Kepler.LP.M05.T159146074878t0000.pin⟩

/-- `104720951411_t0000`（easy_4#232）
M-05 pin: payload module `Kepler.LP.M05.T104720951411t0000` (packed .dat bound certificate). -/
theorem lpT104720951411t0000 : LpTerminalCertifiedPinned "104720951411_t0000" :=
  ⟨Kepler.LP.M05.T104720951411t0000.pin⟩

/-- `73775343845_t0000`（easy_4#233）
M-05 pin: payload module `Kepler.LP.M05.T73775343845t0000` (packed .dat bound certificate). -/
theorem lpT73775343845t0000 : LpTerminalCertifiedPinned "73775343845_t0000" :=
  ⟨Kepler.LP.M05.T73775343845t0000.pin⟩

/-- `184327067027_t0000`（easy_4#234）
M-05 pin: payload module `Kepler.LP.M05.T184327067027t0000` (packed .dat bound certificate). -/
theorem lpT184327067027t0000 : LpTerminalCertifiedPinned "184327067027_t0000" :=
  ⟨Kepler.LP.M05.T184327067027t0000.pin⟩

/-- `75656376129_t0000`（easy_4#235）
M-05 pin: payload module `Kepler.LP.M05.T75656376129t0000` (packed .dat bound certificate). -/
theorem lpT75656376129t0000 : LpTerminalCertifiedPinned "75656376129_t0000" :=
  ⟨Kepler.LP.M05.T75656376129t0000.pin⟩

/-- `223859948563_t0000`（easy_4#236）
M-05 pin: payload module `Kepler.LP.M05.T223859948563t0000` (packed .dat bound certificate). -/
theorem lpT223859948563t0000 : LpTerminalCertifiedPinned "223859948563_t0000" :=
  ⟨Kepler.LP.M05.T223859948563t0000.pin⟩

/-- `123075283871_t0000`（easy_4#237）
M-05 pin: payload module `Kepler.LP.M05.T123075283871t0000` (packed .dat bound certificate). -/
theorem lpT123075283871t0000 : LpTerminalCertifiedPinned "123075283871_t0000" :=
  ⟨Kepler.LP.M05.T123075283871t0000.pin⟩

/-- `67710758691_t0000`（easy_4#238）
M-05 pin: payload module `Kepler.LP.M05.T67710758691t0000` (packed .dat bound certificate). -/
theorem lpT67710758691t0000 : LpTerminalCertifiedPinned "67710758691_t0000" :=
  ⟨Kepler.LP.M05.T67710758691t0000.pin⟩

/-- `81215298635_t0000`（easy_4#239）
M-05 pin: payload module `Kepler.LP.M05.T81215298635t0000` (packed .dat bound certificate). -/
theorem lpT81215298635t0000 : LpTerminalCertifiedPinned "81215298635_t0000" :=
  ⟨Kepler.LP.M05.T81215298635t0000.pin⟩

/-- `29663849506_t0000`（easy_4#240）
M-05 pin: payload module `Kepler.LP.M05.T29663849506t0000` (packed .dat bound certificate). -/
theorem lpT29663849506t0000 : LpTerminalCertifiedPinned "29663849506_t0000" :=
  ⟨Kepler.LP.M05.T29663849506t0000.pin⟩

/-- `116432952489_t0000`（easy_4#241）
M-05 pin: payload module `Kepler.LP.M05.T116432952489t0000` (packed .dat bound certificate). -/
theorem lpT116432952489t0000 : LpTerminalCertifiedPinned "116432952489_t0000" :=
  ⟨Kepler.LP.M05.T116432952489t0000.pin⟩

/-- `104658197059_t0000`（easy_4#242）
M-05 pin: payload module `Kepler.LP.M05.T104658197059t0000` (packed .dat bound certificate). -/
theorem lpT104658197059t0000 : LpTerminalCertifiedPinned "104658197059_t0000" :=
  ⟨Kepler.LP.M05.T104658197059t0000.pin⟩

/-- `20056790668_t0000`（easy_4#243）
M-05 pin: payload module `Kepler.LP.M05.T20056790668t0000` (packed .dat bound certificate). -/
theorem lpT20056790668t0000 : LpTerminalCertifiedPinned "20056790668_t0000" :=
  ⟨Kepler.LP.M05.T20056790668t0000.pin⟩

/-- `246085326492_t0000`（easy_4#244）
M-05 pin: payload module `Kepler.LP.M05.T246085326492t0000` (packed .dat bound certificate). -/
theorem lpT246085326492t0000 : LpTerminalCertifiedPinned "246085326492_t0000" :=
  ⟨Kepler.LP.M05.T246085326492t0000.pin⟩

/-- `2093716137_t0000`（easy_4#245）
M-05 pin: payload module `Kepler.LP.M05.T2093716137t0000` (packed .dat bound certificate). -/
theorem lpT2093716137t0000 : LpTerminalCertifiedPinned "2093716137_t0000" :=
  ⟨Kepler.LP.M05.T2093716137t0000.pin⟩

/-- `5787443546_t0000`（easy_4#246）
M-05 pin: payload module `Kepler.LP.M05.T5787443546t0000` (packed .dat bound certificate). -/
theorem lpT5787443546t0000 : LpTerminalCertifiedPinned "5787443546_t0000" :=
  ⟨Kepler.LP.M05.T5787443546t0000.pin⟩

/-- `170473337360_t0000`（easy_4#247）
M-05 pin: payload module `Kepler.LP.M05.T170473337360t0000` (packed .dat bound certificate). -/
theorem lpT170473337360t0000 : LpTerminalCertifiedPinned "170473337360_t0000" :=
  ⟨Kepler.LP.M05.T170473337360t0000.pin⟩

/-- `176065359323_t0000`（easy_4#248）
M-05 pin: payload module `Kepler.LP.M05.T176065359323t0000` (packed .dat bound certificate). -/
theorem lpT176065359323t0000 : LpTerminalCertifiedPinned "176065359323_t0000" :=
  ⟨Kepler.LP.M05.T176065359323t0000.pin⟩

/-- `11308051601_t0000`（easy_4#249）
M-05 pin: payload module `Kepler.LP.M05.T11308051601t0000` (packed .dat bound certificate). -/
theorem lpT11308051601t0000 : LpTerminalCertifiedPinned "11308051601_t0000" :=
  ⟨Kepler.LP.M05.T11308051601t0000.pin⟩

/-- `127224731780_t0000`（easy_4#250）
M-05 pin: payload module `Kepler.LP.M05.T127224731780t0000` (packed .dat bound certificate). -/
theorem lpT127224731780t0000 : LpTerminalCertifiedPinned "127224731780_t0000" :=
  ⟨Kepler.LP.M05.T127224731780t0000.pin⟩

/-- `17862897153_t0000`（easy_4#251）
M-05 pin: payload module `Kepler.LP.M05.T17862897153t0000` (packed .dat bound certificate). -/
theorem lpT17862897153t0000 : LpTerminalCertifiedPinned "17862897153_t0000" :=
  ⟨Kepler.LP.M05.T17862897153t0000.pin⟩

/-- `200008992567_t0000`（easy_4#252）
M-05 pin: payload module `Kepler.LP.M05.T200008992567t0000` (packed .dat bound certificate). -/
theorem lpT200008992567t0000 : LpTerminalCertifiedPinned "200008992567_t0000" :=
  ⟨Kepler.LP.M05.T200008992567t0000.pin⟩

/-- `93153771484_t0000`（easy_4#253）
M-05 pin: payload module `Kepler.LP.M05.T93153771484t0000` (packed .dat bound certificate). -/
theorem lpT93153771484t0000 : LpTerminalCertifiedPinned "93153771484_t0000" :=
  ⟨Kepler.LP.M05.T93153771484t0000.pin⟩

/-- `201999140038_t0000`（easy_4#254）
M-05 pin: payload module `Kepler.LP.M05.T201999140038t0000` (packed .dat bound certificate). -/
theorem lpT201999140038t0000 : LpTerminalCertifiedPinned "201999140038_t0000" :=
  ⟨Kepler.LP.M05.T201999140038t0000.pin⟩

/-- `164735063380_t0000`（easy_4#255）
M-05 pin: payload module `Kepler.LP.M05.T164735063380t0000` (packed .dat bound certificate). -/
theorem lpT164735063380t0000 : LpTerminalCertifiedPinned "164735063380_t0000" :=
  ⟨Kepler.LP.M05.T164735063380t0000.pin⟩

/-- `77397823440_t0000`（easy_4#256）
M-05 pin: payload module `Kepler.LP.M05.T77397823440t0000` (packed .dat bound certificate). -/
theorem lpT77397823440t0000 : LpTerminalCertifiedPinned "77397823440_t0000" :=
  ⟨Kepler.LP.M05.T77397823440t0000.pin⟩

/-- `150476587242_t0000`（easy_4#257）
M-05 pin: payload module `Kepler.LP.M05.T150476587242t0000` (packed .dat bound certificate). -/
theorem lpT150476587242t0000 : LpTerminalCertifiedPinned "150476587242_t0000" :=
  ⟨Kepler.LP.M05.T150476587242t0000.pin⟩

/-- `123199447806_t0000`（easy_4#258）
M-05 pin: payload module `Kepler.LP.M05.T123199447806t0000` (packed .dat bound certificate). -/
theorem lpT123199447806t0000 : LpTerminalCertifiedPinned "123199447806_t0000" :=
  ⟨Kepler.LP.M05.T123199447806t0000.pin⟩

/-- `22655015524_t0000`（easy_4#259）
M-05 pin: payload module `Kepler.LP.M05.T22655015524t0000` (packed .dat bound certificate). -/
theorem lpT22655015524t0000 : LpTerminalCertifiedPinned "22655015524_t0000" :=
  ⟨Kepler.LP.M05.T22655015524t0000.pin⟩

/-- `107000152307_t0000`（easy_4#260）
M-05 pin: payload module `Kepler.LP.M05.T107000152307t0000` (packed .dat bound certificate). -/
theorem lpT107000152307t0000 : LpTerminalCertifiedPinned "107000152307_t0000" :=
  ⟨Kepler.LP.M05.T107000152307t0000.pin⟩

/-- `45703585805_t0000`（easy_4#261）
M-05 pin: payload module `Kepler.LP.M05.T45703585805t0000` (packed .dat bound certificate). -/
theorem lpT45703585805t0000 : LpTerminalCertifiedPinned "45703585805_t0000" :=
  ⟨Kepler.LP.M05.T45703585805t0000.pin⟩

/-- `19289838397_t0000`（easy_4#262）
M-05 pin: payload module `Kepler.LP.M05.T19289838397t0000` (packed .dat bound certificate). -/
theorem lpT19289838397t0000 : LpTerminalCertifiedPinned "19289838397_t0000" :=
  ⟨Kepler.LP.M05.T19289838397t0000.pin⟩

/-- `182022446205_t0000`（easy_4#263）
M-05 pin: payload module `Kepler.LP.M05.T182022446205t0000` (packed .dat bound certificate). -/
theorem lpT182022446205t0000 : LpTerminalCertifiedPinned "182022446205_t0000" :=
  ⟨Kepler.LP.M05.T182022446205t0000.pin⟩

/-- `140462071094_t0000`（easy_4#264）
M-05 pin: payload module `Kepler.LP.M05.T140462071094t0000` (packed .dat bound certificate). -/
theorem lpT140462071094t0000 : LpTerminalCertifiedPinned "140462071094_t0000" :=
  ⟨Kepler.LP.M05.T140462071094t0000.pin⟩

/-- `91561674428_t0000`（easy_4#265）
M-05 pin: payload module `Kepler.LP.M05.T91561674428t0000` (packed .dat bound certificate). -/
theorem lpT91561674428t0000 : LpTerminalCertifiedPinned "91561674428_t0000" :=
  ⟨Kepler.LP.M05.T91561674428t0000.pin⟩

/-- `118690938988_t0000`（easy_4#266）
M-05 pin: payload module `Kepler.LP.M05.T118690938988t0000` (packed .dat bound certificate). -/
theorem lpT118690938988t0000 : LpTerminalCertifiedPinned "118690938988_t0000" :=
  ⟨Kepler.LP.M05.T118690938988t0000.pin⟩

/-- `221902291842_t0000`（easy_4#267）
M-05 pin: payload module `Kepler.LP.M05.T221902291842t0000` (packed .dat bound certificate). -/
theorem lpT221902291842t0000 : LpTerminalCertifiedPinned "221902291842_t0000" :=
  ⟨Kepler.LP.M05.T221902291842t0000.pin⟩

/-- `198997404862_t0000`（easy_4#268）
M-05 pin: payload module `Kepler.LP.M05.T198997404862t0000` (packed .dat bound certificate). -/
theorem lpT198997404862t0000 : LpTerminalCertifiedPinned "198997404862_t0000" :=
  ⟨Kepler.LP.M05.T198997404862t0000.pin⟩

/-- `62737619803_t0000`（easy_4#269）
M-05 pin: payload module `Kepler.LP.M05.T62737619803t0000` (packed .dat bound certificate). -/
theorem lpT62737619803t0000 : LpTerminalCertifiedPinned "62737619803_t0000" :=
  ⟨Kepler.LP.M05.T62737619803t0000.pin⟩

/-- `115984317784_t0000`（easy_4#270）
M-05 pin: payload module `Kepler.LP.M05.T115984317784t0000` (packed .dat bound certificate). -/
theorem lpT115984317784t0000 : LpTerminalCertifiedPinned "115984317784_t0000" :=
  ⟨Kepler.LP.M05.T115984317784t0000.pin⟩

/-- `112558838286_t0000`（easy_4#271）
M-05 pin: payload module `Kepler.LP.M05.T112558838286t0000` (packed .dat bound certificate). -/
theorem lpT112558838286t0000 : LpTerminalCertifiedPinned "112558838286_t0000" :=
  ⟨Kepler.LP.M05.T112558838286t0000.pin⟩

/-- `90689363261_t0000`（easy_4#272）
M-05 pin: payload module `Kepler.LP.M05.T90689363261t0000` (packed .dat bound certificate). -/
theorem lpT90689363261t0000 : LpTerminalCertifiedPinned "90689363261_t0000" :=
  ⟨Kepler.LP.M05.T90689363261t0000.pin⟩

/-- `187398358692_t0000`（easy_4#273）
M-05 pin: payload module `Kepler.LP.M05.T187398358692t0000` (packed .dat bound certificate). -/
theorem lpT187398358692t0000 : LpTerminalCertifiedPinned "187398358692_t0000" :=
  ⟨Kepler.LP.M05.T187398358692t0000.pin⟩

/-- `4951246974_t0000`（easy_4#274）
M-05 pin: payload module `Kepler.LP.M05.T4951246974t0000` (packed .dat bound certificate). -/
theorem lpT4951246974t0000 : LpTerminalCertifiedPinned "4951246974_t0000" :=
  ⟨Kepler.LP.M05.T4951246974t0000.pin⟩

/-- `216279504554_t0000`（easy_4#275）
M-05 pin: payload module `Kepler.LP.M05.T216279504554t0000` (packed .dat bound certificate). -/
theorem lpT216279504554t0000 : LpTerminalCertifiedPinned "216279504554_t0000" :=
  ⟨Kepler.LP.M05.T216279504554t0000.pin⟩

/-- `94665885248_t0000`（easy_4#276）
M-05 pin: payload module `Kepler.LP.M05.T94665885248t0000` (packed .dat bound certificate). -/
theorem lpT94665885248t0000 : LpTerminalCertifiedPinned "94665885248_t0000" :=
  ⟨Kepler.LP.M05.T94665885248t0000.pin⟩

/-- `131378333114_t0000`（easy_4#277）
M-05 pin: payload module `Kepler.LP.M05.T131378333114t0000` (packed .dat bound certificate). -/
theorem lpT131378333114t0000 : LpTerminalCertifiedPinned "131378333114_t0000" :=
  ⟨Kepler.LP.M05.T131378333114t0000.pin⟩

/-- `193494109642_t0000`（easy_4#278）
M-05 pin: payload module `Kepler.LP.M05.T193494109642t0000` (packed .dat bound certificate). -/
theorem lpT193494109642t0000 : LpTerminalCertifiedPinned "193494109642_t0000" :=
  ⟨Kepler.LP.M05.T193494109642t0000.pin⟩

/-- `147619341891_t0000`（easy_4#279）
M-05 pin: payload module `Kepler.LP.M05.T147619341891t0000` (packed .dat bound certificate). -/
theorem lpT147619341891t0000 : LpTerminalCertifiedPinned "147619341891_t0000" :=
  ⟨Kepler.LP.M05.T147619341891t0000.pin⟩

/-- `206690303648_t0000`（easy_4#280）
M-05 pin: payload module `Kepler.LP.M05.T206690303648t0000` (packed .dat bound certificate). -/
theorem lpT206690303648t0000 : LpTerminalCertifiedPinned "206690303648_t0000" :=
  ⟨Kepler.LP.M05.T206690303648t0000.pin⟩

/-- `33186953647_t0000`（easy_4#281）
M-05 pin: payload module `Kepler.LP.M05.T33186953647t0000` (packed .dat bound certificate). -/
theorem lpT33186953647t0000 : LpTerminalCertifiedPinned "33186953647_t0000" :=
  ⟨Kepler.LP.M05.T33186953647t0000.pin⟩

/-- `56725840122_t0000`（easy_4#282）
M-05 pin: payload module `Kepler.LP.M05.T56725840122t0000` (packed .dat bound certificate). -/
theorem lpT56725840122t0000 : LpTerminalCertifiedPinned "56725840122_t0000" :=
  ⟨Kepler.LP.M05.T56725840122t0000.pin⟩

/-- `23091483236_t0000`（easy_4#283）
M-05 pin: payload module `Kepler.LP.M05.T23091483236t0000` (packed .dat bound certificate). -/
theorem lpT23091483236t0000 : LpTerminalCertifiedPinned "23091483236_t0000" :=
  ⟨Kepler.LP.M05.T23091483236t0000.pin⟩

/-- `141865248609_t0000`（easy_4#284）
M-05 pin: payload module `Kepler.LP.M05.T141865248609t0000` (packed .dat bound certificate). -/
theorem lpT141865248609t0000 : LpTerminalCertifiedPinned "141865248609_t0000" :=
  ⟨Kepler.LP.M05.T141865248609t0000.pin⟩

/-- `109045272027_t0000`（easy_4#285）
M-05 pin: payload module `Kepler.LP.M05.T109045272027t0000` (packed .dat bound certificate). -/
theorem lpT109045272027t0000 : LpTerminalCertifiedPinned "109045272027_t0000" :=
  ⟨Kepler.LP.M05.T109045272027t0000.pin⟩

/-- `106735037808_t0000`（easy_4#286）
M-05 pin: payload module `Kepler.LP.M05.T106735037808t0000` (packed .dat bound certificate). -/
theorem lpT106735037808t0000 : LpTerminalCertifiedPinned "106735037808_t0000" :=
  ⟨Kepler.LP.M05.T106735037808t0000.pin⟩

/-- `169281207866_t0000`（easy_4#287）
M-05 pin: payload module `Kepler.LP.M05.T169281207866t0000` (packed .dat bound certificate). -/
theorem lpT169281207866t0000 : LpTerminalCertifiedPinned "169281207866_t0000" :=
  ⟨Kepler.LP.M05.T169281207866t0000.pin⟩

/-- `187021359747_t0000`（easy_4#288）
M-05 pin: payload module `Kepler.LP.M05.T187021359747t0000` (packed .dat bound certificate). -/
theorem lpT187021359747t0000 : LpTerminalCertifiedPinned "187021359747_t0000" :=
  ⟨Kepler.LP.M05.T187021359747t0000.pin⟩

/-- `205848650335_t0000`（easy_4#289）
M-05 pin: payload module `Kepler.LP.M05.T205848650335t0000` (packed .dat bound certificate). -/
theorem lpT205848650335t0000 : LpTerminalCertifiedPinned "205848650335_t0000" :=
  ⟨Kepler.LP.M05.T205848650335t0000.pin⟩

/-- `121242016422_t0000`（easy_4#290）
M-05 pin: payload module `Kepler.LP.M05.T121242016422t0000` (packed .dat bound certificate). -/
theorem lpT121242016422t0000 : LpTerminalCertifiedPinned "121242016422_t0000" :=
  ⟨Kepler.LP.M05.T121242016422t0000.pin⟩

/-- `239441934028_t0000`（easy_4#291）
M-05 pin: payload module `Kepler.LP.M05.T239441934028t0000` (packed .dat bound certificate). -/
theorem lpT239441934028t0000 : LpTerminalCertifiedPinned "239441934028_t0000" :=
  ⟨Kepler.LP.M05.T239441934028t0000.pin⟩

/-- `72123602371_t0000`（easy_4#292）
M-05 pin: payload module `Kepler.LP.M05.T72123602371t0000` (packed .dat bound certificate). -/
theorem lpT72123602371t0000 : LpTerminalCertifiedPinned "72123602371_t0000" :=
  ⟨Kepler.LP.M05.T72123602371t0000.pin⟩

/-- `218082645751_t0000`（easy_4#293）
M-05 pin: payload module `Kepler.LP.M05.T218082645751t0000` (packed .dat bound certificate). -/
theorem lpT218082645751t0000 : LpTerminalCertifiedPinned "218082645751_t0000" :=
  ⟨Kepler.LP.M05.T218082645751t0000.pin⟩

/-- `135555609232_t0000`（easy_4#294）
M-05 pin: payload module `Kepler.LP.M05.T135555609232t0000` (packed .dat bound certificate). -/
theorem lpT135555609232t0000 : LpTerminalCertifiedPinned "135555609232_t0000" :=
  ⟨Kepler.LP.M05.T135555609232t0000.pin⟩

/-- `204508352194_t0000`（easy_4#295）
M-05 pin: payload module `Kepler.LP.M05.T204508352194t0000` (packed .dat bound certificate). -/
theorem lpT204508352194t0000 : LpTerminalCertifiedPinned "204508352194_t0000" :=
  ⟨Kepler.LP.M05.T204508352194t0000.pin⟩

/-- `239179365207_t0000`（easy_4#296）
M-05 pin: payload module `Kepler.LP.M05.T239179365207t0000` (packed .dat bound certificate). -/
theorem lpT239179365207t0000 : LpTerminalCertifiedPinned "239179365207_t0000" :=
  ⟨Kepler.LP.M05.T239179365207t0000.pin⟩

/-- `92343978023_t0000`（easy_4#297）
M-05 pin: payload module `Kepler.LP.M05.T92343978023t0000` (packed .dat bound certificate). -/
theorem lpT92343978023t0000 : LpTerminalCertifiedPinned "92343978023_t0000" :=
  ⟨Kepler.LP.M05.T92343978023t0000.pin⟩

/-- `129787069341_t0000`（easy_4#298）
M-05 pin: payload module `Kepler.LP.M05.T129787069341t0000` (packed .dat bound certificate). -/
theorem lpT129787069341t0000 : LpTerminalCertifiedPinned "129787069341_t0000" :=
  ⟨Kepler.LP.M05.T129787069341t0000.pin⟩

/-- `4057484715_t0000`（easy_4#299）
M-05 pin: payload module `Kepler.LP.M05.T4057484715t0000` (packed .dat bound certificate). -/
theorem lpT4057484715t0000 : LpTerminalCertifiedPinned "4057484715_t0000" :=
  ⟨Kepler.LP.M05.T4057484715t0000.pin⟩

/-- `140113390779_t0000`（easy_4#300）
M-05 pin: payload module `Kepler.LP.M05.T140113390779t0000` (packed .dat bound certificate). -/
theorem lpT140113390779t0000 : LpTerminalCertifiedPinned "140113390779_t0000" :=
  ⟨Kepler.LP.M05.T140113390779t0000.pin⟩

/-- `127995061326_t0000`（easy_4#301）
M-05 pin: payload module `Kepler.LP.M05.T127995061326t0000` (packed .dat bound certificate). -/
theorem lpT127995061326t0000 : LpTerminalCertifiedPinned "127995061326_t0000" :=
  ⟨Kepler.LP.M05.T127995061326t0000.pin⟩

/-- `8709546369_t0000`（easy_4#302）
M-05 pin: payload module `Kepler.LP.M05.T8709546369t0000` (packed .dat bound certificate). -/
theorem lpT8709546369t0000 : LpTerminalCertifiedPinned "8709546369_t0000" :=
  ⟨Kepler.LP.M05.T8709546369t0000.pin⟩

/-- `48926438912_t0000`（easy_4#303）
M-05 pin: payload module `Kepler.LP.M05.T48926438912t0000` (packed .dat bound certificate). -/
theorem lpT48926438912t0000 : LpTerminalCertifiedPinned "48926438912_t0000" :=
  ⟨Kepler.LP.M05.T48926438912t0000.pin⟩

/-- `173414950162_t0000`（easy_4#304）
M-05 pin: payload module `Kepler.LP.M05.T173414950162t0000` (packed .dat bound certificate). -/
theorem lpT173414950162t0000 : LpTerminalCertifiedPinned "173414950162_t0000" :=
  ⟨Kepler.LP.M05.T173414950162t0000.pin⟩

/-- `71146905831_t0000`（easy_4#305）
M-05 pin: payload module `Kepler.LP.M05.T71146905831t0000` (packed .dat bound certificate). -/
theorem lpT71146905831t0000 : LpTerminalCertifiedPinned "71146905831_t0000" :=
  ⟨Kepler.LP.M05.T71146905831t0000.pin⟩

/-- `209786454881_t0000`（easy_4#306）
M-05 pin: payload module `Kepler.LP.M05.T209786454881t0000` (packed .dat bound certificate). -/
theorem lpT209786454881t0000 : LpTerminalCertifiedPinned "209786454881_t0000" :=
  ⟨Kepler.LP.M05.T209786454881t0000.pin⟩

/-- `219082658528_t0000`（easy_4#307）
M-05 pin: payload module `Kepler.LP.M05.T219082658528t0000` (packed .dat bound certificate). -/
theorem lpT219082658528t0000 : LpTerminalCertifiedPinned "219082658528_t0000" :=
  ⟨Kepler.LP.M05.T219082658528t0000.pin⟩

/-- `42876832954_t0000`（easy_4#308）
M-05 pin: payload module `Kepler.LP.M05.T42876832954t0000` (packed .dat bound certificate). -/
theorem lpT42876832954t0000 : LpTerminalCertifiedPinned "42876832954_t0000" :=
  ⟨Kepler.LP.M05.T42876832954t0000.pin⟩

/-- `156965220315_t0000`（easy_4#309）
M-05 pin: payload module `Kepler.LP.M05.T156965220315t0000` (packed .dat bound certificate). -/
theorem lpT156965220315t0000 : LpTerminalCertifiedPinned "156965220315_t0000" :=
  ⟨Kepler.LP.M05.T156965220315t0000.pin⟩

/-- `28634117774_t0000`（easy_4#310）
M-05 pin: payload module `Kepler.LP.M05.T28634117774t0000` (packed .dat bound certificate). -/
theorem lpT28634117774t0000 : LpTerminalCertifiedPinned "28634117774_t0000" :=
  ⟨Kepler.LP.M05.T28634117774t0000.pin⟩

/-- `241383038524_t0000`（easy_4#311）
M-05 pin: payload module `Kepler.LP.M05.T241383038524t0000` (packed .dat bound certificate). -/
theorem lpT241383038524t0000 : LpTerminalCertifiedPinned "241383038524_t0000" :=
  ⟨Kepler.LP.M05.T241383038524t0000.pin⟩

/-- `214704355540_t0000`（easy_4#312）
M-05 pin: payload module `Kepler.LP.M05.T214704355540t0000` (packed .dat bound certificate). -/
theorem lpT214704355540t0000 : LpTerminalCertifiedPinned "214704355540_t0000" :=
  ⟨Kepler.LP.M05.T214704355540t0000.pin⟩

/-- `138657748105_t0000`（easy_4#313）
M-05 pin: payload module `Kepler.LP.M05.T138657748105t0000` (packed .dat bound certificate). -/
theorem lpT138657748105t0000 : LpTerminalCertifiedPinned "138657748105_t0000" :=
  ⟨Kepler.LP.M05.T138657748105t0000.pin⟩

/-- `118511377431_t0000`（easy_4#314）
M-05 pin: payload module `Kepler.LP.M05.T118511377431t0000` (packed .dat bound certificate). -/
theorem lpT118511377431t0000 : LpTerminalCertifiedPinned "118511377431_t0000" :=
  ⟨Kepler.LP.M05.T118511377431t0000.pin⟩

/-- `101912983442_t0000`（easy_4#315）
M-05 pin: payload module `Kepler.LP.M05.T101912983442t0000` (packed .dat bound certificate). -/
theorem lpT101912983442t0000 : LpTerminalCertifiedPinned "101912983442_t0000" :=
  ⟨Kepler.LP.M05.T101912983442t0000.pin⟩

/-- `138841265027_t0000`（easy_4#316）
M-05 pin: payload module `Kepler.LP.M05.T138841265027t0000` (packed .dat bound certificate). -/
theorem lpT138841265027t0000 : LpTerminalCertifiedPinned "138841265027_t0000" :=
  ⟨Kepler.LP.M05.T138841265027t0000.pin⟩

/-- `244330280266_t0000`（easy_4#317）
M-05 pin: payload module `Kepler.LP.M05.T244330280266t0000` (packed .dat bound certificate). -/
theorem lpT244330280266t0000 : LpTerminalCertifiedPinned "244330280266_t0000" :=
  ⟨Kepler.LP.M05.T244330280266t0000.pin⟩

/-- `62398142797_t0000`（easy_4#318）
M-05 pin: payload module `Kepler.LP.M05.T62398142797t0000` (packed .dat bound certificate). -/
theorem lpT62398142797t0000 : LpTerminalCertifiedPinned "62398142797_t0000" :=
  ⟨Kepler.LP.M05.T62398142797t0000.pin⟩

/-- `222132709628_t0000`（easy_4#319）
M-05 pin: payload module `Kepler.LP.M05.T222132709628t0000` (packed .dat bound certificate). -/
theorem lpT222132709628t0000 : LpTerminalCertifiedPinned "222132709628_t0000" :=
  ⟨Kepler.LP.M05.T222132709628t0000.pin⟩

/-- `174959213116_t0000`（easy_4#320）
M-05 pin: payload module `Kepler.LP.M05.T174959213116t0000` (packed .dat bound certificate). -/
theorem lpT174959213116t0000 : LpTerminalCertifiedPinned "174959213116_t0000" :=
  ⟨Kepler.LP.M05.T174959213116t0000.pin⟩

/-- `77683571926_t0000`（easy_4#321）
M-05 pin: payload module `Kepler.LP.M05.T77683571926t0000` (packed .dat bound certificate). -/
theorem lpT77683571926t0000 : LpTerminalCertifiedPinned "77683571926_t0000" :=
  ⟨Kepler.LP.M05.T77683571926t0000.pin⟩

/-- `148671523651_t0000`（easy_4#322）
M-05 pin: payload module `Kepler.LP.M05.T148671523651t0000` (packed .dat bound certificate). -/
theorem lpT148671523651t0000 : LpTerminalCertifiedPinned "148671523651_t0000" :=
  ⟨Kepler.LP.M05.T148671523651t0000.pin⟩

/-- `187947536470_t0000`（easy_4#323）
M-05 pin: payload module `Kepler.LP.M05.T187947536470t0000` (packed .dat bound certificate). -/
theorem lpT187947536470t0000 : LpTerminalCertifiedPinned "187947536470_t0000" :=
  ⟨Kepler.LP.M05.T187947536470t0000.pin⟩

/-- `197980442642_t0000`（easy_4#324）
M-05 pin: payload module `Kepler.LP.M05.T197980442642t0000` (packed .dat bound certificate). -/
theorem lpT197980442642t0000 : LpTerminalCertifiedPinned "197980442642_t0000" :=
  ⟨Kepler.LP.M05.T197980442642t0000.pin⟩

/-- `135455049784_t0000`（easy_4#325）
M-05 pin: payload module `Kepler.LP.M05.T135455049784t0000` (packed .dat bound certificate). -/
theorem lpT135455049784t0000 : LpTerminalCertifiedPinned "135455049784_t0000" :=
  ⟨Kepler.LP.M05.T135455049784t0000.pin⟩

/-- `180359829024_t0000`（easy_4#326）
M-05 pin: payload module `Kepler.LP.M05.T180359829024t0000` (packed .dat bound certificate). -/
theorem lpT180359829024t0000 : LpTerminalCertifiedPinned "180359829024_t0000" :=
  ⟨Kepler.LP.M05.T180359829024t0000.pin⟩

/-- `86744363595_t0000`（easy_4#327）
M-05 pin: payload module `Kepler.LP.M05.T86744363595t0000` (packed .dat bound certificate). -/
theorem lpT86744363595t0000 : LpTerminalCertifiedPinned "86744363595_t0000" :=
  ⟨Kepler.LP.M05.T86744363595t0000.pin⟩

/-- `224612082242_t0000`（easy_4#328）
M-05 pin: payload module `Kepler.LP.M05.T224612082242t0000` (packed .dat bound certificate). -/
theorem lpT224612082242t0000 : LpTerminalCertifiedPinned "224612082242_t0000" :=
  ⟨Kepler.LP.M05.T224612082242t0000.pin⟩

/-- `98740424100_t0000`（easy_4#329）
M-05 pin: payload module `Kepler.LP.M05.T98740424100t0000` (packed .dat bound certificate). -/
theorem lpT98740424100t0000 : LpTerminalCertifiedPinned "98740424100_t0000" :=
  ⟨Kepler.LP.M05.T98740424100t0000.pin⟩

/-- `10578008822_t0000`（easy_4#330）
M-05 pin: payload module `Kepler.LP.M05.T10578008822t0000` (packed .dat bound certificate). -/
theorem lpT10578008822t0000 : LpTerminalCertifiedPinned "10578008822_t0000" :=
  ⟨Kepler.LP.M05.T10578008822t0000.pin⟩

/-- `216666485109_t0000`（easy_4#332）
M-05 pin: payload module `Kepler.LP.M05.T216666485109t0000` (packed .dat bound certificate). -/
theorem lpT216666485109t0000 : LpTerminalCertifiedPinned "216666485109_t0000" :=
  ⟨Kepler.LP.M05.T216666485109t0000.pin⟩

/-- `161169559728_t0000`（easy_4#333）
M-05 pin: payload module `Kepler.LP.M05.T161169559728t0000` (packed .dat bound certificate). -/
theorem lpT161169559728t0000 : LpTerminalCertifiedPinned "161169559728_t0000" :=
  ⟨Kepler.LP.M05.T161169559728t0000.pin⟩

/-- `136179046638_t0000`（easy_4#334）
M-05 pin: payload module `Kepler.LP.M05.T136179046638t0000` (packed .dat bound certificate). -/
theorem lpT136179046638t0000 : LpTerminalCertifiedPinned "136179046638_t0000" :=
  ⟨Kepler.LP.M05.T136179046638t0000.pin⟩

/-- `241904584176_t0000`（easy_4#335）
M-05 pin: payload module `Kepler.LP.M05.T241904584176t0000` (packed .dat bound certificate). -/
theorem lpT241904584176t0000 : LpTerminalCertifiedPinned "241904584176_t0000" :=
  ⟨Kepler.LP.M05.T241904584176t0000.pin⟩

/-- `86512611121_t0000`（easy_4#336）
M-05 pin: payload module `Kepler.LP.M05.T86512611121t0000` (packed .dat bound certificate). -/
theorem lpT86512611121t0000 : LpTerminalCertifiedPinned "86512611121_t0000" :=
  ⟨Kepler.LP.M05.T86512611121t0000.pin⟩

/-- `251117525334_t0000`（easy_4#337）
M-05 pin: payload module `Kepler.LP.M05.T251117525334t0000` (packed .dat bound certificate). -/
theorem lpT251117525334t0000 : LpTerminalCertifiedPinned "251117525334_t0000" :=
  ⟨Kepler.LP.M05.T251117525334t0000.pin⟩

/-- `18718055411_t0000`（easy_4#338）
M-05 pin: payload module `Kepler.LP.M05.T18718055411t0000` (packed .dat bound certificate). -/
theorem lpT18718055411t0000 : LpTerminalCertifiedPinned "18718055411_t0000" :=
  ⟨Kepler.LP.M05.T18718055411t0000.pin⟩

/-- `68659937007_t0000`（easy_4#339）
M-05 pin: payload module `Kepler.LP.M05.T68659937007t0000` (packed .dat bound certificate). -/
theorem lpT68659937007t0000 : LpTerminalCertifiedPinned "68659937007_t0000" :=
  ⟨Kepler.LP.M05.T68659937007t0000.pin⟩

/-- `6271534347_t0000`（easy_4#340）
M-05 pin: payload module `Kepler.LP.M05.T6271534347t0000` (packed .dat bound certificate). -/
theorem lpT6271534347t0000 : LpTerminalCertifiedPinned "6271534347_t0000" :=
  ⟨Kepler.LP.M05.T6271534347t0000.pin⟩

/-- `251818284756_t0000`（easy_4#341）
M-05 pin: payload module `Kepler.LP.M05.T251818284756t0000` (packed .dat bound certificate). -/
theorem lpT251818284756t0000 : LpTerminalCertifiedPinned "251818284756_t0000" :=
  ⟨Kepler.LP.M05.T251818284756t0000.pin⟩

/-- `98820964802_t0000`（easy_4#342）
M-05 pin: payload module `Kepler.LP.M05.T98820964802t0000` (packed .dat bound certificate). -/
theorem lpT98820964802t0000 : LpTerminalCertifiedPinned "98820964802_t0000" :=
  ⟨Kepler.LP.M05.T98820964802t0000.pin⟩

/-- `176356918188_t0000`（easy_4#343）
M-05 pin: payload module `Kepler.LP.M05.T176356918188t0000` (packed .dat bound certificate). -/
theorem lpT176356918188t0000 : LpTerminalCertifiedPinned "176356918188_t0000" :=
  ⟨Kepler.LP.M05.T176356918188t0000.pin⟩

/-- `79497050630_t0000`（easy_4#344）
M-05 pin: payload module `Kepler.LP.M05.T79497050630t0000` (packed .dat bound certificate). -/
theorem lpT79497050630t0000 : LpTerminalCertifiedPinned "79497050630_t0000" :=
  ⟨Kepler.LP.M05.T79497050630t0000.pin⟩

/-- `163904820802_t0000`（easy_4#345）
M-05 pin: payload module `Kepler.LP.M05.T163904820802t0000` (packed .dat bound certificate). -/
theorem lpT163904820802t0000 : LpTerminalCertifiedPinned "163904820802_t0000" :=
  ⟨Kepler.LP.M05.T163904820802t0000.pin⟩

/-- `59851473924_t0000`（easy_4#346）
M-05 pin: payload module `Kepler.LP.M05.T59851473924t0000` (packed .dat bound certificate). -/
theorem lpT59851473924t0000 : LpTerminalCertifiedPinned "59851473924_t0000" :=
  ⟨Kepler.LP.M05.T59851473924t0000.pin⟩

/-- `159568323880_t0000`（easy_4#347）
M-05 pin: payload module `Kepler.LP.M05.T159568323880t0000` (packed .dat bound certificate). -/
theorem lpT159568323880t0000 : LpTerminalCertifiedPinned "159568323880_t0000" :=
  ⟨Kepler.LP.M05.T159568323880t0000.pin⟩

/-- `182869174189_t0000`（easy_4#348）
M-05 pin: payload module `Kepler.LP.M05.T182869174189t0000` (packed .dat bound certificate). -/
theorem lpT182869174189t0000 : LpTerminalCertifiedPinned "182869174189_t0000" :=
  ⟨Kepler.LP.M05.T182869174189t0000.pin⟩

/-- `77440016408_t0000`（easy_4#349）
M-05 pin: payload module `Kepler.LP.M05.T77440016408t0000` (packed .dat bound certificate). -/
theorem lpT77440016408t0000 : LpTerminalCertifiedPinned "77440016408_t0000" :=
  ⟨Kepler.LP.M05.T77440016408t0000.pin⟩

/-- `152528391216_t0000`（easy_4#350）
M-05 pin: payload module `Kepler.LP.M05.T152528391216t0000` (packed .dat bound certificate). -/
theorem lpT152528391216t0000 : LpTerminalCertifiedPinned "152528391216_t0000" :=
  ⟨Kepler.LP.M05.T152528391216t0000.pin⟩

/-- `31804269737_t0000`（easy_4#351）
M-05 pin: payload module `Kepler.LP.M05.T31804269737t0000` (packed .dat bound certificate). -/
theorem lpT31804269737t0000 : LpTerminalCertifiedPinned "31804269737_t0000" :=
  ⟨Kepler.LP.M05.T31804269737t0000.pin⟩

/-- `76238536391_t0000`（easy_4#352）
M-05 pin: payload module `Kepler.LP.M05.T76238536391t0000` (packed .dat bound certificate). -/
theorem lpT76238536391t0000 : LpTerminalCertifiedPinned "76238536391_t0000" :=
  ⟨Kepler.LP.M05.T76238536391t0000.pin⟩

/-- `110848568511_t0000`（easy_4#353）
M-05 pin: payload module `Kepler.LP.M05.T110848568511t0000` (packed .dat bound certificate). -/
theorem lpT110848568511t0000 : LpTerminalCertifiedPinned "110848568511_t0000" :=
  ⟨Kepler.LP.M05.T110848568511t0000.pin⟩

/-- `99658357366_t0000`（easy_4#354）
M-05 pin: payload module `Kepler.LP.M05.T99658357366t0000` (packed .dat bound certificate). -/
theorem lpT99658357366t0000 : LpTerminalCertifiedPinned "99658357366_t0000" :=
  ⟨Kepler.LP.M05.T99658357366t0000.pin⟩

/-- `108982351410_t0000`（easy_4#355）
M-05 pin: payload module `Kepler.LP.M05.T108982351410t0000` (packed .dat bound certificate). -/
theorem lpT108982351410t0000 : LpTerminalCertifiedPinned "108982351410_t0000" :=
  ⟨Kepler.LP.M05.T108982351410t0000.pin⟩

/-- `132330650453_t0000`（easy_4#356）
M-05 pin: payload module `Kepler.LP.M05.T132330650453t0000` (packed .dat bound certificate). -/
theorem lpT132330650453t0000 : LpTerminalCertifiedPinned "132330650453_t0000" :=
  ⟨Kepler.LP.M05.T132330650453t0000.pin⟩

/-- `204348309853_t0000`（easy_4#357）
M-05 pin: payload module `Kepler.LP.M05.T204348309853t0000` (packed .dat bound certificate). -/
theorem lpT204348309853t0000 : LpTerminalCertifiedPinned "204348309853_t0000" :=
  ⟨Kepler.LP.M05.T204348309853t0000.pin⟩

/-- `124170873977_t0000`（easy_4#358）
M-05 pin: payload module `Kepler.LP.M05.T124170873977t0000` (packed .dat bound certificate). -/
theorem lpT124170873977t0000 : LpTerminalCertifiedPinned "124170873977_t0000" :=
  ⟨Kepler.LP.M05.T124170873977t0000.pin⟩

/-- `72851706693_t0000`（easy_4#359）
M-05 pin: payload module `Kepler.LP.M05.T72851706693t0000` (packed .dat bound certificate). -/
theorem lpT72851706693t0000 : LpTerminalCertifiedPinned "72851706693_t0000" :=
  ⟨Kepler.LP.M05.T72851706693t0000.pin⟩

/-- `67785629530_t0000`（easy_4#360）
M-05 pin: payload module `Kepler.LP.M05.T67785629530t0000` (packed .dat bound certificate). -/
theorem lpT67785629530t0000 : LpTerminalCertifiedPinned "67785629530_t0000" :=
  ⟨Kepler.LP.M05.T67785629530t0000.pin⟩

/-- `115477287462_t0000`（easy_4#361）
M-05 pin: payload module `Kepler.LP.M05.T115477287462t0000` (packed .dat bound certificate). -/
theorem lpT115477287462t0000 : LpTerminalCertifiedPinned "115477287462_t0000" :=
  ⟨Kepler.LP.M05.T115477287462t0000.pin⟩

/-- `44630388250_t0000`（easy_4#362）
M-05 pin: payload module `Kepler.LP.M05.T44630388250t0000` (packed .dat bound certificate). -/
theorem lpT44630388250t0000 : LpTerminalCertifiedPinned "44630388250_t0000" :=
  ⟨Kepler.LP.M05.T44630388250t0000.pin⟩

/-- `27641129332_t0000`（easy_4#363）
M-05 pin: payload module `Kepler.LP.M05.T27641129332t0000` (packed .dat bound certificate). -/
theorem lpT27641129332t0000 : LpTerminalCertifiedPinned "27641129332_t0000" :=
  ⟨Kepler.LP.M05.T27641129332t0000.pin⟩

/-- `229441555212_t0000`（easy_4#364）
M-05 pin: payload module `Kepler.LP.M05.T229441555212t0000` (packed .dat bound certificate). -/
theorem lpT229441555212t0000 : LpTerminalCertifiedPinned "229441555212_t0000" :=
  ⟨Kepler.LP.M05.T229441555212t0000.pin⟩

/-- `71525516086_t0000`（easy_4#366）
M-05 pin: payload module `Kepler.LP.M05.T71525516086t0000` (packed .dat bound certificate). -/
theorem lpT71525516086t0000 : LpTerminalCertifiedPinned "71525516086_t0000" :=
  ⟨Kepler.LP.M05.T71525516086t0000.pin⟩

/-- `97165898404_t0000`（easy_4#367）
M-05 pin: payload module `Kepler.LP.M05.T97165898404t0000` (packed .dat bound certificate). -/
theorem lpT97165898404t0000 : LpTerminalCertifiedPinned "97165898404_t0000" :=
  ⟨Kepler.LP.M05.T97165898404t0000.pin⟩

/-- `215022490880_t0000`（easy_4#368）
M-05 pin: payload module `Kepler.LP.M05.T215022490880t0000` (packed .dat bound certificate). -/
theorem lpT215022490880t0000 : LpTerminalCertifiedPinned "215022490880_t0000" :=
  ⟨Kepler.LP.M05.T215022490880t0000.pin⟩

/-- `105826112752_t0000`（easy_4#369）
M-05 pin: payload module `Kepler.LP.M05.T105826112752t0000` (packed .dat bound certificate). -/
theorem lpT105826112752t0000 : LpTerminalCertifiedPinned "105826112752_t0000" :=
  ⟨Kepler.LP.M05.T105826112752t0000.pin⟩

/-- `138512679985_t0000`（easy_4#370）
M-05 pin: payload module `Kepler.LP.M05.T138512679985t0000` (packed .dat bound certificate). -/
theorem lpT138512679985t0000 : LpTerminalCertifiedPinned "138512679985_t0000" :=
  ⟨Kepler.LP.M05.T138512679985t0000.pin⟩

/-- `193302392829_t0000`（easy_4#371）
M-05 pin: payload module `Kepler.LP.M05.T193302392829t0000` (packed .dat bound certificate). -/
theorem lpT193302392829t0000 : LpTerminalCertifiedPinned "193302392829_t0000" :=
  ⟨Kepler.LP.M05.T193302392829t0000.pin⟩

/-- `238600081631_t0000`（easy_4#372）
M-05 pin: payload module `Kepler.LP.M05.T238600081631t0000` (packed .dat bound certificate). -/
theorem lpT238600081631t0000 : LpTerminalCertifiedPinned "238600081631_t0000" :=
  ⟨Kepler.LP.M05.T238600081631t0000.pin⟩

/-- `160284598697_t0000`（easy_4#373）
M-05 pin: payload module `Kepler.LP.M05.T160284598697t0000` (packed .dat bound certificate). -/
theorem lpT160284598697t0000 : LpTerminalCertifiedPinned "160284598697_t0000" :=
  ⟨Kepler.LP.M05.T160284598697t0000.pin⟩

/-- `156477352261_t0000`（easy_4#374）
M-05 pin: payload module `Kepler.LP.M05.T156477352261t0000` (packed .dat bound certificate). -/
theorem lpT156477352261t0000 : LpTerminalCertifiedPinned "156477352261_t0000" :=
  ⟨Kepler.LP.M05.T156477352261t0000.pin⟩

/-- `79117411898_t0000`（easy_4#375）
M-05 pin: payload module `Kepler.LP.M05.T79117411898t0000` (packed .dat bound certificate). -/
theorem lpT79117411898t0000 : LpTerminalCertifiedPinned "79117411898_t0000" :=
  ⟨Kepler.LP.M05.T79117411898t0000.pin⟩

/-- `154315351983_t0000`（easy_4#376）
M-05 pin: payload module `Kepler.LP.M05.T154315351983t0000` (packed .dat bound certificate). -/
theorem lpT154315351983t0000 : LpTerminalCertifiedPinned "154315351983_t0000" :=
  ⟨Kepler.LP.M05.T154315351983t0000.pin⟩

/-- `7339786430_t0000`（easy_4#377）
M-05 pin: payload module `Kepler.LP.M05.T7339786430t0000` (packed .dat bound certificate). -/
theorem lpT7339786430t0000 : LpTerminalCertifiedPinned "7339786430_t0000" :=
  ⟨Kepler.LP.M05.T7339786430t0000.pin⟩

/-- `97345503304_t0000`（easy_4#378）
M-05 pin: payload module `Kepler.LP.M05.T97345503304t0000` (packed .dat bound certificate). -/
theorem lpT97345503304t0000 : LpTerminalCertifiedPinned "97345503304_t0000" :=
  ⟨Kepler.LP.M05.T97345503304t0000.pin⟩

/-- `89058053036_t0000`（easy_4#379）
M-05 pin: payload module `Kepler.LP.M05.T89058053036t0000` (packed .dat bound certificate). -/
theorem lpT89058053036t0000 : LpTerminalCertifiedPinned "89058053036_t0000" :=
  ⟨Kepler.LP.M05.T89058053036t0000.pin⟩

/-- `27941532140_t0000`（easy_4#380）
M-05 pin: payload module `Kepler.LP.M05.T27941532140t0000` (packed .dat bound certificate). -/
theorem lpT27941532140t0000 : LpTerminalCertifiedPinned "27941532140_t0000" :=
  ⟨Kepler.LP.M05.T27941532140t0000.pin⟩

/-- `90841933813_t0000`（easy_4#381）
M-05 pin: payload module `Kepler.LP.M05.T90841933813t0000` (packed .dat bound certificate). -/
theorem lpT90841933813t0000 : LpTerminalCertifiedPinned "90841933813_t0000" :=
  ⟨Kepler.LP.M05.T90841933813t0000.pin⟩

/-- `189216591632_t0000`（easy_4#382）
M-05 pin: payload module `Kepler.LP.M05.T189216591632t0000` (packed .dat bound certificate). -/
theorem lpT189216591632t0000 : LpTerminalCertifiedPinned "189216591632_t0000" :=
  ⟨Kepler.LP.M05.T189216591632t0000.pin⟩

/-- `87022406576_t0000`（easy_4#383）
M-05 pin: payload module `Kepler.LP.M05.T87022406576t0000` (packed .dat bound certificate). -/
theorem lpT87022406576t0000 : LpTerminalCertifiedPinned "87022406576_t0000" :=
  ⟨Kepler.LP.M05.T87022406576t0000.pin⟩

/-- `103812149526_t0000`（easy_4#384）
M-05 pin: payload module `Kepler.LP.M05.T103812149526t0000` (packed .dat bound certificate). -/
theorem lpT103812149526t0000 : LpTerminalCertifiedPinned "103812149526_t0000" :=
  ⟨Kepler.LP.M05.T103812149526t0000.pin⟩

/-- `192752377214_t0000`（easy_4#385）
M-05 pin: payload module `Kepler.LP.M05.T192752377214t0000` (packed .dat bound certificate). -/
theorem lpT192752377214t0000 : LpTerminalCertifiedPinned "192752377214_t0000" :=
  ⟨Kepler.LP.M05.T192752377214t0000.pin⟩

/-- `22472282539_t0000`（easy_4#386）
M-05 pin: payload module `Kepler.LP.M05.T22472282539t0000` (packed .dat bound certificate). -/
theorem lpT22472282539t0000 : LpTerminalCertifiedPinned "22472282539_t0000" :=
  ⟨Kepler.LP.M05.T22472282539t0000.pin⟩

/-- `209368399550_t0000`（easy_4#387）
M-05 pin: payload module `Kepler.LP.M05.T209368399550t0000` (packed .dat bound certificate). -/
theorem lpT209368399550t0000 : LpTerminalCertifiedPinned "209368399550_t0000" :=
  ⟨Kepler.LP.M05.T209368399550t0000.pin⟩

/-- `3741549839_t0000`（easy_4#388）
M-05 pin: payload module `Kepler.LP.M05.T3741549839t0000` (packed .dat bound certificate). -/
theorem lpT3741549839t0000 : LpTerminalCertifiedPinned "3741549839_t0000" :=
  ⟨Kepler.LP.M05.T3741549839t0000.pin⟩

/-- `167616730055_t0000`（easy_4#389）
M-05 pin: payload module `Kepler.LP.M05.T167616730055t0000` (packed .dat bound certificate). -/
theorem lpT167616730055t0000 : LpTerminalCertifiedPinned "167616730055_t0000" :=
  ⟨Kepler.LP.M05.T167616730055t0000.pin⟩

/-- `87254162513_t0000`（easy_4#390）
M-05 pin: payload module `Kepler.LP.M05.T87254162513t0000` (packed .dat bound certificate). -/
theorem lpT87254162513t0000 : LpTerminalCertifiedPinned "87254162513_t0000" :=
  ⟨Kepler.LP.M05.T87254162513t0000.pin⟩

/-- `221903349656_t0000`（easy_4#391）
M-05 pin: payload module `Kepler.LP.M05.T221903349656t0000` (packed .dat bound certificate). -/
theorem lpT221903349656t0000 : LpTerminalCertifiedPinned "221903349656_t0000" :=
  ⟨Kepler.LP.M05.T221903349656t0000.pin⟩

/-- `19735150082_t0000`（easy_4#392）
M-05 pin: payload module `Kepler.LP.M05.T19735150082t0000` (packed .dat bound certificate). -/
theorem lpT19735150082t0000 : LpTerminalCertifiedPinned "19735150082_t0000" :=
  ⟨Kepler.LP.M05.T19735150082t0000.pin⟩

/-- `259455175_t0000`（easy_4#393）
M-05 pin: payload module `Kepler.LP.M05.T259455175t0000` (packed .dat bound certificate). -/
theorem lpT259455175t0000 : LpTerminalCertifiedPinned "259455175_t0000" :=
  ⟨Kepler.LP.M05.T259455175t0000.pin⟩

/-- `126195045081_t0000`（easy_4#394）
M-05 pin: payload module `Kepler.LP.M05.T126195045081t0000` (packed .dat bound certificate). -/
theorem lpT126195045081t0000 : LpTerminalCertifiedPinned "126195045081_t0000" :=
  ⟨Kepler.LP.M05.T126195045081t0000.pin⟩

/-- `79366039842_t0000`（easy_4#395）
M-05 pin: payload module `Kepler.LP.M05.T79366039842t0000` (packed .dat bound certificate). -/
theorem lpT79366039842t0000 : LpTerminalCertifiedPinned "79366039842_t0000" :=
  ⟨Kepler.LP.M05.T79366039842t0000.pin⟩

/-- `152322243308_t0000`（easy_4#396）
M-05 pin: payload module `Kepler.LP.M05.T152322243308t0000` (packed .dat bound certificate). -/
theorem lpT152322243308t0000 : LpTerminalCertifiedPinned "152322243308_t0000" :=
  ⟨Kepler.LP.M05.T152322243308t0000.pin⟩

/-- `240120873481_t0000`（easy_4#397）
M-05 pin: payload module `Kepler.LP.M05.T240120873481t0000` (packed .dat bound certificate). -/
theorem lpT240120873481t0000 : LpTerminalCertifiedPinned "240120873481_t0000" :=
  ⟨Kepler.LP.M05.T240120873481t0000.pin⟩

/-- `12117840985_t0000`（easy_4#398）
M-05 pin: payload module `Kepler.LP.M05.T12117840985t0000` (packed .dat bound certificate). -/
theorem lpT12117840985t0000 : LpTerminalCertifiedPinned "12117840985_t0000" :=
  ⟨Kepler.LP.M05.T12117840985t0000.pin⟩

/-- `754827380_t0000`（easy_4#399）
M-05 pin: payload module `Kepler.LP.M05.T754827380t0000` (packed .dat bound certificate). -/
theorem lpT754827380t0000 : LpTerminalCertifiedPinned "754827380_t0000" :=
  ⟨Kepler.LP.M05.T754827380t0000.pin⟩

/-- `120710770642_t0000`（easy_4#400）
M-05 pin: payload module `Kepler.LP.M05.T120710770642t0000` (packed .dat bound certificate). -/
theorem lpT120710770642t0000 : LpTerminalCertifiedPinned "120710770642_t0000" :=
  ⟨Kepler.LP.M05.T120710770642t0000.pin⟩

/-- `186796445538_t0000`（easy_4#401）
M-05 pin: payload module `Kepler.LP.M05.T186796445538t0000` (packed .dat bound certificate). -/
theorem lpT186796445538t0000 : LpTerminalCertifiedPinned "186796445538_t0000" :=
  ⟨Kepler.LP.M05.T186796445538t0000.pin⟩

/-- `118034631954_t0000`（easy_4#402）
M-05 pin: payload module `Kepler.LP.M05.T118034631954t0000` (packed .dat bound certificate). -/
theorem lpT118034631954t0000 : LpTerminalCertifiedPinned "118034631954_t0000" :=
  ⟨Kepler.LP.M05.T118034631954t0000.pin⟩

/-- `83349636444_t0000`（easy_4#403）
M-05 pin: payload module `Kepler.LP.M05.T83349636444t0000` (packed .dat bound certificate). -/
theorem lpT83349636444t0000 : LpTerminalCertifiedPinned "83349636444_t0000" :=
  ⟨Kepler.LP.M05.T83349636444t0000.pin⟩

/-- `237590409030_t0000`（easy_4#404）
M-05 pin: payload module `Kepler.LP.M05.T237590409030t0000` (packed .dat bound certificate). -/
theorem lpT237590409030t0000 : LpTerminalCertifiedPinned "237590409030_t0000" :=
  ⟨Kepler.LP.M05.T237590409030t0000.pin⟩

/-- `105640100681_t0000`（easy_4#405）
M-05 pin: payload module `Kepler.LP.M05.T105640100681t0000` (packed .dat bound certificate). -/
theorem lpT105640100681t0000 : LpTerminalCertifiedPinned "105640100681_t0000" :=
  ⟨Kepler.LP.M05.T105640100681t0000.pin⟩

/-- `54168958033_t0000`（easy_4#406）
M-05 pin: payload module `Kepler.LP.M05.T54168958033t0000` (packed .dat bound certificate). -/
theorem lpT54168958033t0000 : LpTerminalCertifiedPinned "54168958033_t0000" :=
  ⟨Kepler.LP.M05.T54168958033t0000.pin⟩

/-- `92330799730_t0000`（easy_4#407）
M-05 pin: payload module `Kepler.LP.M05.T92330799730t0000` (packed .dat bound certificate). -/
theorem lpT92330799730t0000 : LpTerminalCertifiedPinned "92330799730_t0000" :=
  ⟨Kepler.LP.M05.T92330799730t0000.pin⟩

/-- `60406962964_t0000`（easy_4#408）
M-05 pin: payload module `Kepler.LP.M05.T60406962964t0000` (packed .dat bound certificate). -/
theorem lpT60406962964t0000 : LpTerminalCertifiedPinned "60406962964_t0000" :=
  ⟨Kepler.LP.M05.T60406962964t0000.pin⟩

/-- `90909149425_t0000`（easy_4#409）
M-05 pin: payload module `Kepler.LP.M05.T90909149425t0000` (packed .dat bound certificate). -/
theorem lpT90909149425t0000 : LpTerminalCertifiedPinned "90909149425_t0000" :=
  ⟨Kepler.LP.M05.T90909149425t0000.pin⟩

/-- `108850415379_t0000`（easy_4#410）
M-05 pin: payload module `Kepler.LP.M05.T108850415379t0000` (packed .dat bound certificate). -/
theorem lpT108850415379t0000 : LpTerminalCertifiedPinned "108850415379_t0000" :=
  ⟨Kepler.LP.M05.T108850415379t0000.pin⟩

/-- `25547211858_t0000`（easy_4#411）
M-05 pin: payload module `Kepler.LP.M05.T25547211858t0000` (packed .dat bound certificate). -/
theorem lpT25547211858t0000 : LpTerminalCertifiedPinned "25547211858_t0000" :=
  ⟨Kepler.LP.M05.T25547211858t0000.pin⟩

/-- `92684155541_t0000`（easy_4#412）
M-05 pin: payload module `Kepler.LP.M05.T92684155541t0000` (packed .dat bound certificate). -/
theorem lpT92684155541t0000 : LpTerminalCertifiedPinned "92684155541_t0000" :=
  ⟨Kepler.LP.M05.T92684155541t0000.pin⟩

/-- `26732895941_t0000`（easy_4#413）
M-05 pin: payload module `Kepler.LP.M05.T26732895941t0000` (packed .dat bound certificate). -/
theorem lpT26732895941t0000 : LpTerminalCertifiedPinned "26732895941_t0000" :=
  ⟨Kepler.LP.M05.T26732895941t0000.pin⟩

/-- `103846987733_t0000`（easy_4#414）
M-05 pin: payload module `Kepler.LP.M05.T103846987733t0000` (packed .dat bound certificate). -/
theorem lpT103846987733t0000 : LpTerminalCertifiedPinned "103846987733_t0000" :=
  ⟨Kepler.LP.M05.T103846987733t0000.pin⟩

/-- `33355259350_t0000`（easy_4#415）
M-05 pin: payload module `Kepler.LP.M05.T33355259350t0000` (packed .dat bound certificate). -/
theorem lpT33355259350t0000 : LpTerminalCertifiedPinned "33355259350_t0000" :=
  ⟨Kepler.LP.M05.T33355259350t0000.pin⟩

/-- `33978766815_t0000`（easy_4#416）
M-05 pin: payload module `Kepler.LP.M05.T33978766815t0000` (packed .dat bound certificate). -/
theorem lpT33978766815t0000 : LpTerminalCertifiedPinned "33978766815_t0000" :=
  ⟨Kepler.LP.M05.T33978766815t0000.pin⟩

/-- `152728676306_t0000`（easy_4#417）
M-05 pin: payload module `Kepler.LP.M05.T152728676306t0000` (packed .dat bound certificate). -/
theorem lpT152728676306t0000 : LpTerminalCertifiedPinned "152728676306_t0000" :=
  ⟨Kepler.LP.M05.T152728676306t0000.pin⟩

/-- `98470796064_t0000`（easy_4#418）
M-05 pin: payload module `Kepler.LP.M05.T98470796064t0000` (packed .dat bound certificate). -/
theorem lpT98470796064t0000 : LpTerminalCertifiedPinned "98470796064_t0000" :=
  ⟨Kepler.LP.M05.T98470796064t0000.pin⟩

/-- `19633701824_t0000`（easy_4#419）
M-05 pin: payload module `Kepler.LP.M05.T19633701824t0000` (packed .dat bound certificate). -/
theorem lpT19633701824t0000 : LpTerminalCertifiedPinned "19633701824_t0000" :=
  ⟨Kepler.LP.M05.T19633701824t0000.pin⟩

/-- `224180334794_t0000`（easy_4#420）
M-05 pin: payload module `Kepler.LP.M05.T224180334794t0000` (packed .dat bound certificate). -/
theorem lpT224180334794t0000 : LpTerminalCertifiedPinned "224180334794_t0000" :=
  ⟨Kepler.LP.M05.T224180334794t0000.pin⟩

/-- `162560607687_t0000`（easy_4#421）
M-05 pin: payload module `Kepler.LP.M05.T162560607687t0000` (packed .dat bound certificate). -/
theorem lpT162560607687t0000 : LpTerminalCertifiedPinned "162560607687_t0000" :=
  ⟨Kepler.LP.M05.T162560607687t0000.pin⟩

/-- `29745285626_t0000`（easy_4#422）
M-05 pin: payload module `Kepler.LP.M05.T29745285626t0000` (packed .dat bound certificate). -/
theorem lpT29745285626t0000 : LpTerminalCertifiedPinned "29745285626_t0000" :=
  ⟨Kepler.LP.M05.T29745285626t0000.pin⟩

/-- `183386281633_t0000`（easy_4#423）
M-05 pin: payload module `Kepler.LP.M05.T183386281633t0000` (packed .dat bound certificate). -/
theorem lpT183386281633t0000 : LpTerminalCertifiedPinned "183386281633_t0000" :=
  ⟨Kepler.LP.M05.T183386281633t0000.pin⟩

/-- `149188154139_t0000`（easy_4#424）
M-05 pin: payload module `Kepler.LP.M05.T149188154139t0000` (packed .dat bound certificate). -/
theorem lpT149188154139t0000 : LpTerminalCertifiedPinned "149188154139_t0000" :=
  ⟨Kepler.LP.M05.T149188154139t0000.pin⟩

/-- `203566053964_t0000`（easy_4#425）
M-05 pin: payload module `Kepler.LP.M05.T203566053964t0000` (packed .dat bound certificate). -/
theorem lpT203566053964t0000 : LpTerminalCertifiedPinned "203566053964_t0000" :=
  ⟨Kepler.LP.M05.T203566053964t0000.pin⟩

/-- `32965240646_t0000`（easy_4#426）
M-05 pin: payload module `Kepler.LP.M05.T32965240646t0000` (packed .dat bound certificate). -/
theorem lpT32965240646t0000 : LpTerminalCertifiedPinned "32965240646_t0000" :=
  ⟨Kepler.LP.M05.T32965240646t0000.pin⟩

/-- `231143328958_t0000`（easy_4#427）
M-05 pin: payload module `Kepler.LP.M05.T231143328958t0000` (packed .dat bound certificate). -/
theorem lpT231143328958t0000 : LpTerminalCertifiedPinned "231143328958_t0000" :=
  ⟨Kepler.LP.M05.T231143328958t0000.pin⟩

/-- `55356378922_t0000`（easy_4#428）
M-05 pin: payload module `Kepler.LP.M05.T55356378922t0000` (packed .dat bound certificate). -/
theorem lpT55356378922t0000 : LpTerminalCertifiedPinned "55356378922_t0000" :=
  ⟨Kepler.LP.M05.T55356378922t0000.pin⟩

/-- `215041750248_t0000`（easy_4#429）
M-05 pin: payload module `Kepler.LP.M05.T215041750248t0000` (packed .dat bound certificate). -/
theorem lpT215041750248t0000 : LpTerminalCertifiedPinned "215041750248_t0000" :=
  ⟨Kepler.LP.M05.T215041750248t0000.pin⟩

/-- `110870759930_t0000`（easy_4#430）
M-05 pin: payload module `Kepler.LP.M05.T110870759930t0000` (packed .dat bound certificate). -/
theorem lpT110870759930t0000 : LpTerminalCertifiedPinned "110870759930_t0000" :=
  ⟨Kepler.LP.M05.T110870759930t0000.pin⟩

/-- `114472792276_t0000`（easy_4#431）
M-05 pin: payload module `Kepler.LP.M05.T114472792276t0000` (packed .dat bound certificate). -/
theorem lpT114472792276t0000 : LpTerminalCertifiedPinned "114472792276_t0000" :=
  ⟨Kepler.LP.M05.T114472792276t0000.pin⟩

/-- `1400163628_t0000`（easy_4#432）
M-05 pin: payload module `Kepler.LP.M05.T1400163628t0000` (packed .dat bound certificate). -/
theorem lpT1400163628t0000 : LpTerminalCertifiedPinned "1400163628_t0000" :=
  ⟨Kepler.LP.M05.T1400163628t0000.pin⟩

/-- `185266201052_t0000`（easy_4#433）
M-05 pin: payload module `Kepler.LP.M05.T185266201052t0000` (packed .dat bound certificate). -/
theorem lpT185266201052t0000 : LpTerminalCertifiedPinned "185266201052_t0000" :=
  ⟨Kepler.LP.M05.T185266201052t0000.pin⟩

/-- `244839825716_t0000`（easy_4#434）
M-05 pin: payload module `Kepler.LP.M05.T244839825716t0000` (packed .dat bound certificate). -/
theorem lpT244839825716t0000 : LpTerminalCertifiedPinned "244839825716_t0000" :=
  ⟨Kepler.LP.M05.T244839825716t0000.pin⟩

/-- `98918745696_t0000`（easy_4#435）
M-05 pin: payload module `Kepler.LP.M05.T98918745696t0000` (packed .dat bound certificate). -/
theorem lpT98918745696t0000 : LpTerminalCertifiedPinned "98918745696_t0000" :=
  ⟨Kepler.LP.M05.T98918745696t0000.pin⟩

/-- `218791573003_t0000`（easy_4#436）
M-05 pin: payload module `Kepler.LP.M05.T218791573003t0000` (packed .dat bound certificate). -/
theorem lpT218791573003t0000 : LpTerminalCertifiedPinned "218791573003_t0000" :=
  ⟨Kepler.LP.M05.T218791573003t0000.pin⟩

/-- `49908173630_t0000`（easy_4#437）
M-05 pin: payload module `Kepler.LP.M05.T49908173630t0000` (packed .dat bound certificate). -/
theorem lpT49908173630t0000 : LpTerminalCertifiedPinned "49908173630_t0000" :=
  ⟨Kepler.LP.M05.T49908173630t0000.pin⟩

/-- `200496343587_t0000`（easy_4#438）
M-05 pin: payload module `Kepler.LP.M05.T200496343587t0000` (packed .dat bound certificate). -/
theorem lpT200496343587t0000 : LpTerminalCertifiedPinned "200496343587_t0000" :=
  ⟨Kepler.LP.M05.T200496343587t0000.pin⟩

/-- `88805898533_t0000`（easy_4#439）
M-05 pin: payload module `Kepler.LP.M05.T88805898533t0000` (packed .dat bound certificate). -/
theorem lpT88805898533t0000 : LpTerminalCertifiedPinned "88805898533_t0000" :=
  ⟨Kepler.LP.M05.T88805898533t0000.pin⟩

/-- `2268601894_t0000`（easy_4#440）
M-05 pin: payload module `Kepler.LP.M05.T2268601894t0000` (packed .dat bound certificate). -/
theorem lpT2268601894t0000 : LpTerminalCertifiedPinned "2268601894_t0000" :=
  ⟨Kepler.LP.M05.T2268601894t0000.pin⟩

/-- `103764247739_t0000`（easy_4#441）
M-05 pin: payload module `Kepler.LP.M05.T103764247739t0000` (packed .dat bound certificate). -/
theorem lpT103764247739t0000 : LpTerminalCertifiedPinned "103764247739_t0000" :=
  ⟨Kepler.LP.M05.T103764247739t0000.pin⟩

/-- `72088703587_t0000`（easy_4#442）
M-05 pin: payload module `Kepler.LP.M05.T72088703587t0000` (packed .dat bound certificate). -/
theorem lpT72088703587t0000 : LpTerminalCertifiedPinned "72088703587_t0000" :=
  ⟨Kepler.LP.M05.T72088703587t0000.pin⟩

/-- `121430453896_t0000`（easy_4#443）
M-05 pin: payload module `Kepler.LP.M05.T121430453896t0000` (packed .dat bound certificate). -/
theorem lpT121430453896t0000 : LpTerminalCertifiedPinned "121430453896_t0000" :=
  ⟨Kepler.LP.M05.T121430453896t0000.pin⟩

/-- `178325959137_t0000`（easy_4#444）
M-05 pin: payload module `Kepler.LP.M05.T178325959137t0000` (packed .dat bound certificate). -/
theorem lpT178325959137t0000 : LpTerminalCertifiedPinned "178325959137_t0000" :=
  ⟨Kepler.LP.M05.T178325959137t0000.pin⟩

/-- `231268811498_t0000`（easy_4#445）
M-05 pin: payload module `Kepler.LP.M05.T231268811498t0000` (packed .dat bound certificate). -/
theorem lpT231268811498t0000 : LpTerminalCertifiedPinned "231268811498_t0000" :=
  ⟨Kepler.LP.M05.T231268811498t0000.pin⟩

/-- `119537477421_t0000`（easy_4#446）
M-05 pin: payload module `Kepler.LP.M05.T119537477421t0000` (packed .dat bound certificate). -/
theorem lpT119537477421t0000 : LpTerminalCertifiedPinned "119537477421_t0000" :=
  ⟨Kepler.LP.M05.T119537477421t0000.pin⟩

/-- `1542628954_t0000`（easy_4#447）
M-05 pin: payload module `Kepler.LP.M05.T1542628954t0000` (packed .dat bound certificate). -/
theorem lpT1542628954t0000 : LpTerminalCertifiedPinned "1542628954_t0000" :=
  ⟨Kepler.LP.M05.T1542628954t0000.pin⟩

/-- `140336835943_t0000`（easy_4#448）
M-05 pin: payload module `Kepler.LP.M05.T140336835943t0000` (packed .dat bound certificate). -/
theorem lpT140336835943t0000 : LpTerminalCertifiedPinned "140336835943_t0000" :=
  ⟨Kepler.LP.M05.T140336835943t0000.pin⟩

/-- `83886534843_t0000`（easy_4#449）
M-05 pin: payload module `Kepler.LP.M05.T83886534843t0000` (packed .dat bound certificate). -/
theorem lpT83886534843t0000 : LpTerminalCertifiedPinned "83886534843_t0000" :=
  ⟨Kepler.LP.M05.T83886534843t0000.pin⟩

/-- `37549012900_t0000`（easy_4#450）
M-05 pin: payload module `Kepler.LP.M05.T37549012900t0000` (packed .dat bound certificate). -/
theorem lpT37549012900t0000 : LpTerminalCertifiedPinned "37549012900_t0000" :=
  ⟨Kepler.LP.M05.T37549012900t0000.pin⟩

/-- `14587315885_t0000`（easy_4#451）
M-05 pin: payload module `Kepler.LP.M05.T14587315885t0000` (packed .dat bound certificate). -/
theorem lpT14587315885t0000 : LpTerminalCertifiedPinned "14587315885_t0000" :=
  ⟨Kepler.LP.M05.T14587315885t0000.pin⟩

/-- `167431759463_t0000`（easy_4#452）
M-05 pin: payload module `Kepler.LP.M05.T167431759463t0000` (packed .dat bound certificate). -/
theorem lpT167431759463t0000 : LpTerminalCertifiedPinned "167431759463_t0000" :=
  ⟨Kepler.LP.M05.T167431759463t0000.pin⟩

/-- `68269362682_t0000`（easy_4#453）
M-05 pin: payload module `Kepler.LP.M05.T68269362682t0000` (packed .dat bound certificate). -/
theorem lpT68269362682t0000 : LpTerminalCertifiedPinned "68269362682_t0000" :=
  ⟨Kepler.LP.M05.T68269362682t0000.pin⟩

/-- `171983287171_t0000`（easy_4#454）
M-05 pin: payload module `Kepler.LP.M05.T171983287171t0000` (packed .dat bound certificate). -/
theorem lpT171983287171t0000 : LpTerminalCertifiedPinned "171983287171_t0000" :=
  ⟨Kepler.LP.M05.T171983287171t0000.pin⟩

/-- `85725619666_t0000`（easy_4#455）
M-05 pin: payload module `Kepler.LP.M05.T85725619666t0000` (packed .dat bound certificate). -/
theorem lpT85725619666t0000 : LpTerminalCertifiedPinned "85725619666_t0000" :=
  ⟨Kepler.LP.M05.T85725619666t0000.pin⟩

/-- `98260542073_t0000`（easy_4#456）
M-05 pin: payload module `Kepler.LP.M05.T98260542073t0000` (packed .dat bound certificate). -/
theorem lpT98260542073t0000 : LpTerminalCertifiedPinned "98260542073_t0000" :=
  ⟨Kepler.LP.M05.T98260542073t0000.pin⟩

/-- `21407096514_t0000`（easy_4#457）
M-05 pin: payload module `Kepler.LP.M05.T21407096514t0000` (packed .dat bound certificate). -/
theorem lpT21407096514t0000 : LpTerminalCertifiedPinned "21407096514_t0000" :=
  ⟨Kepler.LP.M05.T21407096514t0000.pin⟩

/-- `133429688353_t0000`（easy_4#458）
M-05 pin: payload module `Kepler.LP.M05.T133429688353t0000` (packed .dat bound certificate). -/
theorem lpT133429688353t0000 : LpTerminalCertifiedPinned "133429688353_t0000" :=
  ⟨Kepler.LP.M05.T133429688353t0000.pin⟩

/-- `40512197249_t0000`（easy_4#459）
M-05 pin: payload module `Kepler.LP.M05.T40512197249t0000` (packed .dat bound certificate). -/
theorem lpT40512197249t0000 : LpTerminalCertifiedPinned "40512197249_t0000" :=
  ⟨Kepler.LP.M05.T40512197249t0000.pin⟩

/-- `80814375355_t0000`（easy_4#460）
M-05 pin: payload module `Kepler.LP.M05.T80814375355t0000` (packed .dat bound certificate). -/
theorem lpT80814375355t0000 : LpTerminalCertifiedPinned "80814375355_t0000" :=
  ⟨Kepler.LP.M05.T80814375355t0000.pin⟩

/-- `144961996958_t0000`（easy_4#461）
M-05 pin: payload module `Kepler.LP.M05.T144961996958t0000` (packed .dat bound certificate). -/
theorem lpT144961996958t0000 : LpTerminalCertifiedPinned "144961996958_t0000" :=
  ⟨Kepler.LP.M05.T144961996958t0000.pin⟩

/-- `176040357361_t0000`（easy_4#462）
M-05 pin: payload module `Kepler.LP.M05.T176040357361t0000` (packed .dat bound certificate). -/
theorem lpT176040357361t0000 : LpTerminalCertifiedPinned "176040357361_t0000" :=
  ⟨Kepler.LP.M05.T176040357361t0000.pin⟩

/-- `108903137414_t0000`（easy_4#463）
M-05 pin: payload module `Kepler.LP.M05.T108903137414t0000` (packed .dat bound certificate). -/
theorem lpT108903137414t0000 : LpTerminalCertifiedPinned "108903137414_t0000" :=
  ⟨Kepler.LP.M05.T108903137414t0000.pin⟩

/-- `112047188212_t0000`（easy_4#464）
M-05 pin: payload module `Kepler.LP.M05.T112047188212t0000` (packed .dat bound certificate). -/
theorem lpT112047188212t0000 : LpTerminalCertifiedPinned "112047188212_t0000" :=
  ⟨Kepler.LP.M05.T112047188212t0000.pin⟩

theorem lpAllRoot57Pinned : AllLpTerminalCertifiedPinned lpRootIds57 := by
  intro id hid
  simp only [lpRootIds57, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT14892312122t0000
  rcases hid with rfl | hid
  · exact lpT228063234308t0000
  rcases hid with rfl | hid
  · exact lpT29196277198t0000
  rcases hid with rfl | hid
  · exact lpT66008531752t0000
  rcases hid with rfl | hid
  · exact lpT92214837984t0000
  rcases hid with rfl | hid
  · exact lpT69379650779t0000
  rcases hid with rfl | hid
  · exact lpT39025568352t0000
  rcases hid with rfl | hid
  · exact lpT36721919125t0000
  rcases hid with rfl | hid
  · exact lpT69578286845t0000
  rcases hid with rfl | hid
  · exact lpT55591094155t0000
  rcases hid with rfl | hid
  · exact lpT26294590131t0000
  rcases hid with rfl | hid
  · exact lpT52268399091t0000
  rcases hid with rfl | hid
  · exact lpT51188516311t0000
  rcases hid with rfl | hid
  · exact lpT202766793965t0000
  rcases hid with rfl | hid
  · exact lpT124719003298t0000
  rcases hid with rfl | hid
  · exact lpT223416983821t0000
  rcases hid with rfl | hid
  · exact lpT81011816985t0000
  rcases hid with rfl | hid
  · exact lpT118800038267t0000
  rcases hid with rfl | hid
  · exact lpT159146074878t0000
  rcases hid with rfl | hid
  · exact lpT104720951411t0000
  rcases hid with rfl | hid
  · exact lpT73775343845t0000
  rcases hid with rfl | hid
  · exact lpT184327067027t0000
  rcases hid with rfl | hid
  · exact lpT75656376129t0000
  rcases hid with rfl | hid
  · exact lpT223859948563t0000
  rcases hid with rfl | hid
  · exact lpT123075283871t0000
  rcases hid with rfl | hid
  · exact lpT67710758691t0000
  rcases hid with rfl | hid
  · exact lpT81215298635t0000
  rcases hid with rfl | hid
  · exact lpT29663849506t0000
  rcases hid with rfl | hid
  · exact lpT116432952489t0000
  rcases hid with rfl | hid
  · exact lpT104658197059t0000
  rcases hid with rfl | hid
  · exact lpT20056790668t0000
  rcases hid with rfl | hid
  · exact lpT246085326492t0000
  rcases hid with rfl | hid
  · exact lpT2093716137t0000
  rcases hid with rfl | hid
  · exact lpT5787443546t0000
  rcases hid with rfl | hid
  · exact lpT170473337360t0000
  rcases hid with rfl | hid
  · exact lpT176065359323t0000
  rcases hid with rfl | hid
  · exact lpT11308051601t0000
  rcases hid with rfl | hid
  · exact lpT127224731780t0000
  rcases hid with rfl | hid
  · exact lpT17862897153t0000
  rcases hid with rfl | hid
  · exact lpT200008992567t0000
  rcases hid with rfl | hid
  · exact lpT93153771484t0000
  rcases hid with rfl | hid
  · exact lpT201999140038t0000
  rcases hid with rfl | hid
  · exact lpT164735063380t0000
  rcases hid with rfl | hid
  · exact lpT77397823440t0000
  rcases hid with rfl | hid
  · exact lpT150476587242t0000
  rcases hid with rfl | hid
  · exact lpT123199447806t0000
  rcases hid with rfl | hid
  · exact lpT22655015524t0000
  rcases hid with rfl | hid
  · exact lpT107000152307t0000
  rcases hid with rfl | hid
  · exact lpT45703585805t0000
  rcases hid with rfl | hid
  · exact lpT19289838397t0000
  rcases hid with rfl | hid
  · exact lpT182022446205t0000
  rcases hid with rfl | hid
  · exact lpT140462071094t0000
  rcases hid with rfl | hid
  · exact lpT91561674428t0000
  rcases hid with rfl | hid
  · exact lpT118690938988t0000
  rcases hid with rfl | hid
  · exact lpT221902291842t0000
  rcases hid with rfl | hid
  · exact lpT198997404862t0000
  rcases hid with rfl | hid
  · exact lpT62737619803t0000
  rcases hid with rfl | hid
  · exact lpT115984317784t0000
  rcases hid with rfl | hid
  · exact lpT112558838286t0000
  rcases hid with rfl | hid
  · exact lpT90689363261t0000
  rcases hid with rfl | hid
  · exact lpT187398358692t0000
  rcases hid with rfl | hid
  · exact lpT4951246974t0000
  rcases hid with rfl | hid
  · exact lpT216279504554t0000
  rcases hid with rfl | hid
  · exact lpT94665885248t0000
  rcases hid with rfl | hid
  · exact lpT131378333114t0000
  rcases hid with rfl | hid
  · exact lpT193494109642t0000
  rcases hid with rfl | hid
  · exact lpT147619341891t0000
  rcases hid with rfl | hid
  · exact lpT206690303648t0000
  rcases hid with rfl | hid
  · exact lpT33186953647t0000
  rcases hid with rfl | hid
  · exact lpT56725840122t0000
  rcases hid with rfl | hid
  · exact lpT23091483236t0000
  rcases hid with rfl | hid
  · exact lpT141865248609t0000
  rcases hid with rfl | hid
  · exact lpT109045272027t0000
  rcases hid with rfl | hid
  · exact lpT106735037808t0000
  rcases hid with rfl | hid
  · exact lpT169281207866t0000
  rcases hid with rfl | hid
  · exact lpT187021359747t0000
  rcases hid with rfl | hid
  · exact lpT205848650335t0000
  rcases hid with rfl | hid
  · exact lpT121242016422t0000
  rcases hid with rfl | hid
  · exact lpT239441934028t0000
  rcases hid with rfl | hid
  · exact lpT72123602371t0000
  rcases hid with rfl | hid
  · exact lpT218082645751t0000
  rcases hid with rfl | hid
  · exact lpT135555609232t0000
  rcases hid with rfl | hid
  · exact lpT204508352194t0000
  rcases hid with rfl | hid
  · exact lpT239179365207t0000
  rcases hid with rfl | hid
  · exact lpT92343978023t0000
  rcases hid with rfl | hid
  · exact lpT129787069341t0000
  rcases hid with rfl | hid
  · exact lpT4057484715t0000
  rcases hid with rfl | hid
  · exact lpT140113390779t0000
  rcases hid with rfl | hid
  · exact lpT127995061326t0000
  rcases hid with rfl | hid
  · exact lpT8709546369t0000
  rcases hid with rfl | hid
  · exact lpT48926438912t0000
  rcases hid with rfl | hid
  · exact lpT173414950162t0000
  rcases hid with rfl | hid
  · exact lpT71146905831t0000
  rcases hid with rfl | hid
  · exact lpT209786454881t0000
  rcases hid with rfl | hid
  · exact lpT219082658528t0000
  rcases hid with rfl | hid
  · exact lpT42876832954t0000
  rcases hid with rfl | hid
  · exact lpT156965220315t0000
  rcases hid with rfl | hid
  · exact lpT28634117774t0000
  rcases hid with rfl | hid
  · exact lpT241383038524t0000
  rcases hid with rfl | hid
  · exact lpT214704355540t0000
  rcases hid with rfl | hid
  · exact lpT138657748105t0000
  rcases hid with rfl | hid
  · exact lpT118511377431t0000
  rcases hid with rfl | hid
  · exact lpT101912983442t0000
  rcases hid with rfl | hid
  · exact lpT138841265027t0000
  rcases hid with rfl | hid
  · exact lpT244330280266t0000
  rcases hid with rfl | hid
  · exact lpT62398142797t0000
  rcases hid with rfl | hid
  · exact lpT222132709628t0000
  rcases hid with rfl | hid
  · exact lpT174959213116t0000
  rcases hid with rfl | hid
  · exact lpT77683571926t0000
  rcases hid with rfl | hid
  · exact lpT148671523651t0000
  rcases hid with rfl | hid
  · exact lpT187947536470t0000
  rcases hid with rfl | hid
  · exact lpT197980442642t0000
  rcases hid with rfl | hid
  · exact lpT135455049784t0000
  rcases hid with rfl | hid
  · exact lpT180359829024t0000
  rcases hid with rfl | hid
  · exact lpT86744363595t0000
  rcases hid with rfl | hid
  · exact lpT224612082242t0000
  rcases hid with rfl | hid
  · exact lpT98740424100t0000
  rcases hid with rfl | hid
  · exact lpT10578008822t0000
  rcases hid with rfl | hid
  · exact lpT216666485109t0000
  rcases hid with rfl | hid
  · exact lpT161169559728t0000
  rcases hid with rfl | hid
  · exact lpT136179046638t0000
  rcases hid with rfl | hid
  · exact lpT241904584176t0000
  rcases hid with rfl | hid
  · exact lpT86512611121t0000
  rcases hid with rfl | hid
  · exact lpT251117525334t0000
  rcases hid with rfl | hid
  · exact lpT18718055411t0000
  rcases hid with rfl | hid
  · exact lpT68659937007t0000
  rcases hid with rfl | hid
  · exact lpT6271534347t0000
  rcases hid with rfl | hid
  · exact lpT251818284756t0000
  rcases hid with rfl | hid
  · exact lpT98820964802t0000
  rcases hid with rfl | hid
  · exact lpT176356918188t0000
  rcases hid with rfl | hid
  · exact lpT79497050630t0000
  rcases hid with rfl | hid
  · exact lpT163904820802t0000
  rcases hid with rfl | hid
  · exact lpT59851473924t0000
  rcases hid with rfl | hid
  · exact lpT159568323880t0000
  rcases hid with rfl | hid
  · exact lpT182869174189t0000
  rcases hid with rfl | hid
  · exact lpT77440016408t0000
  rcases hid with rfl | hid
  · exact lpT152528391216t0000
  rcases hid with rfl | hid
  · exact lpT31804269737t0000
  rcases hid with rfl | hid
  · exact lpT76238536391t0000
  rcases hid with rfl | hid
  · exact lpT110848568511t0000
  rcases hid with rfl | hid
  · exact lpT99658357366t0000
  rcases hid with rfl | hid
  · exact lpT108982351410t0000
  rcases hid with rfl | hid
  · exact lpT132330650453t0000
  rcases hid with rfl | hid
  · exact lpT204348309853t0000
  rcases hid with rfl | hid
  · exact lpT124170873977t0000
  rcases hid with rfl | hid
  · exact lpT72851706693t0000
  rcases hid with rfl | hid
  · exact lpT67785629530t0000
  rcases hid with rfl | hid
  · exact lpT115477287462t0000
  rcases hid with rfl | hid
  · exact lpT44630388250t0000
  rcases hid with rfl | hid
  · exact lpT27641129332t0000
  rcases hid with rfl | hid
  · exact lpT229441555212t0000
  rcases hid with rfl | hid
  · exact lpT71525516086t0000
  rcases hid with rfl | hid
  · exact lpT97165898404t0000
  rcases hid with rfl | hid
  · exact lpT215022490880t0000
  rcases hid with rfl | hid
  · exact lpT105826112752t0000
  rcases hid with rfl | hid
  · exact lpT138512679985t0000
  rcases hid with rfl | hid
  · exact lpT193302392829t0000
  rcases hid with rfl | hid
  · exact lpT238600081631t0000
  rcases hid with rfl | hid
  · exact lpT160284598697t0000
  rcases hid with rfl | hid
  · exact lpT156477352261t0000
  rcases hid with rfl | hid
  · exact lpT79117411898t0000
  rcases hid with rfl | hid
  · exact lpT154315351983t0000
  rcases hid with rfl | hid
  · exact lpT7339786430t0000
  rcases hid with rfl | hid
  · exact lpT97345503304t0000
  rcases hid with rfl | hid
  · exact lpT89058053036t0000
  rcases hid with rfl | hid
  · exact lpT27941532140t0000
  rcases hid with rfl | hid
  · exact lpT90841933813t0000
  rcases hid with rfl | hid
  · exact lpT189216591632t0000
  rcases hid with rfl | hid
  · exact lpT87022406576t0000
  rcases hid with rfl | hid
  · exact lpT103812149526t0000
  rcases hid with rfl | hid
  · exact lpT192752377214t0000
  rcases hid with rfl | hid
  · exact lpT22472282539t0000
  rcases hid with rfl | hid
  · exact lpT209368399550t0000
  rcases hid with rfl | hid
  · exact lpT3741549839t0000
  rcases hid with rfl | hid
  · exact lpT167616730055t0000
  rcases hid with rfl | hid
  · exact lpT87254162513t0000
  rcases hid with rfl | hid
  · exact lpT221903349656t0000
  rcases hid with rfl | hid
  · exact lpT19735150082t0000
  rcases hid with rfl | hid
  · exact lpT259455175t0000
  rcases hid with rfl | hid
  · exact lpT126195045081t0000
  rcases hid with rfl | hid
  · exact lpT79366039842t0000
  rcases hid with rfl | hid
  · exact lpT152322243308t0000
  rcases hid with rfl | hid
  · exact lpT240120873481t0000
  rcases hid with rfl | hid
  · exact lpT12117840985t0000
  rcases hid with rfl | hid
  · exact lpT754827380t0000
  rcases hid with rfl | hid
  · exact lpT120710770642t0000
  rcases hid with rfl | hid
  · exact lpT186796445538t0000
  rcases hid with rfl | hid
  · exact lpT118034631954t0000
  rcases hid with rfl | hid
  · exact lpT83349636444t0000
  rcases hid with rfl | hid
  · exact lpT237590409030t0000
  rcases hid with rfl | hid
  · exact lpT105640100681t0000
  rcases hid with rfl | hid
  · exact lpT54168958033t0000
  rcases hid with rfl | hid
  · exact lpT92330799730t0000
  rcases hid with rfl | hid
  · exact lpT60406962964t0000
  rcases hid with rfl | hid
  · exact lpT90909149425t0000
  rcases hid with rfl | hid
  · exact lpT108850415379t0000
  rcases hid with rfl | hid
  · exact lpT25547211858t0000
  rcases hid with rfl | hid
  · exact lpT92684155541t0000
  rcases hid with rfl | hid
  · exact lpT26732895941t0000
  rcases hid with rfl | hid
  · exact lpT103846987733t0000
  rcases hid with rfl | hid
  · exact lpT33355259350t0000
  rcases hid with rfl | hid
  · exact lpT33978766815t0000
  rcases hid with rfl | hid
  · exact lpT152728676306t0000
  rcases hid with rfl | hid
  · exact lpT98470796064t0000
  rcases hid with rfl | hid
  · exact lpT19633701824t0000
  rcases hid with rfl | hid
  · exact lpT224180334794t0000
  rcases hid with rfl | hid
  · exact lpT162560607687t0000
  rcases hid with rfl | hid
  · exact lpT29745285626t0000
  rcases hid with rfl | hid
  · exact lpT183386281633t0000
  rcases hid with rfl | hid
  · exact lpT149188154139t0000
  rcases hid with rfl | hid
  · exact lpT203566053964t0000
  rcases hid with rfl | hid
  · exact lpT32965240646t0000
  rcases hid with rfl | hid
  · exact lpT231143328958t0000
  rcases hid with rfl | hid
  · exact lpT55356378922t0000
  rcases hid with rfl | hid
  · exact lpT215041750248t0000
  rcases hid with rfl | hid
  · exact lpT110870759930t0000
  rcases hid with rfl | hid
  · exact lpT114472792276t0000
  rcases hid with rfl | hid
  · exact lpT1400163628t0000
  rcases hid with rfl | hid
  · exact lpT185266201052t0000
  rcases hid with rfl | hid
  · exact lpT244839825716t0000
  rcases hid with rfl | hid
  · exact lpT98918745696t0000
  rcases hid with rfl | hid
  · exact lpT218791573003t0000
  rcases hid with rfl | hid
  · exact lpT49908173630t0000
  rcases hid with rfl | hid
  · exact lpT200496343587t0000
  rcases hid with rfl | hid
  · exact lpT88805898533t0000
  rcases hid with rfl | hid
  · exact lpT2268601894t0000
  rcases hid with rfl | hid
  · exact lpT103764247739t0000
  rcases hid with rfl | hid
  · exact lpT72088703587t0000
  rcases hid with rfl | hid
  · exact lpT121430453896t0000
  rcases hid with rfl | hid
  · exact lpT178325959137t0000
  rcases hid with rfl | hid
  · exact lpT231268811498t0000
  rcases hid with rfl | hid
  · exact lpT119537477421t0000
  rcases hid with rfl | hid
  · exact lpT1542628954t0000
  rcases hid with rfl | hid
  · exact lpT140336835943t0000
  rcases hid with rfl | hid
  · exact lpT83886534843t0000
  rcases hid with rfl | hid
  · exact lpT37549012900t0000
  rcases hid with rfl | hid
  · exact lpT14587315885t0000
  rcases hid with rfl | hid
  · exact lpT167431759463t0000
  rcases hid with rfl | hid
  · exact lpT68269362682t0000
  rcases hid with rfl | hid
  · exact lpT171983287171t0000
  rcases hid with rfl | hid
  · exact lpT85725619666t0000
  rcases hid with rfl | hid
  · exact lpT98260542073t0000
  rcases hid with rfl | hid
  · exact lpT21407096514t0000
  rcases hid with rfl | hid
  · exact lpT133429688353t0000
  rcases hid with rfl | hid
  · exact lpT40512197249t0000
  rcases hid with rfl | hid
  · exact lpT80814375355t0000
  rcases hid with rfl | hid
  · exact lpT144961996958t0000
  rcases hid with rfl | hid
  · exact lpT176040357361t0000
  rcases hid with rfl | hid
  · exact lpT108903137414t0000
  rcases hid with rfl | hnil
  · exact lpT112047188212t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot57 : AllLpTerminalCertified lpRootIds57 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot57Pinned

end Kepler.Text.LP
