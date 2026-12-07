/-
  Kepler/Text/LP/LPLeafRoot04 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T182852089234t0000
import Kepler.LP.M05.T55948427294t0000
import Kepler.LP.M05.T101862832298t0000
import Kepler.LP.M05.T51393257080t0000
import Kepler.LP.M05.T234665009565t0000
import Kepler.LP.M05.T210292752174t0000
import Kepler.LP.M05.T159533013101t0000
import Kepler.LP.M05.T227957511973t0000
import Kepler.LP.M05.T191353399344t0000
import Kepler.LP.M05.T41649032037t0000
import Kepler.LP.M05.T185450271146t0000
import Kepler.LP.M05.T122247874296t0000
import Kepler.LP.M05.T188581520202t0000
import Kepler.LP.M05.T83333088639t0000
import Kepler.LP.M05.T14525281452t0000
import Kepler.LP.M05.T14609761901t0000
import Kepler.LP.M05.T177792393056t0000
import Kepler.LP.M05.T159754326148t0000
import Kepler.LP.M05.T67092353194t0000
import Kepler.LP.M05.T130240647861t0000
import Kepler.LP.M05.T75206192161t0000
import Kepler.LP.M05.T181664449252t0000
import Kepler.LP.M05.T118628003885t0000
import Kepler.LP.M05.T156427700223t0000
import Kepler.LP.M05.T251066694243t0000
import Kepler.LP.M05.T189011226983t0000
import Kepler.LP.M05.T33826060181t0000
import Kepler.LP.M05.T246494619112t0000
import Kepler.LP.M05.T140863851704t0000
import Kepler.LP.M05.T118530173669t0000
import Kepler.LP.M05.T18079618391t0000
import Kepler.LP.M05.T134936507446t0000
import Kepler.LP.M05.T29984174923t0000
import Kepler.LP.M05.T213289338888t0000
import Kepler.LP.M05.T34310468576t0000
import Kepler.LP.M05.T38958659835t0000
import Kepler.LP.M05.T12552780606t0000
import Kepler.LP.M05.T133220256740t0000
import Kepler.LP.M05.T73585034526t0000
import Kepler.LP.M05.T245295542383t0000
import Kepler.LP.M05.T56726596249t0000
import Kepler.LP.M05.T230653392114t0000
import Kepler.LP.M05.T53020352455t0000
import Kepler.LP.M05.T91246701517t0000
import Kepler.LP.M05.T197706916795t0000
import Kepler.LP.M05.T15908390883t0000
import Kepler.LP.M05.T132400593380t0000
import Kepler.LP.M05.T111779227586t0000
import Kepler.LP.M05.T173363489805t0000
import Kepler.LP.M05.T225628992542t0000
import Kepler.LP.M05.T48262562481t0000
import Kepler.LP.M05.T120500986273t0000
import Kepler.LP.M05.T137623989926t0000
import Kepler.LP.M05.T150424375382t0000
import Kepler.LP.M05.T232475643377t0000
import Kepler.LP.M05.T245933382773t0000
import Kepler.LP.M05.T177503883042t0000
import Kepler.LP.M05.T17670627826t0000
import Kepler.LP.M05.T24509730470t0000
import Kepler.LP.M05.T203877690335t0000
import Kepler.LP.M05.T220517787771t0000
import Kepler.LP.M05.T92662682482t0000
import Kepler.LP.M05.T189538554339t0000
import Kepler.LP.M05.T179686448601t0000
import Kepler.LP.M05.T218709906509t0000
import Kepler.LP.M05.T99646235748t0000
import Kepler.LP.M05.T19154434470t0000
import Kepler.LP.M05.T73283638791t0000
import Kepler.LP.M05.T162623197928t0000
import Kepler.LP.M05.T221406350886t0000
import Kepler.LP.M05.T144147883416t0000
import Kepler.LP.M05.T18330369879t0000
import Kepler.LP.M05.T133719657048t0000
import Kepler.LP.M05.T241958705227t0000
import Kepler.LP.M05.T129716797475t0000
import Kepler.LP.M05.T114088822019t0000
import Kepler.LP.M05.T74437599445t0000
import Kepler.LP.M05.T198249033546t0000
import Kepler.LP.M05.T236053388635t0000
import Kepler.LP.M05.T102718751195t0000
import Kepler.LP.M05.T239100472756t0000
import Kepler.LP.M05.T118045088930t0000
import Kepler.LP.M05.T95741217679t0000
import Kepler.LP.M05.T246114285368t0000
import Kepler.LP.M05.T713664294t0000
import Kepler.LP.M05.T228687587715t0000
import Kepler.LP.M05.T29957853213t0000
import Kepler.LP.M05.T67504998698t0000
import Kepler.LP.M05.T54909434530t0000
import Kepler.LP.M05.T6294477414t0000
import Kepler.LP.M05.T53131304432t0000
import Kepler.LP.M05.T236799977069t0000
import Kepler.LP.M05.T215741091291t0000
import Kepler.LP.M05.T57425191946t0000
import Kepler.LP.M05.T46305455742t0000
import Kepler.LP.M05.T50851036325t0000
import Kepler.LP.M05.T242932659204t0000
import Kepler.LP.M05.T223639537412t0000
import Kepler.LP.M05.T21599693776t0000
import Kepler.LP.M05.T244258466436t0000
import Kepler.LP.M05.T190869709487t0000
import Kepler.LP.M05.T7360998046t0000
import Kepler.LP.M05.T124087528134t0000
import Kepler.LP.M05.T122289247379t0000
import Kepler.LP.M05.T174249970718t0000
import Kepler.LP.M05.T66263080244t0000
import Kepler.LP.M05.T234012213962t0000
import Kepler.LP.M05.T12789497982t0000
import Kepler.LP.M05.T31507141346t0000
import Kepler.LP.M05.T97083257912t0000
import Kepler.LP.M05.T116738723780t0000
import Kepler.LP.M05.T158138463383t0000
import Kepler.LP.M05.T110624210111t0000
import Kepler.LP.M05.T156285968506t0000
import Kepler.LP.M05.T148918249786t0000
import Kepler.LP.M05.T213899292551t0000
import Kepler.LP.M05.T237805431909t0000
import Kepler.LP.M05.T218584946048t0000
import Kepler.LP.M05.T90901078662t0000
import Kepler.LP.M05.T32613438457t0000
import Kepler.LP.M05.T233265009087t0000
import Kepler.LP.M05.T184205236635t0000
import Kepler.LP.M05.T214949560905t0000
import Kepler.LP.M05.T135706542583t0000
import Kepler.LP.M05.T180038723151t0000
import Kepler.LP.M05.T92498627758t0000
import Kepler.LP.M05.T165576185793t0000
import Kepler.LP.M05.T34992537610t0000
import Kepler.LP.M05.T220755303262t0000
import Kepler.LP.M05.T22157587387t0000
import Kepler.LP.M05.T113198842545t0000
import Kepler.LP.M05.T179836788161t0000
import Kepler.LP.M05.T172938422550t0000
import Kepler.LP.M05.T53874245610t0000
import Kepler.LP.M05.T177244399991t0000
import Kepler.LP.M05.T35561630299t0000
import Kepler.LP.M05.T245367622032t0000
import Kepler.LP.M05.T32691789729t0000
import Kepler.LP.M05.T57807669329t0000
import Kepler.LP.M05.T86416356408t0000
import Kepler.LP.M05.T176199307353t0000
import Kepler.LP.M05.T95246357021t0000
import Kepler.LP.M05.T43748391731t0000
import Kepler.LP.M05.T250300442698t0000
import Kepler.LP.M05.T46253897507t0000
import Kepler.LP.M05.T113628587428t0000
import Kepler.LP.M05.T54400446524t0000
import Kepler.LP.M05.T117711567526t0000
import Kepler.LP.M05.T105304743342t0000
import Kepler.LP.M05.T39058015539t0000
import Kepler.LP.M05.T30000783457t0000
import Kepler.LP.M05.T7888587057t0000
import Kepler.LP.M05.T109755482655t0000
import Kepler.LP.M05.T123865939584t0000
import Kepler.LP.M05.T177231312238t0000
import Kepler.LP.M05.T140648392312t0000
import Kepler.LP.M05.T201585815867t0000
import Kepler.LP.M05.T109781603286t0000
import Kepler.LP.M05.T105312918199t0000
import Kepler.LP.M05.T69534513371t0000
import Kepler.LP.M05.T194527747678t0000
import Kepler.LP.M05.T159562505488t0000
import Kepler.LP.M05.T121794496370t0000
import Kepler.LP.M05.T11288837335t0000
import Kepler.LP.M05.T111494762820t0000
import Kepler.LP.M05.T107700682759t0000
import Kepler.LP.M05.T150867280672t0000
import Kepler.LP.M05.T223792692884t0000
import Kepler.LP.M05.T225929031094t0000
import Kepler.LP.M05.T34432838246t0000
import Kepler.LP.M05.T42892541240t0000
import Kepler.LP.M05.T143177216103t0000
import Kepler.LP.M05.T9139839564t0000
import Kepler.LP.M05.T181101155521t0000
import Kepler.LP.M05.T20492654204t0000
import Kepler.LP.M05.T193670481869t0000
import Kepler.LP.M05.T199527719657t0000
import Kepler.LP.M05.T75123404670t0000
import Kepler.LP.M05.T138503709875t0000
import Kepler.LP.M05.T85883964325t0000
import Kepler.LP.M05.T160945651948t0000
import Kepler.LP.M05.T56807763059t0000
import Kepler.LP.M05.T5243025629t0000
import Kepler.LP.M05.T103485174139t0000
import Kepler.LP.M05.T49510831856t0000
import Kepler.LP.M05.T161268171254t0000
import Kepler.LP.M05.T23512851510t0000
import Kepler.LP.M05.T112997434253t0000
import Kepler.LP.M05.T225551162554t0000
import Kepler.LP.M05.T248656798907t0000
import Kepler.LP.M05.T26071080311t0000
import Kepler.LP.M05.T101331485031t0000
import Kepler.LP.M05.T246259707460t0000
import Kepler.LP.M05.T189208657540t0000
import Kepler.LP.M05.T74384638071t0000
import Kepler.LP.M05.T134374892629t0000
import Kepler.LP.M05.T242795166891t0000
import Kepler.LP.M05.T167851467183t0000
import Kepler.LP.M05.T249637785592t0000
import Kepler.LP.M05.T217634728944t0000
import Kepler.LP.M05.T49787498904t0000
import Kepler.LP.M05.T171539080396t0000
import Kepler.LP.M05.T96995909687t0000
import Kepler.LP.M05.T224307532836t0000
import Kepler.LP.M05.T37255511098t0000
import Kepler.LP.M05.T87848738978t0000
import Kepler.LP.M05.T173442691967t0000
import Kepler.LP.M05.T64059362405t0000
import Kepler.LP.M05.T186409093610t0000
import Kepler.LP.M05.T133300464353t0000
import Kepler.LP.M05.T182052922575t0000
import Kepler.LP.M05.T184516423080t0000
import Kepler.LP.M05.T120374029374t0000
import Kepler.LP.M05.T19033141042t0000
import Kepler.LP.M05.T36068344399t0000
import Kepler.LP.M05.T3560422931t0000
import Kepler.LP.M05.T191670236865t0000
import Kepler.LP.M05.T45524011141t0000
import Kepler.LP.M05.T40522365955t0000
import Kepler.LP.M05.T36160966243t0000
import Kepler.LP.M05.T173123417671t0000
import Kepler.LP.M05.T236411637887t0000
import Kepler.LP.M05.T25491255305t0000
import Kepler.LP.M05.T43211262700t0000
import Kepler.LP.M05.T246313113945t0000
import Kepler.LP.M05.T53843952663t0000
import Kepler.LP.M05.T28910756578t0000
import Kepler.LP.M05.T3549618129t0000
import Kepler.LP.M05.T163315311720t0000
import Kepler.LP.M05.T112410008566t0000
import Kepler.LP.M05.T91483363587t0000
import Kepler.LP.M05.T76599131831t0000
import Kepler.LP.M05.T78048542374t0000
import Kepler.LP.M05.T37774021287t0000
import Kepler.LP.M05.T97268911307t0000
import Kepler.LP.M05.T163476251142t0000
import Kepler.LP.M05.T98021464839t0000
import Kepler.LP.M05.T194351457411t0000
import Kepler.LP.M05.T139920914578t0000
import Kepler.LP.M05.T135225797254t0000
import Kepler.LP.M05.T120188028607t0000
import Kepler.LP.M05.T5798297165t0000
import Kepler.LP.M05.T85753837431t0000
import Kepler.LP.M05.T143645985987t0000
import Kepler.LP.M05.T144880802924t0000
import Kepler.LP.M05.T119398015945t0000
import Kepler.LP.M05.T53554297096t0000
import Kepler.LP.M05.T122978745325t0000
import Kepler.LP.M05.T39010490856t0000
import Kepler.LP.M05.T127396306928t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `182852089234_t0000`（easy_10#641）
M-05 pin: payload module `Kepler.LP.M05.T182852089234t0000` (packed .dat bound certificate). -/
theorem lpT182852089234t0000 : LpTerminalCertifiedPinned "182852089234_t0000" :=
  ⟨Kepler.LP.M05.T182852089234t0000.pin⟩

/-- `55948427294_t0000`（easy_10#642）
M-05 pin: payload module `Kepler.LP.M05.T55948427294t0000` (packed .dat bound certificate). -/
theorem lpT55948427294t0000 : LpTerminalCertifiedPinned "55948427294_t0000" :=
  ⟨Kepler.LP.M05.T55948427294t0000.pin⟩

/-- `101862832298_t0000`（easy_10#643）
M-05 pin: payload module `Kepler.LP.M05.T101862832298t0000` (packed .dat bound certificate). -/
theorem lpT101862832298t0000 : LpTerminalCertifiedPinned "101862832298_t0000" :=
  ⟨Kepler.LP.M05.T101862832298t0000.pin⟩

/-- `51393257080_t0000`（easy_10#644）
M-05 pin: payload module `Kepler.LP.M05.T51393257080t0000` (packed .dat bound certificate). -/
theorem lpT51393257080t0000 : LpTerminalCertifiedPinned "51393257080_t0000" :=
  ⟨Kepler.LP.M05.T51393257080t0000.pin⟩

/-- `234665009565_t0000`（easy_10#645）
M-05 pin: payload module `Kepler.LP.M05.T234665009565t0000` (packed .dat bound certificate). -/
theorem lpT234665009565t0000 : LpTerminalCertifiedPinned "234665009565_t0000" :=
  ⟨Kepler.LP.M05.T234665009565t0000.pin⟩

/-- `210292752174_t0000`（easy_10#646）
M-05 pin: payload module `Kepler.LP.M05.T210292752174t0000` (packed .dat bound certificate). -/
theorem lpT210292752174t0000 : LpTerminalCertifiedPinned "210292752174_t0000" :=
  ⟨Kepler.LP.M05.T210292752174t0000.pin⟩

/-- `159533013101_t0000`（easy_10#647）
M-05 pin: payload module `Kepler.LP.M05.T159533013101t0000` (packed .dat bound certificate). -/
theorem lpT159533013101t0000 : LpTerminalCertifiedPinned "159533013101_t0000" :=
  ⟨Kepler.LP.M05.T159533013101t0000.pin⟩

/-- `227957511973_t0000`（easy_10#648）
M-05 pin: payload module `Kepler.LP.M05.T227957511973t0000` (packed .dat bound certificate). -/
theorem lpT227957511973t0000 : LpTerminalCertifiedPinned "227957511973_t0000" :=
  ⟨Kepler.LP.M05.T227957511973t0000.pin⟩

/-- `191353399344_t0000`（easy_10#649）
M-05 pin: payload module `Kepler.LP.M05.T191353399344t0000` (packed .dat bound certificate). -/
theorem lpT191353399344t0000 : LpTerminalCertifiedPinned "191353399344_t0000" :=
  ⟨Kepler.LP.M05.T191353399344t0000.pin⟩

/-- `41649032037_t0000`（easy_10#650）
M-05 pin: payload module `Kepler.LP.M05.T41649032037t0000` (packed .dat bound certificate). -/
theorem lpT41649032037t0000 : LpTerminalCertifiedPinned "41649032037_t0000" :=
  ⟨Kepler.LP.M05.T41649032037t0000.pin⟩

/-- `185450271146_t0000`（easy_10#651）
M-05 pin: payload module `Kepler.LP.M05.T185450271146t0000` (packed .dat bound certificate). -/
theorem lpT185450271146t0000 : LpTerminalCertifiedPinned "185450271146_t0000" :=
  ⟨Kepler.LP.M05.T185450271146t0000.pin⟩

/-- `122247874296_t0000`（easy_10#652）
M-05 pin: payload module `Kepler.LP.M05.T122247874296t0000` (packed .dat bound certificate). -/
theorem lpT122247874296t0000 : LpTerminalCertifiedPinned "122247874296_t0000" :=
  ⟨Kepler.LP.M05.T122247874296t0000.pin⟩

/-- `188581520202_t0000`（easy_10#653）
M-05 pin: payload module `Kepler.LP.M05.T188581520202t0000` (packed .dat bound certificate). -/
theorem lpT188581520202t0000 : LpTerminalCertifiedPinned "188581520202_t0000" :=
  ⟨Kepler.LP.M05.T188581520202t0000.pin⟩

/-- `83333088639_t0000`（easy_10#654）
M-05 pin: payload module `Kepler.LP.M05.T83333088639t0000` (packed .dat bound certificate). -/
theorem lpT83333088639t0000 : LpTerminalCertifiedPinned "83333088639_t0000" :=
  ⟨Kepler.LP.M05.T83333088639t0000.pin⟩

/-- `14525281452_t0000`（easy_10#655）
M-05 pin: payload module `Kepler.LP.M05.T14525281452t0000` (packed .dat bound certificate). -/
theorem lpT14525281452t0000 : LpTerminalCertifiedPinned "14525281452_t0000" :=
  ⟨Kepler.LP.M05.T14525281452t0000.pin⟩

/-- `14609761901_t0000`（easy_10#656）
M-05 pin: payload module `Kepler.LP.M05.T14609761901t0000` (packed .dat bound certificate). -/
theorem lpT14609761901t0000 : LpTerminalCertifiedPinned "14609761901_t0000" :=
  ⟨Kepler.LP.M05.T14609761901t0000.pin⟩

/-- `177792393056_t0000`（easy_10#657）
M-05 pin: payload module `Kepler.LP.M05.T177792393056t0000` (packed .dat bound certificate). -/
theorem lpT177792393056t0000 : LpTerminalCertifiedPinned "177792393056_t0000" :=
  ⟨Kepler.LP.M05.T177792393056t0000.pin⟩

/-- `159754326148_t0000`（easy_10#658）
M-05 pin: payload module `Kepler.LP.M05.T159754326148t0000` (packed .dat bound certificate). -/
theorem lpT159754326148t0000 : LpTerminalCertifiedPinned "159754326148_t0000" :=
  ⟨Kepler.LP.M05.T159754326148t0000.pin⟩

/-- `67092353194_t0000`（easy_10#659）
M-05 pin: payload module `Kepler.LP.M05.T67092353194t0000` (packed .dat bound certificate). -/
theorem lpT67092353194t0000 : LpTerminalCertifiedPinned "67092353194_t0000" :=
  ⟨Kepler.LP.M05.T67092353194t0000.pin⟩

/-- `130240647861_t0000`（easy_10#660）
M-05 pin: payload module `Kepler.LP.M05.T130240647861t0000` (packed .dat bound certificate). -/
theorem lpT130240647861t0000 : LpTerminalCertifiedPinned "130240647861_t0000" :=
  ⟨Kepler.LP.M05.T130240647861t0000.pin⟩

/-- `75206192161_t0000`（easy_10#661）
M-05 pin: payload module `Kepler.LP.M05.T75206192161t0000` (packed .dat bound certificate). -/
theorem lpT75206192161t0000 : LpTerminalCertifiedPinned "75206192161_t0000" :=
  ⟨Kepler.LP.M05.T75206192161t0000.pin⟩

/-- `181664449252_t0000`（easy_10#662）
M-05 pin: payload module `Kepler.LP.M05.T181664449252t0000` (packed .dat bound certificate). -/
theorem lpT181664449252t0000 : LpTerminalCertifiedPinned "181664449252_t0000" :=
  ⟨Kepler.LP.M05.T181664449252t0000.pin⟩

/-- `118628003885_t0000`（easy_10#663）
M-05 pin: payload module `Kepler.LP.M05.T118628003885t0000` (packed .dat bound certificate). -/
theorem lpT118628003885t0000 : LpTerminalCertifiedPinned "118628003885_t0000" :=
  ⟨Kepler.LP.M05.T118628003885t0000.pin⟩

/-- `156427700223_t0000`（easy_10#664）
M-05 pin: payload module `Kepler.LP.M05.T156427700223t0000` (packed .dat bound certificate). -/
theorem lpT156427700223t0000 : LpTerminalCertifiedPinned "156427700223_t0000" :=
  ⟨Kepler.LP.M05.T156427700223t0000.pin⟩

/-- `251066694243_t0000`（easy_10#665）
M-05 pin: payload module `Kepler.LP.M05.T251066694243t0000` (packed .dat bound certificate). -/
theorem lpT251066694243t0000 : LpTerminalCertifiedPinned "251066694243_t0000" :=
  ⟨Kepler.LP.M05.T251066694243t0000.pin⟩

/-- `189011226983_t0000`（easy_10#666）
M-05 pin: payload module `Kepler.LP.M05.T189011226983t0000` (packed .dat bound certificate). -/
theorem lpT189011226983t0000 : LpTerminalCertifiedPinned "189011226983_t0000" :=
  ⟨Kepler.LP.M05.T189011226983t0000.pin⟩

/-- `33826060181_t0000`（easy_10#667）
M-05 pin: payload module `Kepler.LP.M05.T33826060181t0000` (packed .dat bound certificate). -/
theorem lpT33826060181t0000 : LpTerminalCertifiedPinned "33826060181_t0000" :=
  ⟨Kepler.LP.M05.T33826060181t0000.pin⟩

/-- `246494619112_t0000`（easy_10#668）
M-05 pin: payload module `Kepler.LP.M05.T246494619112t0000` (packed .dat bound certificate). -/
theorem lpT246494619112t0000 : LpTerminalCertifiedPinned "246494619112_t0000" :=
  ⟨Kepler.LP.M05.T246494619112t0000.pin⟩

/-- `140863851704_t0000`（easy_10#669）
M-05 pin: payload module `Kepler.LP.M05.T140863851704t0000` (packed .dat bound certificate). -/
theorem lpT140863851704t0000 : LpTerminalCertifiedPinned "140863851704_t0000" :=
  ⟨Kepler.LP.M05.T140863851704t0000.pin⟩

/-- `118530173669_t0000`（easy_10#670）
M-05 pin: payload module `Kepler.LP.M05.T118530173669t0000` (packed .dat bound certificate). -/
theorem lpT118530173669t0000 : LpTerminalCertifiedPinned "118530173669_t0000" :=
  ⟨Kepler.LP.M05.T118530173669t0000.pin⟩

/-- `18079618391_t0000`（easy_10#671）
M-05 pin: payload module `Kepler.LP.M05.T18079618391t0000` (packed .dat bound certificate). -/
theorem lpT18079618391t0000 : LpTerminalCertifiedPinned "18079618391_t0000" :=
  ⟨Kepler.LP.M05.T18079618391t0000.pin⟩

/-- `134936507446_t0000`（easy_10#672）
M-05 pin: payload module `Kepler.LP.M05.T134936507446t0000` (packed .dat bound certificate). -/
theorem lpT134936507446t0000 : LpTerminalCertifiedPinned "134936507446_t0000" :=
  ⟨Kepler.LP.M05.T134936507446t0000.pin⟩

/-- `29984174923_t0000`（easy_10#673）
M-05 pin: payload module `Kepler.LP.M05.T29984174923t0000` (packed .dat bound certificate). -/
theorem lpT29984174923t0000 : LpTerminalCertifiedPinned "29984174923_t0000" :=
  ⟨Kepler.LP.M05.T29984174923t0000.pin⟩

/-- `213289338888_t0000`（easy_10#674）
M-05 pin: payload module `Kepler.LP.M05.T213289338888t0000` (packed .dat bound certificate). -/
theorem lpT213289338888t0000 : LpTerminalCertifiedPinned "213289338888_t0000" :=
  ⟨Kepler.LP.M05.T213289338888t0000.pin⟩

/-- `34310468576_t0000`（easy_10#675）
M-05 pin: payload module `Kepler.LP.M05.T34310468576t0000` (packed .dat bound certificate). -/
theorem lpT34310468576t0000 : LpTerminalCertifiedPinned "34310468576_t0000" :=
  ⟨Kepler.LP.M05.T34310468576t0000.pin⟩

/-- `38958659835_t0000`（easy_10#676）
M-05 pin: payload module `Kepler.LP.M05.T38958659835t0000` (packed .dat bound certificate). -/
theorem lpT38958659835t0000 : LpTerminalCertifiedPinned "38958659835_t0000" :=
  ⟨Kepler.LP.M05.T38958659835t0000.pin⟩

/-- `12552780606_t0000`（easy_10#677）
M-05 pin: payload module `Kepler.LP.M05.T12552780606t0000` (packed .dat bound certificate). -/
theorem lpT12552780606t0000 : LpTerminalCertifiedPinned "12552780606_t0000" :=
  ⟨Kepler.LP.M05.T12552780606t0000.pin⟩

/-- `133220256740_t0000`（easy_10#678）
M-05 pin: payload module `Kepler.LP.M05.T133220256740t0000` (packed .dat bound certificate). -/
theorem lpT133220256740t0000 : LpTerminalCertifiedPinned "133220256740_t0000" :=
  ⟨Kepler.LP.M05.T133220256740t0000.pin⟩

/-- `73585034526_t0000`（easy_10#679）
M-05 pin: payload module `Kepler.LP.M05.T73585034526t0000` (packed .dat bound certificate). -/
theorem lpT73585034526t0000 : LpTerminalCertifiedPinned "73585034526_t0000" :=
  ⟨Kepler.LP.M05.T73585034526t0000.pin⟩

/-- `245295542383_t0000`（easy_10#680）
M-05 pin: payload module `Kepler.LP.M05.T245295542383t0000` (packed .dat bound certificate). -/
theorem lpT245295542383t0000 : LpTerminalCertifiedPinned "245295542383_t0000" :=
  ⟨Kepler.LP.M05.T245295542383t0000.pin⟩

/-- `56726596249_t0000`（easy_10#681）
M-05 pin: payload module `Kepler.LP.M05.T56726596249t0000` (packed .dat bound certificate). -/
theorem lpT56726596249t0000 : LpTerminalCertifiedPinned "56726596249_t0000" :=
  ⟨Kepler.LP.M05.T56726596249t0000.pin⟩

/-- `230653392114_t0000`（easy_10#682）
M-05 pin: payload module `Kepler.LP.M05.T230653392114t0000` (packed .dat bound certificate). -/
theorem lpT230653392114t0000 : LpTerminalCertifiedPinned "230653392114_t0000" :=
  ⟨Kepler.LP.M05.T230653392114t0000.pin⟩

/-- `53020352455_t0000`（easy_10#683）
M-05 pin: payload module `Kepler.LP.M05.T53020352455t0000` (packed .dat bound certificate). -/
theorem lpT53020352455t0000 : LpTerminalCertifiedPinned "53020352455_t0000" :=
  ⟨Kepler.LP.M05.T53020352455t0000.pin⟩

/-- `91246701517_t0000`（easy_10#684）
M-05 pin: payload module `Kepler.LP.M05.T91246701517t0000` (packed .dat bound certificate). -/
theorem lpT91246701517t0000 : LpTerminalCertifiedPinned "91246701517_t0000" :=
  ⟨Kepler.LP.M05.T91246701517t0000.pin⟩

/-- `197706916795_t0000`（easy_10#685）
M-05 pin: payload module `Kepler.LP.M05.T197706916795t0000` (packed .dat bound certificate). -/
theorem lpT197706916795t0000 : LpTerminalCertifiedPinned "197706916795_t0000" :=
  ⟨Kepler.LP.M05.T197706916795t0000.pin⟩

/-- `15908390883_t0000`（easy_10#686）
M-05 pin: payload module `Kepler.LP.M05.T15908390883t0000` (packed .dat bound certificate). -/
theorem lpT15908390883t0000 : LpTerminalCertifiedPinned "15908390883_t0000" :=
  ⟨Kepler.LP.M05.T15908390883t0000.pin⟩

/-- `132400593380_t0000`（easy_10#687）
M-05 pin: payload module `Kepler.LP.M05.T132400593380t0000` (packed .dat bound certificate). -/
theorem lpT132400593380t0000 : LpTerminalCertifiedPinned "132400593380_t0000" :=
  ⟨Kepler.LP.M05.T132400593380t0000.pin⟩

/-- `111779227586_t0000`（easy_10#688）
M-05 pin: payload module `Kepler.LP.M05.T111779227586t0000` (packed .dat bound certificate). -/
theorem lpT111779227586t0000 : LpTerminalCertifiedPinned "111779227586_t0000" :=
  ⟨Kepler.LP.M05.T111779227586t0000.pin⟩

/-- `173363489805_t0000`（easy_10#689）
M-05 pin: payload module `Kepler.LP.M05.T173363489805t0000` (packed .dat bound certificate). -/
theorem lpT173363489805t0000 : LpTerminalCertifiedPinned "173363489805_t0000" :=
  ⟨Kepler.LP.M05.T173363489805t0000.pin⟩

/-- `225628992542_t0000`（easy_10#691）
M-05 pin: payload module `Kepler.LP.M05.T225628992542t0000` (packed .dat bound certificate). -/
theorem lpT225628992542t0000 : LpTerminalCertifiedPinned "225628992542_t0000" :=
  ⟨Kepler.LP.M05.T225628992542t0000.pin⟩

/-- `48262562481_t0000`（easy_10#692）
M-05 pin: payload module `Kepler.LP.M05.T48262562481t0000` (packed .dat bound certificate). -/
theorem lpT48262562481t0000 : LpTerminalCertifiedPinned "48262562481_t0000" :=
  ⟨Kepler.LP.M05.T48262562481t0000.pin⟩

/-- `120500986273_t0000`（easy_10#693）
M-05 pin: payload module `Kepler.LP.M05.T120500986273t0000` (packed .dat bound certificate). -/
theorem lpT120500986273t0000 : LpTerminalCertifiedPinned "120500986273_t0000" :=
  ⟨Kepler.LP.M05.T120500986273t0000.pin⟩

/-- `137623989926_t0000`（easy_10#694）
M-05 pin: payload module `Kepler.LP.M05.T137623989926t0000` (packed .dat bound certificate). -/
theorem lpT137623989926t0000 : LpTerminalCertifiedPinned "137623989926_t0000" :=
  ⟨Kepler.LP.M05.T137623989926t0000.pin⟩

/-- `150424375382_t0000`（easy_10#695）
M-05 pin: payload module `Kepler.LP.M05.T150424375382t0000` (packed .dat bound certificate). -/
theorem lpT150424375382t0000 : LpTerminalCertifiedPinned "150424375382_t0000" :=
  ⟨Kepler.LP.M05.T150424375382t0000.pin⟩

/-- `232475643377_t0000`（easy_10#696）
M-05 pin: payload module `Kepler.LP.M05.T232475643377t0000` (packed .dat bound certificate). -/
theorem lpT232475643377t0000 : LpTerminalCertifiedPinned "232475643377_t0000" :=
  ⟨Kepler.LP.M05.T232475643377t0000.pin⟩

/-- `245933382773_t0000`（easy_10#697）
M-05 pin: payload module `Kepler.LP.M05.T245933382773t0000` (packed .dat bound certificate). -/
theorem lpT245933382773t0000 : LpTerminalCertifiedPinned "245933382773_t0000" :=
  ⟨Kepler.LP.M05.T245933382773t0000.pin⟩

/-- `177503883042_t0000`（easy_10#698）
M-05 pin: payload module `Kepler.LP.M05.T177503883042t0000` (packed .dat bound certificate). -/
theorem lpT177503883042t0000 : LpTerminalCertifiedPinned "177503883042_t0000" :=
  ⟨Kepler.LP.M05.T177503883042t0000.pin⟩

/-- `17670627826_t0000`（easy_10#699）
M-05 pin: payload module `Kepler.LP.M05.T17670627826t0000` (packed .dat bound certificate). -/
theorem lpT17670627826t0000 : LpTerminalCertifiedPinned "17670627826_t0000" :=
  ⟨Kepler.LP.M05.T17670627826t0000.pin⟩

/-- `24509730470_t0000`（easy_10#700）
M-05 pin: payload module `Kepler.LP.M05.T24509730470t0000` (packed .dat bound certificate). -/
theorem lpT24509730470t0000 : LpTerminalCertifiedPinned "24509730470_t0000" :=
  ⟨Kepler.LP.M05.T24509730470t0000.pin⟩

/-- `203877690335_t0000`（easy_10#701）
M-05 pin: payload module `Kepler.LP.M05.T203877690335t0000` (packed .dat bound certificate). -/
theorem lpT203877690335t0000 : LpTerminalCertifiedPinned "203877690335_t0000" :=
  ⟨Kepler.LP.M05.T203877690335t0000.pin⟩

/-- `220517787771_t0000`（easy_10#702）
M-05 pin: payload module `Kepler.LP.M05.T220517787771t0000` (packed .dat bound certificate). -/
theorem lpT220517787771t0000 : LpTerminalCertifiedPinned "220517787771_t0000" :=
  ⟨Kepler.LP.M05.T220517787771t0000.pin⟩

/-- `92662682482_t0000`（easy_10#703）
M-05 pin: payload module `Kepler.LP.M05.T92662682482t0000` (packed .dat bound certificate). -/
theorem lpT92662682482t0000 : LpTerminalCertifiedPinned "92662682482_t0000" :=
  ⟨Kepler.LP.M05.T92662682482t0000.pin⟩

/-- `189538554339_t0000`（easy_10#704）
M-05 pin: payload module `Kepler.LP.M05.T189538554339t0000` (packed .dat bound certificate). -/
theorem lpT189538554339t0000 : LpTerminalCertifiedPinned "189538554339_t0000" :=
  ⟨Kepler.LP.M05.T189538554339t0000.pin⟩

/-- `179686448601_t0000`（easy_10#705）
M-05 pin: payload module `Kepler.LP.M05.T179686448601t0000` (packed .dat bound certificate). -/
theorem lpT179686448601t0000 : LpTerminalCertifiedPinned "179686448601_t0000" :=
  ⟨Kepler.LP.M05.T179686448601t0000.pin⟩

/-- `218709906509_t0000`（easy_10#706）
M-05 pin: payload module `Kepler.LP.M05.T218709906509t0000` (packed .dat bound certificate). -/
theorem lpT218709906509t0000 : LpTerminalCertifiedPinned "218709906509_t0000" :=
  ⟨Kepler.LP.M05.T218709906509t0000.pin⟩

/-- `99646235748_t0000`（easy_10#707）
M-05 pin: payload module `Kepler.LP.M05.T99646235748t0000` (packed .dat bound certificate). -/
theorem lpT99646235748t0000 : LpTerminalCertifiedPinned "99646235748_t0000" :=
  ⟨Kepler.LP.M05.T99646235748t0000.pin⟩

/-- `19154434470_t0000`（easy_10#708）
M-05 pin: payload module `Kepler.LP.M05.T19154434470t0000` (packed .dat bound certificate). -/
theorem lpT19154434470t0000 : LpTerminalCertifiedPinned "19154434470_t0000" :=
  ⟨Kepler.LP.M05.T19154434470t0000.pin⟩

/-- `73283638791_t0000`（easy_10#709）
M-05 pin: payload module `Kepler.LP.M05.T73283638791t0000` (packed .dat bound certificate). -/
theorem lpT73283638791t0000 : LpTerminalCertifiedPinned "73283638791_t0000" :=
  ⟨Kepler.LP.M05.T73283638791t0000.pin⟩

/-- `162623197928_t0000`（easy_10#710）
M-05 pin: payload module `Kepler.LP.M05.T162623197928t0000` (packed .dat bound certificate). -/
theorem lpT162623197928t0000 : LpTerminalCertifiedPinned "162623197928_t0000" :=
  ⟨Kepler.LP.M05.T162623197928t0000.pin⟩

/-- `221406350886_t0000`（easy_10#711）
M-05 pin: payload module `Kepler.LP.M05.T221406350886t0000` (packed .dat bound certificate). -/
theorem lpT221406350886t0000 : LpTerminalCertifiedPinned "221406350886_t0000" :=
  ⟨Kepler.LP.M05.T221406350886t0000.pin⟩

/-- `144147883416_t0000`（easy_10#712）
M-05 pin: payload module `Kepler.LP.M05.T144147883416t0000` (packed .dat bound certificate). -/
theorem lpT144147883416t0000 : LpTerminalCertifiedPinned "144147883416_t0000" :=
  ⟨Kepler.LP.M05.T144147883416t0000.pin⟩

/-- `18330369879_t0000`（easy_10#713）
M-05 pin: payload module `Kepler.LP.M05.T18330369879t0000` (packed .dat bound certificate). -/
theorem lpT18330369879t0000 : LpTerminalCertifiedPinned "18330369879_t0000" :=
  ⟨Kepler.LP.M05.T18330369879t0000.pin⟩

/-- `133719657048_t0000`（easy_10#715）
M-05 pin: payload module `Kepler.LP.M05.T133719657048t0000` (packed .dat bound certificate). -/
theorem lpT133719657048t0000 : LpTerminalCertifiedPinned "133719657048_t0000" :=
  ⟨Kepler.LP.M05.T133719657048t0000.pin⟩

/-- `241958705227_t0000`（easy_10#716）
M-05 pin: payload module `Kepler.LP.M05.T241958705227t0000` (packed .dat bound certificate). -/
theorem lpT241958705227t0000 : LpTerminalCertifiedPinned "241958705227_t0000" :=
  ⟨Kepler.LP.M05.T241958705227t0000.pin⟩

/-- `129716797475_t0000`（easy_10#717）
M-05 pin: payload module `Kepler.LP.M05.T129716797475t0000` (packed .dat bound certificate). -/
theorem lpT129716797475t0000 : LpTerminalCertifiedPinned "129716797475_t0000" :=
  ⟨Kepler.LP.M05.T129716797475t0000.pin⟩

/-- `114088822019_t0000`（easy_10#718）
M-05 pin: payload module `Kepler.LP.M05.T114088822019t0000` (packed .dat bound certificate). -/
theorem lpT114088822019t0000 : LpTerminalCertifiedPinned "114088822019_t0000" :=
  ⟨Kepler.LP.M05.T114088822019t0000.pin⟩

/-- `74437599445_t0000`（easy_10#719）
M-05 pin: payload module `Kepler.LP.M05.T74437599445t0000` (packed .dat bound certificate). -/
theorem lpT74437599445t0000 : LpTerminalCertifiedPinned "74437599445_t0000" :=
  ⟨Kepler.LP.M05.T74437599445t0000.pin⟩

/-- `198249033546_t0000`（easy_10#720）
M-05 pin: payload module `Kepler.LP.M05.T198249033546t0000` (packed .dat bound certificate). -/
theorem lpT198249033546t0000 : LpTerminalCertifiedPinned "198249033546_t0000" :=
  ⟨Kepler.LP.M05.T198249033546t0000.pin⟩

/-- `236053388635_t0000`（easy_10#721）
M-05 pin: payload module `Kepler.LP.M05.T236053388635t0000` (packed .dat bound certificate). -/
theorem lpT236053388635t0000 : LpTerminalCertifiedPinned "236053388635_t0000" :=
  ⟨Kepler.LP.M05.T236053388635t0000.pin⟩

/-- `102718751195_t0000`（easy_10#722）
M-05 pin: payload module `Kepler.LP.M05.T102718751195t0000` (packed .dat bound certificate). -/
theorem lpT102718751195t0000 : LpTerminalCertifiedPinned "102718751195_t0000" :=
  ⟨Kepler.LP.M05.T102718751195t0000.pin⟩

/-- `239100472756_t0000`（easy_10#723）
M-05 pin: payload module `Kepler.LP.M05.T239100472756t0000` (packed .dat bound certificate). -/
theorem lpT239100472756t0000 : LpTerminalCertifiedPinned "239100472756_t0000" :=
  ⟨Kepler.LP.M05.T239100472756t0000.pin⟩

/-- `118045088930_t0000`（easy_10#724）
M-05 pin: payload module `Kepler.LP.M05.T118045088930t0000` (packed .dat bound certificate). -/
theorem lpT118045088930t0000 : LpTerminalCertifiedPinned "118045088930_t0000" :=
  ⟨Kepler.LP.M05.T118045088930t0000.pin⟩

/-- `95741217679_t0000`（easy_10#725）
M-05 pin: payload module `Kepler.LP.M05.T95741217679t0000` (packed .dat bound certificate). -/
theorem lpT95741217679t0000 : LpTerminalCertifiedPinned "95741217679_t0000" :=
  ⟨Kepler.LP.M05.T95741217679t0000.pin⟩

/-- `246114285368_t0000`（easy_10#726）
M-05 pin: payload module `Kepler.LP.M05.T246114285368t0000` (packed .dat bound certificate). -/
theorem lpT246114285368t0000 : LpTerminalCertifiedPinned "246114285368_t0000" :=
  ⟨Kepler.LP.M05.T246114285368t0000.pin⟩

/-- `713664294_t0000`（easy_10#727）
M-05 pin: payload module `Kepler.LP.M05.T713664294t0000` (packed .dat bound certificate). -/
theorem lpT713664294t0000 : LpTerminalCertifiedPinned "713664294_t0000" :=
  ⟨Kepler.LP.M05.T713664294t0000.pin⟩

/-- `228687587715_t0000`（easy_10#728）
M-05 pin: payload module `Kepler.LP.M05.T228687587715t0000` (packed .dat bound certificate). -/
theorem lpT228687587715t0000 : LpTerminalCertifiedPinned "228687587715_t0000" :=
  ⟨Kepler.LP.M05.T228687587715t0000.pin⟩

/-- `29957853213_t0000`（easy_10#729）
M-05 pin: payload module `Kepler.LP.M05.T29957853213t0000` (packed .dat bound certificate). -/
theorem lpT29957853213t0000 : LpTerminalCertifiedPinned "29957853213_t0000" :=
  ⟨Kepler.LP.M05.T29957853213t0000.pin⟩

/-- `67504998698_t0000`（easy_10#730）
M-05 pin: payload module `Kepler.LP.M05.T67504998698t0000` (packed .dat bound certificate). -/
theorem lpT67504998698t0000 : LpTerminalCertifiedPinned "67504998698_t0000" :=
  ⟨Kepler.LP.M05.T67504998698t0000.pin⟩

/-- `54909434530_t0000`（easy_10#731）
M-05 pin: payload module `Kepler.LP.M05.T54909434530t0000` (packed .dat bound certificate). -/
theorem lpT54909434530t0000 : LpTerminalCertifiedPinned "54909434530_t0000" :=
  ⟨Kepler.LP.M05.T54909434530t0000.pin⟩

/-- `6294477414_t0000`（easy_10#732）
M-05 pin: payload module `Kepler.LP.M05.T6294477414t0000` (packed .dat bound certificate). -/
theorem lpT6294477414t0000 : LpTerminalCertifiedPinned "6294477414_t0000" :=
  ⟨Kepler.LP.M05.T6294477414t0000.pin⟩

/-- `53131304432_t0000`（easy_10#733）
M-05 pin: payload module `Kepler.LP.M05.T53131304432t0000` (packed .dat bound certificate). -/
theorem lpT53131304432t0000 : LpTerminalCertifiedPinned "53131304432_t0000" :=
  ⟨Kepler.LP.M05.T53131304432t0000.pin⟩

/-- `236799977069_t0000`（easy_10#734）
M-05 pin: payload module `Kepler.LP.M05.T236799977069t0000` (packed .dat bound certificate). -/
theorem lpT236799977069t0000 : LpTerminalCertifiedPinned "236799977069_t0000" :=
  ⟨Kepler.LP.M05.T236799977069t0000.pin⟩

/-- `215741091291_t0000`（easy_10#735）
M-05 pin: payload module `Kepler.LP.M05.T215741091291t0000` (packed .dat bound certificate). -/
theorem lpT215741091291t0000 : LpTerminalCertifiedPinned "215741091291_t0000" :=
  ⟨Kepler.LP.M05.T215741091291t0000.pin⟩

/-- `57425191946_t0000`（easy_10#736）
M-05 pin: payload module `Kepler.LP.M05.T57425191946t0000` (packed .dat bound certificate). -/
theorem lpT57425191946t0000 : LpTerminalCertifiedPinned "57425191946_t0000" :=
  ⟨Kepler.LP.M05.T57425191946t0000.pin⟩

/-- `46305455742_t0000`（easy_10#737）
M-05 pin: payload module `Kepler.LP.M05.T46305455742t0000` (packed .dat bound certificate). -/
theorem lpT46305455742t0000 : LpTerminalCertifiedPinned "46305455742_t0000" :=
  ⟨Kepler.LP.M05.T46305455742t0000.pin⟩

/-- `50851036325_t0000`（easy_10#738）
M-05 pin: payload module `Kepler.LP.M05.T50851036325t0000` (packed .dat bound certificate). -/
theorem lpT50851036325t0000 : LpTerminalCertifiedPinned "50851036325_t0000" :=
  ⟨Kepler.LP.M05.T50851036325t0000.pin⟩

/-- `242932659204_t0000`（easy_10#739）
M-05 pin: payload module `Kepler.LP.M05.T242932659204t0000` (packed .dat bound certificate). -/
theorem lpT242932659204t0000 : LpTerminalCertifiedPinned "242932659204_t0000" :=
  ⟨Kepler.LP.M05.T242932659204t0000.pin⟩

/-- `223639537412_t0000`（easy_10#740）
M-05 pin: payload module `Kepler.LP.M05.T223639537412t0000` (packed .dat bound certificate). -/
theorem lpT223639537412t0000 : LpTerminalCertifiedPinned "223639537412_t0000" :=
  ⟨Kepler.LP.M05.T223639537412t0000.pin⟩

/-- `21599693776_t0000`（easy_10#741）
M-05 pin: payload module `Kepler.LP.M05.T21599693776t0000` (packed .dat bound certificate). -/
theorem lpT21599693776t0000 : LpTerminalCertifiedPinned "21599693776_t0000" :=
  ⟨Kepler.LP.M05.T21599693776t0000.pin⟩

/-- `244258466436_t0000`（easy_10#742）
M-05 pin: payload module `Kepler.LP.M05.T244258466436t0000` (packed .dat bound certificate). -/
theorem lpT244258466436t0000 : LpTerminalCertifiedPinned "244258466436_t0000" :=
  ⟨Kepler.LP.M05.T244258466436t0000.pin⟩

/-- `190869709487_t0000`（easy_10#743）
M-05 pin: payload module `Kepler.LP.M05.T190869709487t0000` (packed .dat bound certificate). -/
theorem lpT190869709487t0000 : LpTerminalCertifiedPinned "190869709487_t0000" :=
  ⟨Kepler.LP.M05.T190869709487t0000.pin⟩

/-- `7360998046_t0000`（easy_10#744）
M-05 pin: payload module `Kepler.LP.M05.T7360998046t0000` (packed .dat bound certificate). -/
theorem lpT7360998046t0000 : LpTerminalCertifiedPinned "7360998046_t0000" :=
  ⟨Kepler.LP.M05.T7360998046t0000.pin⟩

/-- `124087528134_t0000`（easy_10#745）
M-05 pin: payload module `Kepler.LP.M05.T124087528134t0000` (packed .dat bound certificate). -/
theorem lpT124087528134t0000 : LpTerminalCertifiedPinned "124087528134_t0000" :=
  ⟨Kepler.LP.M05.T124087528134t0000.pin⟩

/-- `122289247379_t0000`（easy_10#746）
M-05 pin: payload module `Kepler.LP.M05.T122289247379t0000` (packed .dat bound certificate). -/
theorem lpT122289247379t0000 : LpTerminalCertifiedPinned "122289247379_t0000" :=
  ⟨Kepler.LP.M05.T122289247379t0000.pin⟩

/-- `174249970718_t0000`（easy_10#747）
M-05 pin: payload module `Kepler.LP.M05.T174249970718t0000` (packed .dat bound certificate). -/
theorem lpT174249970718t0000 : LpTerminalCertifiedPinned "174249970718_t0000" :=
  ⟨Kepler.LP.M05.T174249970718t0000.pin⟩

/-- `66263080244_t0000`（easy_10#748）
M-05 pin: payload module `Kepler.LP.M05.T66263080244t0000` (packed .dat bound certificate). -/
theorem lpT66263080244t0000 : LpTerminalCertifiedPinned "66263080244_t0000" :=
  ⟨Kepler.LP.M05.T66263080244t0000.pin⟩

/-- `234012213962_t0000`（easy_10#749）
M-05 pin: payload module `Kepler.LP.M05.T234012213962t0000` (packed .dat bound certificate). -/
theorem lpT234012213962t0000 : LpTerminalCertifiedPinned "234012213962_t0000" :=
  ⟨Kepler.LP.M05.T234012213962t0000.pin⟩

/-- `12789497982_t0000`（easy_10#750）
M-05 pin: payload module `Kepler.LP.M05.T12789497982t0000` (packed .dat bound certificate). -/
theorem lpT12789497982t0000 : LpTerminalCertifiedPinned "12789497982_t0000" :=
  ⟨Kepler.LP.M05.T12789497982t0000.pin⟩

/-- `31507141346_t0000`（easy_10#751）
M-05 pin: payload module `Kepler.LP.M05.T31507141346t0000` (packed .dat bound certificate). -/
theorem lpT31507141346t0000 : LpTerminalCertifiedPinned "31507141346_t0000" :=
  ⟨Kepler.LP.M05.T31507141346t0000.pin⟩

/-- `97083257912_t0000`（easy_10#752）
M-05 pin: payload module `Kepler.LP.M05.T97083257912t0000` (packed .dat bound certificate). -/
theorem lpT97083257912t0000 : LpTerminalCertifiedPinned "97083257912_t0000" :=
  ⟨Kepler.LP.M05.T97083257912t0000.pin⟩

/-- `116738723780_t0000`（easy_10#753）
M-05 pin: payload module `Kepler.LP.M05.T116738723780t0000` (packed .dat bound certificate). -/
theorem lpT116738723780t0000 : LpTerminalCertifiedPinned "116738723780_t0000" :=
  ⟨Kepler.LP.M05.T116738723780t0000.pin⟩

/-- `158138463383_t0000`（easy_10#754）
M-05 pin: payload module `Kepler.LP.M05.T158138463383t0000` (packed .dat bound certificate). -/
theorem lpT158138463383t0000 : LpTerminalCertifiedPinned "158138463383_t0000" :=
  ⟨Kepler.LP.M05.T158138463383t0000.pin⟩

/-- `110624210111_t0000`（easy_10#755）
M-05 pin: payload module `Kepler.LP.M05.T110624210111t0000` (packed .dat bound certificate). -/
theorem lpT110624210111t0000 : LpTerminalCertifiedPinned "110624210111_t0000" :=
  ⟨Kepler.LP.M05.T110624210111t0000.pin⟩

/-- `156285968506_t0000`（easy_10#756）
M-05 pin: payload module `Kepler.LP.M05.T156285968506t0000` (packed .dat bound certificate). -/
theorem lpT156285968506t0000 : LpTerminalCertifiedPinned "156285968506_t0000" :=
  ⟨Kepler.LP.M05.T156285968506t0000.pin⟩

/-- `148918249786_t0000`（easy_10#757）
M-05 pin: payload module `Kepler.LP.M05.T148918249786t0000` (packed .dat bound certificate). -/
theorem lpT148918249786t0000 : LpTerminalCertifiedPinned "148918249786_t0000" :=
  ⟨Kepler.LP.M05.T148918249786t0000.pin⟩

/-- `213899292551_t0000`（easy_10#758）
M-05 pin: payload module `Kepler.LP.M05.T213899292551t0000` (packed .dat bound certificate). -/
theorem lpT213899292551t0000 : LpTerminalCertifiedPinned "213899292551_t0000" :=
  ⟨Kepler.LP.M05.T213899292551t0000.pin⟩

/-- `237805431909_t0000`（easy_10#759）
M-05 pin: payload module `Kepler.LP.M05.T237805431909t0000` (packed .dat bound certificate). -/
theorem lpT237805431909t0000 : LpTerminalCertifiedPinned "237805431909_t0000" :=
  ⟨Kepler.LP.M05.T237805431909t0000.pin⟩

/-- `218584946048_t0000`（easy_10#760）
M-05 pin: payload module `Kepler.LP.M05.T218584946048t0000` (packed .dat bound certificate). -/
theorem lpT218584946048t0000 : LpTerminalCertifiedPinned "218584946048_t0000" :=
  ⟨Kepler.LP.M05.T218584946048t0000.pin⟩

/-- `90901078662_t0000`（easy_10#761）
M-05 pin: payload module `Kepler.LP.M05.T90901078662t0000` (packed .dat bound certificate). -/
theorem lpT90901078662t0000 : LpTerminalCertifiedPinned "90901078662_t0000" :=
  ⟨Kepler.LP.M05.T90901078662t0000.pin⟩

/-- `32613438457_t0000`（easy_10#762）
M-05 pin: payload module `Kepler.LP.M05.T32613438457t0000` (packed .dat bound certificate). -/
theorem lpT32613438457t0000 : LpTerminalCertifiedPinned "32613438457_t0000" :=
  ⟨Kepler.LP.M05.T32613438457t0000.pin⟩

/-- `233265009087_t0000`（easy_10#763）
M-05 pin: payload module `Kepler.LP.M05.T233265009087t0000` (packed .dat bound certificate). -/
theorem lpT233265009087t0000 : LpTerminalCertifiedPinned "233265009087_t0000" :=
  ⟨Kepler.LP.M05.T233265009087t0000.pin⟩

/-- `184205236635_t0000`（easy_10#764）
M-05 pin: payload module `Kepler.LP.M05.T184205236635t0000` (packed .dat bound certificate). -/
theorem lpT184205236635t0000 : LpTerminalCertifiedPinned "184205236635_t0000" :=
  ⟨Kepler.LP.M05.T184205236635t0000.pin⟩

/-- `214949560905_t0000`（easy_10#765）
M-05 pin: payload module `Kepler.LP.M05.T214949560905t0000` (packed .dat bound certificate). -/
theorem lpT214949560905t0000 : LpTerminalCertifiedPinned "214949560905_t0000" :=
  ⟨Kepler.LP.M05.T214949560905t0000.pin⟩

/-- `135706542583_t0000`（easy_10#766）
M-05 pin: payload module `Kepler.LP.M05.T135706542583t0000` (packed .dat bound certificate). -/
theorem lpT135706542583t0000 : LpTerminalCertifiedPinned "135706542583_t0000" :=
  ⟨Kepler.LP.M05.T135706542583t0000.pin⟩

/-- `180038723151_t0000`（easy_10#767）
M-05 pin: payload module `Kepler.LP.M05.T180038723151t0000` (packed .dat bound certificate). -/
theorem lpT180038723151t0000 : LpTerminalCertifiedPinned "180038723151_t0000" :=
  ⟨Kepler.LP.M05.T180038723151t0000.pin⟩

/-- `92498627758_t0000`（easy_10#768）
M-05 pin: payload module `Kepler.LP.M05.T92498627758t0000` (packed .dat bound certificate). -/
theorem lpT92498627758t0000 : LpTerminalCertifiedPinned "92498627758_t0000" :=
  ⟨Kepler.LP.M05.T92498627758t0000.pin⟩

/-- `165576185793_t0000`（easy_10#769）
M-05 pin: payload module `Kepler.LP.M05.T165576185793t0000` (packed .dat bound certificate). -/
theorem lpT165576185793t0000 : LpTerminalCertifiedPinned "165576185793_t0000" :=
  ⟨Kepler.LP.M05.T165576185793t0000.pin⟩

/-- `34992537610_t0000`（easy_10#770）
M-05 pin: payload module `Kepler.LP.M05.T34992537610t0000` (packed .dat bound certificate). -/
theorem lpT34992537610t0000 : LpTerminalCertifiedPinned "34992537610_t0000" :=
  ⟨Kepler.LP.M05.T34992537610t0000.pin⟩

/-- `220755303262_t0000`（easy_10#771）
M-05 pin: payload module `Kepler.LP.M05.T220755303262t0000` (packed .dat bound certificate). -/
theorem lpT220755303262t0000 : LpTerminalCertifiedPinned "220755303262_t0000" :=
  ⟨Kepler.LP.M05.T220755303262t0000.pin⟩

/-- `22157587387_t0000`（easy_10#772）
M-05 pin: payload module `Kepler.LP.M05.T22157587387t0000` (packed .dat bound certificate). -/
theorem lpT22157587387t0000 : LpTerminalCertifiedPinned "22157587387_t0000" :=
  ⟨Kepler.LP.M05.T22157587387t0000.pin⟩

/-- `113198842545_t0000`（easy_10#773）
M-05 pin: payload module `Kepler.LP.M05.T113198842545t0000` (packed .dat bound certificate). -/
theorem lpT113198842545t0000 : LpTerminalCertifiedPinned "113198842545_t0000" :=
  ⟨Kepler.LP.M05.T113198842545t0000.pin⟩

/-- `179836788161_t0000`（easy_10#774）
M-05 pin: payload module `Kepler.LP.M05.T179836788161t0000` (packed .dat bound certificate). -/
theorem lpT179836788161t0000 : LpTerminalCertifiedPinned "179836788161_t0000" :=
  ⟨Kepler.LP.M05.T179836788161t0000.pin⟩

/-- `172938422550_t0000`（easy_10#775）
M-05 pin: payload module `Kepler.LP.M05.T172938422550t0000` (packed .dat bound certificate). -/
theorem lpT172938422550t0000 : LpTerminalCertifiedPinned "172938422550_t0000" :=
  ⟨Kepler.LP.M05.T172938422550t0000.pin⟩

/-- `53874245610_t0000`（easy_10#776）
M-05 pin: payload module `Kepler.LP.M05.T53874245610t0000` (packed .dat bound certificate). -/
theorem lpT53874245610t0000 : LpTerminalCertifiedPinned "53874245610_t0000" :=
  ⟨Kepler.LP.M05.T53874245610t0000.pin⟩

/-- `177244399991_t0000`（easy_10#777）
M-05 pin: payload module `Kepler.LP.M05.T177244399991t0000` (packed .dat bound certificate). -/
theorem lpT177244399991t0000 : LpTerminalCertifiedPinned "177244399991_t0000" :=
  ⟨Kepler.LP.M05.T177244399991t0000.pin⟩

/-- `35561630299_t0000`（easy_10#778）
M-05 pin: payload module `Kepler.LP.M05.T35561630299t0000` (packed .dat bound certificate). -/
theorem lpT35561630299t0000 : LpTerminalCertifiedPinned "35561630299_t0000" :=
  ⟨Kepler.LP.M05.T35561630299t0000.pin⟩

/-- `245367622032_t0000`（easy_10#779）
M-05 pin: payload module `Kepler.LP.M05.T245367622032t0000` (packed .dat bound certificate). -/
theorem lpT245367622032t0000 : LpTerminalCertifiedPinned "245367622032_t0000" :=
  ⟨Kepler.LP.M05.T245367622032t0000.pin⟩

/-- `32691789729_t0000`（easy_10#780）
M-05 pin: payload module `Kepler.LP.M05.T32691789729t0000` (packed .dat bound certificate). -/
theorem lpT32691789729t0000 : LpTerminalCertifiedPinned "32691789729_t0000" :=
  ⟨Kepler.LP.M05.T32691789729t0000.pin⟩

/-- `57807669329_t0000`（easy_10#781）
M-05 pin: payload module `Kepler.LP.M05.T57807669329t0000` (packed .dat bound certificate). -/
theorem lpT57807669329t0000 : LpTerminalCertifiedPinned "57807669329_t0000" :=
  ⟨Kepler.LP.M05.T57807669329t0000.pin⟩

/-- `86416356408_t0000`（easy_10#782）
M-05 pin: payload module `Kepler.LP.M05.T86416356408t0000` (packed .dat bound certificate). -/
theorem lpT86416356408t0000 : LpTerminalCertifiedPinned "86416356408_t0000" :=
  ⟨Kepler.LP.M05.T86416356408t0000.pin⟩

/-- `176199307353_t0000`（easy_10#783）
M-05 pin: payload module `Kepler.LP.M05.T176199307353t0000` (packed .dat bound certificate). -/
theorem lpT176199307353t0000 : LpTerminalCertifiedPinned "176199307353_t0000" :=
  ⟨Kepler.LP.M05.T176199307353t0000.pin⟩

/-- `95246357021_t0000`（easy_10#784）
M-05 pin: payload module `Kepler.LP.M05.T95246357021t0000` (packed .dat bound certificate). -/
theorem lpT95246357021t0000 : LpTerminalCertifiedPinned "95246357021_t0000" :=
  ⟨Kepler.LP.M05.T95246357021t0000.pin⟩

/-- `43748391731_t0000`（easy_10#785）
M-05 pin: payload module `Kepler.LP.M05.T43748391731t0000` (packed .dat bound certificate). -/
theorem lpT43748391731t0000 : LpTerminalCertifiedPinned "43748391731_t0000" :=
  ⟨Kepler.LP.M05.T43748391731t0000.pin⟩

/-- `250300442698_t0000`（easy_10#786）
M-05 pin: payload module `Kepler.LP.M05.T250300442698t0000` (packed .dat bound certificate). -/
theorem lpT250300442698t0000 : LpTerminalCertifiedPinned "250300442698_t0000" :=
  ⟨Kepler.LP.M05.T250300442698t0000.pin⟩

/-- `46253897507_t0000`（easy_10#787）
M-05 pin: payload module `Kepler.LP.M05.T46253897507t0000` (packed .dat bound certificate). -/
theorem lpT46253897507t0000 : LpTerminalCertifiedPinned "46253897507_t0000" :=
  ⟨Kepler.LP.M05.T46253897507t0000.pin⟩

/-- `113628587428_t0000`（easy_10#788）
M-05 pin: payload module `Kepler.LP.M05.T113628587428t0000` (packed .dat bound certificate). -/
theorem lpT113628587428t0000 : LpTerminalCertifiedPinned "113628587428_t0000" :=
  ⟨Kepler.LP.M05.T113628587428t0000.pin⟩

/-- `54400446524_t0000`（easy_10#789）
M-05 pin: payload module `Kepler.LP.M05.T54400446524t0000` (packed .dat bound certificate). -/
theorem lpT54400446524t0000 : LpTerminalCertifiedPinned "54400446524_t0000" :=
  ⟨Kepler.LP.M05.T54400446524t0000.pin⟩

/-- `117711567526_t0000`（easy_10#790）
M-05 pin: payload module `Kepler.LP.M05.T117711567526t0000` (packed .dat bound certificate). -/
theorem lpT117711567526t0000 : LpTerminalCertifiedPinned "117711567526_t0000" :=
  ⟨Kepler.LP.M05.T117711567526t0000.pin⟩

/-- `105304743342_t0000`（easy_10#791）
M-05 pin: payload module `Kepler.LP.M05.T105304743342t0000` (packed .dat bound certificate). -/
theorem lpT105304743342t0000 : LpTerminalCertifiedPinned "105304743342_t0000" :=
  ⟨Kepler.LP.M05.T105304743342t0000.pin⟩

/-- `39058015539_t0000`（easy_10#792）
M-05 pin: payload module `Kepler.LP.M05.T39058015539t0000` (packed .dat bound certificate). -/
theorem lpT39058015539t0000 : LpTerminalCertifiedPinned "39058015539_t0000" :=
  ⟨Kepler.LP.M05.T39058015539t0000.pin⟩

/-- `30000783457_t0000`（easy_10#793）
M-05 pin: payload module `Kepler.LP.M05.T30000783457t0000` (packed .dat bound certificate). -/
theorem lpT30000783457t0000 : LpTerminalCertifiedPinned "30000783457_t0000" :=
  ⟨Kepler.LP.M05.T30000783457t0000.pin⟩

/-- `7888587057_t0000`（easy_10#794）
M-05 pin: payload module `Kepler.LP.M05.T7888587057t0000` (packed .dat bound certificate). -/
theorem lpT7888587057t0000 : LpTerminalCertifiedPinned "7888587057_t0000" :=
  ⟨Kepler.LP.M05.T7888587057t0000.pin⟩

/-- `109755482655_t0000`（easy_10#795）
M-05 pin: payload module `Kepler.LP.M05.T109755482655t0000` (packed .dat bound certificate). -/
theorem lpT109755482655t0000 : LpTerminalCertifiedPinned "109755482655_t0000" :=
  ⟨Kepler.LP.M05.T109755482655t0000.pin⟩

/-- `123865939584_t0000`（easy_10#796）
M-05 pin: payload module `Kepler.LP.M05.T123865939584t0000` (packed .dat bound certificate). -/
theorem lpT123865939584t0000 : LpTerminalCertifiedPinned "123865939584_t0000" :=
  ⟨Kepler.LP.M05.T123865939584t0000.pin⟩

/-- `177231312238_t0000`（easy_10#797）
M-05 pin: payload module `Kepler.LP.M05.T177231312238t0000` (packed .dat bound certificate). -/
theorem lpT177231312238t0000 : LpTerminalCertifiedPinned "177231312238_t0000" :=
  ⟨Kepler.LP.M05.T177231312238t0000.pin⟩

/-- `140648392312_t0000`（easy_10#798）
M-05 pin: payload module `Kepler.LP.M05.T140648392312t0000` (packed .dat bound certificate). -/
theorem lpT140648392312t0000 : LpTerminalCertifiedPinned "140648392312_t0000" :=
  ⟨Kepler.LP.M05.T140648392312t0000.pin⟩

/-- `201585815867_t0000`（easy_10#799）
M-05 pin: payload module `Kepler.LP.M05.T201585815867t0000` (packed .dat bound certificate). -/
theorem lpT201585815867t0000 : LpTerminalCertifiedPinned "201585815867_t0000" :=
  ⟨Kepler.LP.M05.T201585815867t0000.pin⟩

/-- `109781603286_t0000`（easy_10#800）
M-05 pin: payload module `Kepler.LP.M05.T109781603286t0000` (packed .dat bound certificate). -/
theorem lpT109781603286t0000 : LpTerminalCertifiedPinned "109781603286_t0000" :=
  ⟨Kepler.LP.M05.T109781603286t0000.pin⟩

/-- `105312918199_t0000`（easy_10#801）
M-05 pin: payload module `Kepler.LP.M05.T105312918199t0000` (packed .dat bound certificate). -/
theorem lpT105312918199t0000 : LpTerminalCertifiedPinned "105312918199_t0000" :=
  ⟨Kepler.LP.M05.T105312918199t0000.pin⟩

/-- `69534513371_t0000`（easy_10#802）
M-05 pin: payload module `Kepler.LP.M05.T69534513371t0000` (packed .dat bound certificate). -/
theorem lpT69534513371t0000 : LpTerminalCertifiedPinned "69534513371_t0000" :=
  ⟨Kepler.LP.M05.T69534513371t0000.pin⟩

/-- `194527747678_t0000`（easy_10#803）
M-05 pin: payload module `Kepler.LP.M05.T194527747678t0000` (packed .dat bound certificate). -/
theorem lpT194527747678t0000 : LpTerminalCertifiedPinned "194527747678_t0000" :=
  ⟨Kepler.LP.M05.T194527747678t0000.pin⟩

/-- `159562505488_t0000`（easy_10#804）
M-05 pin: payload module `Kepler.LP.M05.T159562505488t0000` (packed .dat bound certificate). -/
theorem lpT159562505488t0000 : LpTerminalCertifiedPinned "159562505488_t0000" :=
  ⟨Kepler.LP.M05.T159562505488t0000.pin⟩

/-- `121794496370_t0000`（easy_10#805）
M-05 pin: payload module `Kepler.LP.M05.T121794496370t0000` (packed .dat bound certificate). -/
theorem lpT121794496370t0000 : LpTerminalCertifiedPinned "121794496370_t0000" :=
  ⟨Kepler.LP.M05.T121794496370t0000.pin⟩

/-- `11288837335_t0000`（easy_10#806）
M-05 pin: payload module `Kepler.LP.M05.T11288837335t0000` (packed .dat bound certificate). -/
theorem lpT11288837335t0000 : LpTerminalCertifiedPinned "11288837335_t0000" :=
  ⟨Kepler.LP.M05.T11288837335t0000.pin⟩

/-- `111494762820_t0000`（easy_10#807）
M-05 pin: payload module `Kepler.LP.M05.T111494762820t0000` (packed .dat bound certificate). -/
theorem lpT111494762820t0000 : LpTerminalCertifiedPinned "111494762820_t0000" :=
  ⟨Kepler.LP.M05.T111494762820t0000.pin⟩

/-- `107700682759_t0000`（easy_10#808）
M-05 pin: payload module `Kepler.LP.M05.T107700682759t0000` (packed .dat bound certificate). -/
theorem lpT107700682759t0000 : LpTerminalCertifiedPinned "107700682759_t0000" :=
  ⟨Kepler.LP.M05.T107700682759t0000.pin⟩

/-- `150867280672_t0000`（easy_10#809）
M-05 pin: payload module `Kepler.LP.M05.T150867280672t0000` (packed .dat bound certificate). -/
theorem lpT150867280672t0000 : LpTerminalCertifiedPinned "150867280672_t0000" :=
  ⟨Kepler.LP.M05.T150867280672t0000.pin⟩

/-- `223792692884_t0000`（easy_10#810）
M-05 pin: payload module `Kepler.LP.M05.T223792692884t0000` (packed .dat bound certificate). -/
theorem lpT223792692884t0000 : LpTerminalCertifiedPinned "223792692884_t0000" :=
  ⟨Kepler.LP.M05.T223792692884t0000.pin⟩

/-- `225929031094_t0000`（easy_10#811）
M-05 pin: payload module `Kepler.LP.M05.T225929031094t0000` (packed .dat bound certificate). -/
theorem lpT225929031094t0000 : LpTerminalCertifiedPinned "225929031094_t0000" :=
  ⟨Kepler.LP.M05.T225929031094t0000.pin⟩

/-- `34432838246_t0000`（easy_10#812）
M-05 pin: payload module `Kepler.LP.M05.T34432838246t0000` (packed .dat bound certificate). -/
theorem lpT34432838246t0000 : LpTerminalCertifiedPinned "34432838246_t0000" :=
  ⟨Kepler.LP.M05.T34432838246t0000.pin⟩

/-- `42892541240_t0000`（easy_10#813）
M-05 pin: payload module `Kepler.LP.M05.T42892541240t0000` (packed .dat bound certificate). -/
theorem lpT42892541240t0000 : LpTerminalCertifiedPinned "42892541240_t0000" :=
  ⟨Kepler.LP.M05.T42892541240t0000.pin⟩

/-- `143177216103_t0000`（easy_10#814）
M-05 pin: payload module `Kepler.LP.M05.T143177216103t0000` (packed .dat bound certificate). -/
theorem lpT143177216103t0000 : LpTerminalCertifiedPinned "143177216103_t0000" :=
  ⟨Kepler.LP.M05.T143177216103t0000.pin⟩

/-- `9139839564_t0000`（easy_10#815）
M-05 pin: payload module `Kepler.LP.M05.T9139839564t0000` (packed .dat bound certificate). -/
theorem lpT9139839564t0000 : LpTerminalCertifiedPinned "9139839564_t0000" :=
  ⟨Kepler.LP.M05.T9139839564t0000.pin⟩

/-- `181101155521_t0000`（easy_10#816）
M-05 pin: payload module `Kepler.LP.M05.T181101155521t0000` (packed .dat bound certificate). -/
theorem lpT181101155521t0000 : LpTerminalCertifiedPinned "181101155521_t0000" :=
  ⟨Kepler.LP.M05.T181101155521t0000.pin⟩

/-- `20492654204_t0000`（easy_10#817）
M-05 pin: payload module `Kepler.LP.M05.T20492654204t0000` (packed .dat bound certificate). -/
theorem lpT20492654204t0000 : LpTerminalCertifiedPinned "20492654204_t0000" :=
  ⟨Kepler.LP.M05.T20492654204t0000.pin⟩

/-- `193670481869_t0000`（easy_10#818）
M-05 pin: payload module `Kepler.LP.M05.T193670481869t0000` (packed .dat bound certificate). -/
theorem lpT193670481869t0000 : LpTerminalCertifiedPinned "193670481869_t0000" :=
  ⟨Kepler.LP.M05.T193670481869t0000.pin⟩

/-- `199527719657_t0000`（easy_10#819）
M-05 pin: payload module `Kepler.LP.M05.T199527719657t0000` (packed .dat bound certificate). -/
theorem lpT199527719657t0000 : LpTerminalCertifiedPinned "199527719657_t0000" :=
  ⟨Kepler.LP.M05.T199527719657t0000.pin⟩

/-- `75123404670_t0000`（easy_10#820）
M-05 pin: payload module `Kepler.LP.M05.T75123404670t0000` (packed .dat bound certificate). -/
theorem lpT75123404670t0000 : LpTerminalCertifiedPinned "75123404670_t0000" :=
  ⟨Kepler.LP.M05.T75123404670t0000.pin⟩

/-- `138503709875_t0000`（easy_10#821）
M-05 pin: payload module `Kepler.LP.M05.T138503709875t0000` (packed .dat bound certificate). -/
theorem lpT138503709875t0000 : LpTerminalCertifiedPinned "138503709875_t0000" :=
  ⟨Kepler.LP.M05.T138503709875t0000.pin⟩

/-- `85883964325_t0000`（easy_10#822）
M-05 pin: payload module `Kepler.LP.M05.T85883964325t0000` (packed .dat bound certificate). -/
theorem lpT85883964325t0000 : LpTerminalCertifiedPinned "85883964325_t0000" :=
  ⟨Kepler.LP.M05.T85883964325t0000.pin⟩

/-- `160945651948_t0000`（easy_10#823）
M-05 pin: payload module `Kepler.LP.M05.T160945651948t0000` (packed .dat bound certificate). -/
theorem lpT160945651948t0000 : LpTerminalCertifiedPinned "160945651948_t0000" :=
  ⟨Kepler.LP.M05.T160945651948t0000.pin⟩

/-- `56807763059_t0000`（easy_10#824）
M-05 pin: payload module `Kepler.LP.M05.T56807763059t0000` (packed .dat bound certificate). -/
theorem lpT56807763059t0000 : LpTerminalCertifiedPinned "56807763059_t0000" :=
  ⟨Kepler.LP.M05.T56807763059t0000.pin⟩

/-- `5243025629_t0000`（easy_10#825）
M-05 pin: payload module `Kepler.LP.M05.T5243025629t0000` (packed .dat bound certificate). -/
theorem lpT5243025629t0000 : LpTerminalCertifiedPinned "5243025629_t0000" :=
  ⟨Kepler.LP.M05.T5243025629t0000.pin⟩

/-- `103485174139_t0000`（easy_10#826）
M-05 pin: payload module `Kepler.LP.M05.T103485174139t0000` (packed .dat bound certificate). -/
theorem lpT103485174139t0000 : LpTerminalCertifiedPinned "103485174139_t0000" :=
  ⟨Kepler.LP.M05.T103485174139t0000.pin⟩

/-- `49510831856_t0000`（easy_10#827）
M-05 pin: payload module `Kepler.LP.M05.T49510831856t0000` (packed .dat bound certificate). -/
theorem lpT49510831856t0000 : LpTerminalCertifiedPinned "49510831856_t0000" :=
  ⟨Kepler.LP.M05.T49510831856t0000.pin⟩

/-- `161268171254_t0000`（easy_10#828）
M-05 pin: payload module `Kepler.LP.M05.T161268171254t0000` (packed .dat bound certificate). -/
theorem lpT161268171254t0000 : LpTerminalCertifiedPinned "161268171254_t0000" :=
  ⟨Kepler.LP.M05.T161268171254t0000.pin⟩

/-- `23512851510_t0000`（easy_10#829）
M-05 pin: payload module `Kepler.LP.M05.T23512851510t0000` (packed .dat bound certificate). -/
theorem lpT23512851510t0000 : LpTerminalCertifiedPinned "23512851510_t0000" :=
  ⟨Kepler.LP.M05.T23512851510t0000.pin⟩

/-- `112997434253_t0000`（easy_10#830）
M-05 pin: payload module `Kepler.LP.M05.T112997434253t0000` (packed .dat bound certificate). -/
theorem lpT112997434253t0000 : LpTerminalCertifiedPinned "112997434253_t0000" :=
  ⟨Kepler.LP.M05.T112997434253t0000.pin⟩

/-- `225551162554_t0000`（easy_10#831）
M-05 pin: payload module `Kepler.LP.M05.T225551162554t0000` (packed .dat bound certificate). -/
theorem lpT225551162554t0000 : LpTerminalCertifiedPinned "225551162554_t0000" :=
  ⟨Kepler.LP.M05.T225551162554t0000.pin⟩

/-- `248656798907_t0000`（easy_10#832）
M-05 pin: payload module `Kepler.LP.M05.T248656798907t0000` (packed .dat bound certificate). -/
theorem lpT248656798907t0000 : LpTerminalCertifiedPinned "248656798907_t0000" :=
  ⟨Kepler.LP.M05.T248656798907t0000.pin⟩

/-- `26071080311_t0000`（easy_10#833）
M-05 pin: payload module `Kepler.LP.M05.T26071080311t0000` (packed .dat bound certificate). -/
theorem lpT26071080311t0000 : LpTerminalCertifiedPinned "26071080311_t0000" :=
  ⟨Kepler.LP.M05.T26071080311t0000.pin⟩

/-- `101331485031_t0000`（easy_10#834）
M-05 pin: payload module `Kepler.LP.M05.T101331485031t0000` (packed .dat bound certificate). -/
theorem lpT101331485031t0000 : LpTerminalCertifiedPinned "101331485031_t0000" :=
  ⟨Kepler.LP.M05.T101331485031t0000.pin⟩

/-- `246259707460_t0000`（easy_10#835）
M-05 pin: payload module `Kepler.LP.M05.T246259707460t0000` (packed .dat bound certificate). -/
theorem lpT246259707460t0000 : LpTerminalCertifiedPinned "246259707460_t0000" :=
  ⟨Kepler.LP.M05.T246259707460t0000.pin⟩

/-- `189208657540_t0000`（easy_10#836）
M-05 pin: payload module `Kepler.LP.M05.T189208657540t0000` (packed .dat bound certificate). -/
theorem lpT189208657540t0000 : LpTerminalCertifiedPinned "189208657540_t0000" :=
  ⟨Kepler.LP.M05.T189208657540t0000.pin⟩

/-- `74384638071_t0000`（easy_10#837）
M-05 pin: payload module `Kepler.LP.M05.T74384638071t0000` (packed .dat bound certificate). -/
theorem lpT74384638071t0000 : LpTerminalCertifiedPinned "74384638071_t0000" :=
  ⟨Kepler.LP.M05.T74384638071t0000.pin⟩

/-- `134374892629_t0000`（easy_10#838）
M-05 pin: payload module `Kepler.LP.M05.T134374892629t0000` (packed .dat bound certificate). -/
theorem lpT134374892629t0000 : LpTerminalCertifiedPinned "134374892629_t0000" :=
  ⟨Kepler.LP.M05.T134374892629t0000.pin⟩

/-- `242795166891_t0000`（easy_10#839）
M-05 pin: payload module `Kepler.LP.M05.T242795166891t0000` (packed .dat bound certificate). -/
theorem lpT242795166891t0000 : LpTerminalCertifiedPinned "242795166891_t0000" :=
  ⟨Kepler.LP.M05.T242795166891t0000.pin⟩

/-- `167851467183_t0000`（easy_10#840）
M-05 pin: payload module `Kepler.LP.M05.T167851467183t0000` (packed .dat bound certificate). -/
theorem lpT167851467183t0000 : LpTerminalCertifiedPinned "167851467183_t0000" :=
  ⟨Kepler.LP.M05.T167851467183t0000.pin⟩

/-- `249637785592_t0000`（easy_10#841）
M-05 pin: payload module `Kepler.LP.M05.T249637785592t0000` (packed .dat bound certificate). -/
theorem lpT249637785592t0000 : LpTerminalCertifiedPinned "249637785592_t0000" :=
  ⟨Kepler.LP.M05.T249637785592t0000.pin⟩

/-- `217634728944_t0000`（easy_10#842）
M-05 pin: payload module `Kepler.LP.M05.T217634728944t0000` (packed .dat bound certificate). -/
theorem lpT217634728944t0000 : LpTerminalCertifiedPinned "217634728944_t0000" :=
  ⟨Kepler.LP.M05.T217634728944t0000.pin⟩

/-- `49787498904_t0000`（easy_10#843）
M-05 pin: payload module `Kepler.LP.M05.T49787498904t0000` (packed .dat bound certificate). -/
theorem lpT49787498904t0000 : LpTerminalCertifiedPinned "49787498904_t0000" :=
  ⟨Kepler.LP.M05.T49787498904t0000.pin⟩

/-- `171539080396_t0000`（easy_10#844）
M-05 pin: payload module `Kepler.LP.M05.T171539080396t0000` (packed .dat bound certificate). -/
theorem lpT171539080396t0000 : LpTerminalCertifiedPinned "171539080396_t0000" :=
  ⟨Kepler.LP.M05.T171539080396t0000.pin⟩

/-- `96995909687_t0000`（easy_10#846）
M-05 pin: payload module `Kepler.LP.M05.T96995909687t0000` (packed .dat bound certificate). -/
theorem lpT96995909687t0000 : LpTerminalCertifiedPinned "96995909687_t0000" :=
  ⟨Kepler.LP.M05.T96995909687t0000.pin⟩

/-- `224307532836_t0000`（easy_10#847）
M-05 pin: payload module `Kepler.LP.M05.T224307532836t0000` (packed .dat bound certificate). -/
theorem lpT224307532836t0000 : LpTerminalCertifiedPinned "224307532836_t0000" :=
  ⟨Kepler.LP.M05.T224307532836t0000.pin⟩

/-- `37255511098_t0000`（easy_10#848）
M-05 pin: payload module `Kepler.LP.M05.T37255511098t0000` (packed .dat bound certificate). -/
theorem lpT37255511098t0000 : LpTerminalCertifiedPinned "37255511098_t0000" :=
  ⟨Kepler.LP.M05.T37255511098t0000.pin⟩

/-- `87848738978_t0000`（easy_10#849）
M-05 pin: payload module `Kepler.LP.M05.T87848738978t0000` (packed .dat bound certificate). -/
theorem lpT87848738978t0000 : LpTerminalCertifiedPinned "87848738978_t0000" :=
  ⟨Kepler.LP.M05.T87848738978t0000.pin⟩

/-- `173442691967_t0000`（easy_10#850）
M-05 pin: payload module `Kepler.LP.M05.T173442691967t0000` (packed .dat bound certificate). -/
theorem lpT173442691967t0000 : LpTerminalCertifiedPinned "173442691967_t0000" :=
  ⟨Kepler.LP.M05.T173442691967t0000.pin⟩

/-- `64059362405_t0000`（easy_10#851）
M-05 pin: payload module `Kepler.LP.M05.T64059362405t0000` (packed .dat bound certificate). -/
theorem lpT64059362405t0000 : LpTerminalCertifiedPinned "64059362405_t0000" :=
  ⟨Kepler.LP.M05.T64059362405t0000.pin⟩

/-- `186409093610_t0000`（easy_10#852）
M-05 pin: payload module `Kepler.LP.M05.T186409093610t0000` (packed .dat bound certificate). -/
theorem lpT186409093610t0000 : LpTerminalCertifiedPinned "186409093610_t0000" :=
  ⟨Kepler.LP.M05.T186409093610t0000.pin⟩

/-- `133300464353_t0000`（easy_10#853）
M-05 pin: payload module `Kepler.LP.M05.T133300464353t0000` (packed .dat bound certificate). -/
theorem lpT133300464353t0000 : LpTerminalCertifiedPinned "133300464353_t0000" :=
  ⟨Kepler.LP.M05.T133300464353t0000.pin⟩

/-- `182052922575_t0000`（easy_10#854）
M-05 pin: payload module `Kepler.LP.M05.T182052922575t0000` (packed .dat bound certificate). -/
theorem lpT182052922575t0000 : LpTerminalCertifiedPinned "182052922575_t0000" :=
  ⟨Kepler.LP.M05.T182052922575t0000.pin⟩

/-- `184516423080_t0000`（easy_10#855）
M-05 pin: payload module `Kepler.LP.M05.T184516423080t0000` (packed .dat bound certificate). -/
theorem lpT184516423080t0000 : LpTerminalCertifiedPinned "184516423080_t0000" :=
  ⟨Kepler.LP.M05.T184516423080t0000.pin⟩

/-- `120374029374_t0000`（easy_10#856）
M-05 pin: payload module `Kepler.LP.M05.T120374029374t0000` (packed .dat bound certificate). -/
theorem lpT120374029374t0000 : LpTerminalCertifiedPinned "120374029374_t0000" :=
  ⟨Kepler.LP.M05.T120374029374t0000.pin⟩

/-- `19033141042_t0000`（easy_10#857）
M-05 pin: payload module `Kepler.LP.M05.T19033141042t0000` (packed .dat bound certificate). -/
theorem lpT19033141042t0000 : LpTerminalCertifiedPinned "19033141042_t0000" :=
  ⟨Kepler.LP.M05.T19033141042t0000.pin⟩

/-- `36068344399_t0000`（easy_10#858）
M-05 pin: payload module `Kepler.LP.M05.T36068344399t0000` (packed .dat bound certificate). -/
theorem lpT36068344399t0000 : LpTerminalCertifiedPinned "36068344399_t0000" :=
  ⟨Kepler.LP.M05.T36068344399t0000.pin⟩

/-- `3560422931_t0000`（easy_10#859）
M-05 pin: payload module `Kepler.LP.M05.T3560422931t0000` (packed .dat bound certificate). -/
theorem lpT3560422931t0000 : LpTerminalCertifiedPinned "3560422931_t0000" :=
  ⟨Kepler.LP.M05.T3560422931t0000.pin⟩

/-- `191670236865_t0000`（easy_10#860）
M-05 pin: payload module `Kepler.LP.M05.T191670236865t0000` (packed .dat bound certificate). -/
theorem lpT191670236865t0000 : LpTerminalCertifiedPinned "191670236865_t0000" :=
  ⟨Kepler.LP.M05.T191670236865t0000.pin⟩

/-- `45524011141_t0000`（easy_10#861）
M-05 pin: payload module `Kepler.LP.M05.T45524011141t0000` (packed .dat bound certificate). -/
theorem lpT45524011141t0000 : LpTerminalCertifiedPinned "45524011141_t0000" :=
  ⟨Kepler.LP.M05.T45524011141t0000.pin⟩

/-- `40522365955_t0000`（easy_10#862）
M-05 pin: payload module `Kepler.LP.M05.T40522365955t0000` (packed .dat bound certificate). -/
theorem lpT40522365955t0000 : LpTerminalCertifiedPinned "40522365955_t0000" :=
  ⟨Kepler.LP.M05.T40522365955t0000.pin⟩

/-- `36160966243_t0000`（easy_10#863）
M-05 pin: payload module `Kepler.LP.M05.T36160966243t0000` (packed .dat bound certificate). -/
theorem lpT36160966243t0000 : LpTerminalCertifiedPinned "36160966243_t0000" :=
  ⟨Kepler.LP.M05.T36160966243t0000.pin⟩

/-- `173123417671_t0000`（easy_10#864）
M-05 pin: payload module `Kepler.LP.M05.T173123417671t0000` (packed .dat bound certificate). -/
theorem lpT173123417671t0000 : LpTerminalCertifiedPinned "173123417671_t0000" :=
  ⟨Kepler.LP.M05.T173123417671t0000.pin⟩

/-- `236411637887_t0000`（easy_10#865）
M-05 pin: payload module `Kepler.LP.M05.T236411637887t0000` (packed .dat bound certificate). -/
theorem lpT236411637887t0000 : LpTerminalCertifiedPinned "236411637887_t0000" :=
  ⟨Kepler.LP.M05.T236411637887t0000.pin⟩

/-- `25491255305_t0000`（easy_10#866）
M-05 pin: payload module `Kepler.LP.M05.T25491255305t0000` (packed .dat bound certificate). -/
theorem lpT25491255305t0000 : LpTerminalCertifiedPinned "25491255305_t0000" :=
  ⟨Kepler.LP.M05.T25491255305t0000.pin⟩

/-- `43211262700_t0000`（easy_10#867）
M-05 pin: payload module `Kepler.LP.M05.T43211262700t0000` (packed .dat bound certificate). -/
theorem lpT43211262700t0000 : LpTerminalCertifiedPinned "43211262700_t0000" :=
  ⟨Kepler.LP.M05.T43211262700t0000.pin⟩

/-- `246313113945_t0000`（easy_10#868）
M-05 pin: payload module `Kepler.LP.M05.T246313113945t0000` (packed .dat bound certificate). -/
theorem lpT246313113945t0000 : LpTerminalCertifiedPinned "246313113945_t0000" :=
  ⟨Kepler.LP.M05.T246313113945t0000.pin⟩

/-- `53843952663_t0000`（easy_10#869）
M-05 pin: payload module `Kepler.LP.M05.T53843952663t0000` (packed .dat bound certificate). -/
theorem lpT53843952663t0000 : LpTerminalCertifiedPinned "53843952663_t0000" :=
  ⟨Kepler.LP.M05.T53843952663t0000.pin⟩

/-- `28910756578_t0000`（easy_10#870）
M-05 pin: payload module `Kepler.LP.M05.T28910756578t0000` (packed .dat bound certificate). -/
theorem lpT28910756578t0000 : LpTerminalCertifiedPinned "28910756578_t0000" :=
  ⟨Kepler.LP.M05.T28910756578t0000.pin⟩

/-- `3549618129_t0000`（easy_10#871）
M-05 pin: payload module `Kepler.LP.M05.T3549618129t0000` (packed .dat bound certificate). -/
theorem lpT3549618129t0000 : LpTerminalCertifiedPinned "3549618129_t0000" :=
  ⟨Kepler.LP.M05.T3549618129t0000.pin⟩

/-- `163315311720_t0000`（easy_10#872）
M-05 pin: payload module `Kepler.LP.M05.T163315311720t0000` (packed .dat bound certificate). -/
theorem lpT163315311720t0000 : LpTerminalCertifiedPinned "163315311720_t0000" :=
  ⟨Kepler.LP.M05.T163315311720t0000.pin⟩

/-- `112410008566_t0000`（easy_10#873）
M-05 pin: payload module `Kepler.LP.M05.T112410008566t0000` (packed .dat bound certificate). -/
theorem lpT112410008566t0000 : LpTerminalCertifiedPinned "112410008566_t0000" :=
  ⟨Kepler.LP.M05.T112410008566t0000.pin⟩

/-- `91483363587_t0000`（easy_10#874）
M-05 pin: payload module `Kepler.LP.M05.T91483363587t0000` (packed .dat bound certificate). -/
theorem lpT91483363587t0000 : LpTerminalCertifiedPinned "91483363587_t0000" :=
  ⟨Kepler.LP.M05.T91483363587t0000.pin⟩

/-- `76599131831_t0000`（easy_10#875）
M-05 pin: payload module `Kepler.LP.M05.T76599131831t0000` (packed .dat bound certificate). -/
theorem lpT76599131831t0000 : LpTerminalCertifiedPinned "76599131831_t0000" :=
  ⟨Kepler.LP.M05.T76599131831t0000.pin⟩

/-- `78048542374_t0000`（easy_10#876）
M-05 pin: payload module `Kepler.LP.M05.T78048542374t0000` (packed .dat bound certificate). -/
theorem lpT78048542374t0000 : LpTerminalCertifiedPinned "78048542374_t0000" :=
  ⟨Kepler.LP.M05.T78048542374t0000.pin⟩

/-- `37774021287_t0000`（easy_10#877）
M-05 pin: payload module `Kepler.LP.M05.T37774021287t0000` (packed .dat bound certificate). -/
theorem lpT37774021287t0000 : LpTerminalCertifiedPinned "37774021287_t0000" :=
  ⟨Kepler.LP.M05.T37774021287t0000.pin⟩

/-- `97268911307_t0000`（easy_10#878）
M-05 pin: payload module `Kepler.LP.M05.T97268911307t0000` (packed .dat bound certificate). -/
theorem lpT97268911307t0000 : LpTerminalCertifiedPinned "97268911307_t0000" :=
  ⟨Kepler.LP.M05.T97268911307t0000.pin⟩

/-- `163476251142_t0000`（easy_10#879）
M-05 pin: payload module `Kepler.LP.M05.T163476251142t0000` (packed .dat bound certificate). -/
theorem lpT163476251142t0000 : LpTerminalCertifiedPinned "163476251142_t0000" :=
  ⟨Kepler.LP.M05.T163476251142t0000.pin⟩

/-- `98021464839_t0000`（easy_10#880）
M-05 pin: payload module `Kepler.LP.M05.T98021464839t0000` (packed .dat bound certificate). -/
theorem lpT98021464839t0000 : LpTerminalCertifiedPinned "98021464839_t0000" :=
  ⟨Kepler.LP.M05.T98021464839t0000.pin⟩

/-- `194351457411_t0000`（easy_10#881）
M-05 pin: payload module `Kepler.LP.M05.T194351457411t0000` (packed .dat bound certificate). -/
theorem lpT194351457411t0000 : LpTerminalCertifiedPinned "194351457411_t0000" :=
  ⟨Kepler.LP.M05.T194351457411t0000.pin⟩

/-- `139920914578_t0000`（easy_10#882）
M-05 pin: payload module `Kepler.LP.M05.T139920914578t0000` (packed .dat bound certificate). -/
theorem lpT139920914578t0000 : LpTerminalCertifiedPinned "139920914578_t0000" :=
  ⟨Kepler.LP.M05.T139920914578t0000.pin⟩

/-- `135225797254_t0000`（easy_10#883）
M-05 pin: payload module `Kepler.LP.M05.T135225797254t0000` (packed .dat bound certificate). -/
theorem lpT135225797254t0000 : LpTerminalCertifiedPinned "135225797254_t0000" :=
  ⟨Kepler.LP.M05.T135225797254t0000.pin⟩

/-- `120188028607_t0000`（easy_10#885）
M-05 pin: payload module `Kepler.LP.M05.T120188028607t0000` (packed .dat bound certificate). -/
theorem lpT120188028607t0000 : LpTerminalCertifiedPinned "120188028607_t0000" :=
  ⟨Kepler.LP.M05.T120188028607t0000.pin⟩

/-- `5798297165_t0000`（easy_10#886）
M-05 pin: payload module `Kepler.LP.M05.T5798297165t0000` (packed .dat bound certificate). -/
theorem lpT5798297165t0000 : LpTerminalCertifiedPinned "5798297165_t0000" :=
  ⟨Kepler.LP.M05.T5798297165t0000.pin⟩

/-- `85753837431_t0000`（easy_11#0）
M-05 pin: payload module `Kepler.LP.M05.T85753837431t0000` (packed .dat bound certificate). -/
theorem lpT85753837431t0000 : LpTerminalCertifiedPinned "85753837431_t0000" :=
  ⟨Kepler.LP.M05.T85753837431t0000.pin⟩

/-- `143645985987_t0000`（easy_11#1）
M-05 pin: payload module `Kepler.LP.M05.T143645985987t0000` (packed .dat bound certificate). -/
theorem lpT143645985987t0000 : LpTerminalCertifiedPinned "143645985987_t0000" :=
  ⟨Kepler.LP.M05.T143645985987t0000.pin⟩

/-- `144880802924_t0000`（easy_11#2）
M-05 pin: payload module `Kepler.LP.M05.T144880802924t0000` (packed .dat bound certificate). -/
theorem lpT144880802924t0000 : LpTerminalCertifiedPinned "144880802924_t0000" :=
  ⟨Kepler.LP.M05.T144880802924t0000.pin⟩

/-- `119398015945_t0000`（easy_11#3）
M-05 pin: payload module `Kepler.LP.M05.T119398015945t0000` (packed .dat bound certificate). -/
theorem lpT119398015945t0000 : LpTerminalCertifiedPinned "119398015945_t0000" :=
  ⟨Kepler.LP.M05.T119398015945t0000.pin⟩

/-- `53554297096_t0000`（easy_11#4）
M-05 pin: payload module `Kepler.LP.M05.T53554297096t0000` (packed .dat bound certificate). -/
theorem lpT53554297096t0000 : LpTerminalCertifiedPinned "53554297096_t0000" :=
  ⟨Kepler.LP.M05.T53554297096t0000.pin⟩

/-- `122978745325_t0000`（easy_11#5）
M-05 pin: payload module `Kepler.LP.M05.T122978745325t0000` (packed .dat bound certificate). -/
theorem lpT122978745325t0000 : LpTerminalCertifiedPinned "122978745325_t0000" :=
  ⟨Kepler.LP.M05.T122978745325t0000.pin⟩

/-- `39010490856_t0000`（easy_11#6）
M-05 pin: payload module `Kepler.LP.M05.T39010490856t0000` (packed .dat bound certificate). -/
theorem lpT39010490856t0000 : LpTerminalCertifiedPinned "39010490856_t0000" :=
  ⟨Kepler.LP.M05.T39010490856t0000.pin⟩

/-- `127396306928_t0000`（easy_11#7）
M-05 pin: payload module `Kepler.LP.M05.T127396306928t0000` (packed .dat bound certificate). -/
theorem lpT127396306928t0000 : LpTerminalCertifiedPinned "127396306928_t0000" :=
  ⟨Kepler.LP.M05.T127396306928t0000.pin⟩

theorem lpAllRoot04Pinned : AllLpTerminalCertifiedPinned lpRootIds04 := by
  intro id hid
  simp only [lpRootIds04, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT182852089234t0000
  rcases hid with rfl | hid
  · exact lpT55948427294t0000
  rcases hid with rfl | hid
  · exact lpT101862832298t0000
  rcases hid with rfl | hid
  · exact lpT51393257080t0000
  rcases hid with rfl | hid
  · exact lpT234665009565t0000
  rcases hid with rfl | hid
  · exact lpT210292752174t0000
  rcases hid with rfl | hid
  · exact lpT159533013101t0000
  rcases hid with rfl | hid
  · exact lpT227957511973t0000
  rcases hid with rfl | hid
  · exact lpT191353399344t0000
  rcases hid with rfl | hid
  · exact lpT41649032037t0000
  rcases hid with rfl | hid
  · exact lpT185450271146t0000
  rcases hid with rfl | hid
  · exact lpT122247874296t0000
  rcases hid with rfl | hid
  · exact lpT188581520202t0000
  rcases hid with rfl | hid
  · exact lpT83333088639t0000
  rcases hid with rfl | hid
  · exact lpT14525281452t0000
  rcases hid with rfl | hid
  · exact lpT14609761901t0000
  rcases hid with rfl | hid
  · exact lpT177792393056t0000
  rcases hid with rfl | hid
  · exact lpT159754326148t0000
  rcases hid with rfl | hid
  · exact lpT67092353194t0000
  rcases hid with rfl | hid
  · exact lpT130240647861t0000
  rcases hid with rfl | hid
  · exact lpT75206192161t0000
  rcases hid with rfl | hid
  · exact lpT181664449252t0000
  rcases hid with rfl | hid
  · exact lpT118628003885t0000
  rcases hid with rfl | hid
  · exact lpT156427700223t0000
  rcases hid with rfl | hid
  · exact lpT251066694243t0000
  rcases hid with rfl | hid
  · exact lpT189011226983t0000
  rcases hid with rfl | hid
  · exact lpT33826060181t0000
  rcases hid with rfl | hid
  · exact lpT246494619112t0000
  rcases hid with rfl | hid
  · exact lpT140863851704t0000
  rcases hid with rfl | hid
  · exact lpT118530173669t0000
  rcases hid with rfl | hid
  · exact lpT18079618391t0000
  rcases hid with rfl | hid
  · exact lpT134936507446t0000
  rcases hid with rfl | hid
  · exact lpT29984174923t0000
  rcases hid with rfl | hid
  · exact lpT213289338888t0000
  rcases hid with rfl | hid
  · exact lpT34310468576t0000
  rcases hid with rfl | hid
  · exact lpT38958659835t0000
  rcases hid with rfl | hid
  · exact lpT12552780606t0000
  rcases hid with rfl | hid
  · exact lpT133220256740t0000
  rcases hid with rfl | hid
  · exact lpT73585034526t0000
  rcases hid with rfl | hid
  · exact lpT245295542383t0000
  rcases hid with rfl | hid
  · exact lpT56726596249t0000
  rcases hid with rfl | hid
  · exact lpT230653392114t0000
  rcases hid with rfl | hid
  · exact lpT53020352455t0000
  rcases hid with rfl | hid
  · exact lpT91246701517t0000
  rcases hid with rfl | hid
  · exact lpT197706916795t0000
  rcases hid with rfl | hid
  · exact lpT15908390883t0000
  rcases hid with rfl | hid
  · exact lpT132400593380t0000
  rcases hid with rfl | hid
  · exact lpT111779227586t0000
  rcases hid with rfl | hid
  · exact lpT173363489805t0000
  rcases hid with rfl | hid
  · exact lpT225628992542t0000
  rcases hid with rfl | hid
  · exact lpT48262562481t0000
  rcases hid with rfl | hid
  · exact lpT120500986273t0000
  rcases hid with rfl | hid
  · exact lpT137623989926t0000
  rcases hid with rfl | hid
  · exact lpT150424375382t0000
  rcases hid with rfl | hid
  · exact lpT232475643377t0000
  rcases hid with rfl | hid
  · exact lpT245933382773t0000
  rcases hid with rfl | hid
  · exact lpT177503883042t0000
  rcases hid with rfl | hid
  · exact lpT17670627826t0000
  rcases hid with rfl | hid
  · exact lpT24509730470t0000
  rcases hid with rfl | hid
  · exact lpT203877690335t0000
  rcases hid with rfl | hid
  · exact lpT220517787771t0000
  rcases hid with rfl | hid
  · exact lpT92662682482t0000
  rcases hid with rfl | hid
  · exact lpT189538554339t0000
  rcases hid with rfl | hid
  · exact lpT179686448601t0000
  rcases hid with rfl | hid
  · exact lpT218709906509t0000
  rcases hid with rfl | hid
  · exact lpT99646235748t0000
  rcases hid with rfl | hid
  · exact lpT19154434470t0000
  rcases hid with rfl | hid
  · exact lpT73283638791t0000
  rcases hid with rfl | hid
  · exact lpT162623197928t0000
  rcases hid with rfl | hid
  · exact lpT221406350886t0000
  rcases hid with rfl | hid
  · exact lpT144147883416t0000
  rcases hid with rfl | hid
  · exact lpT18330369879t0000
  rcases hid with rfl | hid
  · exact lpT133719657048t0000
  rcases hid with rfl | hid
  · exact lpT241958705227t0000
  rcases hid with rfl | hid
  · exact lpT129716797475t0000
  rcases hid with rfl | hid
  · exact lpT114088822019t0000
  rcases hid with rfl | hid
  · exact lpT74437599445t0000
  rcases hid with rfl | hid
  · exact lpT198249033546t0000
  rcases hid with rfl | hid
  · exact lpT236053388635t0000
  rcases hid with rfl | hid
  · exact lpT102718751195t0000
  rcases hid with rfl | hid
  · exact lpT239100472756t0000
  rcases hid with rfl | hid
  · exact lpT118045088930t0000
  rcases hid with rfl | hid
  · exact lpT95741217679t0000
  rcases hid with rfl | hid
  · exact lpT246114285368t0000
  rcases hid with rfl | hid
  · exact lpT713664294t0000
  rcases hid with rfl | hid
  · exact lpT228687587715t0000
  rcases hid with rfl | hid
  · exact lpT29957853213t0000
  rcases hid with rfl | hid
  · exact lpT67504998698t0000
  rcases hid with rfl | hid
  · exact lpT54909434530t0000
  rcases hid with rfl | hid
  · exact lpT6294477414t0000
  rcases hid with rfl | hid
  · exact lpT53131304432t0000
  rcases hid with rfl | hid
  · exact lpT236799977069t0000
  rcases hid with rfl | hid
  · exact lpT215741091291t0000
  rcases hid with rfl | hid
  · exact lpT57425191946t0000
  rcases hid with rfl | hid
  · exact lpT46305455742t0000
  rcases hid with rfl | hid
  · exact lpT50851036325t0000
  rcases hid with rfl | hid
  · exact lpT242932659204t0000
  rcases hid with rfl | hid
  · exact lpT223639537412t0000
  rcases hid with rfl | hid
  · exact lpT21599693776t0000
  rcases hid with rfl | hid
  · exact lpT244258466436t0000
  rcases hid with rfl | hid
  · exact lpT190869709487t0000
  rcases hid with rfl | hid
  · exact lpT7360998046t0000
  rcases hid with rfl | hid
  · exact lpT124087528134t0000
  rcases hid with rfl | hid
  · exact lpT122289247379t0000
  rcases hid with rfl | hid
  · exact lpT174249970718t0000
  rcases hid with rfl | hid
  · exact lpT66263080244t0000
  rcases hid with rfl | hid
  · exact lpT234012213962t0000
  rcases hid with rfl | hid
  · exact lpT12789497982t0000
  rcases hid with rfl | hid
  · exact lpT31507141346t0000
  rcases hid with rfl | hid
  · exact lpT97083257912t0000
  rcases hid with rfl | hid
  · exact lpT116738723780t0000
  rcases hid with rfl | hid
  · exact lpT158138463383t0000
  rcases hid with rfl | hid
  · exact lpT110624210111t0000
  rcases hid with rfl | hid
  · exact lpT156285968506t0000
  rcases hid with rfl | hid
  · exact lpT148918249786t0000
  rcases hid with rfl | hid
  · exact lpT213899292551t0000
  rcases hid with rfl | hid
  · exact lpT237805431909t0000
  rcases hid with rfl | hid
  · exact lpT218584946048t0000
  rcases hid with rfl | hid
  · exact lpT90901078662t0000
  rcases hid with rfl | hid
  · exact lpT32613438457t0000
  rcases hid with rfl | hid
  · exact lpT233265009087t0000
  rcases hid with rfl | hid
  · exact lpT184205236635t0000
  rcases hid with rfl | hid
  · exact lpT214949560905t0000
  rcases hid with rfl | hid
  · exact lpT135706542583t0000
  rcases hid with rfl | hid
  · exact lpT180038723151t0000
  rcases hid with rfl | hid
  · exact lpT92498627758t0000
  rcases hid with rfl | hid
  · exact lpT165576185793t0000
  rcases hid with rfl | hid
  · exact lpT34992537610t0000
  rcases hid with rfl | hid
  · exact lpT220755303262t0000
  rcases hid with rfl | hid
  · exact lpT22157587387t0000
  rcases hid with rfl | hid
  · exact lpT113198842545t0000
  rcases hid with rfl | hid
  · exact lpT179836788161t0000
  rcases hid with rfl | hid
  · exact lpT172938422550t0000
  rcases hid with rfl | hid
  · exact lpT53874245610t0000
  rcases hid with rfl | hid
  · exact lpT177244399991t0000
  rcases hid with rfl | hid
  · exact lpT35561630299t0000
  rcases hid with rfl | hid
  · exact lpT245367622032t0000
  rcases hid with rfl | hid
  · exact lpT32691789729t0000
  rcases hid with rfl | hid
  · exact lpT57807669329t0000
  rcases hid with rfl | hid
  · exact lpT86416356408t0000
  rcases hid with rfl | hid
  · exact lpT176199307353t0000
  rcases hid with rfl | hid
  · exact lpT95246357021t0000
  rcases hid with rfl | hid
  · exact lpT43748391731t0000
  rcases hid with rfl | hid
  · exact lpT250300442698t0000
  rcases hid with rfl | hid
  · exact lpT46253897507t0000
  rcases hid with rfl | hid
  · exact lpT113628587428t0000
  rcases hid with rfl | hid
  · exact lpT54400446524t0000
  rcases hid with rfl | hid
  · exact lpT117711567526t0000
  rcases hid with rfl | hid
  · exact lpT105304743342t0000
  rcases hid with rfl | hid
  · exact lpT39058015539t0000
  rcases hid with rfl | hid
  · exact lpT30000783457t0000
  rcases hid with rfl | hid
  · exact lpT7888587057t0000
  rcases hid with rfl | hid
  · exact lpT109755482655t0000
  rcases hid with rfl | hid
  · exact lpT123865939584t0000
  rcases hid with rfl | hid
  · exact lpT177231312238t0000
  rcases hid with rfl | hid
  · exact lpT140648392312t0000
  rcases hid with rfl | hid
  · exact lpT201585815867t0000
  rcases hid with rfl | hid
  · exact lpT109781603286t0000
  rcases hid with rfl | hid
  · exact lpT105312918199t0000
  rcases hid with rfl | hid
  · exact lpT69534513371t0000
  rcases hid with rfl | hid
  · exact lpT194527747678t0000
  rcases hid with rfl | hid
  · exact lpT159562505488t0000
  rcases hid with rfl | hid
  · exact lpT121794496370t0000
  rcases hid with rfl | hid
  · exact lpT11288837335t0000
  rcases hid with rfl | hid
  · exact lpT111494762820t0000
  rcases hid with rfl | hid
  · exact lpT107700682759t0000
  rcases hid with rfl | hid
  · exact lpT150867280672t0000
  rcases hid with rfl | hid
  · exact lpT223792692884t0000
  rcases hid with rfl | hid
  · exact lpT225929031094t0000
  rcases hid with rfl | hid
  · exact lpT34432838246t0000
  rcases hid with rfl | hid
  · exact lpT42892541240t0000
  rcases hid with rfl | hid
  · exact lpT143177216103t0000
  rcases hid with rfl | hid
  · exact lpT9139839564t0000
  rcases hid with rfl | hid
  · exact lpT181101155521t0000
  rcases hid with rfl | hid
  · exact lpT20492654204t0000
  rcases hid with rfl | hid
  · exact lpT193670481869t0000
  rcases hid with rfl | hid
  · exact lpT199527719657t0000
  rcases hid with rfl | hid
  · exact lpT75123404670t0000
  rcases hid with rfl | hid
  · exact lpT138503709875t0000
  rcases hid with rfl | hid
  · exact lpT85883964325t0000
  rcases hid with rfl | hid
  · exact lpT160945651948t0000
  rcases hid with rfl | hid
  · exact lpT56807763059t0000
  rcases hid with rfl | hid
  · exact lpT5243025629t0000
  rcases hid with rfl | hid
  · exact lpT103485174139t0000
  rcases hid with rfl | hid
  · exact lpT49510831856t0000
  rcases hid with rfl | hid
  · exact lpT161268171254t0000
  rcases hid with rfl | hid
  · exact lpT23512851510t0000
  rcases hid with rfl | hid
  · exact lpT112997434253t0000
  rcases hid with rfl | hid
  · exact lpT225551162554t0000
  rcases hid with rfl | hid
  · exact lpT248656798907t0000
  rcases hid with rfl | hid
  · exact lpT26071080311t0000
  rcases hid with rfl | hid
  · exact lpT101331485031t0000
  rcases hid with rfl | hid
  · exact lpT246259707460t0000
  rcases hid with rfl | hid
  · exact lpT189208657540t0000
  rcases hid with rfl | hid
  · exact lpT74384638071t0000
  rcases hid with rfl | hid
  · exact lpT134374892629t0000
  rcases hid with rfl | hid
  · exact lpT242795166891t0000
  rcases hid with rfl | hid
  · exact lpT167851467183t0000
  rcases hid with rfl | hid
  · exact lpT249637785592t0000
  rcases hid with rfl | hid
  · exact lpT217634728944t0000
  rcases hid with rfl | hid
  · exact lpT49787498904t0000
  rcases hid with rfl | hid
  · exact lpT171539080396t0000
  rcases hid with rfl | hid
  · exact lpT96995909687t0000
  rcases hid with rfl | hid
  · exact lpT224307532836t0000
  rcases hid with rfl | hid
  · exact lpT37255511098t0000
  rcases hid with rfl | hid
  · exact lpT87848738978t0000
  rcases hid with rfl | hid
  · exact lpT173442691967t0000
  rcases hid with rfl | hid
  · exact lpT64059362405t0000
  rcases hid with rfl | hid
  · exact lpT186409093610t0000
  rcases hid with rfl | hid
  · exact lpT133300464353t0000
  rcases hid with rfl | hid
  · exact lpT182052922575t0000
  rcases hid with rfl | hid
  · exact lpT184516423080t0000
  rcases hid with rfl | hid
  · exact lpT120374029374t0000
  rcases hid with rfl | hid
  · exact lpT19033141042t0000
  rcases hid with rfl | hid
  · exact lpT36068344399t0000
  rcases hid with rfl | hid
  · exact lpT3560422931t0000
  rcases hid with rfl | hid
  · exact lpT191670236865t0000
  rcases hid with rfl | hid
  · exact lpT45524011141t0000
  rcases hid with rfl | hid
  · exact lpT40522365955t0000
  rcases hid with rfl | hid
  · exact lpT36160966243t0000
  rcases hid with rfl | hid
  · exact lpT173123417671t0000
  rcases hid with rfl | hid
  · exact lpT236411637887t0000
  rcases hid with rfl | hid
  · exact lpT25491255305t0000
  rcases hid with rfl | hid
  · exact lpT43211262700t0000
  rcases hid with rfl | hid
  · exact lpT246313113945t0000
  rcases hid with rfl | hid
  · exact lpT53843952663t0000
  rcases hid with rfl | hid
  · exact lpT28910756578t0000
  rcases hid with rfl | hid
  · exact lpT3549618129t0000
  rcases hid with rfl | hid
  · exact lpT163315311720t0000
  rcases hid with rfl | hid
  · exact lpT112410008566t0000
  rcases hid with rfl | hid
  · exact lpT91483363587t0000
  rcases hid with rfl | hid
  · exact lpT76599131831t0000
  rcases hid with rfl | hid
  · exact lpT78048542374t0000
  rcases hid with rfl | hid
  · exact lpT37774021287t0000
  rcases hid with rfl | hid
  · exact lpT97268911307t0000
  rcases hid with rfl | hid
  · exact lpT163476251142t0000
  rcases hid with rfl | hid
  · exact lpT98021464839t0000
  rcases hid with rfl | hid
  · exact lpT194351457411t0000
  rcases hid with rfl | hid
  · exact lpT139920914578t0000
  rcases hid with rfl | hid
  · exact lpT135225797254t0000
  rcases hid with rfl | hid
  · exact lpT120188028607t0000
  rcases hid with rfl | hid
  · exact lpT5798297165t0000
  rcases hid with rfl | hid
  · exact lpT85753837431t0000
  rcases hid with rfl | hid
  · exact lpT143645985987t0000
  rcases hid with rfl | hid
  · exact lpT144880802924t0000
  rcases hid with rfl | hid
  · exact lpT119398015945t0000
  rcases hid with rfl | hid
  · exact lpT53554297096t0000
  rcases hid with rfl | hid
  · exact lpT122978745325t0000
  rcases hid with rfl | hid
  · exact lpT39010490856t0000
  rcases hid with rfl | hnil
  · exact lpT127396306928t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot04 : AllLpTerminalCertified lpRootIds04 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot04Pinned

end Kepler.Text.LP
