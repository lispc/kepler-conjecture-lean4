/-
  Kepler/Text/LP/LPLeafRoot70 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T117407934493t0000
import Kepler.LP.M05.T130124008190t0000
import Kepler.LP.M05.T205693906946t0000
import Kepler.LP.M05.T8665087956t0000
import Kepler.LP.M05.T2930947678t0000
import Kepler.LP.M05.T190147329499t0000
import Kepler.LP.M05.T66221080760t0000
import Kepler.LP.M05.T21079347233t0000
import Kepler.LP.M05.T196027126326t0000
import Kepler.LP.M05.T155624034862t0000
import Kepler.LP.M05.T135273618566t0000
import Kepler.LP.M05.T67797470390t0000
import Kepler.LP.M05.T141899965720t0000
import Kepler.LP.M05.T2598773409t0000
import Kepler.LP.M05.T133667429289t0000
import Kepler.LP.M05.T21260119589t0000
import Kepler.LP.M05.T135366299198t0000
import Kepler.LP.M05.T40491347161t0000
import Kepler.LP.M05.T21408041967t0000
import Kepler.LP.M05.T47581394796t0000
import Kepler.LP.M05.T205883728516t0000
import Kepler.LP.M05.T215708768460t0000
import Kepler.LP.M05.T11969109328t0000
import Kepler.LP.M05.T6364034414t0000
import Kepler.LP.M05.T144706756672t0000
import Kepler.LP.M05.T71570774252t0000
import Kepler.LP.M05.T20372039597t0000
import Kepler.LP.M05.T16398719772t0000
import Kepler.LP.M05.T114199860466t0000
import Kepler.LP.M05.T232452959384t0000
import Kepler.LP.M05.T155273910543t0000
import Kepler.LP.M05.T57285843940t0000
import Kepler.LP.M05.T126591600902t0000
import Kepler.LP.M05.T52717714541t0000
import Kepler.LP.M05.T231039930118t0000
import Kepler.LP.M05.T70460770274t0000
import Kepler.LP.M05.T1706341459t0000
import Kepler.LP.M05.T26097482033t0000
import Kepler.LP.M05.T113836607122t0000
import Kepler.LP.M05.T65720180894t0000
import Kepler.LP.M05.T180905726396t0000
import Kepler.LP.M05.T140808284214t0000
import Kepler.LP.M05.T39379985680t0000
import Kepler.LP.M05.T82795189678t0000
import Kepler.LP.M05.T233054550792t0000
import Kepler.LP.M05.T15832980448t0000
import Kepler.LP.M05.T55814514317t0000
import Kepler.LP.M05.T110273927983t0000
import Kepler.LP.M05.T189984581259t0000
import Kepler.LP.M05.T57355155504t0000
import Kepler.LP.M05.T60897507524t0000
import Kepler.LP.M05.T76291740956t0000
import Kepler.LP.M05.T251641416148t0000
import Kepler.LP.M05.T89259258831t0000
import Kepler.LP.M05.T95358439952t0000
import Kepler.LP.M05.T67110670563t0000
import Kepler.LP.M05.T228069793081t0000
import Kepler.LP.M05.T97015674125t0000
import Kepler.LP.M05.T214999854571t0000
import Kepler.LP.M05.T68977953199t0000
import Kepler.LP.M05.T197817190933t0000
import Kepler.LP.M05.T125380998713t0000
import Kepler.LP.M05.T180662899801t0000
import Kepler.LP.M05.T101335106872t0000
import Kepler.LP.M05.T148856025101t0000
import Kepler.LP.M05.T222890133932t0000
import Kepler.LP.M05.T240320726525t0000
import Kepler.LP.M05.T151049576563t0000
import Kepler.LP.M05.T77853319564t0000
import Kepler.LP.M05.T169361579891t0000
import Kepler.LP.M05.T143309498500t0000
import Kepler.LP.M05.T38682742847t0000
import Kepler.LP.M05.T121526552328t0000
import Kepler.LP.M05.T241755453345t0000
import Kepler.LP.M05.T64740858419t0000
import Kepler.LP.M05.T232504183961t0000
import Kepler.LP.M05.T8661059735t0000
import Kepler.LP.M05.T199616337304t0000
import Kepler.LP.M05.T117891847385t0000
import Kepler.LP.M05.T217931327908t0000
import Kepler.LP.M05.T210935670528t0000
import Kepler.LP.M05.T1905147450t0000
import Kepler.LP.M05.T161903215245t0000
import Kepler.LP.M05.T72308604219t0000
import Kepler.LP.M05.T64711334582t0000
import Kepler.LP.M05.T246423683562t0000
import Kepler.LP.M05.T190407582128t0000
import Kepler.LP.M05.T135391225139t0000
import Kepler.LP.M05.T241950098822t0000
import Kepler.LP.M05.T95976797533t0000
import Kepler.LP.M05.T64038398902t0000
import Kepler.LP.M05.T32319590137t0000
import Kepler.LP.M05.T175676578979t0000
import Kepler.LP.M05.T171714383668t0000
import Kepler.LP.M05.T101569760783t0000
import Kepler.LP.M05.T79474645225t0000
import Kepler.LP.M05.T140225286620t0000
import Kepler.LP.M05.T11577499706t0000
import Kepler.LP.M05.T129597772617t0000
import Kepler.LP.M05.T95931854178t0000
import Kepler.LP.M05.T212445112695t0000
import Kepler.LP.M05.T151588617987t0000
import Kepler.LP.M05.T1350996700t0000
import Kepler.LP.M05.T198297724547t0000
import Kepler.LP.M05.T47981517285t0000
import Kepler.LP.M05.T224019238765t0000
import Kepler.LP.M05.T42886207526t0000
import Kepler.LP.M05.T232248868827t0000
import Kepler.LP.M05.T230820893814t0000
import Kepler.LP.M05.T137321981021t0000
import Kepler.LP.M05.T79852118644t0000
import Kepler.LP.M05.T36106293941t0000
import Kepler.LP.M05.T221330516219t0000
import Kepler.LP.M05.T225160068068t0000
import Kepler.LP.M05.T32351145528t0000
import Kepler.LP.M05.T166490337590t0000
import Kepler.LP.M05.T110480260180t0000
import Kepler.LP.M05.T140864767024t0000
import Kepler.LP.M05.T22728119105t0000
import Kepler.LP.M05.T185535329586t0000
import Kepler.LP.M05.T221992763233t0000
import Kepler.LP.M05.T208001912775t0000
import Kepler.LP.M05.T191622075284t0000
import Kepler.LP.M05.T60281684954t0000
import Kepler.LP.M05.T51785703485t0000
import Kepler.LP.M05.T107415726471t0000
import Kepler.LP.M05.T244090116722t0000
import Kepler.LP.M05.T31565318228t0000
import Kepler.LP.M05.T116353859654t0000
import Kepler.LP.M05.T180945449613t0000
import Kepler.LP.M05.T103566096247t0000
import Kepler.LP.M05.T121950445690t0000
import Kepler.LP.M05.T13739095260t0000
import Kepler.LP.M05.T65229782882t0000
import Kepler.LP.M05.T35318917094t0000
import Kepler.LP.M05.T231629242054t0000
import Kepler.LP.M05.T231752045696t0000
import Kepler.LP.M05.T240476821449t0000
import Kepler.LP.M05.T84189561249t0000
import Kepler.LP.M05.T7286798210t0000
import Kepler.LP.M05.T158331348340t0000
import Kepler.LP.M05.T208070986762t0000
import Kepler.LP.M05.T245500226540t0000
import Kepler.LP.M05.T181799698110t0000
import Kepler.LP.M05.T247521349918t0000
import Kepler.LP.M05.T36617271990t0000
import Kepler.LP.M05.T115820210961t0000
import Kepler.LP.M05.T43430765291t0000
import Kepler.LP.M05.T71488894948t0000
import Kepler.LP.M05.T131043655418t0000
import Kepler.LP.M05.T113329855261t0000
import Kepler.LP.M05.T43552299316t0000
import Kepler.LP.M05.T4921092812t0000
import Kepler.LP.M05.T243975287754t0000
import Kepler.LP.M05.T7271538864t0000
import Kepler.LP.M05.T17399844163t0000
import Kepler.LP.M05.T12369934751t0000
import Kepler.LP.M05.T24311717145t0000
import Kepler.LP.M05.T120708159581t0000
import Kepler.LP.M05.T244043690950t0000
import Kepler.LP.M05.T14049442586t0000
import Kepler.LP.M05.T96758166077t0000
import Kepler.LP.M05.T204300706661t0000
import Kepler.LP.M05.T48871738251t0000
import Kepler.LP.M05.T166900137974t0000
import Kepler.LP.M05.T242515137607t0000
import Kepler.LP.M05.T250152414111t0000
import Kepler.LP.M05.T251395534080t0000
import Kepler.LP.M05.T35592721584t0000
import Kepler.LP.M05.T231407418327t0000
import Kepler.LP.M05.T105850075537t0000
import Kepler.LP.M05.T40872400266t0000
import Kepler.LP.M05.T95319170065t0000
import Kepler.LP.M05.T177263501483t0000
import Kepler.LP.M05.T30291054158t0000
import Kepler.LP.M05.T225629117984t0000
import Kepler.LP.M05.T61362144199t0000
import Kepler.LP.M05.T109343022185t0000
import Kepler.LP.M05.T132875986523t0000
import Kepler.LP.M05.T155845670180t0000
import Kepler.LP.M05.T170883528700t0000
import Kepler.LP.M05.T34751354645t0000
import Kepler.LP.M05.T8236631118t0000
import Kepler.LP.M05.T806282923t0000
import Kepler.LP.M05.T194947709413t0000
import Kepler.LP.M05.T116805104245t0000
import Kepler.LP.M05.T8815246860t0000
import Kepler.LP.M05.T232537233099t0000
import Kepler.LP.M05.T157635184144t0000
import Kepler.LP.M05.T129285607198t0000
import Kepler.LP.M05.T198279700822t0000
import Kepler.LP.M05.T78093226984t0000
import Kepler.LP.M05.T108614715732t0000
import Kepler.LP.M05.T78163505104t0000
import Kepler.LP.M05.T115863794644t0000
import Kepler.LP.M05.T182936483857t0000
import Kepler.LP.M05.T64909429283t0000
import Kepler.LP.M05.T179931195269t0000
import Kepler.LP.M05.T81856649590t0000
import Kepler.LP.M05.T56397131268t0000
import Kepler.LP.M05.T115632177677t0000
import Kepler.LP.M05.T8928023977t0000
import Kepler.LP.M05.T225408508575t0000
import Kepler.LP.M05.T26052467998t0000
import Kepler.LP.M05.T247922550023t0000
import Kepler.LP.M05.T66172775964t0000
import Kepler.LP.M05.T152738238533t0000
import Kepler.LP.M05.T106064849760t0000
import Kepler.LP.M05.T128466492983t0000
import Kepler.LP.M05.T29939307031t0000
import Kepler.LP.M05.T20890834136t0000
import Kepler.LP.M05.T78845552786t0000
import Kepler.LP.M05.T5447229353t0000
import Kepler.LP.M05.T72243889380t0000
import Kepler.LP.M05.T2093303545t0000
import Kepler.LP.M05.T139284263117t0000
import Kepler.LP.M05.T4553584326t0000
import Kepler.LP.M05.T198791215732t0000
import Kepler.LP.M05.T20035642306t0000
import Kepler.LP.M05.T163385542897t0000
import Kepler.LP.M05.T248702478117t0000
import Kepler.LP.M05.T193662869691t0000
import Kepler.LP.M05.T158140047819t0000
import Kepler.LP.M05.T128299139069t0000
import Kepler.LP.M05.T51445959418t0000
import Kepler.LP.M05.T161392908753t0000
import Kepler.LP.M05.T138136453510t0000
import Kepler.LP.M05.T138277784695t0000
import Kepler.LP.M05.T97815305959t0000
import Kepler.LP.M05.T150528469052t0000
import Kepler.LP.M05.T41759326410t0000
import Kepler.LP.M05.T206467709592t0000
import Kepler.LP.M05.T88464934697t0000
import Kepler.LP.M05.T174311293114t0000
import Kepler.LP.M05.T237190215218t0000
import Kepler.LP.M05.T62625301385t0000
import Kepler.LP.M05.T236975457102t0000
import Kepler.LP.M05.T113747308901t0000
import Kepler.LP.M05.T184939156257t0000
import Kepler.LP.M05.T198818869933t0000
import Kepler.LP.M05.T36848896315t0000
import Kepler.LP.M05.T7881388327t0000
import Kepler.LP.M05.T100439902257t0000
import Kepler.LP.M05.T155028261751t0000
import Kepler.LP.M05.T2338155480t0000
import Kepler.LP.M05.T45504363296t0000
import Kepler.LP.M05.T248299093795t0000
import Kepler.LP.M05.T232343918241t0000
import Kepler.LP.M05.T163597788661t0000
import Kepler.LP.M05.T79168990179t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `117407934493_t0000`（easy_8#120）
M-05 pin: payload module `Kepler.LP.M05.T117407934493t0000` (packed .dat bound certificate). -/
theorem lpT117407934493t0000 : LpTerminalCertifiedPinned "117407934493_t0000" :=
  ⟨Kepler.LP.M05.T117407934493t0000.pin⟩

/-- `130124008190_t0000`（easy_8#121）
M-05 pin: payload module `Kepler.LP.M05.T130124008190t0000` (packed .dat bound certificate). -/
theorem lpT130124008190t0000 : LpTerminalCertifiedPinned "130124008190_t0000" :=
  ⟨Kepler.LP.M05.T130124008190t0000.pin⟩

/-- `205693906946_t0000`（easy_8#122）
M-05 pin: payload module `Kepler.LP.M05.T205693906946t0000` (packed .dat bound certificate). -/
theorem lpT205693906946t0000 : LpTerminalCertifiedPinned "205693906946_t0000" :=
  ⟨Kepler.LP.M05.T205693906946t0000.pin⟩

/-- `8665087956_t0000`（easy_8#123）
M-05 pin: payload module `Kepler.LP.M05.T8665087956t0000` (packed .dat bound certificate). -/
theorem lpT8665087956t0000 : LpTerminalCertifiedPinned "8665087956_t0000" :=
  ⟨Kepler.LP.M05.T8665087956t0000.pin⟩

/-- `2930947678_t0000`（easy_8#124）
M-05 pin: payload module `Kepler.LP.M05.T2930947678t0000` (packed .dat bound certificate). -/
theorem lpT2930947678t0000 : LpTerminalCertifiedPinned "2930947678_t0000" :=
  ⟨Kepler.LP.M05.T2930947678t0000.pin⟩

/-- `190147329499_t0000`（easy_8#125）
M-05 pin: payload module `Kepler.LP.M05.T190147329499t0000` (packed .dat bound certificate). -/
theorem lpT190147329499t0000 : LpTerminalCertifiedPinned "190147329499_t0000" :=
  ⟨Kepler.LP.M05.T190147329499t0000.pin⟩

/-- `66221080760_t0000`（easy_8#126）
M-05 pin: payload module `Kepler.LP.M05.T66221080760t0000` (packed .dat bound certificate). -/
theorem lpT66221080760t0000 : LpTerminalCertifiedPinned "66221080760_t0000" :=
  ⟨Kepler.LP.M05.T66221080760t0000.pin⟩

/-- `21079347233_t0000`（easy_8#127）
M-05 pin: payload module `Kepler.LP.M05.T21079347233t0000` (packed .dat bound certificate). -/
theorem lpT21079347233t0000 : LpTerminalCertifiedPinned "21079347233_t0000" :=
  ⟨Kepler.LP.M05.T21079347233t0000.pin⟩

/-- `196027126326_t0000`（easy_8#128）
M-05 pin: payload module `Kepler.LP.M05.T196027126326t0000` (packed .dat bound certificate). -/
theorem lpT196027126326t0000 : LpTerminalCertifiedPinned "196027126326_t0000" :=
  ⟨Kepler.LP.M05.T196027126326t0000.pin⟩

/-- `155624034862_t0000`（easy_8#129）
M-05 pin: payload module `Kepler.LP.M05.T155624034862t0000` (packed .dat bound certificate). -/
theorem lpT155624034862t0000 : LpTerminalCertifiedPinned "155624034862_t0000" :=
  ⟨Kepler.LP.M05.T155624034862t0000.pin⟩

/-- `135273618566_t0000`（easy_8#130）
M-05 pin: payload module `Kepler.LP.M05.T135273618566t0000` (packed .dat bound certificate). -/
theorem lpT135273618566t0000 : LpTerminalCertifiedPinned "135273618566_t0000" :=
  ⟨Kepler.LP.M05.T135273618566t0000.pin⟩

/-- `67797470390_t0000`（easy_8#131）
M-05 pin: payload module `Kepler.LP.M05.T67797470390t0000` (packed .dat bound certificate). -/
theorem lpT67797470390t0000 : LpTerminalCertifiedPinned "67797470390_t0000" :=
  ⟨Kepler.LP.M05.T67797470390t0000.pin⟩

/-- `141899965720_t0000`（easy_8#132）
M-05 pin: payload module `Kepler.LP.M05.T141899965720t0000` (packed .dat bound certificate). -/
theorem lpT141899965720t0000 : LpTerminalCertifiedPinned "141899965720_t0000" :=
  ⟨Kepler.LP.M05.T141899965720t0000.pin⟩

/-- `2598773409_t0000`（easy_8#133）
M-05 pin: payload module `Kepler.LP.M05.T2598773409t0000` (packed .dat bound certificate). -/
theorem lpT2598773409t0000 : LpTerminalCertifiedPinned "2598773409_t0000" :=
  ⟨Kepler.LP.M05.T2598773409t0000.pin⟩

/-- `133667429289_t0000`（easy_8#134）
M-05 pin: payload module `Kepler.LP.M05.T133667429289t0000` (packed .dat bound certificate). -/
theorem lpT133667429289t0000 : LpTerminalCertifiedPinned "133667429289_t0000" :=
  ⟨Kepler.LP.M05.T133667429289t0000.pin⟩

/-- `21260119589_t0000`（easy_8#135）
M-05 pin: payload module `Kepler.LP.M05.T21260119589t0000` (packed .dat bound certificate). -/
theorem lpT21260119589t0000 : LpTerminalCertifiedPinned "21260119589_t0000" :=
  ⟨Kepler.LP.M05.T21260119589t0000.pin⟩

/-- `135366299198_t0000`（easy_8#136）
M-05 pin: payload module `Kepler.LP.M05.T135366299198t0000` (packed .dat bound certificate). -/
theorem lpT135366299198t0000 : LpTerminalCertifiedPinned "135366299198_t0000" :=
  ⟨Kepler.LP.M05.T135366299198t0000.pin⟩

/-- `40491347161_t0000`（easy_8#137）
M-05 pin: payload module `Kepler.LP.M05.T40491347161t0000` (packed .dat bound certificate). -/
theorem lpT40491347161t0000 : LpTerminalCertifiedPinned "40491347161_t0000" :=
  ⟨Kepler.LP.M05.T40491347161t0000.pin⟩

/-- `21408041967_t0000`（easy_8#138）
M-05 pin: payload module `Kepler.LP.M05.T21408041967t0000` (packed .dat bound certificate). -/
theorem lpT21408041967t0000 : LpTerminalCertifiedPinned "21408041967_t0000" :=
  ⟨Kepler.LP.M05.T21408041967t0000.pin⟩

/-- `47581394796_t0000`（easy_8#140）
M-05 pin: payload module `Kepler.LP.M05.T47581394796t0000` (packed .dat bound certificate). -/
theorem lpT47581394796t0000 : LpTerminalCertifiedPinned "47581394796_t0000" :=
  ⟨Kepler.LP.M05.T47581394796t0000.pin⟩

/-- `205883728516_t0000`（easy_8#141）
M-05 pin: payload module `Kepler.LP.M05.T205883728516t0000` (packed .dat bound certificate). -/
theorem lpT205883728516t0000 : LpTerminalCertifiedPinned "205883728516_t0000" :=
  ⟨Kepler.LP.M05.T205883728516t0000.pin⟩

/-- `215708768460_t0000`（easy_8#142）
M-05 pin: payload module `Kepler.LP.M05.T215708768460t0000` (packed .dat bound certificate). -/
theorem lpT215708768460t0000 : LpTerminalCertifiedPinned "215708768460_t0000" :=
  ⟨Kepler.LP.M05.T215708768460t0000.pin⟩

/-- `11969109328_t0000`（easy_8#143）
M-05 pin: payload module `Kepler.LP.M05.T11969109328t0000` (packed .dat bound certificate). -/
theorem lpT11969109328t0000 : LpTerminalCertifiedPinned "11969109328_t0000" :=
  ⟨Kepler.LP.M05.T11969109328t0000.pin⟩

/-- `6364034414_t0000`（easy_8#144）
M-05 pin: payload module `Kepler.LP.M05.T6364034414t0000` (packed .dat bound certificate). -/
theorem lpT6364034414t0000 : LpTerminalCertifiedPinned "6364034414_t0000" :=
  ⟨Kepler.LP.M05.T6364034414t0000.pin⟩

/-- `144706756672_t0000`（easy_8#145）
M-05 pin: payload module `Kepler.LP.M05.T144706756672t0000` (packed .dat bound certificate). -/
theorem lpT144706756672t0000 : LpTerminalCertifiedPinned "144706756672_t0000" :=
  ⟨Kepler.LP.M05.T144706756672t0000.pin⟩

/-- `71570774252_t0000`（easy_8#146）
M-05 pin: payload module `Kepler.LP.M05.T71570774252t0000` (packed .dat bound certificate). -/
theorem lpT71570774252t0000 : LpTerminalCertifiedPinned "71570774252_t0000" :=
  ⟨Kepler.LP.M05.T71570774252t0000.pin⟩

/-- `20372039597_t0000`（easy_8#147）
M-05 pin: payload module `Kepler.LP.M05.T20372039597t0000` (packed .dat bound certificate). -/
theorem lpT20372039597t0000 : LpTerminalCertifiedPinned "20372039597_t0000" :=
  ⟨Kepler.LP.M05.T20372039597t0000.pin⟩

/-- `16398719772_t0000`（easy_8#148）
M-05 pin: payload module `Kepler.LP.M05.T16398719772t0000` (packed .dat bound certificate). -/
theorem lpT16398719772t0000 : LpTerminalCertifiedPinned "16398719772_t0000" :=
  ⟨Kepler.LP.M05.T16398719772t0000.pin⟩

/-- `114199860466_t0000`（easy_8#149）
M-05 pin: payload module `Kepler.LP.M05.T114199860466t0000` (packed .dat bound certificate). -/
theorem lpT114199860466t0000 : LpTerminalCertifiedPinned "114199860466_t0000" :=
  ⟨Kepler.LP.M05.T114199860466t0000.pin⟩

/-- `232452959384_t0000`（easy_8#150）
M-05 pin: payload module `Kepler.LP.M05.T232452959384t0000` (packed .dat bound certificate). -/
theorem lpT232452959384t0000 : LpTerminalCertifiedPinned "232452959384_t0000" :=
  ⟨Kepler.LP.M05.T232452959384t0000.pin⟩

/-- `155273910543_t0000`（easy_8#151）
M-05 pin: payload module `Kepler.LP.M05.T155273910543t0000` (packed .dat bound certificate). -/
theorem lpT155273910543t0000 : LpTerminalCertifiedPinned "155273910543_t0000" :=
  ⟨Kepler.LP.M05.T155273910543t0000.pin⟩

/-- `57285843940_t0000`（easy_8#152）
M-05 pin: payload module `Kepler.LP.M05.T57285843940t0000` (packed .dat bound certificate). -/
theorem lpT57285843940t0000 : LpTerminalCertifiedPinned "57285843940_t0000" :=
  ⟨Kepler.LP.M05.T57285843940t0000.pin⟩

/-- `126591600902_t0000`（easy_8#153）
M-05 pin: payload module `Kepler.LP.M05.T126591600902t0000` (packed .dat bound certificate). -/
theorem lpT126591600902t0000 : LpTerminalCertifiedPinned "126591600902_t0000" :=
  ⟨Kepler.LP.M05.T126591600902t0000.pin⟩

/-- `52717714541_t0000`（easy_8#154）
M-05 pin: payload module `Kepler.LP.M05.T52717714541t0000` (packed .dat bound certificate). -/
theorem lpT52717714541t0000 : LpTerminalCertifiedPinned "52717714541_t0000" :=
  ⟨Kepler.LP.M05.T52717714541t0000.pin⟩

/-- `231039930118_t0000`（easy_8#155）
M-05 pin: payload module `Kepler.LP.M05.T231039930118t0000` (packed .dat bound certificate). -/
theorem lpT231039930118t0000 : LpTerminalCertifiedPinned "231039930118_t0000" :=
  ⟨Kepler.LP.M05.T231039930118t0000.pin⟩

/-- `70460770274_t0000`（easy_8#156）
M-05 pin: payload module `Kepler.LP.M05.T70460770274t0000` (packed .dat bound certificate). -/
theorem lpT70460770274t0000 : LpTerminalCertifiedPinned "70460770274_t0000" :=
  ⟨Kepler.LP.M05.T70460770274t0000.pin⟩

/-- `1706341459_t0000`（easy_8#157）
M-05 pin: payload module `Kepler.LP.M05.T1706341459t0000` (packed .dat bound certificate). -/
theorem lpT1706341459t0000 : LpTerminalCertifiedPinned "1706341459_t0000" :=
  ⟨Kepler.LP.M05.T1706341459t0000.pin⟩

/-- `26097482033_t0000`（easy_8#158）
M-05 pin: payload module `Kepler.LP.M05.T26097482033t0000` (packed .dat bound certificate). -/
theorem lpT26097482033t0000 : LpTerminalCertifiedPinned "26097482033_t0000" :=
  ⟨Kepler.LP.M05.T26097482033t0000.pin⟩

/-- `113836607122_t0000`（easy_8#159）
M-05 pin: payload module `Kepler.LP.M05.T113836607122t0000` (packed .dat bound certificate). -/
theorem lpT113836607122t0000 : LpTerminalCertifiedPinned "113836607122_t0000" :=
  ⟨Kepler.LP.M05.T113836607122t0000.pin⟩

/-- `65720180894_t0000`（easy_8#160）
M-05 pin: payload module `Kepler.LP.M05.T65720180894t0000` (packed .dat bound certificate). -/
theorem lpT65720180894t0000 : LpTerminalCertifiedPinned "65720180894_t0000" :=
  ⟨Kepler.LP.M05.T65720180894t0000.pin⟩

/-- `180905726396_t0000`（easy_8#161）
M-05 pin: payload module `Kepler.LP.M05.T180905726396t0000` (packed .dat bound certificate). -/
theorem lpT180905726396t0000 : LpTerminalCertifiedPinned "180905726396_t0000" :=
  ⟨Kepler.LP.M05.T180905726396t0000.pin⟩

/-- `140808284214_t0000`（easy_8#162）
M-05 pin: payload module `Kepler.LP.M05.T140808284214t0000` (packed .dat bound certificate). -/
theorem lpT140808284214t0000 : LpTerminalCertifiedPinned "140808284214_t0000" :=
  ⟨Kepler.LP.M05.T140808284214t0000.pin⟩

/-- `39379985680_t0000`（easy_8#163）
M-05 pin: payload module `Kepler.LP.M05.T39379985680t0000` (packed .dat bound certificate). -/
theorem lpT39379985680t0000 : LpTerminalCertifiedPinned "39379985680_t0000" :=
  ⟨Kepler.LP.M05.T39379985680t0000.pin⟩

/-- `82795189678_t0000`（easy_8#164）
M-05 pin: payload module `Kepler.LP.M05.T82795189678t0000` (packed .dat bound certificate). -/
theorem lpT82795189678t0000 : LpTerminalCertifiedPinned "82795189678_t0000" :=
  ⟨Kepler.LP.M05.T82795189678t0000.pin⟩

/-- `233054550792_t0000`（easy_8#165）
M-05 pin: payload module `Kepler.LP.M05.T233054550792t0000` (packed .dat bound certificate). -/
theorem lpT233054550792t0000 : LpTerminalCertifiedPinned "233054550792_t0000" :=
  ⟨Kepler.LP.M05.T233054550792t0000.pin⟩

/-- `15832980448_t0000`（easy_8#166）
M-05 pin: payload module `Kepler.LP.M05.T15832980448t0000` (packed .dat bound certificate). -/
theorem lpT15832980448t0000 : LpTerminalCertifiedPinned "15832980448_t0000" :=
  ⟨Kepler.LP.M05.T15832980448t0000.pin⟩

/-- `55814514317_t0000`（easy_8#167）
M-05 pin: payload module `Kepler.LP.M05.T55814514317t0000` (packed .dat bound certificate). -/
theorem lpT55814514317t0000 : LpTerminalCertifiedPinned "55814514317_t0000" :=
  ⟨Kepler.LP.M05.T55814514317t0000.pin⟩

/-- `110273927983_t0000`（easy_8#168）
M-05 pin: payload module `Kepler.LP.M05.T110273927983t0000` (packed .dat bound certificate). -/
theorem lpT110273927983t0000 : LpTerminalCertifiedPinned "110273927983_t0000" :=
  ⟨Kepler.LP.M05.T110273927983t0000.pin⟩

/-- `189984581259_t0000`（easy_8#169）
M-05 pin: payload module `Kepler.LP.M05.T189984581259t0000` (packed .dat bound certificate). -/
theorem lpT189984581259t0000 : LpTerminalCertifiedPinned "189984581259_t0000" :=
  ⟨Kepler.LP.M05.T189984581259t0000.pin⟩

/-- `57355155504_t0000`（easy_8#170）
M-05 pin: payload module `Kepler.LP.M05.T57355155504t0000` (packed .dat bound certificate). -/
theorem lpT57355155504t0000 : LpTerminalCertifiedPinned "57355155504_t0000" :=
  ⟨Kepler.LP.M05.T57355155504t0000.pin⟩

/-- `60897507524_t0000`（easy_8#171）
M-05 pin: payload module `Kepler.LP.M05.T60897507524t0000` (packed .dat bound certificate). -/
theorem lpT60897507524t0000 : LpTerminalCertifiedPinned "60897507524_t0000" :=
  ⟨Kepler.LP.M05.T60897507524t0000.pin⟩

/-- `76291740956_t0000`（easy_8#172）
M-05 pin: payload module `Kepler.LP.M05.T76291740956t0000` (packed .dat bound certificate). -/
theorem lpT76291740956t0000 : LpTerminalCertifiedPinned "76291740956_t0000" :=
  ⟨Kepler.LP.M05.T76291740956t0000.pin⟩

/-- `251641416148_t0000`（easy_8#173）
M-05 pin: payload module `Kepler.LP.M05.T251641416148t0000` (packed .dat bound certificate). -/
theorem lpT251641416148t0000 : LpTerminalCertifiedPinned "251641416148_t0000" :=
  ⟨Kepler.LP.M05.T251641416148t0000.pin⟩

/-- `89259258831_t0000`（easy_8#174）
M-05 pin: payload module `Kepler.LP.M05.T89259258831t0000` (packed .dat bound certificate). -/
theorem lpT89259258831t0000 : LpTerminalCertifiedPinned "89259258831_t0000" :=
  ⟨Kepler.LP.M05.T89259258831t0000.pin⟩

/-- `95358439952_t0000`（easy_8#175）
M-05 pin: payload module `Kepler.LP.M05.T95358439952t0000` (packed .dat bound certificate). -/
theorem lpT95358439952t0000 : LpTerminalCertifiedPinned "95358439952_t0000" :=
  ⟨Kepler.LP.M05.T95358439952t0000.pin⟩

/-- `67110670563_t0000`（easy_8#176）
M-05 pin: payload module `Kepler.LP.M05.T67110670563t0000` (packed .dat bound certificate). -/
theorem lpT67110670563t0000 : LpTerminalCertifiedPinned "67110670563_t0000" :=
  ⟨Kepler.LP.M05.T67110670563t0000.pin⟩

/-- `228069793081_t0000`（easy_8#177）
M-05 pin: payload module `Kepler.LP.M05.T228069793081t0000` (packed .dat bound certificate). -/
theorem lpT228069793081t0000 : LpTerminalCertifiedPinned "228069793081_t0000" :=
  ⟨Kepler.LP.M05.T228069793081t0000.pin⟩

/-- `97015674125_t0000`（easy_8#178）
M-05 pin: payload module `Kepler.LP.M05.T97015674125t0000` (packed .dat bound certificate). -/
theorem lpT97015674125t0000 : LpTerminalCertifiedPinned "97015674125_t0000" :=
  ⟨Kepler.LP.M05.T97015674125t0000.pin⟩

/-- `214999854571_t0000`（easy_8#179）
M-05 pin: payload module `Kepler.LP.M05.T214999854571t0000` (packed .dat bound certificate). -/
theorem lpT214999854571t0000 : LpTerminalCertifiedPinned "214999854571_t0000" :=
  ⟨Kepler.LP.M05.T214999854571t0000.pin⟩

/-- `68977953199_t0000`（easy_8#180）
M-05 pin: payload module `Kepler.LP.M05.T68977953199t0000` (packed .dat bound certificate). -/
theorem lpT68977953199t0000 : LpTerminalCertifiedPinned "68977953199_t0000" :=
  ⟨Kepler.LP.M05.T68977953199t0000.pin⟩

/-- `197817190933_t0000`（easy_8#181）
M-05 pin: payload module `Kepler.LP.M05.T197817190933t0000` (packed .dat bound certificate). -/
theorem lpT197817190933t0000 : LpTerminalCertifiedPinned "197817190933_t0000" :=
  ⟨Kepler.LP.M05.T197817190933t0000.pin⟩

/-- `125380998713_t0000`（easy_8#182）
M-05 pin: payload module `Kepler.LP.M05.T125380998713t0000` (packed .dat bound certificate). -/
theorem lpT125380998713t0000 : LpTerminalCertifiedPinned "125380998713_t0000" :=
  ⟨Kepler.LP.M05.T125380998713t0000.pin⟩

/-- `180662899801_t0000`（easy_8#183）
M-05 pin: payload module `Kepler.LP.M05.T180662899801t0000` (packed .dat bound certificate). -/
theorem lpT180662899801t0000 : LpTerminalCertifiedPinned "180662899801_t0000" :=
  ⟨Kepler.LP.M05.T180662899801t0000.pin⟩

/-- `101335106872_t0000`（easy_8#184）
M-05 pin: payload module `Kepler.LP.M05.T101335106872t0000` (packed .dat bound certificate). -/
theorem lpT101335106872t0000 : LpTerminalCertifiedPinned "101335106872_t0000" :=
  ⟨Kepler.LP.M05.T101335106872t0000.pin⟩

/-- `148856025101_t0000`（easy_8#185）
M-05 pin: payload module `Kepler.LP.M05.T148856025101t0000` (packed .dat bound certificate). -/
theorem lpT148856025101t0000 : LpTerminalCertifiedPinned "148856025101_t0000" :=
  ⟨Kepler.LP.M05.T148856025101t0000.pin⟩

/-- `222890133932_t0000`（easy_8#186）
M-05 pin: payload module `Kepler.LP.M05.T222890133932t0000` (packed .dat bound certificate). -/
theorem lpT222890133932t0000 : LpTerminalCertifiedPinned "222890133932_t0000" :=
  ⟨Kepler.LP.M05.T222890133932t0000.pin⟩

/-- `240320726525_t0000`（easy_8#187）
M-05 pin: payload module `Kepler.LP.M05.T240320726525t0000` (packed .dat bound certificate). -/
theorem lpT240320726525t0000 : LpTerminalCertifiedPinned "240320726525_t0000" :=
  ⟨Kepler.LP.M05.T240320726525t0000.pin⟩

/-- `151049576563_t0000`（easy_8#188）
M-05 pin: payload module `Kepler.LP.M05.T151049576563t0000` (packed .dat bound certificate). -/
theorem lpT151049576563t0000 : LpTerminalCertifiedPinned "151049576563_t0000" :=
  ⟨Kepler.LP.M05.T151049576563t0000.pin⟩

/-- `77853319564_t0000`（easy_8#189）
M-05 pin: payload module `Kepler.LP.M05.T77853319564t0000` (packed .dat bound certificate). -/
theorem lpT77853319564t0000 : LpTerminalCertifiedPinned "77853319564_t0000" :=
  ⟨Kepler.LP.M05.T77853319564t0000.pin⟩

/-- `169361579891_t0000`（easy_8#190）
M-05 pin: payload module `Kepler.LP.M05.T169361579891t0000` (packed .dat bound certificate). -/
theorem lpT169361579891t0000 : LpTerminalCertifiedPinned "169361579891_t0000" :=
  ⟨Kepler.LP.M05.T169361579891t0000.pin⟩

/-- `143309498500_t0000`（easy_8#191）
M-05 pin: payload module `Kepler.LP.M05.T143309498500t0000` (packed .dat bound certificate). -/
theorem lpT143309498500t0000 : LpTerminalCertifiedPinned "143309498500_t0000" :=
  ⟨Kepler.LP.M05.T143309498500t0000.pin⟩

/-- `38682742847_t0000`（easy_8#192）
M-05 pin: payload module `Kepler.LP.M05.T38682742847t0000` (packed .dat bound certificate). -/
theorem lpT38682742847t0000 : LpTerminalCertifiedPinned "38682742847_t0000" :=
  ⟨Kepler.LP.M05.T38682742847t0000.pin⟩

/-- `121526552328_t0000`（easy_8#193）
M-05 pin: payload module `Kepler.LP.M05.T121526552328t0000` (packed .dat bound certificate). -/
theorem lpT121526552328t0000 : LpTerminalCertifiedPinned "121526552328_t0000" :=
  ⟨Kepler.LP.M05.T121526552328t0000.pin⟩

/-- `241755453345_t0000`（easy_8#194）
M-05 pin: payload module `Kepler.LP.M05.T241755453345t0000` (packed .dat bound certificate). -/
theorem lpT241755453345t0000 : LpTerminalCertifiedPinned "241755453345_t0000" :=
  ⟨Kepler.LP.M05.T241755453345t0000.pin⟩

/-- `64740858419_t0000`（easy_8#195）
M-05 pin: payload module `Kepler.LP.M05.T64740858419t0000` (packed .dat bound certificate). -/
theorem lpT64740858419t0000 : LpTerminalCertifiedPinned "64740858419_t0000" :=
  ⟨Kepler.LP.M05.T64740858419t0000.pin⟩

/-- `232504183961_t0000`（easy_8#196）
M-05 pin: payload module `Kepler.LP.M05.T232504183961t0000` (packed .dat bound certificate). -/
theorem lpT232504183961t0000 : LpTerminalCertifiedPinned "232504183961_t0000" :=
  ⟨Kepler.LP.M05.T232504183961t0000.pin⟩

/-- `8661059735_t0000`（easy_8#197）
M-05 pin: payload module `Kepler.LP.M05.T8661059735t0000` (packed .dat bound certificate). -/
theorem lpT8661059735t0000 : LpTerminalCertifiedPinned "8661059735_t0000" :=
  ⟨Kepler.LP.M05.T8661059735t0000.pin⟩

/-- `199616337304_t0000`（easy_8#198）
M-05 pin: payload module `Kepler.LP.M05.T199616337304t0000` (packed .dat bound certificate). -/
theorem lpT199616337304t0000 : LpTerminalCertifiedPinned "199616337304_t0000" :=
  ⟨Kepler.LP.M05.T199616337304t0000.pin⟩

/-- `117891847385_t0000`（easy_8#199）
M-05 pin: payload module `Kepler.LP.M05.T117891847385t0000` (packed .dat bound certificate). -/
theorem lpT117891847385t0000 : LpTerminalCertifiedPinned "117891847385_t0000" :=
  ⟨Kepler.LP.M05.T117891847385t0000.pin⟩

/-- `217931327908_t0000`（easy_8#200）
M-05 pin: payload module `Kepler.LP.M05.T217931327908t0000` (packed .dat bound certificate). -/
theorem lpT217931327908t0000 : LpTerminalCertifiedPinned "217931327908_t0000" :=
  ⟨Kepler.LP.M05.T217931327908t0000.pin⟩

/-- `210935670528_t0000`（easy_8#201）
M-05 pin: payload module `Kepler.LP.M05.T210935670528t0000` (packed .dat bound certificate). -/
theorem lpT210935670528t0000 : LpTerminalCertifiedPinned "210935670528_t0000" :=
  ⟨Kepler.LP.M05.T210935670528t0000.pin⟩

/-- `1905147450_t0000`（easy_8#202）
M-05 pin: payload module `Kepler.LP.M05.T1905147450t0000` (packed .dat bound certificate). -/
theorem lpT1905147450t0000 : LpTerminalCertifiedPinned "1905147450_t0000" :=
  ⟨Kepler.LP.M05.T1905147450t0000.pin⟩

/-- `161903215245_t0000`（easy_8#203）
M-05 pin: payload module `Kepler.LP.M05.T161903215245t0000` (packed .dat bound certificate). -/
theorem lpT161903215245t0000 : LpTerminalCertifiedPinned "161903215245_t0000" :=
  ⟨Kepler.LP.M05.T161903215245t0000.pin⟩

/-- `72308604219_t0000`（easy_8#204）
M-05 pin: payload module `Kepler.LP.M05.T72308604219t0000` (packed .dat bound certificate). -/
theorem lpT72308604219t0000 : LpTerminalCertifiedPinned "72308604219_t0000" :=
  ⟨Kepler.LP.M05.T72308604219t0000.pin⟩

/-- `64711334582_t0000`（easy_8#205）
M-05 pin: payload module `Kepler.LP.M05.T64711334582t0000` (packed .dat bound certificate). -/
theorem lpT64711334582t0000 : LpTerminalCertifiedPinned "64711334582_t0000" :=
  ⟨Kepler.LP.M05.T64711334582t0000.pin⟩

/-- `246423683562_t0000`（easy_8#206）
M-05 pin: payload module `Kepler.LP.M05.T246423683562t0000` (packed .dat bound certificate). -/
theorem lpT246423683562t0000 : LpTerminalCertifiedPinned "246423683562_t0000" :=
  ⟨Kepler.LP.M05.T246423683562t0000.pin⟩

/-- `190407582128_t0000`（easy_8#207）
M-05 pin: payload module `Kepler.LP.M05.T190407582128t0000` (packed .dat bound certificate). -/
theorem lpT190407582128t0000 : LpTerminalCertifiedPinned "190407582128_t0000" :=
  ⟨Kepler.LP.M05.T190407582128t0000.pin⟩

/-- `135391225139_t0000`（easy_8#208）
M-05 pin: payload module `Kepler.LP.M05.T135391225139t0000` (packed .dat bound certificate). -/
theorem lpT135391225139t0000 : LpTerminalCertifiedPinned "135391225139_t0000" :=
  ⟨Kepler.LP.M05.T135391225139t0000.pin⟩

/-- `241950098822_t0000`（easy_8#209）
M-05 pin: payload module `Kepler.LP.M05.T241950098822t0000` (packed .dat bound certificate). -/
theorem lpT241950098822t0000 : LpTerminalCertifiedPinned "241950098822_t0000" :=
  ⟨Kepler.LP.M05.T241950098822t0000.pin⟩

/-- `95976797533_t0000`（easy_8#210）
M-05 pin: payload module `Kepler.LP.M05.T95976797533t0000` (packed .dat bound certificate). -/
theorem lpT95976797533t0000 : LpTerminalCertifiedPinned "95976797533_t0000" :=
  ⟨Kepler.LP.M05.T95976797533t0000.pin⟩

/-- `64038398902_t0000`（easy_8#211）
M-05 pin: payload module `Kepler.LP.M05.T64038398902t0000` (packed .dat bound certificate). -/
theorem lpT64038398902t0000 : LpTerminalCertifiedPinned "64038398902_t0000" :=
  ⟨Kepler.LP.M05.T64038398902t0000.pin⟩

/-- `32319590137_t0000`（easy_8#212）
M-05 pin: payload module `Kepler.LP.M05.T32319590137t0000` (packed .dat bound certificate). -/
theorem lpT32319590137t0000 : LpTerminalCertifiedPinned "32319590137_t0000" :=
  ⟨Kepler.LP.M05.T32319590137t0000.pin⟩

/-- `175676578979_t0000`（easy_8#213）
M-05 pin: payload module `Kepler.LP.M05.T175676578979t0000` (packed .dat bound certificate). -/
theorem lpT175676578979t0000 : LpTerminalCertifiedPinned "175676578979_t0000" :=
  ⟨Kepler.LP.M05.T175676578979t0000.pin⟩

/-- `171714383668_t0000`（easy_8#214）
M-05 pin: payload module `Kepler.LP.M05.T171714383668t0000` (packed .dat bound certificate). -/
theorem lpT171714383668t0000 : LpTerminalCertifiedPinned "171714383668_t0000" :=
  ⟨Kepler.LP.M05.T171714383668t0000.pin⟩

/-- `101569760783_t0000`（easy_8#215）
M-05 pin: payload module `Kepler.LP.M05.T101569760783t0000` (packed .dat bound certificate). -/
theorem lpT101569760783t0000 : LpTerminalCertifiedPinned "101569760783_t0000" :=
  ⟨Kepler.LP.M05.T101569760783t0000.pin⟩

/-- `79474645225_t0000`（easy_8#216）
M-05 pin: payload module `Kepler.LP.M05.T79474645225t0000` (packed .dat bound certificate). -/
theorem lpT79474645225t0000 : LpTerminalCertifiedPinned "79474645225_t0000" :=
  ⟨Kepler.LP.M05.T79474645225t0000.pin⟩

/-- `140225286620_t0000`（easy_8#217）
M-05 pin: payload module `Kepler.LP.M05.T140225286620t0000` (packed .dat bound certificate). -/
theorem lpT140225286620t0000 : LpTerminalCertifiedPinned "140225286620_t0000" :=
  ⟨Kepler.LP.M05.T140225286620t0000.pin⟩

/-- `11577499706_t0000`（easy_8#218）
M-05 pin: payload module `Kepler.LP.M05.T11577499706t0000` (packed .dat bound certificate). -/
theorem lpT11577499706t0000 : LpTerminalCertifiedPinned "11577499706_t0000" :=
  ⟨Kepler.LP.M05.T11577499706t0000.pin⟩

/-- `129597772617_t0000`（easy_8#219）
M-05 pin: payload module `Kepler.LP.M05.T129597772617t0000` (packed .dat bound certificate). -/
theorem lpT129597772617t0000 : LpTerminalCertifiedPinned "129597772617_t0000" :=
  ⟨Kepler.LP.M05.T129597772617t0000.pin⟩

/-- `95931854178_t0000`（easy_8#220）
M-05 pin: payload module `Kepler.LP.M05.T95931854178t0000` (packed .dat bound certificate). -/
theorem lpT95931854178t0000 : LpTerminalCertifiedPinned "95931854178_t0000" :=
  ⟨Kepler.LP.M05.T95931854178t0000.pin⟩

/-- `212445112695_t0000`（easy_8#221）
M-05 pin: payload module `Kepler.LP.M05.T212445112695t0000` (packed .dat bound certificate). -/
theorem lpT212445112695t0000 : LpTerminalCertifiedPinned "212445112695_t0000" :=
  ⟨Kepler.LP.M05.T212445112695t0000.pin⟩

/-- `151588617987_t0000`（easy_8#222）
M-05 pin: payload module `Kepler.LP.M05.T151588617987t0000` (packed .dat bound certificate). -/
theorem lpT151588617987t0000 : LpTerminalCertifiedPinned "151588617987_t0000" :=
  ⟨Kepler.LP.M05.T151588617987t0000.pin⟩

/-- `1350996700_t0000`（easy_8#223）
M-05 pin: payload module `Kepler.LP.M05.T1350996700t0000` (packed .dat bound certificate). -/
theorem lpT1350996700t0000 : LpTerminalCertifiedPinned "1350996700_t0000" :=
  ⟨Kepler.LP.M05.T1350996700t0000.pin⟩

/-- `198297724547_t0000`（easy_8#224）
M-05 pin: payload module `Kepler.LP.M05.T198297724547t0000` (packed .dat bound certificate). -/
theorem lpT198297724547t0000 : LpTerminalCertifiedPinned "198297724547_t0000" :=
  ⟨Kepler.LP.M05.T198297724547t0000.pin⟩

/-- `47981517285_t0000`（easy_8#225）
M-05 pin: payload module `Kepler.LP.M05.T47981517285t0000` (packed .dat bound certificate). -/
theorem lpT47981517285t0000 : LpTerminalCertifiedPinned "47981517285_t0000" :=
  ⟨Kepler.LP.M05.T47981517285t0000.pin⟩

/-- `224019238765_t0000`（easy_8#226）
M-05 pin: payload module `Kepler.LP.M05.T224019238765t0000` (packed .dat bound certificate). -/
theorem lpT224019238765t0000 : LpTerminalCertifiedPinned "224019238765_t0000" :=
  ⟨Kepler.LP.M05.T224019238765t0000.pin⟩

/-- `42886207526_t0000`（easy_8#227）
M-05 pin: payload module `Kepler.LP.M05.T42886207526t0000` (packed .dat bound certificate). -/
theorem lpT42886207526t0000 : LpTerminalCertifiedPinned "42886207526_t0000" :=
  ⟨Kepler.LP.M05.T42886207526t0000.pin⟩

/-- `232248868827_t0000`（easy_8#228）
M-05 pin: payload module `Kepler.LP.M05.T232248868827t0000` (packed .dat bound certificate). -/
theorem lpT232248868827t0000 : LpTerminalCertifiedPinned "232248868827_t0000" :=
  ⟨Kepler.LP.M05.T232248868827t0000.pin⟩

/-- `230820893814_t0000`（easy_8#229）
M-05 pin: payload module `Kepler.LP.M05.T230820893814t0000` (packed .dat bound certificate). -/
theorem lpT230820893814t0000 : LpTerminalCertifiedPinned "230820893814_t0000" :=
  ⟨Kepler.LP.M05.T230820893814t0000.pin⟩

/-- `137321981021_t0000`（easy_8#230）
M-05 pin: payload module `Kepler.LP.M05.T137321981021t0000` (packed .dat bound certificate). -/
theorem lpT137321981021t0000 : LpTerminalCertifiedPinned "137321981021_t0000" :=
  ⟨Kepler.LP.M05.T137321981021t0000.pin⟩

/-- `79852118644_t0000`（easy_8#231）
M-05 pin: payload module `Kepler.LP.M05.T79852118644t0000` (packed .dat bound certificate). -/
theorem lpT79852118644t0000 : LpTerminalCertifiedPinned "79852118644_t0000" :=
  ⟨Kepler.LP.M05.T79852118644t0000.pin⟩

/-- `36106293941_t0000`（easy_8#232）
M-05 pin: payload module `Kepler.LP.M05.T36106293941t0000` (packed .dat bound certificate). -/
theorem lpT36106293941t0000 : LpTerminalCertifiedPinned "36106293941_t0000" :=
  ⟨Kepler.LP.M05.T36106293941t0000.pin⟩

/-- `221330516219_t0000`（easy_8#233）
M-05 pin: payload module `Kepler.LP.M05.T221330516219t0000` (packed .dat bound certificate). -/
theorem lpT221330516219t0000 : LpTerminalCertifiedPinned "221330516219_t0000" :=
  ⟨Kepler.LP.M05.T221330516219t0000.pin⟩

/-- `225160068068_t0000`（easy_8#234）
M-05 pin: payload module `Kepler.LP.M05.T225160068068t0000` (packed .dat bound certificate). -/
theorem lpT225160068068t0000 : LpTerminalCertifiedPinned "225160068068_t0000" :=
  ⟨Kepler.LP.M05.T225160068068t0000.pin⟩

/-- `32351145528_t0000`（easy_8#235）
M-05 pin: payload module `Kepler.LP.M05.T32351145528t0000` (packed .dat bound certificate). -/
theorem lpT32351145528t0000 : LpTerminalCertifiedPinned "32351145528_t0000" :=
  ⟨Kepler.LP.M05.T32351145528t0000.pin⟩

/-- `166490337590_t0000`（easy_8#236）
M-05 pin: payload module `Kepler.LP.M05.T166490337590t0000` (packed .dat bound certificate). -/
theorem lpT166490337590t0000 : LpTerminalCertifiedPinned "166490337590_t0000" :=
  ⟨Kepler.LP.M05.T166490337590t0000.pin⟩

/-- `110480260180_t0000`（easy_8#237）
M-05 pin: payload module `Kepler.LP.M05.T110480260180t0000` (packed .dat bound certificate). -/
theorem lpT110480260180t0000 : LpTerminalCertifiedPinned "110480260180_t0000" :=
  ⟨Kepler.LP.M05.T110480260180t0000.pin⟩

/-- `140864767024_t0000`（easy_8#238）
M-05 pin: payload module `Kepler.LP.M05.T140864767024t0000` (packed .dat bound certificate). -/
theorem lpT140864767024t0000 : LpTerminalCertifiedPinned "140864767024_t0000" :=
  ⟨Kepler.LP.M05.T140864767024t0000.pin⟩

/-- `22728119105_t0000`（easy_8#239）
M-05 pin: payload module `Kepler.LP.M05.T22728119105t0000` (packed .dat bound certificate). -/
theorem lpT22728119105t0000 : LpTerminalCertifiedPinned "22728119105_t0000" :=
  ⟨Kepler.LP.M05.T22728119105t0000.pin⟩

/-- `185535329586_t0000`（easy_8#240）
M-05 pin: payload module `Kepler.LP.M05.T185535329586t0000` (packed .dat bound certificate). -/
theorem lpT185535329586t0000 : LpTerminalCertifiedPinned "185535329586_t0000" :=
  ⟨Kepler.LP.M05.T185535329586t0000.pin⟩

/-- `221992763233_t0000`（easy_8#241）
M-05 pin: payload module `Kepler.LP.M05.T221992763233t0000` (packed .dat bound certificate). -/
theorem lpT221992763233t0000 : LpTerminalCertifiedPinned "221992763233_t0000" :=
  ⟨Kepler.LP.M05.T221992763233t0000.pin⟩

/-- `208001912775_t0000`（easy_8#242）
M-05 pin: payload module `Kepler.LP.M05.T208001912775t0000` (packed .dat bound certificate). -/
theorem lpT208001912775t0000 : LpTerminalCertifiedPinned "208001912775_t0000" :=
  ⟨Kepler.LP.M05.T208001912775t0000.pin⟩

/-- `191622075284_t0000`（easy_8#243）
M-05 pin: payload module `Kepler.LP.M05.T191622075284t0000` (packed .dat bound certificate). -/
theorem lpT191622075284t0000 : LpTerminalCertifiedPinned "191622075284_t0000" :=
  ⟨Kepler.LP.M05.T191622075284t0000.pin⟩

/-- `60281684954_t0000`（easy_8#244）
M-05 pin: payload module `Kepler.LP.M05.T60281684954t0000` (packed .dat bound certificate). -/
theorem lpT60281684954t0000 : LpTerminalCertifiedPinned "60281684954_t0000" :=
  ⟨Kepler.LP.M05.T60281684954t0000.pin⟩

/-- `51785703485_t0000`（easy_8#245）
M-05 pin: payload module `Kepler.LP.M05.T51785703485t0000` (packed .dat bound certificate). -/
theorem lpT51785703485t0000 : LpTerminalCertifiedPinned "51785703485_t0000" :=
  ⟨Kepler.LP.M05.T51785703485t0000.pin⟩

/-- `107415726471_t0000`（easy_8#246）
M-05 pin: payload module `Kepler.LP.M05.T107415726471t0000` (packed .dat bound certificate). -/
theorem lpT107415726471t0000 : LpTerminalCertifiedPinned "107415726471_t0000" :=
  ⟨Kepler.LP.M05.T107415726471t0000.pin⟩

/-- `244090116722_t0000`（easy_8#247）
M-05 pin: payload module `Kepler.LP.M05.T244090116722t0000` (packed .dat bound certificate). -/
theorem lpT244090116722t0000 : LpTerminalCertifiedPinned "244090116722_t0000" :=
  ⟨Kepler.LP.M05.T244090116722t0000.pin⟩

/-- `31565318228_t0000`（easy_8#248）
M-05 pin: payload module `Kepler.LP.M05.T31565318228t0000` (packed .dat bound certificate). -/
theorem lpT31565318228t0000 : LpTerminalCertifiedPinned "31565318228_t0000" :=
  ⟨Kepler.LP.M05.T31565318228t0000.pin⟩

/-- `116353859654_t0000`（easy_8#249）
M-05 pin: payload module `Kepler.LP.M05.T116353859654t0000` (packed .dat bound certificate). -/
theorem lpT116353859654t0000 : LpTerminalCertifiedPinned "116353859654_t0000" :=
  ⟨Kepler.LP.M05.T116353859654t0000.pin⟩

/-- `180945449613_t0000`（easy_8#250）
M-05 pin: payload module `Kepler.LP.M05.T180945449613t0000` (packed .dat bound certificate). -/
theorem lpT180945449613t0000 : LpTerminalCertifiedPinned "180945449613_t0000" :=
  ⟨Kepler.LP.M05.T180945449613t0000.pin⟩

/-- `103566096247_t0000`（easy_8#251）
M-05 pin: payload module `Kepler.LP.M05.T103566096247t0000` (packed .dat bound certificate). -/
theorem lpT103566096247t0000 : LpTerminalCertifiedPinned "103566096247_t0000" :=
  ⟨Kepler.LP.M05.T103566096247t0000.pin⟩

/-- `121950445690_t0000`（easy_8#252）
M-05 pin: payload module `Kepler.LP.M05.T121950445690t0000` (packed .dat bound certificate). -/
theorem lpT121950445690t0000 : LpTerminalCertifiedPinned "121950445690_t0000" :=
  ⟨Kepler.LP.M05.T121950445690t0000.pin⟩

/-- `13739095260_t0000`（easy_8#253）
M-05 pin: payload module `Kepler.LP.M05.T13739095260t0000` (packed .dat bound certificate). -/
theorem lpT13739095260t0000 : LpTerminalCertifiedPinned "13739095260_t0000" :=
  ⟨Kepler.LP.M05.T13739095260t0000.pin⟩

/-- `65229782882_t0000`（easy_8#254）
M-05 pin: payload module `Kepler.LP.M05.T65229782882t0000` (packed .dat bound certificate). -/
theorem lpT65229782882t0000 : LpTerminalCertifiedPinned "65229782882_t0000" :=
  ⟨Kepler.LP.M05.T65229782882t0000.pin⟩

/-- `35318917094_t0000`（easy_8#255）
M-05 pin: payload module `Kepler.LP.M05.T35318917094t0000` (packed .dat bound certificate). -/
theorem lpT35318917094t0000 : LpTerminalCertifiedPinned "35318917094_t0000" :=
  ⟨Kepler.LP.M05.T35318917094t0000.pin⟩

/-- `231629242054_t0000`（easy_8#256）
M-05 pin: payload module `Kepler.LP.M05.T231629242054t0000` (packed .dat bound certificate). -/
theorem lpT231629242054t0000 : LpTerminalCertifiedPinned "231629242054_t0000" :=
  ⟨Kepler.LP.M05.T231629242054t0000.pin⟩

/-- `231752045696_t0000`（easy_8#257）
M-05 pin: payload module `Kepler.LP.M05.T231752045696t0000` (packed .dat bound certificate). -/
theorem lpT231752045696t0000 : LpTerminalCertifiedPinned "231752045696_t0000" :=
  ⟨Kepler.LP.M05.T231752045696t0000.pin⟩

/-- `240476821449_t0000`（easy_8#258）
M-05 pin: payload module `Kepler.LP.M05.T240476821449t0000` (packed .dat bound certificate). -/
theorem lpT240476821449t0000 : LpTerminalCertifiedPinned "240476821449_t0000" :=
  ⟨Kepler.LP.M05.T240476821449t0000.pin⟩

/-- `84189561249_t0000`（easy_8#259）
M-05 pin: payload module `Kepler.LP.M05.T84189561249t0000` (packed .dat bound certificate). -/
theorem lpT84189561249t0000 : LpTerminalCertifiedPinned "84189561249_t0000" :=
  ⟨Kepler.LP.M05.T84189561249t0000.pin⟩

/-- `7286798210_t0000`（easy_8#260）
M-05 pin: payload module `Kepler.LP.M05.T7286798210t0000` (packed .dat bound certificate). -/
theorem lpT7286798210t0000 : LpTerminalCertifiedPinned "7286798210_t0000" :=
  ⟨Kepler.LP.M05.T7286798210t0000.pin⟩

/-- `158331348340_t0000`（easy_8#261）
M-05 pin: payload module `Kepler.LP.M05.T158331348340t0000` (packed .dat bound certificate). -/
theorem lpT158331348340t0000 : LpTerminalCertifiedPinned "158331348340_t0000" :=
  ⟨Kepler.LP.M05.T158331348340t0000.pin⟩

/-- `208070986762_t0000`（easy_8#262）
M-05 pin: payload module `Kepler.LP.M05.T208070986762t0000` (packed .dat bound certificate). -/
theorem lpT208070986762t0000 : LpTerminalCertifiedPinned "208070986762_t0000" :=
  ⟨Kepler.LP.M05.T208070986762t0000.pin⟩

/-- `245500226540_t0000`（easy_8#263）
M-05 pin: payload module `Kepler.LP.M05.T245500226540t0000` (packed .dat bound certificate). -/
theorem lpT245500226540t0000 : LpTerminalCertifiedPinned "245500226540_t0000" :=
  ⟨Kepler.LP.M05.T245500226540t0000.pin⟩

/-- `181799698110_t0000`（easy_8#264）
M-05 pin: payload module `Kepler.LP.M05.T181799698110t0000` (packed .dat bound certificate). -/
theorem lpT181799698110t0000 : LpTerminalCertifiedPinned "181799698110_t0000" :=
  ⟨Kepler.LP.M05.T181799698110t0000.pin⟩

/-- `247521349918_t0000`（easy_8#265）
M-05 pin: payload module `Kepler.LP.M05.T247521349918t0000` (packed .dat bound certificate). -/
theorem lpT247521349918t0000 : LpTerminalCertifiedPinned "247521349918_t0000" :=
  ⟨Kepler.LP.M05.T247521349918t0000.pin⟩

/-- `36617271990_t0000`（easy_8#266）
M-05 pin: payload module `Kepler.LP.M05.T36617271990t0000` (packed .dat bound certificate). -/
theorem lpT36617271990t0000 : LpTerminalCertifiedPinned "36617271990_t0000" :=
  ⟨Kepler.LP.M05.T36617271990t0000.pin⟩

/-- `115820210961_t0000`（easy_8#267）
M-05 pin: payload module `Kepler.LP.M05.T115820210961t0000` (packed .dat bound certificate). -/
theorem lpT115820210961t0000 : LpTerminalCertifiedPinned "115820210961_t0000" :=
  ⟨Kepler.LP.M05.T115820210961t0000.pin⟩

/-- `43430765291_t0000`（easy_8#268）
M-05 pin: payload module `Kepler.LP.M05.T43430765291t0000` (packed .dat bound certificate). -/
theorem lpT43430765291t0000 : LpTerminalCertifiedPinned "43430765291_t0000" :=
  ⟨Kepler.LP.M05.T43430765291t0000.pin⟩

/-- `71488894948_t0000`（easy_8#269）
M-05 pin: payload module `Kepler.LP.M05.T71488894948t0000` (packed .dat bound certificate). -/
theorem lpT71488894948t0000 : LpTerminalCertifiedPinned "71488894948_t0000" :=
  ⟨Kepler.LP.M05.T71488894948t0000.pin⟩

/-- `131043655418_t0000`（easy_8#270）
M-05 pin: payload module `Kepler.LP.M05.T131043655418t0000` (packed .dat bound certificate). -/
theorem lpT131043655418t0000 : LpTerminalCertifiedPinned "131043655418_t0000" :=
  ⟨Kepler.LP.M05.T131043655418t0000.pin⟩

/-- `113329855261_t0000`（easy_8#271）
M-05 pin: payload module `Kepler.LP.M05.T113329855261t0000` (packed .dat bound certificate). -/
theorem lpT113329855261t0000 : LpTerminalCertifiedPinned "113329855261_t0000" :=
  ⟨Kepler.LP.M05.T113329855261t0000.pin⟩

/-- `43552299316_t0000`（easy_8#272）
M-05 pin: payload module `Kepler.LP.M05.T43552299316t0000` (packed .dat bound certificate). -/
theorem lpT43552299316t0000 : LpTerminalCertifiedPinned "43552299316_t0000" :=
  ⟨Kepler.LP.M05.T43552299316t0000.pin⟩

/-- `4921092812_t0000`（easy_8#273）
M-05 pin: payload module `Kepler.LP.M05.T4921092812t0000` (packed .dat bound certificate). -/
theorem lpT4921092812t0000 : LpTerminalCertifiedPinned "4921092812_t0000" :=
  ⟨Kepler.LP.M05.T4921092812t0000.pin⟩

/-- `243975287754_t0000`（easy_8#274）
M-05 pin: payload module `Kepler.LP.M05.T243975287754t0000` (packed .dat bound certificate). -/
theorem lpT243975287754t0000 : LpTerminalCertifiedPinned "243975287754_t0000" :=
  ⟨Kepler.LP.M05.T243975287754t0000.pin⟩

/-- `7271538864_t0000`（easy_8#275）
M-05 pin: payload module `Kepler.LP.M05.T7271538864t0000` (packed .dat bound certificate). -/
theorem lpT7271538864t0000 : LpTerminalCertifiedPinned "7271538864_t0000" :=
  ⟨Kepler.LP.M05.T7271538864t0000.pin⟩

/-- `17399844163_t0000`（easy_8#276）
M-05 pin: payload module `Kepler.LP.M05.T17399844163t0000` (packed .dat bound certificate). -/
theorem lpT17399844163t0000 : LpTerminalCertifiedPinned "17399844163_t0000" :=
  ⟨Kepler.LP.M05.T17399844163t0000.pin⟩

/-- `12369934751_t0000`（easy_8#277）
M-05 pin: payload module `Kepler.LP.M05.T12369934751t0000` (packed .dat bound certificate). -/
theorem lpT12369934751t0000 : LpTerminalCertifiedPinned "12369934751_t0000" :=
  ⟨Kepler.LP.M05.T12369934751t0000.pin⟩

/-- `24311717145_t0000`（easy_8#278）
M-05 pin: payload module `Kepler.LP.M05.T24311717145t0000` (packed .dat bound certificate). -/
theorem lpT24311717145t0000 : LpTerminalCertifiedPinned "24311717145_t0000" :=
  ⟨Kepler.LP.M05.T24311717145t0000.pin⟩

/-- `120708159581_t0000`（easy_8#279）
M-05 pin: payload module `Kepler.LP.M05.T120708159581t0000` (packed .dat bound certificate). -/
theorem lpT120708159581t0000 : LpTerminalCertifiedPinned "120708159581_t0000" :=
  ⟨Kepler.LP.M05.T120708159581t0000.pin⟩

/-- `244043690950_t0000`（easy_8#280）
M-05 pin: payload module `Kepler.LP.M05.T244043690950t0000` (packed .dat bound certificate). -/
theorem lpT244043690950t0000 : LpTerminalCertifiedPinned "244043690950_t0000" :=
  ⟨Kepler.LP.M05.T244043690950t0000.pin⟩

/-- `14049442586_t0000`（easy_8#281）
M-05 pin: payload module `Kepler.LP.M05.T14049442586t0000` (packed .dat bound certificate). -/
theorem lpT14049442586t0000 : LpTerminalCertifiedPinned "14049442586_t0000" :=
  ⟨Kepler.LP.M05.T14049442586t0000.pin⟩

/-- `96758166077_t0000`（easy_8#282）
M-05 pin: payload module `Kepler.LP.M05.T96758166077t0000` (packed .dat bound certificate). -/
theorem lpT96758166077t0000 : LpTerminalCertifiedPinned "96758166077_t0000" :=
  ⟨Kepler.LP.M05.T96758166077t0000.pin⟩

/-- `204300706661_t0000`（easy_8#283）
M-05 pin: payload module `Kepler.LP.M05.T204300706661t0000` (packed .dat bound certificate). -/
theorem lpT204300706661t0000 : LpTerminalCertifiedPinned "204300706661_t0000" :=
  ⟨Kepler.LP.M05.T204300706661t0000.pin⟩

/-- `48871738251_t0000`（easy_8#284）
M-05 pin: payload module `Kepler.LP.M05.T48871738251t0000` (packed .dat bound certificate). -/
theorem lpT48871738251t0000 : LpTerminalCertifiedPinned "48871738251_t0000" :=
  ⟨Kepler.LP.M05.T48871738251t0000.pin⟩

/-- `166900137974_t0000`（easy_8#285）
M-05 pin: payload module `Kepler.LP.M05.T166900137974t0000` (packed .dat bound certificate). -/
theorem lpT166900137974t0000 : LpTerminalCertifiedPinned "166900137974_t0000" :=
  ⟨Kepler.LP.M05.T166900137974t0000.pin⟩

/-- `242515137607_t0000`（easy_8#286）
M-05 pin: payload module `Kepler.LP.M05.T242515137607t0000` (packed .dat bound certificate). -/
theorem lpT242515137607t0000 : LpTerminalCertifiedPinned "242515137607_t0000" :=
  ⟨Kepler.LP.M05.T242515137607t0000.pin⟩

/-- `250152414111_t0000`（easy_8#287）
M-05 pin: payload module `Kepler.LP.M05.T250152414111t0000` (packed .dat bound certificate). -/
theorem lpT250152414111t0000 : LpTerminalCertifiedPinned "250152414111_t0000" :=
  ⟨Kepler.LP.M05.T250152414111t0000.pin⟩

/-- `251395534080_t0000`（easy_8#288）
M-05 pin: payload module `Kepler.LP.M05.T251395534080t0000` (packed .dat bound certificate). -/
theorem lpT251395534080t0000 : LpTerminalCertifiedPinned "251395534080_t0000" :=
  ⟨Kepler.LP.M05.T251395534080t0000.pin⟩

/-- `35592721584_t0000`（easy_8#289）
M-05 pin: payload module `Kepler.LP.M05.T35592721584t0000` (packed .dat bound certificate). -/
theorem lpT35592721584t0000 : LpTerminalCertifiedPinned "35592721584_t0000" :=
  ⟨Kepler.LP.M05.T35592721584t0000.pin⟩

/-- `231407418327_t0000`（easy_8#290）
M-05 pin: payload module `Kepler.LP.M05.T231407418327t0000` (packed .dat bound certificate). -/
theorem lpT231407418327t0000 : LpTerminalCertifiedPinned "231407418327_t0000" :=
  ⟨Kepler.LP.M05.T231407418327t0000.pin⟩

/-- `105850075537_t0000`（easy_8#291）
M-05 pin: payload module `Kepler.LP.M05.T105850075537t0000` (packed .dat bound certificate). -/
theorem lpT105850075537t0000 : LpTerminalCertifiedPinned "105850075537_t0000" :=
  ⟨Kepler.LP.M05.T105850075537t0000.pin⟩

/-- `40872400266_t0000`（easy_8#292）
M-05 pin: payload module `Kepler.LP.M05.T40872400266t0000` (packed .dat bound certificate). -/
theorem lpT40872400266t0000 : LpTerminalCertifiedPinned "40872400266_t0000" :=
  ⟨Kepler.LP.M05.T40872400266t0000.pin⟩

/-- `95319170065_t0000`（easy_8#293）
M-05 pin: payload module `Kepler.LP.M05.T95319170065t0000` (packed .dat bound certificate). -/
theorem lpT95319170065t0000 : LpTerminalCertifiedPinned "95319170065_t0000" :=
  ⟨Kepler.LP.M05.T95319170065t0000.pin⟩

/-- `177263501483_t0000`（easy_8#294）
M-05 pin: payload module `Kepler.LP.M05.T177263501483t0000` (packed .dat bound certificate). -/
theorem lpT177263501483t0000 : LpTerminalCertifiedPinned "177263501483_t0000" :=
  ⟨Kepler.LP.M05.T177263501483t0000.pin⟩

/-- `30291054158_t0000`（easy_8#295）
M-05 pin: payload module `Kepler.LP.M05.T30291054158t0000` (packed .dat bound certificate). -/
theorem lpT30291054158t0000 : LpTerminalCertifiedPinned "30291054158_t0000" :=
  ⟨Kepler.LP.M05.T30291054158t0000.pin⟩

/-- `225629117984_t0000`（easy_8#296）
M-05 pin: payload module `Kepler.LP.M05.T225629117984t0000` (packed .dat bound certificate). -/
theorem lpT225629117984t0000 : LpTerminalCertifiedPinned "225629117984_t0000" :=
  ⟨Kepler.LP.M05.T225629117984t0000.pin⟩

/-- `61362144199_t0000`（easy_8#297）
M-05 pin: payload module `Kepler.LP.M05.T61362144199t0000` (packed .dat bound certificate). -/
theorem lpT61362144199t0000 : LpTerminalCertifiedPinned "61362144199_t0000" :=
  ⟨Kepler.LP.M05.T61362144199t0000.pin⟩

/-- `109343022185_t0000`（easy_8#298）
M-05 pin: payload module `Kepler.LP.M05.T109343022185t0000` (packed .dat bound certificate). -/
theorem lpT109343022185t0000 : LpTerminalCertifiedPinned "109343022185_t0000" :=
  ⟨Kepler.LP.M05.T109343022185t0000.pin⟩

/-- `132875986523_t0000`（easy_8#299）
M-05 pin: payload module `Kepler.LP.M05.T132875986523t0000` (packed .dat bound certificate). -/
theorem lpT132875986523t0000 : LpTerminalCertifiedPinned "132875986523_t0000" :=
  ⟨Kepler.LP.M05.T132875986523t0000.pin⟩

/-- `155845670180_t0000`（easy_8#300）
M-05 pin: payload module `Kepler.LP.M05.T155845670180t0000` (packed .dat bound certificate). -/
theorem lpT155845670180t0000 : LpTerminalCertifiedPinned "155845670180_t0000" :=
  ⟨Kepler.LP.M05.T155845670180t0000.pin⟩

/-- `170883528700_t0000`（easy_8#302）
M-05 pin: payload module `Kepler.LP.M05.T170883528700t0000` (packed .dat bound certificate). -/
theorem lpT170883528700t0000 : LpTerminalCertifiedPinned "170883528700_t0000" :=
  ⟨Kepler.LP.M05.T170883528700t0000.pin⟩

/-- `34751354645_t0000`（easy_8#303）
M-05 pin: payload module `Kepler.LP.M05.T34751354645t0000` (packed .dat bound certificate). -/
theorem lpT34751354645t0000 : LpTerminalCertifiedPinned "34751354645_t0000" :=
  ⟨Kepler.LP.M05.T34751354645t0000.pin⟩

/-- `8236631118_t0000`（easy_8#304）
M-05 pin: payload module `Kepler.LP.M05.T8236631118t0000` (packed .dat bound certificate). -/
theorem lpT8236631118t0000 : LpTerminalCertifiedPinned "8236631118_t0000" :=
  ⟨Kepler.LP.M05.T8236631118t0000.pin⟩

/-- `806282923_t0000`（easy_8#305）
M-05 pin: payload module `Kepler.LP.M05.T806282923t0000` (packed .dat bound certificate). -/
theorem lpT806282923t0000 : LpTerminalCertifiedPinned "806282923_t0000" :=
  ⟨Kepler.LP.M05.T806282923t0000.pin⟩

/-- `194947709413_t0000`（easy_8#306）
M-05 pin: payload module `Kepler.LP.M05.T194947709413t0000` (packed .dat bound certificate). -/
theorem lpT194947709413t0000 : LpTerminalCertifiedPinned "194947709413_t0000" :=
  ⟨Kepler.LP.M05.T194947709413t0000.pin⟩

/-- `116805104245_t0000`（easy_8#307）
M-05 pin: payload module `Kepler.LP.M05.T116805104245t0000` (packed .dat bound certificate). -/
theorem lpT116805104245t0000 : LpTerminalCertifiedPinned "116805104245_t0000" :=
  ⟨Kepler.LP.M05.T116805104245t0000.pin⟩

/-- `8815246860_t0000`（easy_8#308）
M-05 pin: payload module `Kepler.LP.M05.T8815246860t0000` (packed .dat bound certificate). -/
theorem lpT8815246860t0000 : LpTerminalCertifiedPinned "8815246860_t0000" :=
  ⟨Kepler.LP.M05.T8815246860t0000.pin⟩

/-- `232537233099_t0000`（easy_8#309）
M-05 pin: payload module `Kepler.LP.M05.T232537233099t0000` (packed .dat bound certificate). -/
theorem lpT232537233099t0000 : LpTerminalCertifiedPinned "232537233099_t0000" :=
  ⟨Kepler.LP.M05.T232537233099t0000.pin⟩

/-- `157635184144_t0000`（easy_8#310）
M-05 pin: payload module `Kepler.LP.M05.T157635184144t0000` (packed .dat bound certificate). -/
theorem lpT157635184144t0000 : LpTerminalCertifiedPinned "157635184144_t0000" :=
  ⟨Kepler.LP.M05.T157635184144t0000.pin⟩

/-- `129285607198_t0000`（easy_8#311）
M-05 pin: payload module `Kepler.LP.M05.T129285607198t0000` (packed .dat bound certificate). -/
theorem lpT129285607198t0000 : LpTerminalCertifiedPinned "129285607198_t0000" :=
  ⟨Kepler.LP.M05.T129285607198t0000.pin⟩

/-- `198279700822_t0000`（easy_8#312）
M-05 pin: payload module `Kepler.LP.M05.T198279700822t0000` (packed .dat bound certificate). -/
theorem lpT198279700822t0000 : LpTerminalCertifiedPinned "198279700822_t0000" :=
  ⟨Kepler.LP.M05.T198279700822t0000.pin⟩

/-- `78093226984_t0000`（easy_8#313）
M-05 pin: payload module `Kepler.LP.M05.T78093226984t0000` (packed .dat bound certificate). -/
theorem lpT78093226984t0000 : LpTerminalCertifiedPinned "78093226984_t0000" :=
  ⟨Kepler.LP.M05.T78093226984t0000.pin⟩

/-- `108614715732_t0000`（easy_8#314）
M-05 pin: payload module `Kepler.LP.M05.T108614715732t0000` (packed .dat bound certificate). -/
theorem lpT108614715732t0000 : LpTerminalCertifiedPinned "108614715732_t0000" :=
  ⟨Kepler.LP.M05.T108614715732t0000.pin⟩

/-- `78163505104_t0000`（easy_8#315）
M-05 pin: payload module `Kepler.LP.M05.T78163505104t0000` (packed .dat bound certificate). -/
theorem lpT78163505104t0000 : LpTerminalCertifiedPinned "78163505104_t0000" :=
  ⟨Kepler.LP.M05.T78163505104t0000.pin⟩

/-- `115863794644_t0000`（easy_8#316）
M-05 pin: payload module `Kepler.LP.M05.T115863794644t0000` (packed .dat bound certificate). -/
theorem lpT115863794644t0000 : LpTerminalCertifiedPinned "115863794644_t0000" :=
  ⟨Kepler.LP.M05.T115863794644t0000.pin⟩

/-- `182936483857_t0000`（easy_8#317）
M-05 pin: payload module `Kepler.LP.M05.T182936483857t0000` (packed .dat bound certificate). -/
theorem lpT182936483857t0000 : LpTerminalCertifiedPinned "182936483857_t0000" :=
  ⟨Kepler.LP.M05.T182936483857t0000.pin⟩

/-- `64909429283_t0000`（easy_8#318）
M-05 pin: payload module `Kepler.LP.M05.T64909429283t0000` (packed .dat bound certificate). -/
theorem lpT64909429283t0000 : LpTerminalCertifiedPinned "64909429283_t0000" :=
  ⟨Kepler.LP.M05.T64909429283t0000.pin⟩

/-- `179931195269_t0000`（easy_8#319）
M-05 pin: payload module `Kepler.LP.M05.T179931195269t0000` (packed .dat bound certificate). -/
theorem lpT179931195269t0000 : LpTerminalCertifiedPinned "179931195269_t0000" :=
  ⟨Kepler.LP.M05.T179931195269t0000.pin⟩

/-- `81856649590_t0000`（easy_8#320）
M-05 pin: payload module `Kepler.LP.M05.T81856649590t0000` (packed .dat bound certificate). -/
theorem lpT81856649590t0000 : LpTerminalCertifiedPinned "81856649590_t0000" :=
  ⟨Kepler.LP.M05.T81856649590t0000.pin⟩

/-- `56397131268_t0000`（easy_8#321）
M-05 pin: payload module `Kepler.LP.M05.T56397131268t0000` (packed .dat bound certificate). -/
theorem lpT56397131268t0000 : LpTerminalCertifiedPinned "56397131268_t0000" :=
  ⟨Kepler.LP.M05.T56397131268t0000.pin⟩

/-- `115632177677_t0000`（easy_8#322）
M-05 pin: payload module `Kepler.LP.M05.T115632177677t0000` (packed .dat bound certificate). -/
theorem lpT115632177677t0000 : LpTerminalCertifiedPinned "115632177677_t0000" :=
  ⟨Kepler.LP.M05.T115632177677t0000.pin⟩

/-- `8928023977_t0000`（easy_8#323）
M-05 pin: payload module `Kepler.LP.M05.T8928023977t0000` (packed .dat bound certificate). -/
theorem lpT8928023977t0000 : LpTerminalCertifiedPinned "8928023977_t0000" :=
  ⟨Kepler.LP.M05.T8928023977t0000.pin⟩

/-- `225408508575_t0000`（easy_8#324）
M-05 pin: payload module `Kepler.LP.M05.T225408508575t0000` (packed .dat bound certificate). -/
theorem lpT225408508575t0000 : LpTerminalCertifiedPinned "225408508575_t0000" :=
  ⟨Kepler.LP.M05.T225408508575t0000.pin⟩

/-- `26052467998_t0000`（easy_8#325）
M-05 pin: payload module `Kepler.LP.M05.T26052467998t0000` (packed .dat bound certificate). -/
theorem lpT26052467998t0000 : LpTerminalCertifiedPinned "26052467998_t0000" :=
  ⟨Kepler.LP.M05.T26052467998t0000.pin⟩

/-- `247922550023_t0000`（easy_8#326）
M-05 pin: payload module `Kepler.LP.M05.T247922550023t0000` (packed .dat bound certificate). -/
theorem lpT247922550023t0000 : LpTerminalCertifiedPinned "247922550023_t0000" :=
  ⟨Kepler.LP.M05.T247922550023t0000.pin⟩

/-- `66172775964_t0000`（easy_8#327）
M-05 pin: payload module `Kepler.LP.M05.T66172775964t0000` (packed .dat bound certificate). -/
theorem lpT66172775964t0000 : LpTerminalCertifiedPinned "66172775964_t0000" :=
  ⟨Kepler.LP.M05.T66172775964t0000.pin⟩

/-- `152738238533_t0000`（easy_8#328）
M-05 pin: payload module `Kepler.LP.M05.T152738238533t0000` (packed .dat bound certificate). -/
theorem lpT152738238533t0000 : LpTerminalCertifiedPinned "152738238533_t0000" :=
  ⟨Kepler.LP.M05.T152738238533t0000.pin⟩

/-- `106064849760_t0000`（easy_8#329）
M-05 pin: payload module `Kepler.LP.M05.T106064849760t0000` (packed .dat bound certificate). -/
theorem lpT106064849760t0000 : LpTerminalCertifiedPinned "106064849760_t0000" :=
  ⟨Kepler.LP.M05.T106064849760t0000.pin⟩

/-- `128466492983_t0000`（easy_8#330）
M-05 pin: payload module `Kepler.LP.M05.T128466492983t0000` (packed .dat bound certificate). -/
theorem lpT128466492983t0000 : LpTerminalCertifiedPinned "128466492983_t0000" :=
  ⟨Kepler.LP.M05.T128466492983t0000.pin⟩

/-- `29939307031_t0000`（easy_8#331）
M-05 pin: payload module `Kepler.LP.M05.T29939307031t0000` (packed .dat bound certificate). -/
theorem lpT29939307031t0000 : LpTerminalCertifiedPinned "29939307031_t0000" :=
  ⟨Kepler.LP.M05.T29939307031t0000.pin⟩

/-- `20890834136_t0000`（easy_8#332）
M-05 pin: payload module `Kepler.LP.M05.T20890834136t0000` (packed .dat bound certificate). -/
theorem lpT20890834136t0000 : LpTerminalCertifiedPinned "20890834136_t0000" :=
  ⟨Kepler.LP.M05.T20890834136t0000.pin⟩

/-- `78845552786_t0000`（easy_8#333）
M-05 pin: payload module `Kepler.LP.M05.T78845552786t0000` (packed .dat bound certificate). -/
theorem lpT78845552786t0000 : LpTerminalCertifiedPinned "78845552786_t0000" :=
  ⟨Kepler.LP.M05.T78845552786t0000.pin⟩

/-- `5447229353_t0000`（easy_8#334）
M-05 pin: payload module `Kepler.LP.M05.T5447229353t0000` (packed .dat bound certificate). -/
theorem lpT5447229353t0000 : LpTerminalCertifiedPinned "5447229353_t0000" :=
  ⟨Kepler.LP.M05.T5447229353t0000.pin⟩

/-- `72243889380_t0000`（easy_8#335）
M-05 pin: payload module `Kepler.LP.M05.T72243889380t0000` (packed .dat bound certificate). -/
theorem lpT72243889380t0000 : LpTerminalCertifiedPinned "72243889380_t0000" :=
  ⟨Kepler.LP.M05.T72243889380t0000.pin⟩

/-- `2093303545_t0000`（easy_8#336）
M-05 pin: payload module `Kepler.LP.M05.T2093303545t0000` (packed .dat bound certificate). -/
theorem lpT2093303545t0000 : LpTerminalCertifiedPinned "2093303545_t0000" :=
  ⟨Kepler.LP.M05.T2093303545t0000.pin⟩

/-- `139284263117_t0000`（easy_8#337）
M-05 pin: payload module `Kepler.LP.M05.T139284263117t0000` (packed .dat bound certificate). -/
theorem lpT139284263117t0000 : LpTerminalCertifiedPinned "139284263117_t0000" :=
  ⟨Kepler.LP.M05.T139284263117t0000.pin⟩

/-- `4553584326_t0000`（easy_8#338）
M-05 pin: payload module `Kepler.LP.M05.T4553584326t0000` (packed .dat bound certificate). -/
theorem lpT4553584326t0000 : LpTerminalCertifiedPinned "4553584326_t0000" :=
  ⟨Kepler.LP.M05.T4553584326t0000.pin⟩

/-- `198791215732_t0000`（easy_8#339）
M-05 pin: payload module `Kepler.LP.M05.T198791215732t0000` (packed .dat bound certificate). -/
theorem lpT198791215732t0000 : LpTerminalCertifiedPinned "198791215732_t0000" :=
  ⟨Kepler.LP.M05.T198791215732t0000.pin⟩

/-- `20035642306_t0000`（easy_8#340）
M-05 pin: payload module `Kepler.LP.M05.T20035642306t0000` (packed .dat bound certificate). -/
theorem lpT20035642306t0000 : LpTerminalCertifiedPinned "20035642306_t0000" :=
  ⟨Kepler.LP.M05.T20035642306t0000.pin⟩

/-- `163385542897_t0000`（easy_8#341）
M-05 pin: payload module `Kepler.LP.M05.T163385542897t0000` (packed .dat bound certificate). -/
theorem lpT163385542897t0000 : LpTerminalCertifiedPinned "163385542897_t0000" :=
  ⟨Kepler.LP.M05.T163385542897t0000.pin⟩

/-- `248702478117_t0000`（easy_8#342）
M-05 pin: payload module `Kepler.LP.M05.T248702478117t0000` (packed .dat bound certificate). -/
theorem lpT248702478117t0000 : LpTerminalCertifiedPinned "248702478117_t0000" :=
  ⟨Kepler.LP.M05.T248702478117t0000.pin⟩

/-- `193662869691_t0000`（easy_8#343）
M-05 pin: payload module `Kepler.LP.M05.T193662869691t0000` (packed .dat bound certificate). -/
theorem lpT193662869691t0000 : LpTerminalCertifiedPinned "193662869691_t0000" :=
  ⟨Kepler.LP.M05.T193662869691t0000.pin⟩

/-- `158140047819_t0000`（easy_8#344）
M-05 pin: payload module `Kepler.LP.M05.T158140047819t0000` (packed .dat bound certificate). -/
theorem lpT158140047819t0000 : LpTerminalCertifiedPinned "158140047819_t0000" :=
  ⟨Kepler.LP.M05.T158140047819t0000.pin⟩

/-- `128299139069_t0000`（easy_8#345）
M-05 pin: payload module `Kepler.LP.M05.T128299139069t0000` (packed .dat bound certificate). -/
theorem lpT128299139069t0000 : LpTerminalCertifiedPinned "128299139069_t0000" :=
  ⟨Kepler.LP.M05.T128299139069t0000.pin⟩

/-- `51445959418_t0000`（easy_8#346）
M-05 pin: payload module `Kepler.LP.M05.T51445959418t0000` (packed .dat bound certificate). -/
theorem lpT51445959418t0000 : LpTerminalCertifiedPinned "51445959418_t0000" :=
  ⟨Kepler.LP.M05.T51445959418t0000.pin⟩

/-- `161392908753_t0000`（easy_8#347）
M-05 pin: payload module `Kepler.LP.M05.T161392908753t0000` (packed .dat bound certificate). -/
theorem lpT161392908753t0000 : LpTerminalCertifiedPinned "161392908753_t0000" :=
  ⟨Kepler.LP.M05.T161392908753t0000.pin⟩

/-- `138136453510_t0000`（easy_8#348）
M-05 pin: payload module `Kepler.LP.M05.T138136453510t0000` (packed .dat bound certificate). -/
theorem lpT138136453510t0000 : LpTerminalCertifiedPinned "138136453510_t0000" :=
  ⟨Kepler.LP.M05.T138136453510t0000.pin⟩

/-- `138277784695_t0000`（easy_8#349）
M-05 pin: payload module `Kepler.LP.M05.T138277784695t0000` (packed .dat bound certificate). -/
theorem lpT138277784695t0000 : LpTerminalCertifiedPinned "138277784695_t0000" :=
  ⟨Kepler.LP.M05.T138277784695t0000.pin⟩

/-- `97815305959_t0000`（easy_8#350）
M-05 pin: payload module `Kepler.LP.M05.T97815305959t0000` (packed .dat bound certificate). -/
theorem lpT97815305959t0000 : LpTerminalCertifiedPinned "97815305959_t0000" :=
  ⟨Kepler.LP.M05.T97815305959t0000.pin⟩

/-- `150528469052_t0000`（easy_8#351）
M-05 pin: payload module `Kepler.LP.M05.T150528469052t0000` (packed .dat bound certificate). -/
theorem lpT150528469052t0000 : LpTerminalCertifiedPinned "150528469052_t0000" :=
  ⟨Kepler.LP.M05.T150528469052t0000.pin⟩

/-- `41759326410_t0000`（easy_8#352）
M-05 pin: payload module `Kepler.LP.M05.T41759326410t0000` (packed .dat bound certificate). -/
theorem lpT41759326410t0000 : LpTerminalCertifiedPinned "41759326410_t0000" :=
  ⟨Kepler.LP.M05.T41759326410t0000.pin⟩

/-- `206467709592_t0000`（easy_8#353）
M-05 pin: payload module `Kepler.LP.M05.T206467709592t0000` (packed .dat bound certificate). -/
theorem lpT206467709592t0000 : LpTerminalCertifiedPinned "206467709592_t0000" :=
  ⟨Kepler.LP.M05.T206467709592t0000.pin⟩

/-- `88464934697_t0000`（easy_8#354）
M-05 pin: payload module `Kepler.LP.M05.T88464934697t0000` (packed .dat bound certificate). -/
theorem lpT88464934697t0000 : LpTerminalCertifiedPinned "88464934697_t0000" :=
  ⟨Kepler.LP.M05.T88464934697t0000.pin⟩

/-- `174311293114_t0000`（easy_8#355）
M-05 pin: payload module `Kepler.LP.M05.T174311293114t0000` (packed .dat bound certificate). -/
theorem lpT174311293114t0000 : LpTerminalCertifiedPinned "174311293114_t0000" :=
  ⟨Kepler.LP.M05.T174311293114t0000.pin⟩

/-- `237190215218_t0000`（easy_8#356）
M-05 pin: payload module `Kepler.LP.M05.T237190215218t0000` (packed .dat bound certificate). -/
theorem lpT237190215218t0000 : LpTerminalCertifiedPinned "237190215218_t0000" :=
  ⟨Kepler.LP.M05.T237190215218t0000.pin⟩

/-- `62625301385_t0000`（easy_8#357）
M-05 pin: payload module `Kepler.LP.M05.T62625301385t0000` (packed .dat bound certificate). -/
theorem lpT62625301385t0000 : LpTerminalCertifiedPinned "62625301385_t0000" :=
  ⟨Kepler.LP.M05.T62625301385t0000.pin⟩

/-- `236975457102_t0000`（easy_8#358）
M-05 pin: payload module `Kepler.LP.M05.T236975457102t0000` (packed .dat bound certificate). -/
theorem lpT236975457102t0000 : LpTerminalCertifiedPinned "236975457102_t0000" :=
  ⟨Kepler.LP.M05.T236975457102t0000.pin⟩

/-- `113747308901_t0000`（easy_8#359）
M-05 pin: payload module `Kepler.LP.M05.T113747308901t0000` (packed .dat bound certificate). -/
theorem lpT113747308901t0000 : LpTerminalCertifiedPinned "113747308901_t0000" :=
  ⟨Kepler.LP.M05.T113747308901t0000.pin⟩

/-- `184939156257_t0000`（easy_8#360）
M-05 pin: payload module `Kepler.LP.M05.T184939156257t0000` (packed .dat bound certificate). -/
theorem lpT184939156257t0000 : LpTerminalCertifiedPinned "184939156257_t0000" :=
  ⟨Kepler.LP.M05.T184939156257t0000.pin⟩

/-- `198818869933_t0000`（easy_8#361）
M-05 pin: payload module `Kepler.LP.M05.T198818869933t0000` (packed .dat bound certificate). -/
theorem lpT198818869933t0000 : LpTerminalCertifiedPinned "198818869933_t0000" :=
  ⟨Kepler.LP.M05.T198818869933t0000.pin⟩

/-- `36848896315_t0000`（easy_8#362）
M-05 pin: payload module `Kepler.LP.M05.T36848896315t0000` (packed .dat bound certificate). -/
theorem lpT36848896315t0000 : LpTerminalCertifiedPinned "36848896315_t0000" :=
  ⟨Kepler.LP.M05.T36848896315t0000.pin⟩

/-- `7881388327_t0000`（easy_8#363）
M-05 pin: payload module `Kepler.LP.M05.T7881388327t0000` (packed .dat bound certificate). -/
theorem lpT7881388327t0000 : LpTerminalCertifiedPinned "7881388327_t0000" :=
  ⟨Kepler.LP.M05.T7881388327t0000.pin⟩

/-- `100439902257_t0000`（easy_8#364）
M-05 pin: payload module `Kepler.LP.M05.T100439902257t0000` (packed .dat bound certificate). -/
theorem lpT100439902257t0000 : LpTerminalCertifiedPinned "100439902257_t0000" :=
  ⟨Kepler.LP.M05.T100439902257t0000.pin⟩

/-- `155028261751_t0000`（easy_8#365）
M-05 pin: payload module `Kepler.LP.M05.T155028261751t0000` (packed .dat bound certificate). -/
theorem lpT155028261751t0000 : LpTerminalCertifiedPinned "155028261751_t0000" :=
  ⟨Kepler.LP.M05.T155028261751t0000.pin⟩

/-- `2338155480_t0000`（easy_8#366）
M-05 pin: payload module `Kepler.LP.M05.T2338155480t0000` (packed .dat bound certificate). -/
theorem lpT2338155480t0000 : LpTerminalCertifiedPinned "2338155480_t0000" :=
  ⟨Kepler.LP.M05.T2338155480t0000.pin⟩

/-- `45504363296_t0000`（easy_8#367）
M-05 pin: payload module `Kepler.LP.M05.T45504363296t0000` (packed .dat bound certificate). -/
theorem lpT45504363296t0000 : LpTerminalCertifiedPinned "45504363296_t0000" :=
  ⟨Kepler.LP.M05.T45504363296t0000.pin⟩

/-- `248299093795_t0000`（easy_8#368）
M-05 pin: payload module `Kepler.LP.M05.T248299093795t0000` (packed .dat bound certificate). -/
theorem lpT248299093795t0000 : LpTerminalCertifiedPinned "248299093795_t0000" :=
  ⟨Kepler.LP.M05.T248299093795t0000.pin⟩

/-- `232343918241_t0000`（easy_8#369）
M-05 pin: payload module `Kepler.LP.M05.T232343918241t0000` (packed .dat bound certificate). -/
theorem lpT232343918241t0000 : LpTerminalCertifiedPinned "232343918241_t0000" :=
  ⟨Kepler.LP.M05.T232343918241t0000.pin⟩

/-- `163597788661_t0000`（easy_8#370）
M-05 pin: payload module `Kepler.LP.M05.T163597788661t0000` (packed .dat bound certificate). -/
theorem lpT163597788661t0000 : LpTerminalCertifiedPinned "163597788661_t0000" :=
  ⟨Kepler.LP.M05.T163597788661t0000.pin⟩

/-- `79168990179_t0000`（easy_8#371）
M-05 pin: payload module `Kepler.LP.M05.T79168990179t0000` (packed .dat bound certificate). -/
theorem lpT79168990179t0000 : LpTerminalCertifiedPinned "79168990179_t0000" :=
  ⟨Kepler.LP.M05.T79168990179t0000.pin⟩

theorem lpAllRoot70Pinned : AllLpTerminalCertifiedPinned lpRootIds70 := by
  intro id hid
  simp only [lpRootIds70, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT117407934493t0000
  rcases hid with rfl | hid
  · exact lpT130124008190t0000
  rcases hid with rfl | hid
  · exact lpT205693906946t0000
  rcases hid with rfl | hid
  · exact lpT8665087956t0000
  rcases hid with rfl | hid
  · exact lpT2930947678t0000
  rcases hid with rfl | hid
  · exact lpT190147329499t0000
  rcases hid with rfl | hid
  · exact lpT66221080760t0000
  rcases hid with rfl | hid
  · exact lpT21079347233t0000
  rcases hid with rfl | hid
  · exact lpT196027126326t0000
  rcases hid with rfl | hid
  · exact lpT155624034862t0000
  rcases hid with rfl | hid
  · exact lpT135273618566t0000
  rcases hid with rfl | hid
  · exact lpT67797470390t0000
  rcases hid with rfl | hid
  · exact lpT141899965720t0000
  rcases hid with rfl | hid
  · exact lpT2598773409t0000
  rcases hid with rfl | hid
  · exact lpT133667429289t0000
  rcases hid with rfl | hid
  · exact lpT21260119589t0000
  rcases hid with rfl | hid
  · exact lpT135366299198t0000
  rcases hid with rfl | hid
  · exact lpT40491347161t0000
  rcases hid with rfl | hid
  · exact lpT21408041967t0000
  rcases hid with rfl | hid
  · exact lpT47581394796t0000
  rcases hid with rfl | hid
  · exact lpT205883728516t0000
  rcases hid with rfl | hid
  · exact lpT215708768460t0000
  rcases hid with rfl | hid
  · exact lpT11969109328t0000
  rcases hid with rfl | hid
  · exact lpT6364034414t0000
  rcases hid with rfl | hid
  · exact lpT144706756672t0000
  rcases hid with rfl | hid
  · exact lpT71570774252t0000
  rcases hid with rfl | hid
  · exact lpT20372039597t0000
  rcases hid with rfl | hid
  · exact lpT16398719772t0000
  rcases hid with rfl | hid
  · exact lpT114199860466t0000
  rcases hid with rfl | hid
  · exact lpT232452959384t0000
  rcases hid with rfl | hid
  · exact lpT155273910543t0000
  rcases hid with rfl | hid
  · exact lpT57285843940t0000
  rcases hid with rfl | hid
  · exact lpT126591600902t0000
  rcases hid with rfl | hid
  · exact lpT52717714541t0000
  rcases hid with rfl | hid
  · exact lpT231039930118t0000
  rcases hid with rfl | hid
  · exact lpT70460770274t0000
  rcases hid with rfl | hid
  · exact lpT1706341459t0000
  rcases hid with rfl | hid
  · exact lpT26097482033t0000
  rcases hid with rfl | hid
  · exact lpT113836607122t0000
  rcases hid with rfl | hid
  · exact lpT65720180894t0000
  rcases hid with rfl | hid
  · exact lpT180905726396t0000
  rcases hid with rfl | hid
  · exact lpT140808284214t0000
  rcases hid with rfl | hid
  · exact lpT39379985680t0000
  rcases hid with rfl | hid
  · exact lpT82795189678t0000
  rcases hid with rfl | hid
  · exact lpT233054550792t0000
  rcases hid with rfl | hid
  · exact lpT15832980448t0000
  rcases hid with rfl | hid
  · exact lpT55814514317t0000
  rcases hid with rfl | hid
  · exact lpT110273927983t0000
  rcases hid with rfl | hid
  · exact lpT189984581259t0000
  rcases hid with rfl | hid
  · exact lpT57355155504t0000
  rcases hid with rfl | hid
  · exact lpT60897507524t0000
  rcases hid with rfl | hid
  · exact lpT76291740956t0000
  rcases hid with rfl | hid
  · exact lpT251641416148t0000
  rcases hid with rfl | hid
  · exact lpT89259258831t0000
  rcases hid with rfl | hid
  · exact lpT95358439952t0000
  rcases hid with rfl | hid
  · exact lpT67110670563t0000
  rcases hid with rfl | hid
  · exact lpT228069793081t0000
  rcases hid with rfl | hid
  · exact lpT97015674125t0000
  rcases hid with rfl | hid
  · exact lpT214999854571t0000
  rcases hid with rfl | hid
  · exact lpT68977953199t0000
  rcases hid with rfl | hid
  · exact lpT197817190933t0000
  rcases hid with rfl | hid
  · exact lpT125380998713t0000
  rcases hid with rfl | hid
  · exact lpT180662899801t0000
  rcases hid with rfl | hid
  · exact lpT101335106872t0000
  rcases hid with rfl | hid
  · exact lpT148856025101t0000
  rcases hid with rfl | hid
  · exact lpT222890133932t0000
  rcases hid with rfl | hid
  · exact lpT240320726525t0000
  rcases hid with rfl | hid
  · exact lpT151049576563t0000
  rcases hid with rfl | hid
  · exact lpT77853319564t0000
  rcases hid with rfl | hid
  · exact lpT169361579891t0000
  rcases hid with rfl | hid
  · exact lpT143309498500t0000
  rcases hid with rfl | hid
  · exact lpT38682742847t0000
  rcases hid with rfl | hid
  · exact lpT121526552328t0000
  rcases hid with rfl | hid
  · exact lpT241755453345t0000
  rcases hid with rfl | hid
  · exact lpT64740858419t0000
  rcases hid with rfl | hid
  · exact lpT232504183961t0000
  rcases hid with rfl | hid
  · exact lpT8661059735t0000
  rcases hid with rfl | hid
  · exact lpT199616337304t0000
  rcases hid with rfl | hid
  · exact lpT117891847385t0000
  rcases hid with rfl | hid
  · exact lpT217931327908t0000
  rcases hid with rfl | hid
  · exact lpT210935670528t0000
  rcases hid with rfl | hid
  · exact lpT1905147450t0000
  rcases hid with rfl | hid
  · exact lpT161903215245t0000
  rcases hid with rfl | hid
  · exact lpT72308604219t0000
  rcases hid with rfl | hid
  · exact lpT64711334582t0000
  rcases hid with rfl | hid
  · exact lpT246423683562t0000
  rcases hid with rfl | hid
  · exact lpT190407582128t0000
  rcases hid with rfl | hid
  · exact lpT135391225139t0000
  rcases hid with rfl | hid
  · exact lpT241950098822t0000
  rcases hid with rfl | hid
  · exact lpT95976797533t0000
  rcases hid with rfl | hid
  · exact lpT64038398902t0000
  rcases hid with rfl | hid
  · exact lpT32319590137t0000
  rcases hid with rfl | hid
  · exact lpT175676578979t0000
  rcases hid with rfl | hid
  · exact lpT171714383668t0000
  rcases hid with rfl | hid
  · exact lpT101569760783t0000
  rcases hid with rfl | hid
  · exact lpT79474645225t0000
  rcases hid with rfl | hid
  · exact lpT140225286620t0000
  rcases hid with rfl | hid
  · exact lpT11577499706t0000
  rcases hid with rfl | hid
  · exact lpT129597772617t0000
  rcases hid with rfl | hid
  · exact lpT95931854178t0000
  rcases hid with rfl | hid
  · exact lpT212445112695t0000
  rcases hid with rfl | hid
  · exact lpT151588617987t0000
  rcases hid with rfl | hid
  · exact lpT1350996700t0000
  rcases hid with rfl | hid
  · exact lpT198297724547t0000
  rcases hid with rfl | hid
  · exact lpT47981517285t0000
  rcases hid with rfl | hid
  · exact lpT224019238765t0000
  rcases hid with rfl | hid
  · exact lpT42886207526t0000
  rcases hid with rfl | hid
  · exact lpT232248868827t0000
  rcases hid with rfl | hid
  · exact lpT230820893814t0000
  rcases hid with rfl | hid
  · exact lpT137321981021t0000
  rcases hid with rfl | hid
  · exact lpT79852118644t0000
  rcases hid with rfl | hid
  · exact lpT36106293941t0000
  rcases hid with rfl | hid
  · exact lpT221330516219t0000
  rcases hid with rfl | hid
  · exact lpT225160068068t0000
  rcases hid with rfl | hid
  · exact lpT32351145528t0000
  rcases hid with rfl | hid
  · exact lpT166490337590t0000
  rcases hid with rfl | hid
  · exact lpT110480260180t0000
  rcases hid with rfl | hid
  · exact lpT140864767024t0000
  rcases hid with rfl | hid
  · exact lpT22728119105t0000
  rcases hid with rfl | hid
  · exact lpT185535329586t0000
  rcases hid with rfl | hid
  · exact lpT221992763233t0000
  rcases hid with rfl | hid
  · exact lpT208001912775t0000
  rcases hid with rfl | hid
  · exact lpT191622075284t0000
  rcases hid with rfl | hid
  · exact lpT60281684954t0000
  rcases hid with rfl | hid
  · exact lpT51785703485t0000
  rcases hid with rfl | hid
  · exact lpT107415726471t0000
  rcases hid with rfl | hid
  · exact lpT244090116722t0000
  rcases hid with rfl | hid
  · exact lpT31565318228t0000
  rcases hid with rfl | hid
  · exact lpT116353859654t0000
  rcases hid with rfl | hid
  · exact lpT180945449613t0000
  rcases hid with rfl | hid
  · exact lpT103566096247t0000
  rcases hid with rfl | hid
  · exact lpT121950445690t0000
  rcases hid with rfl | hid
  · exact lpT13739095260t0000
  rcases hid with rfl | hid
  · exact lpT65229782882t0000
  rcases hid with rfl | hid
  · exact lpT35318917094t0000
  rcases hid with rfl | hid
  · exact lpT231629242054t0000
  rcases hid with rfl | hid
  · exact lpT231752045696t0000
  rcases hid with rfl | hid
  · exact lpT240476821449t0000
  rcases hid with rfl | hid
  · exact lpT84189561249t0000
  rcases hid with rfl | hid
  · exact lpT7286798210t0000
  rcases hid with rfl | hid
  · exact lpT158331348340t0000
  rcases hid with rfl | hid
  · exact lpT208070986762t0000
  rcases hid with rfl | hid
  · exact lpT245500226540t0000
  rcases hid with rfl | hid
  · exact lpT181799698110t0000
  rcases hid with rfl | hid
  · exact lpT247521349918t0000
  rcases hid with rfl | hid
  · exact lpT36617271990t0000
  rcases hid with rfl | hid
  · exact lpT115820210961t0000
  rcases hid with rfl | hid
  · exact lpT43430765291t0000
  rcases hid with rfl | hid
  · exact lpT71488894948t0000
  rcases hid with rfl | hid
  · exact lpT131043655418t0000
  rcases hid with rfl | hid
  · exact lpT113329855261t0000
  rcases hid with rfl | hid
  · exact lpT43552299316t0000
  rcases hid with rfl | hid
  · exact lpT4921092812t0000
  rcases hid with rfl | hid
  · exact lpT243975287754t0000
  rcases hid with rfl | hid
  · exact lpT7271538864t0000
  rcases hid with rfl | hid
  · exact lpT17399844163t0000
  rcases hid with rfl | hid
  · exact lpT12369934751t0000
  rcases hid with rfl | hid
  · exact lpT24311717145t0000
  rcases hid with rfl | hid
  · exact lpT120708159581t0000
  rcases hid with rfl | hid
  · exact lpT244043690950t0000
  rcases hid with rfl | hid
  · exact lpT14049442586t0000
  rcases hid with rfl | hid
  · exact lpT96758166077t0000
  rcases hid with rfl | hid
  · exact lpT204300706661t0000
  rcases hid with rfl | hid
  · exact lpT48871738251t0000
  rcases hid with rfl | hid
  · exact lpT166900137974t0000
  rcases hid with rfl | hid
  · exact lpT242515137607t0000
  rcases hid with rfl | hid
  · exact lpT250152414111t0000
  rcases hid with rfl | hid
  · exact lpT251395534080t0000
  rcases hid with rfl | hid
  · exact lpT35592721584t0000
  rcases hid with rfl | hid
  · exact lpT231407418327t0000
  rcases hid with rfl | hid
  · exact lpT105850075537t0000
  rcases hid with rfl | hid
  · exact lpT40872400266t0000
  rcases hid with rfl | hid
  · exact lpT95319170065t0000
  rcases hid with rfl | hid
  · exact lpT177263501483t0000
  rcases hid with rfl | hid
  · exact lpT30291054158t0000
  rcases hid with rfl | hid
  · exact lpT225629117984t0000
  rcases hid with rfl | hid
  · exact lpT61362144199t0000
  rcases hid with rfl | hid
  · exact lpT109343022185t0000
  rcases hid with rfl | hid
  · exact lpT132875986523t0000
  rcases hid with rfl | hid
  · exact lpT155845670180t0000
  rcases hid with rfl | hid
  · exact lpT170883528700t0000
  rcases hid with rfl | hid
  · exact lpT34751354645t0000
  rcases hid with rfl | hid
  · exact lpT8236631118t0000
  rcases hid with rfl | hid
  · exact lpT806282923t0000
  rcases hid with rfl | hid
  · exact lpT194947709413t0000
  rcases hid with rfl | hid
  · exact lpT116805104245t0000
  rcases hid with rfl | hid
  · exact lpT8815246860t0000
  rcases hid with rfl | hid
  · exact lpT232537233099t0000
  rcases hid with rfl | hid
  · exact lpT157635184144t0000
  rcases hid with rfl | hid
  · exact lpT129285607198t0000
  rcases hid with rfl | hid
  · exact lpT198279700822t0000
  rcases hid with rfl | hid
  · exact lpT78093226984t0000
  rcases hid with rfl | hid
  · exact lpT108614715732t0000
  rcases hid with rfl | hid
  · exact lpT78163505104t0000
  rcases hid with rfl | hid
  · exact lpT115863794644t0000
  rcases hid with rfl | hid
  · exact lpT182936483857t0000
  rcases hid with rfl | hid
  · exact lpT64909429283t0000
  rcases hid with rfl | hid
  · exact lpT179931195269t0000
  rcases hid with rfl | hid
  · exact lpT81856649590t0000
  rcases hid with rfl | hid
  · exact lpT56397131268t0000
  rcases hid with rfl | hid
  · exact lpT115632177677t0000
  rcases hid with rfl | hid
  · exact lpT8928023977t0000
  rcases hid with rfl | hid
  · exact lpT225408508575t0000
  rcases hid with rfl | hid
  · exact lpT26052467998t0000
  rcases hid with rfl | hid
  · exact lpT247922550023t0000
  rcases hid with rfl | hid
  · exact lpT66172775964t0000
  rcases hid with rfl | hid
  · exact lpT152738238533t0000
  rcases hid with rfl | hid
  · exact lpT106064849760t0000
  rcases hid with rfl | hid
  · exact lpT128466492983t0000
  rcases hid with rfl | hid
  · exact lpT29939307031t0000
  rcases hid with rfl | hid
  · exact lpT20890834136t0000
  rcases hid with rfl | hid
  · exact lpT78845552786t0000
  rcases hid with rfl | hid
  · exact lpT5447229353t0000
  rcases hid with rfl | hid
  · exact lpT72243889380t0000
  rcases hid with rfl | hid
  · exact lpT2093303545t0000
  rcases hid with rfl | hid
  · exact lpT139284263117t0000
  rcases hid with rfl | hid
  · exact lpT4553584326t0000
  rcases hid with rfl | hid
  · exact lpT198791215732t0000
  rcases hid with rfl | hid
  · exact lpT20035642306t0000
  rcases hid with rfl | hid
  · exact lpT163385542897t0000
  rcases hid with rfl | hid
  · exact lpT248702478117t0000
  rcases hid with rfl | hid
  · exact lpT193662869691t0000
  rcases hid with rfl | hid
  · exact lpT158140047819t0000
  rcases hid with rfl | hid
  · exact lpT128299139069t0000
  rcases hid with rfl | hid
  · exact lpT51445959418t0000
  rcases hid with rfl | hid
  · exact lpT161392908753t0000
  rcases hid with rfl | hid
  · exact lpT138136453510t0000
  rcases hid with rfl | hid
  · exact lpT138277784695t0000
  rcases hid with rfl | hid
  · exact lpT97815305959t0000
  rcases hid with rfl | hid
  · exact lpT150528469052t0000
  rcases hid with rfl | hid
  · exact lpT41759326410t0000
  rcases hid with rfl | hid
  · exact lpT206467709592t0000
  rcases hid with rfl | hid
  · exact lpT88464934697t0000
  rcases hid with rfl | hid
  · exact lpT174311293114t0000
  rcases hid with rfl | hid
  · exact lpT237190215218t0000
  rcases hid with rfl | hid
  · exact lpT62625301385t0000
  rcases hid with rfl | hid
  · exact lpT236975457102t0000
  rcases hid with rfl | hid
  · exact lpT113747308901t0000
  rcases hid with rfl | hid
  · exact lpT184939156257t0000
  rcases hid with rfl | hid
  · exact lpT198818869933t0000
  rcases hid with rfl | hid
  · exact lpT36848896315t0000
  rcases hid with rfl | hid
  · exact lpT7881388327t0000
  rcases hid with rfl | hid
  · exact lpT100439902257t0000
  rcases hid with rfl | hid
  · exact lpT155028261751t0000
  rcases hid with rfl | hid
  · exact lpT2338155480t0000
  rcases hid with rfl | hid
  · exact lpT45504363296t0000
  rcases hid with rfl | hid
  · exact lpT248299093795t0000
  rcases hid with rfl | hid
  · exact lpT232343918241t0000
  rcases hid with rfl | hid
  · exact lpT163597788661t0000
  rcases hid with rfl | hnil
  · exact lpT79168990179t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot70 : AllLpTerminalCertified lpRootIds70 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot70Pinned

end Kepler.Text.LP
