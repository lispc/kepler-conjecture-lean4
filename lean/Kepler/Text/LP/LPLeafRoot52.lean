/-
  Kepler/Text/LP/LPLeafRoot52 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T248944432729t0000
import Kepler.LP.M05.T148499131088t0000
import Kepler.LP.M05.T104856196733t0000
import Kepler.LP.M05.T156961640404t0000
import Kepler.LP.M05.T173938643621t0000
import Kepler.LP.M05.T167905406331t0000
import Kepler.LP.M05.T92744162160t0000
import Kepler.LP.M05.T112703311310t0000
import Kepler.LP.M05.T218109966886t0000
import Kepler.LP.M05.T98432671098t0000
import Kepler.LP.M05.T39975788790t0000
import Kepler.LP.M05.T202278146511t0000
import Kepler.LP.M05.T97286133003t0000
import Kepler.LP.M05.T194293225797t0000
import Kepler.LP.M05.T196732182352t0000
import Kepler.LP.M05.T80185357716t0000
import Kepler.LP.M05.T31925646273t0000
import Kepler.LP.M05.T237157104098t0000
import Kepler.LP.M05.T147617427936t0000
import Kepler.LP.M05.T214413824625t0000
import Kepler.LP.M05.T18374365762t0000
import Kepler.LP.M05.T56581527422t0000
import Kepler.LP.M05.T154646617178t0000
import Kepler.LP.M05.T182594816488t0000
import Kepler.LP.M05.T10216187164t0000
import Kepler.LP.M05.T65889076505t0000
import Kepler.LP.M05.T160178873251t0000
import Kepler.LP.M05.T133322074246t0000
import Kepler.LP.M05.T154061522442t0000
import Kepler.LP.M05.T49316607569t0000
import Kepler.LP.M05.T96309090284t0000
import Kepler.LP.M05.T60459136488t0000
import Kepler.LP.M05.T222639319117t0000
import Kepler.LP.M05.T179375385723t0000
import Kepler.LP.M05.T13499899758t0000
import Kepler.LP.M05.T90172142209t0000
import Kepler.LP.M05.T123179820310t0000
import Kepler.LP.M05.T104183705151t0000
import Kepler.LP.M05.T167564467208t0000
import Kepler.LP.M05.T192918798500t0000
import Kepler.LP.M05.T134721964635t0000
import Kepler.LP.M05.T250918008472t0000
import Kepler.LP.M05.T60550129111t0000
import Kepler.LP.M05.T130361279094t0000
import Kepler.LP.M05.T29396239413t0000
import Kepler.LP.M05.T50437186274t0000
import Kepler.LP.M05.T70286550637t0000
import Kepler.LP.M05.T4834013985t0000
import Kepler.LP.M05.T179959176070t0000
import Kepler.LP.M05.T231682055426t0000
import Kepler.LP.M05.T234779909352t0000
import Kepler.LP.M05.T129254087338t0000
import Kepler.LP.M05.T77147659960t0000
import Kepler.LP.M05.T67464978533t0000
import Kepler.LP.M05.T86056730028t0000
import Kepler.LP.M05.T199301919242t0000
import Kepler.LP.M05.T50470177236t0000
import Kepler.LP.M05.T163088101580t0000
import Kepler.LP.M05.T246989599637t0000
import Kepler.LP.M05.T149900812706t0000
import Kepler.LP.M05.T118546463343t0000
import Kepler.LP.M05.T157650734782t0000
import Kepler.LP.M05.T153786043733t0000
import Kepler.LP.M05.T46574011928t0000
import Kepler.LP.M05.T100870923816t0000
import Kepler.LP.M05.T184484500516t0000
import Kepler.LP.M05.T4999387051t0000
import Kepler.LP.M05.T148941013562t0000
import Kepler.LP.M05.T245574832065t0000
import Kepler.LP.M05.T167806803675t0000
import Kepler.LP.M05.T189584305669t0000
import Kepler.LP.M05.T232871850661t0000
import Kepler.LP.M05.T11583006762t0000
import Kepler.LP.M05.T152882562421t0000
import Kepler.LP.M05.T196325517797t0000
import Kepler.LP.M05.T138013542134t0000
import Kepler.LP.M05.T158839078181t0000
import Kepler.LP.M05.T146978090677t0000
import Kepler.LP.M05.T129154206078t0000
import Kepler.LP.M05.T195399441309t0000
import Kepler.LP.M05.T12672293886t0000
import Kepler.LP.M05.T181131817646t0000
import Kepler.LP.M05.T58425338324t0000
import Kepler.LP.M05.T26939105909t0000
import Kepler.LP.M05.T208192928720t0000
import Kepler.LP.M05.T122952481929t0000
import Kepler.LP.M05.T198037486480t0000
import Kepler.LP.M05.T82214932146t0000
import Kepler.LP.M05.T43302499497t0000
import Kepler.LP.M05.T154830969356t0000
import Kepler.LP.M05.T115837294058t0000
import Kepler.LP.M05.T51482755801t0000
import Kepler.LP.M05.T23181615736t0000
import Kepler.LP.M05.T109443344130t0000
import Kepler.LP.M05.T139477821657t0000
import Kepler.LP.M05.T76064274680t0000
import Kepler.LP.M05.T43543069679t0000
import Kepler.LP.M05.T188848575007t0000
import Kepler.LP.M05.T82252732214t0000
import Kepler.LP.M05.T189632428072t0000
import Kepler.LP.M05.T114123262701t0000
import Kepler.LP.M05.T38321436034t0000
import Kepler.LP.M05.T36457116401t0000
import Kepler.LP.M05.T28055658386t0000
import Kepler.LP.M05.T219582057870t0000
import Kepler.LP.M05.T233820289860t0000
import Kepler.LP.M05.T114519690772t0000
import Kepler.LP.M05.T105349443916t0000
import Kepler.LP.M05.T218713857848t0000
import Kepler.LP.M05.T192496780062t0000
import Kepler.LP.M05.T167023745986t0000
import Kepler.LP.M05.T67251845830t0000
import Kepler.LP.M05.T146201129310t0000
import Kepler.LP.M05.T146822675311t0000
import Kepler.LP.M05.T182265945592t0000
import Kepler.LP.M05.T61618476022t0000
import Kepler.LP.M05.T76705707037t0000
import Kepler.LP.M05.T164722148100t0000
import Kepler.LP.M05.T207632039315t0000
import Kepler.LP.M05.T226633112506t0000
import Kepler.LP.M05.T184127996798t0000
import Kepler.LP.M05.T127956409582t0000
import Kepler.LP.M05.T8810837271t0000
import Kepler.LP.M05.T38634190110t0000
import Kepler.LP.M05.T3195306343t0000
import Kepler.LP.M05.T46001988737t0000
import Kepler.LP.M05.T142265137689t0000
import Kepler.LP.M05.T222922489420t0000
import Kepler.LP.M05.T228211146311t0000
import Kepler.LP.M05.T143074275910t0000
import Kepler.LP.M05.T144609373932t0000
import Kepler.LP.M05.T19122531329t0000
import Kepler.LP.M05.T88164141177t0000
import Kepler.LP.M05.T117245943081t0000
import Kepler.LP.M05.T214849612991t0000
import Kepler.LP.M05.T157147903425t0000
import Kepler.LP.M05.T102707736369t0000
import Kepler.LP.M05.T52436964034t0000
import Kepler.LP.M05.T65857826342t0000
import Kepler.LP.M05.T132445013175t0000
import Kepler.LP.M05.T131798389755t0000
import Kepler.LP.M05.T6896240695t0000
import Kepler.LP.M05.T27405456401t0000
import Kepler.LP.M05.T154580579458t0000
import Kepler.LP.M05.T125836661890t0000
import Kepler.LP.M05.T224580425049t0000
import Kepler.LP.M05.T130202901902t0000
import Kepler.LP.M05.T10693878727t0000
import Kepler.LP.M05.T172643414748t0000
import Kepler.LP.M05.T24439196187t0000
import Kepler.LP.M05.T9212340173t0000
import Kepler.LP.M05.T78745065323t0000
import Kepler.LP.M05.T28725392551t0000
import Kepler.LP.M05.T229982653839t0000
import Kepler.LP.M05.T14425740894t0000
import Kepler.LP.M05.T226155279924t0000
import Kepler.LP.M05.T174178374643t0000
import Kepler.LP.M05.T229392985105t0000
import Kepler.LP.M05.T251710774323t0000
import Kepler.LP.M05.T96274031130t0000
import Kepler.LP.M05.T133464738927t0000
import Kepler.LP.M05.T14438976267t0000
import Kepler.LP.M05.T29803374745t0000
import Kepler.LP.M05.T1050101503t0000
import Kepler.LP.M05.T163899249377t0000
import Kepler.LP.M05.T25265468541t0000
import Kepler.LP.M05.T72122737805t0000
import Kepler.LP.M05.T144551265842t0000
import Kepler.LP.M05.T142124167490t0000
import Kepler.LP.M05.T130930249767t0000
import Kepler.LP.M05.T101765332376t0000
import Kepler.LP.M05.T151136181178t0000
import Kepler.LP.M05.T135421193097t0000
import Kepler.LP.M05.T160744222416t0000
import Kepler.LP.M05.T215620529166t0000
import Kepler.LP.M05.T238914854026t0000
import Kepler.LP.M05.T50787183174t0000
import Kepler.LP.M05.T103575822538t0000
import Kepler.LP.M05.T126173370722t0000
import Kepler.LP.M05.T220348727926t0000
import Kepler.LP.M05.T168815951322t0000
import Kepler.LP.M05.T223209654290t0000
import Kepler.LP.M05.T148708415644t0000
import Kepler.LP.M05.T73246602670t0000
import Kepler.LP.M05.T25923185518t0000
import Kepler.LP.M05.T95105503065t0000
import Kepler.LP.M05.T77040483092t0000
import Kepler.LP.M05.T124372143406t0000
import Kepler.LP.M05.T84942841119t0000
import Kepler.LP.M05.T188988337807t0000
import Kepler.LP.M05.T247308158264t0000
import Kepler.LP.M05.T20999902868t0000
import Kepler.LP.M05.T211546066407t0000
import Kepler.LP.M05.T191562182951t0000
import Kepler.LP.M05.T251209732967t0000
import Kepler.LP.M05.T8210216107t0000
import Kepler.LP.M05.T88320529642t0000
import Kepler.LP.M05.T163759606302t0000
import Kepler.LP.M05.T68882576948t0000
import Kepler.LP.M05.T106168004242t0000
import Kepler.LP.M05.T128881616379t0000
import Kepler.LP.M05.T168941837467t0000
import Kepler.LP.M05.T195109012810t0000
import Kepler.LP.M05.T48961373404t0000
import Kepler.LP.M05.T3158981639t0000
import Kepler.LP.M05.T237118771020t0000
import Kepler.LP.M05.T86121540203t0000
import Kepler.LP.M05.T211202636201t0000
import Kepler.LP.M05.T65356194794t0000
import Kepler.LP.M05.T35249808201t0000
import Kepler.LP.M05.T77185543149t0000
import Kepler.LP.M05.T44618454983t0000
import Kepler.LP.M05.T126208711933t0000
import Kepler.LP.M05.T47166144886t0000
import Kepler.LP.M05.T191608643561t0000
import Kepler.LP.M05.T245847720400t0000
import Kepler.LP.M05.T173182332664t0000
import Kepler.LP.M05.T238749024455t0000
import Kepler.LP.M05.T137512782048t0000
import Kepler.LP.M05.T130006225532t0000
import Kepler.LP.M05.T84484168907t0000
import Kepler.LP.M05.T43440436069t0000
import Kepler.LP.M05.T182429269100t0000
import Kepler.LP.M05.T85964564028t0000
import Kepler.LP.M05.T174024623028t0000
import Kepler.LP.M05.T22544058670t0000
import Kepler.LP.M05.T196177273101t0000
import Kepler.LP.M05.T154594657197t0000
import Kepler.LP.M05.T113460579441t0000
import Kepler.LP.M05.T15188812039t0000
import Kepler.LP.M05.T152408428350t0000
import Kepler.LP.M05.T92066797801t0000
import Kepler.LP.M05.T233367454849t0000
import Kepler.LP.M05.T93150608480t0000
import Kepler.LP.M05.T245296047775t0000
import Kepler.LP.M05.T174102788692t0000
import Kepler.LP.M05.T231202786691t0000
import Kepler.LP.M05.T223014387899t0000
import Kepler.LP.M05.T250372705121t0000
import Kepler.LP.M05.T23139744483t0000
import Kepler.LP.M05.T32093245661t0000
import Kepler.LP.M05.T86324340346t0000
import Kepler.LP.M05.T170297150456t0000
import Kepler.LP.M05.T52296628513t0000
import Kepler.LP.M05.T164437621294t0000
import Kepler.LP.M05.T7572745847t0000
import Kepler.LP.M05.T78383829510t0000
import Kepler.LP.M05.T27194452205t0000
import Kepler.LP.M05.T30040807742t0000
import Kepler.LP.M05.T164202361427t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `248944432729_t0000`（easy_23#805）
M-05 pin: payload module `Kepler.LP.M05.T248944432729t0000` (packed .dat bound certificate). -/
theorem lpT248944432729t0000 : LpTerminalCertifiedPinned "248944432729_t0000" :=
  ⟨Kepler.LP.M05.T248944432729t0000.pin⟩

/-- `148499131088_t0000`（easy_23#806）
M-05 pin: payload module `Kepler.LP.M05.T148499131088t0000` (packed .dat bound certificate). -/
theorem lpT148499131088t0000 : LpTerminalCertifiedPinned "148499131088_t0000" :=
  ⟨Kepler.LP.M05.T148499131088t0000.pin⟩

/-- `104856196733_t0000`（easy_23#807）
M-05 pin: payload module `Kepler.LP.M05.T104856196733t0000` (packed .dat bound certificate). -/
theorem lpT104856196733t0000 : LpTerminalCertifiedPinned "104856196733_t0000" :=
  ⟨Kepler.LP.M05.T104856196733t0000.pin⟩

/-- `156961640404_t0000`（easy_23#808）
M-05 pin: payload module `Kepler.LP.M05.T156961640404t0000` (packed .dat bound certificate). -/
theorem lpT156961640404t0000 : LpTerminalCertifiedPinned "156961640404_t0000" :=
  ⟨Kepler.LP.M05.T156961640404t0000.pin⟩

/-- `173938643621_t0000`（easy_23#809）
M-05 pin: payload module `Kepler.LP.M05.T173938643621t0000` (packed .dat bound certificate). -/
theorem lpT173938643621t0000 : LpTerminalCertifiedPinned "173938643621_t0000" :=
  ⟨Kepler.LP.M05.T173938643621t0000.pin⟩

/-- `167905406331_t0000`（easy_23#810）
M-05 pin: payload module `Kepler.LP.M05.T167905406331t0000` (packed .dat bound certificate). -/
theorem lpT167905406331t0000 : LpTerminalCertifiedPinned "167905406331_t0000" :=
  ⟨Kepler.LP.M05.T167905406331t0000.pin⟩

/-- `92744162160_t0000`（easy_23#811）
M-05 pin: payload module `Kepler.LP.M05.T92744162160t0000` (packed .dat bound certificate). -/
theorem lpT92744162160t0000 : LpTerminalCertifiedPinned "92744162160_t0000" :=
  ⟨Kepler.LP.M05.T92744162160t0000.pin⟩

/-- `112703311310_t0000`（easy_23#812）
M-05 pin: payload module `Kepler.LP.M05.T112703311310t0000` (packed .dat bound certificate). -/
theorem lpT112703311310t0000 : LpTerminalCertifiedPinned "112703311310_t0000" :=
  ⟨Kepler.LP.M05.T112703311310t0000.pin⟩

/-- `218109966886_t0000`（easy_23#813）
M-05 pin: payload module `Kepler.LP.M05.T218109966886t0000` (packed .dat bound certificate). -/
theorem lpT218109966886t0000 : LpTerminalCertifiedPinned "218109966886_t0000" :=
  ⟨Kepler.LP.M05.T218109966886t0000.pin⟩

/-- `98432671098_t0000`（easy_23#814）
M-05 pin: payload module `Kepler.LP.M05.T98432671098t0000` (packed .dat bound certificate). -/
theorem lpT98432671098t0000 : LpTerminalCertifiedPinned "98432671098_t0000" :=
  ⟨Kepler.LP.M05.T98432671098t0000.pin⟩

/-- `39975788790_t0000`（easy_23#815）
M-05 pin: payload module `Kepler.LP.M05.T39975788790t0000` (packed .dat bound certificate). -/
theorem lpT39975788790t0000 : LpTerminalCertifiedPinned "39975788790_t0000" :=
  ⟨Kepler.LP.M05.T39975788790t0000.pin⟩

/-- `202278146511_t0000`（easy_23#816）
M-05 pin: payload module `Kepler.LP.M05.T202278146511t0000` (packed .dat bound certificate). -/
theorem lpT202278146511t0000 : LpTerminalCertifiedPinned "202278146511_t0000" :=
  ⟨Kepler.LP.M05.T202278146511t0000.pin⟩

/-- `97286133003_t0000`（easy_23#817）
M-05 pin: payload module `Kepler.LP.M05.T97286133003t0000` (packed .dat bound certificate). -/
theorem lpT97286133003t0000 : LpTerminalCertifiedPinned "97286133003_t0000" :=
  ⟨Kepler.LP.M05.T97286133003t0000.pin⟩

/-- `194293225797_t0000`（easy_23#818）
M-05 pin: payload module `Kepler.LP.M05.T194293225797t0000` (packed .dat bound certificate). -/
theorem lpT194293225797t0000 : LpTerminalCertifiedPinned "194293225797_t0000" :=
  ⟨Kepler.LP.M05.T194293225797t0000.pin⟩

/-- `196732182352_t0000`（easy_23#819）
M-05 pin: payload module `Kepler.LP.M05.T196732182352t0000` (packed .dat bound certificate). -/
theorem lpT196732182352t0000 : LpTerminalCertifiedPinned "196732182352_t0000" :=
  ⟨Kepler.LP.M05.T196732182352t0000.pin⟩

/-- `80185357716_t0000`（easy_23#820）
M-05 pin: payload module `Kepler.LP.M05.T80185357716t0000` (packed .dat bound certificate). -/
theorem lpT80185357716t0000 : LpTerminalCertifiedPinned "80185357716_t0000" :=
  ⟨Kepler.LP.M05.T80185357716t0000.pin⟩

/-- `31925646273_t0000`（easy_23#821）
M-05 pin: payload module `Kepler.LP.M05.T31925646273t0000` (packed .dat bound certificate). -/
theorem lpT31925646273t0000 : LpTerminalCertifiedPinned "31925646273_t0000" :=
  ⟨Kepler.LP.M05.T31925646273t0000.pin⟩

/-- `237157104098_t0000`（easy_23#822）
M-05 pin: payload module `Kepler.LP.M05.T237157104098t0000` (packed .dat bound certificate). -/
theorem lpT237157104098t0000 : LpTerminalCertifiedPinned "237157104098_t0000" :=
  ⟨Kepler.LP.M05.T237157104098t0000.pin⟩

/-- `147617427936_t0000`（easy_23#823）
M-05 pin: payload module `Kepler.LP.M05.T147617427936t0000` (packed .dat bound certificate). -/
theorem lpT147617427936t0000 : LpTerminalCertifiedPinned "147617427936_t0000" :=
  ⟨Kepler.LP.M05.T147617427936t0000.pin⟩

/-- `214413824625_t0000`（easy_23#824）
M-05 pin: payload module `Kepler.LP.M05.T214413824625t0000` (packed .dat bound certificate). -/
theorem lpT214413824625t0000 : LpTerminalCertifiedPinned "214413824625_t0000" :=
  ⟨Kepler.LP.M05.T214413824625t0000.pin⟩

/-- `18374365762_t0000`（easy_23#825）
M-05 pin: payload module `Kepler.LP.M05.T18374365762t0000` (packed .dat bound certificate). -/
theorem lpT18374365762t0000 : LpTerminalCertifiedPinned "18374365762_t0000" :=
  ⟨Kepler.LP.M05.T18374365762t0000.pin⟩

/-- `56581527422_t0000`（easy_23#826）
M-05 pin: payload module `Kepler.LP.M05.T56581527422t0000` (packed .dat bound certificate). -/
theorem lpT56581527422t0000 : LpTerminalCertifiedPinned "56581527422_t0000" :=
  ⟨Kepler.LP.M05.T56581527422t0000.pin⟩

/-- `154646617178_t0000`（easy_23#827）
M-05 pin: payload module `Kepler.LP.M05.T154646617178t0000` (packed .dat bound certificate). -/
theorem lpT154646617178t0000 : LpTerminalCertifiedPinned "154646617178_t0000" :=
  ⟨Kepler.LP.M05.T154646617178t0000.pin⟩

/-- `182594816488_t0000`（easy_23#828）
M-05 pin: payload module `Kepler.LP.M05.T182594816488t0000` (packed .dat bound certificate). -/
theorem lpT182594816488t0000 : LpTerminalCertifiedPinned "182594816488_t0000" :=
  ⟨Kepler.LP.M05.T182594816488t0000.pin⟩

/-- `10216187164_t0000`（easy_23#829）
M-05 pin: payload module `Kepler.LP.M05.T10216187164t0000` (packed .dat bound certificate). -/
theorem lpT10216187164t0000 : LpTerminalCertifiedPinned "10216187164_t0000" :=
  ⟨Kepler.LP.M05.T10216187164t0000.pin⟩

/-- `65889076505_t0000`（easy_23#830）
M-05 pin: payload module `Kepler.LP.M05.T65889076505t0000` (packed .dat bound certificate). -/
theorem lpT65889076505t0000 : LpTerminalCertifiedPinned "65889076505_t0000" :=
  ⟨Kepler.LP.M05.T65889076505t0000.pin⟩

/-- `160178873251_t0000`（easy_23#831）
M-05 pin: payload module `Kepler.LP.M05.T160178873251t0000` (packed .dat bound certificate). -/
theorem lpT160178873251t0000 : LpTerminalCertifiedPinned "160178873251_t0000" :=
  ⟨Kepler.LP.M05.T160178873251t0000.pin⟩

/-- `133322074246_t0000`（easy_23#832）
M-05 pin: payload module `Kepler.LP.M05.T133322074246t0000` (packed .dat bound certificate). -/
theorem lpT133322074246t0000 : LpTerminalCertifiedPinned "133322074246_t0000" :=
  ⟨Kepler.LP.M05.T133322074246t0000.pin⟩

/-- `154061522442_t0000`（easy_23#833）
M-05 pin: payload module `Kepler.LP.M05.T154061522442t0000` (packed .dat bound certificate). -/
theorem lpT154061522442t0000 : LpTerminalCertifiedPinned "154061522442_t0000" :=
  ⟨Kepler.LP.M05.T154061522442t0000.pin⟩

/-- `49316607569_t0000`（easy_23#834）
M-05 pin: payload module `Kepler.LP.M05.T49316607569t0000` (packed .dat bound certificate). -/
theorem lpT49316607569t0000 : LpTerminalCertifiedPinned "49316607569_t0000" :=
  ⟨Kepler.LP.M05.T49316607569t0000.pin⟩

/-- `96309090284_t0000`（easy_23#835）
M-05 pin: payload module `Kepler.LP.M05.T96309090284t0000` (packed .dat bound certificate). -/
theorem lpT96309090284t0000 : LpTerminalCertifiedPinned "96309090284_t0000" :=
  ⟨Kepler.LP.M05.T96309090284t0000.pin⟩

/-- `60459136488_t0000`（easy_23#836）
M-05 pin: payload module `Kepler.LP.M05.T60459136488t0000` (packed .dat bound certificate). -/
theorem lpT60459136488t0000 : LpTerminalCertifiedPinned "60459136488_t0000" :=
  ⟨Kepler.LP.M05.T60459136488t0000.pin⟩

/-- `222639319117_t0000`（easy_23#837）
M-05 pin: payload module `Kepler.LP.M05.T222639319117t0000` (packed .dat bound certificate). -/
theorem lpT222639319117t0000 : LpTerminalCertifiedPinned "222639319117_t0000" :=
  ⟨Kepler.LP.M05.T222639319117t0000.pin⟩

/-- `179375385723_t0000`（easy_23#839）
M-05 pin: payload module `Kepler.LP.M05.T179375385723t0000` (packed .dat bound certificate). -/
theorem lpT179375385723t0000 : LpTerminalCertifiedPinned "179375385723_t0000" :=
  ⟨Kepler.LP.M05.T179375385723t0000.pin⟩

/-- `13499899758_t0000`（easy_23#840）
M-05 pin: payload module `Kepler.LP.M05.T13499899758t0000` (packed .dat bound certificate). -/
theorem lpT13499899758t0000 : LpTerminalCertifiedPinned "13499899758_t0000" :=
  ⟨Kepler.LP.M05.T13499899758t0000.pin⟩

/-- `90172142209_t0000`（easy_23#841）
M-05 pin: payload module `Kepler.LP.M05.T90172142209t0000` (packed .dat bound certificate). -/
theorem lpT90172142209t0000 : LpTerminalCertifiedPinned "90172142209_t0000" :=
  ⟨Kepler.LP.M05.T90172142209t0000.pin⟩

/-- `123179820310_t0000`（easy_23#842）
M-05 pin: payload module `Kepler.LP.M05.T123179820310t0000` (packed .dat bound certificate). -/
theorem lpT123179820310t0000 : LpTerminalCertifiedPinned "123179820310_t0000" :=
  ⟨Kepler.LP.M05.T123179820310t0000.pin⟩

/-- `104183705151_t0000`（easy_23#843）
M-05 pin: payload module `Kepler.LP.M05.T104183705151t0000` (packed .dat bound certificate). -/
theorem lpT104183705151t0000 : LpTerminalCertifiedPinned "104183705151_t0000" :=
  ⟨Kepler.LP.M05.T104183705151t0000.pin⟩

/-- `167564467208_t0000`（easy_23#844）
M-05 pin: payload module `Kepler.LP.M05.T167564467208t0000` (packed .dat bound certificate). -/
theorem lpT167564467208t0000 : LpTerminalCertifiedPinned "167564467208_t0000" :=
  ⟨Kepler.LP.M05.T167564467208t0000.pin⟩

/-- `192918798500_t0000`（easy_23#845）
M-05 pin: payload module `Kepler.LP.M05.T192918798500t0000` (packed .dat bound certificate). -/
theorem lpT192918798500t0000 : LpTerminalCertifiedPinned "192918798500_t0000" :=
  ⟨Kepler.LP.M05.T192918798500t0000.pin⟩

/-- `134721964635_t0000`（easy_23#846）
M-05 pin: payload module `Kepler.LP.M05.T134721964635t0000` (packed .dat bound certificate). -/
theorem lpT134721964635t0000 : LpTerminalCertifiedPinned "134721964635_t0000" :=
  ⟨Kepler.LP.M05.T134721964635t0000.pin⟩

/-- `250918008472_t0000`（easy_23#847）
M-05 pin: payload module `Kepler.LP.M05.T250918008472t0000` (packed .dat bound certificate). -/
theorem lpT250918008472t0000 : LpTerminalCertifiedPinned "250918008472_t0000" :=
  ⟨Kepler.LP.M05.T250918008472t0000.pin⟩

/-- `60550129111_t0000`（easy_23#848）
M-05 pin: payload module `Kepler.LP.M05.T60550129111t0000` (packed .dat bound certificate). -/
theorem lpT60550129111t0000 : LpTerminalCertifiedPinned "60550129111_t0000" :=
  ⟨Kepler.LP.M05.T60550129111t0000.pin⟩

/-- `130361279094_t0000`（easy_23#849）
M-05 pin: payload module `Kepler.LP.M05.T130361279094t0000` (packed .dat bound certificate). -/
theorem lpT130361279094t0000 : LpTerminalCertifiedPinned "130361279094_t0000" :=
  ⟨Kepler.LP.M05.T130361279094t0000.pin⟩

/-- `29396239413_t0000`（easy_23#850）
M-05 pin: payload module `Kepler.LP.M05.T29396239413t0000` (packed .dat bound certificate). -/
theorem lpT29396239413t0000 : LpTerminalCertifiedPinned "29396239413_t0000" :=
  ⟨Kepler.LP.M05.T29396239413t0000.pin⟩

/-- `50437186274_t0000`（easy_23#851）
M-05 pin: payload module `Kepler.LP.M05.T50437186274t0000` (packed .dat bound certificate). -/
theorem lpT50437186274t0000 : LpTerminalCertifiedPinned "50437186274_t0000" :=
  ⟨Kepler.LP.M05.T50437186274t0000.pin⟩

/-- `70286550637_t0000`（easy_23#852）
M-05 pin: payload module `Kepler.LP.M05.T70286550637t0000` (packed .dat bound certificate). -/
theorem lpT70286550637t0000 : LpTerminalCertifiedPinned "70286550637_t0000" :=
  ⟨Kepler.LP.M05.T70286550637t0000.pin⟩

/-- `4834013985_t0000`（easy_23#853）
M-05 pin: payload module `Kepler.LP.M05.T4834013985t0000` (packed .dat bound certificate). -/
theorem lpT4834013985t0000 : LpTerminalCertifiedPinned "4834013985_t0000" :=
  ⟨Kepler.LP.M05.T4834013985t0000.pin⟩

/-- `179959176070_t0000`（easy_23#854）
M-05 pin: payload module `Kepler.LP.M05.T179959176070t0000` (packed .dat bound certificate). -/
theorem lpT179959176070t0000 : LpTerminalCertifiedPinned "179959176070_t0000" :=
  ⟨Kepler.LP.M05.T179959176070t0000.pin⟩

/-- `231682055426_t0000`（easy_23#855）
M-05 pin: payload module `Kepler.LP.M05.T231682055426t0000` (packed .dat bound certificate). -/
theorem lpT231682055426t0000 : LpTerminalCertifiedPinned "231682055426_t0000" :=
  ⟨Kepler.LP.M05.T231682055426t0000.pin⟩

/-- `234779909352_t0000`（easy_23#856）
M-05 pin: payload module `Kepler.LP.M05.T234779909352t0000` (packed .dat bound certificate). -/
theorem lpT234779909352t0000 : LpTerminalCertifiedPinned "234779909352_t0000" :=
  ⟨Kepler.LP.M05.T234779909352t0000.pin⟩

/-- `129254087338_t0000`（easy_23#857）
M-05 pin: payload module `Kepler.LP.M05.T129254087338t0000` (packed .dat bound certificate). -/
theorem lpT129254087338t0000 : LpTerminalCertifiedPinned "129254087338_t0000" :=
  ⟨Kepler.LP.M05.T129254087338t0000.pin⟩

/-- `77147659960_t0000`（easy_23#858）
M-05 pin: payload module `Kepler.LP.M05.T77147659960t0000` (packed .dat bound certificate). -/
theorem lpT77147659960t0000 : LpTerminalCertifiedPinned "77147659960_t0000" :=
  ⟨Kepler.LP.M05.T77147659960t0000.pin⟩

/-- `67464978533_t0000`（easy_23#859）
M-05 pin: payload module `Kepler.LP.M05.T67464978533t0000` (packed .dat bound certificate). -/
theorem lpT67464978533t0000 : LpTerminalCertifiedPinned "67464978533_t0000" :=
  ⟨Kepler.LP.M05.T67464978533t0000.pin⟩

/-- `86056730028_t0000`（easy_23#860）
M-05 pin: payload module `Kepler.LP.M05.T86056730028t0000` (packed .dat bound certificate). -/
theorem lpT86056730028t0000 : LpTerminalCertifiedPinned "86056730028_t0000" :=
  ⟨Kepler.LP.M05.T86056730028t0000.pin⟩

/-- `199301919242_t0000`（easy_23#861）
M-05 pin: payload module `Kepler.LP.M05.T199301919242t0000` (packed .dat bound certificate). -/
theorem lpT199301919242t0000 : LpTerminalCertifiedPinned "199301919242_t0000" :=
  ⟨Kepler.LP.M05.T199301919242t0000.pin⟩

/-- `50470177236_t0000`（easy_23#862）
M-05 pin: payload module `Kepler.LP.M05.T50470177236t0000` (packed .dat bound certificate). -/
theorem lpT50470177236t0000 : LpTerminalCertifiedPinned "50470177236_t0000" :=
  ⟨Kepler.LP.M05.T50470177236t0000.pin⟩

/-- `163088101580_t0000`（easy_23#863）
M-05 pin: payload module `Kepler.LP.M05.T163088101580t0000` (packed .dat bound certificate). -/
theorem lpT163088101580t0000 : LpTerminalCertifiedPinned "163088101580_t0000" :=
  ⟨Kepler.LP.M05.T163088101580t0000.pin⟩

/-- `246989599637_t0000`（easy_23#864）
M-05 pin: payload module `Kepler.LP.M05.T246989599637t0000` (packed .dat bound certificate). -/
theorem lpT246989599637t0000 : LpTerminalCertifiedPinned "246989599637_t0000" :=
  ⟨Kepler.LP.M05.T246989599637t0000.pin⟩

/-- `149900812706_t0000`（easy_23#865）
M-05 pin: payload module `Kepler.LP.M05.T149900812706t0000` (packed .dat bound certificate). -/
theorem lpT149900812706t0000 : LpTerminalCertifiedPinned "149900812706_t0000" :=
  ⟨Kepler.LP.M05.T149900812706t0000.pin⟩

/-- `118546463343_t0000`（easy_23#866）
M-05 pin: payload module `Kepler.LP.M05.T118546463343t0000` (packed .dat bound certificate). -/
theorem lpT118546463343t0000 : LpTerminalCertifiedPinned "118546463343_t0000" :=
  ⟨Kepler.LP.M05.T118546463343t0000.pin⟩

/-- `157650734782_t0000`（easy_23#867）
M-05 pin: payload module `Kepler.LP.M05.T157650734782t0000` (packed .dat bound certificate). -/
theorem lpT157650734782t0000 : LpTerminalCertifiedPinned "157650734782_t0000" :=
  ⟨Kepler.LP.M05.T157650734782t0000.pin⟩

/-- `153786043733_t0000`（easy_23#868）
M-05 pin: payload module `Kepler.LP.M05.T153786043733t0000` (packed .dat bound certificate). -/
theorem lpT153786043733t0000 : LpTerminalCertifiedPinned "153786043733_t0000" :=
  ⟨Kepler.LP.M05.T153786043733t0000.pin⟩

/-- `46574011928_t0000`（easy_23#869）
M-05 pin: payload module `Kepler.LP.M05.T46574011928t0000` (packed .dat bound certificate). -/
theorem lpT46574011928t0000 : LpTerminalCertifiedPinned "46574011928_t0000" :=
  ⟨Kepler.LP.M05.T46574011928t0000.pin⟩

/-- `100870923816_t0000`（easy_23#870）
M-05 pin: payload module `Kepler.LP.M05.T100870923816t0000` (packed .dat bound certificate). -/
theorem lpT100870923816t0000 : LpTerminalCertifiedPinned "100870923816_t0000" :=
  ⟨Kepler.LP.M05.T100870923816t0000.pin⟩

/-- `184484500516_t0000`（easy_23#871）
M-05 pin: payload module `Kepler.LP.M05.T184484500516t0000` (packed .dat bound certificate). -/
theorem lpT184484500516t0000 : LpTerminalCertifiedPinned "184484500516_t0000" :=
  ⟨Kepler.LP.M05.T184484500516t0000.pin⟩

/-- `4999387051_t0000`（easy_23#872）
M-05 pin: payload module `Kepler.LP.M05.T4999387051t0000` (packed .dat bound certificate). -/
theorem lpT4999387051t0000 : LpTerminalCertifiedPinned "4999387051_t0000" :=
  ⟨Kepler.LP.M05.T4999387051t0000.pin⟩

/-- `148941013562_t0000`（easy_23#873）
M-05 pin: payload module `Kepler.LP.M05.T148941013562t0000` (packed .dat bound certificate). -/
theorem lpT148941013562t0000 : LpTerminalCertifiedPinned "148941013562_t0000" :=
  ⟨Kepler.LP.M05.T148941013562t0000.pin⟩

/-- `245574832065_t0000`（easy_23#874）
M-05 pin: payload module `Kepler.LP.M05.T245574832065t0000` (packed .dat bound certificate). -/
theorem lpT245574832065t0000 : LpTerminalCertifiedPinned "245574832065_t0000" :=
  ⟨Kepler.LP.M05.T245574832065t0000.pin⟩

/-- `167806803675_t0000`（easy_23#875）
M-05 pin: payload module `Kepler.LP.M05.T167806803675t0000` (packed .dat bound certificate). -/
theorem lpT167806803675t0000 : LpTerminalCertifiedPinned "167806803675_t0000" :=
  ⟨Kepler.LP.M05.T167806803675t0000.pin⟩

/-- `189584305669_t0000`（easy_23#876）
M-05 pin: payload module `Kepler.LP.M05.T189584305669t0000` (packed .dat bound certificate). -/
theorem lpT189584305669t0000 : LpTerminalCertifiedPinned "189584305669_t0000" :=
  ⟨Kepler.LP.M05.T189584305669t0000.pin⟩

/-- `232871850661_t0000`（easy_23#877）
M-05 pin: payload module `Kepler.LP.M05.T232871850661t0000` (packed .dat bound certificate). -/
theorem lpT232871850661t0000 : LpTerminalCertifiedPinned "232871850661_t0000" :=
  ⟨Kepler.LP.M05.T232871850661t0000.pin⟩

/-- `11583006762_t0000`（easy_23#878）
M-05 pin: payload module `Kepler.LP.M05.T11583006762t0000` (packed .dat bound certificate). -/
theorem lpT11583006762t0000 : LpTerminalCertifiedPinned "11583006762_t0000" :=
  ⟨Kepler.LP.M05.T11583006762t0000.pin⟩

/-- `152882562421_t0000`（easy_23#879）
M-05 pin: payload module `Kepler.LP.M05.T152882562421t0000` (packed .dat bound certificate). -/
theorem lpT152882562421t0000 : LpTerminalCertifiedPinned "152882562421_t0000" :=
  ⟨Kepler.LP.M05.T152882562421t0000.pin⟩

/-- `196325517797_t0000`（easy_23#880）
M-05 pin: payload module `Kepler.LP.M05.T196325517797t0000` (packed .dat bound certificate). -/
theorem lpT196325517797t0000 : LpTerminalCertifiedPinned "196325517797_t0000" :=
  ⟨Kepler.LP.M05.T196325517797t0000.pin⟩

/-- `138013542134_t0000`（easy_23#881）
M-05 pin: payload module `Kepler.LP.M05.T138013542134t0000` (packed .dat bound certificate). -/
theorem lpT138013542134t0000 : LpTerminalCertifiedPinned "138013542134_t0000" :=
  ⟨Kepler.LP.M05.T138013542134t0000.pin⟩

/-- `158839078181_t0000`（easy_23#882）
M-05 pin: payload module `Kepler.LP.M05.T158839078181t0000` (packed .dat bound certificate). -/
theorem lpT158839078181t0000 : LpTerminalCertifiedPinned "158839078181_t0000" :=
  ⟨Kepler.LP.M05.T158839078181t0000.pin⟩

/-- `146978090677_t0000`（easy_23#883）
M-05 pin: payload module `Kepler.LP.M05.T146978090677t0000` (packed .dat bound certificate). -/
theorem lpT146978090677t0000 : LpTerminalCertifiedPinned "146978090677_t0000" :=
  ⟨Kepler.LP.M05.T146978090677t0000.pin⟩

/-- `129154206078_t0000`（easy_23#884）
M-05 pin: payload module `Kepler.LP.M05.T129154206078t0000` (packed .dat bound certificate). -/
theorem lpT129154206078t0000 : LpTerminalCertifiedPinned "129154206078_t0000" :=
  ⟨Kepler.LP.M05.T129154206078t0000.pin⟩

/-- `195399441309_t0000`（easy_23#885）
M-05 pin: payload module `Kepler.LP.M05.T195399441309t0000` (packed .dat bound certificate). -/
theorem lpT195399441309t0000 : LpTerminalCertifiedPinned "195399441309_t0000" :=
  ⟨Kepler.LP.M05.T195399441309t0000.pin⟩

/-- `12672293886_t0000`（easy_23#886）
M-05 pin: payload module `Kepler.LP.M05.T12672293886t0000` (packed .dat bound certificate). -/
theorem lpT12672293886t0000 : LpTerminalCertifiedPinned "12672293886_t0000" :=
  ⟨Kepler.LP.M05.T12672293886t0000.pin⟩

/-- `181131817646_t0000`（easy_23#887）
M-05 pin: payload module `Kepler.LP.M05.T181131817646t0000` (packed .dat bound certificate). -/
theorem lpT181131817646t0000 : LpTerminalCertifiedPinned "181131817646_t0000" :=
  ⟨Kepler.LP.M05.T181131817646t0000.pin⟩

/-- `58425338324_t0000`（easy_23#888）
M-05 pin: payload module `Kepler.LP.M05.T58425338324t0000` (packed .dat bound certificate). -/
theorem lpT58425338324t0000 : LpTerminalCertifiedPinned "58425338324_t0000" :=
  ⟨Kepler.LP.M05.T58425338324t0000.pin⟩

/-- `26939105909_t0000`（easy_23#889）
M-05 pin: payload module `Kepler.LP.M05.T26939105909t0000` (packed .dat bound certificate). -/
theorem lpT26939105909t0000 : LpTerminalCertifiedPinned "26939105909_t0000" :=
  ⟨Kepler.LP.M05.T26939105909t0000.pin⟩

/-- `208192928720_t0000`（easy_23#890）
M-05 pin: payload module `Kepler.LP.M05.T208192928720t0000` (packed .dat bound certificate). -/
theorem lpT208192928720t0000 : LpTerminalCertifiedPinned "208192928720_t0000" :=
  ⟨Kepler.LP.M05.T208192928720t0000.pin⟩

/-- `122952481929_t0000`（easy_23#891）
M-05 pin: payload module `Kepler.LP.M05.T122952481929t0000` (packed .dat bound certificate). -/
theorem lpT122952481929t0000 : LpTerminalCertifiedPinned "122952481929_t0000" :=
  ⟨Kepler.LP.M05.T122952481929t0000.pin⟩

/-- `198037486480_t0000`（easy_23#892）
M-05 pin: payload module `Kepler.LP.M05.T198037486480t0000` (packed .dat bound certificate). -/
theorem lpT198037486480t0000 : LpTerminalCertifiedPinned "198037486480_t0000" :=
  ⟨Kepler.LP.M05.T198037486480t0000.pin⟩

/-- `82214932146_t0000`（easy_23#893）
M-05 pin: payload module `Kepler.LP.M05.T82214932146t0000` (packed .dat bound certificate). -/
theorem lpT82214932146t0000 : LpTerminalCertifiedPinned "82214932146_t0000" :=
  ⟨Kepler.LP.M05.T82214932146t0000.pin⟩

/-- `43302499497_t0000`（easy_23#894）
M-05 pin: payload module `Kepler.LP.M05.T43302499497t0000` (packed .dat bound certificate). -/
theorem lpT43302499497t0000 : LpTerminalCertifiedPinned "43302499497_t0000" :=
  ⟨Kepler.LP.M05.T43302499497t0000.pin⟩

/-- `154830969356_t0000`（easy_23#895）
M-05 pin: payload module `Kepler.LP.M05.T154830969356t0000` (packed .dat bound certificate). -/
theorem lpT154830969356t0000 : LpTerminalCertifiedPinned "154830969356_t0000" :=
  ⟨Kepler.LP.M05.T154830969356t0000.pin⟩

/-- `115837294058_t0000`（easy_23#896）
M-05 pin: payload module `Kepler.LP.M05.T115837294058t0000` (packed .dat bound certificate). -/
theorem lpT115837294058t0000 : LpTerminalCertifiedPinned "115837294058_t0000" :=
  ⟨Kepler.LP.M05.T115837294058t0000.pin⟩

/-- `51482755801_t0000`（easy_23#897）
M-05 pin: payload module `Kepler.LP.M05.T51482755801t0000` (packed .dat bound certificate). -/
theorem lpT51482755801t0000 : LpTerminalCertifiedPinned "51482755801_t0000" :=
  ⟨Kepler.LP.M05.T51482755801t0000.pin⟩

/-- `23181615736_t0000`（easy_23#898）
M-05 pin: payload module `Kepler.LP.M05.T23181615736t0000` (packed .dat bound certificate). -/
theorem lpT23181615736t0000 : LpTerminalCertifiedPinned "23181615736_t0000" :=
  ⟨Kepler.LP.M05.T23181615736t0000.pin⟩

/-- `109443344130_t0000`（easy_23#899）
M-05 pin: payload module `Kepler.LP.M05.T109443344130t0000` (packed .dat bound certificate). -/
theorem lpT109443344130t0000 : LpTerminalCertifiedPinned "109443344130_t0000" :=
  ⟨Kepler.LP.M05.T109443344130t0000.pin⟩

/-- `139477821657_t0000`（easy_23#900）
M-05 pin: payload module `Kepler.LP.M05.T139477821657t0000` (packed .dat bound certificate). -/
theorem lpT139477821657t0000 : LpTerminalCertifiedPinned "139477821657_t0000" :=
  ⟨Kepler.LP.M05.T139477821657t0000.pin⟩

/-- `76064274680_t0000`（easy_23#901）
M-05 pin: payload module `Kepler.LP.M05.T76064274680t0000` (packed .dat bound certificate). -/
theorem lpT76064274680t0000 : LpTerminalCertifiedPinned "76064274680_t0000" :=
  ⟨Kepler.LP.M05.T76064274680t0000.pin⟩

/-- `43543069679_t0000`（easy_23#902）
M-05 pin: payload module `Kepler.LP.M05.T43543069679t0000` (packed .dat bound certificate). -/
theorem lpT43543069679t0000 : LpTerminalCertifiedPinned "43543069679_t0000" :=
  ⟨Kepler.LP.M05.T43543069679t0000.pin⟩

/-- `188848575007_t0000`（easy_23#903）
M-05 pin: payload module `Kepler.LP.M05.T188848575007t0000` (packed .dat bound certificate). -/
theorem lpT188848575007t0000 : LpTerminalCertifiedPinned "188848575007_t0000" :=
  ⟨Kepler.LP.M05.T188848575007t0000.pin⟩

/-- `82252732214_t0000`（easy_23#904）
M-05 pin: payload module `Kepler.LP.M05.T82252732214t0000` (packed .dat bound certificate). -/
theorem lpT82252732214t0000 : LpTerminalCertifiedPinned "82252732214_t0000" :=
  ⟨Kepler.LP.M05.T82252732214t0000.pin⟩

/-- `189632428072_t0000`（easy_23#905）
M-05 pin: payload module `Kepler.LP.M05.T189632428072t0000` (packed .dat bound certificate). -/
theorem lpT189632428072t0000 : LpTerminalCertifiedPinned "189632428072_t0000" :=
  ⟨Kepler.LP.M05.T189632428072t0000.pin⟩

/-- `114123262701_t0000`（easy_23#906）
M-05 pin: payload module `Kepler.LP.M05.T114123262701t0000` (packed .dat bound certificate). -/
theorem lpT114123262701t0000 : LpTerminalCertifiedPinned "114123262701_t0000" :=
  ⟨Kepler.LP.M05.T114123262701t0000.pin⟩

/-- `38321436034_t0000`（easy_23#907）
M-05 pin: payload module `Kepler.LP.M05.T38321436034t0000` (packed .dat bound certificate). -/
theorem lpT38321436034t0000 : LpTerminalCertifiedPinned "38321436034_t0000" :=
  ⟨Kepler.LP.M05.T38321436034t0000.pin⟩

/-- `36457116401_t0000`（easy_23#908）
M-05 pin: payload module `Kepler.LP.M05.T36457116401t0000` (packed .dat bound certificate). -/
theorem lpT36457116401t0000 : LpTerminalCertifiedPinned "36457116401_t0000" :=
  ⟨Kepler.LP.M05.T36457116401t0000.pin⟩

/-- `28055658386_t0000`（easy_23#909）
M-05 pin: payload module `Kepler.LP.M05.T28055658386t0000` (packed .dat bound certificate). -/
theorem lpT28055658386t0000 : LpTerminalCertifiedPinned "28055658386_t0000" :=
  ⟨Kepler.LP.M05.T28055658386t0000.pin⟩

/-- `219582057870_t0000`（easy_23#910）
M-05 pin: payload module `Kepler.LP.M05.T219582057870t0000` (packed .dat bound certificate). -/
theorem lpT219582057870t0000 : LpTerminalCertifiedPinned "219582057870_t0000" :=
  ⟨Kepler.LP.M05.T219582057870t0000.pin⟩

/-- `233820289860_t0000`（easy_23#911）
M-05 pin: payload module `Kepler.LP.M05.T233820289860t0000` (packed .dat bound certificate). -/
theorem lpT233820289860t0000 : LpTerminalCertifiedPinned "233820289860_t0000" :=
  ⟨Kepler.LP.M05.T233820289860t0000.pin⟩

/-- `114519690772_t0000`（easy_23#912）
M-05 pin: payload module `Kepler.LP.M05.T114519690772t0000` (packed .dat bound certificate). -/
theorem lpT114519690772t0000 : LpTerminalCertifiedPinned "114519690772_t0000" :=
  ⟨Kepler.LP.M05.T114519690772t0000.pin⟩

/-- `105349443916_t0000`（easy_23#913）
M-05 pin: payload module `Kepler.LP.M05.T105349443916t0000` (packed .dat bound certificate). -/
theorem lpT105349443916t0000 : LpTerminalCertifiedPinned "105349443916_t0000" :=
  ⟨Kepler.LP.M05.T105349443916t0000.pin⟩

/-- `218713857848_t0000`（easy_23#914）
M-05 pin: payload module `Kepler.LP.M05.T218713857848t0000` (packed .dat bound certificate). -/
theorem lpT218713857848t0000 : LpTerminalCertifiedPinned "218713857848_t0000" :=
  ⟨Kepler.LP.M05.T218713857848t0000.pin⟩

/-- `192496780062_t0000`（easy_23#915）
M-05 pin: payload module `Kepler.LP.M05.T192496780062t0000` (packed .dat bound certificate). -/
theorem lpT192496780062t0000 : LpTerminalCertifiedPinned "192496780062_t0000" :=
  ⟨Kepler.LP.M05.T192496780062t0000.pin⟩

/-- `167023745986_t0000`（easy_23#916）
M-05 pin: payload module `Kepler.LP.M05.T167023745986t0000` (packed .dat bound certificate). -/
theorem lpT167023745986t0000 : LpTerminalCertifiedPinned "167023745986_t0000" :=
  ⟨Kepler.LP.M05.T167023745986t0000.pin⟩

/-- `67251845830_t0000`（easy_23#917）
M-05 pin: payload module `Kepler.LP.M05.T67251845830t0000` (packed .dat bound certificate). -/
theorem lpT67251845830t0000 : LpTerminalCertifiedPinned "67251845830_t0000" :=
  ⟨Kepler.LP.M05.T67251845830t0000.pin⟩

/-- `146201129310_t0000`（easy_23#918）
M-05 pin: payload module `Kepler.LP.M05.T146201129310t0000` (packed .dat bound certificate). -/
theorem lpT146201129310t0000 : LpTerminalCertifiedPinned "146201129310_t0000" :=
  ⟨Kepler.LP.M05.T146201129310t0000.pin⟩

/-- `146822675311_t0000`（easy_23#919）
M-05 pin: payload module `Kepler.LP.M05.T146822675311t0000` (packed .dat bound certificate). -/
theorem lpT146822675311t0000 : LpTerminalCertifiedPinned "146822675311_t0000" :=
  ⟨Kepler.LP.M05.T146822675311t0000.pin⟩

/-- `182265945592_t0000`（easy_23#920）
M-05 pin: payload module `Kepler.LP.M05.T182265945592t0000` (packed .dat bound certificate). -/
theorem lpT182265945592t0000 : LpTerminalCertifiedPinned "182265945592_t0000" :=
  ⟨Kepler.LP.M05.T182265945592t0000.pin⟩

/-- `61618476022_t0000`（easy_23#921）
M-05 pin: payload module `Kepler.LP.M05.T61618476022t0000` (packed .dat bound certificate). -/
theorem lpT61618476022t0000 : LpTerminalCertifiedPinned "61618476022_t0000" :=
  ⟨Kepler.LP.M05.T61618476022t0000.pin⟩

/-- `76705707037_t0000`（easy_23#922）
M-05 pin: payload module `Kepler.LP.M05.T76705707037t0000` (packed .dat bound certificate). -/
theorem lpT76705707037t0000 : LpTerminalCertifiedPinned "76705707037_t0000" :=
  ⟨Kepler.LP.M05.T76705707037t0000.pin⟩

/-- `164722148100_t0000`（easy_23#923）
M-05 pin: payload module `Kepler.LP.M05.T164722148100t0000` (packed .dat bound certificate). -/
theorem lpT164722148100t0000 : LpTerminalCertifiedPinned "164722148100_t0000" :=
  ⟨Kepler.LP.M05.T164722148100t0000.pin⟩

/-- `207632039315_t0000`（easy_23#924）
M-05 pin: payload module `Kepler.LP.M05.T207632039315t0000` (packed .dat bound certificate). -/
theorem lpT207632039315t0000 : LpTerminalCertifiedPinned "207632039315_t0000" :=
  ⟨Kepler.LP.M05.T207632039315t0000.pin⟩

/-- `226633112506_t0000`（easy_23#925）
M-05 pin: payload module `Kepler.LP.M05.T226633112506t0000` (packed .dat bound certificate). -/
theorem lpT226633112506t0000 : LpTerminalCertifiedPinned "226633112506_t0000" :=
  ⟨Kepler.LP.M05.T226633112506t0000.pin⟩

/-- `184127996798_t0000`（easy_23#926）
M-05 pin: payload module `Kepler.LP.M05.T184127996798t0000` (packed .dat bound certificate). -/
theorem lpT184127996798t0000 : LpTerminalCertifiedPinned "184127996798_t0000" :=
  ⟨Kepler.LP.M05.T184127996798t0000.pin⟩

/-- `127956409582_t0000`（easy_23#927）
M-05 pin: payload module `Kepler.LP.M05.T127956409582t0000` (packed .dat bound certificate). -/
theorem lpT127956409582t0000 : LpTerminalCertifiedPinned "127956409582_t0000" :=
  ⟨Kepler.LP.M05.T127956409582t0000.pin⟩

/-- `8810837271_t0000`（easy_23#928）
M-05 pin: payload module `Kepler.LP.M05.T8810837271t0000` (packed .dat bound certificate). -/
theorem lpT8810837271t0000 : LpTerminalCertifiedPinned "8810837271_t0000" :=
  ⟨Kepler.LP.M05.T8810837271t0000.pin⟩

/-- `38634190110_t0000`（easy_23#929）
M-05 pin: payload module `Kepler.LP.M05.T38634190110t0000` (packed .dat bound certificate). -/
theorem lpT38634190110t0000 : LpTerminalCertifiedPinned "38634190110_t0000" :=
  ⟨Kepler.LP.M05.T38634190110t0000.pin⟩

/-- `3195306343_t0000`（easy_23#930）
M-05 pin: payload module `Kepler.LP.M05.T3195306343t0000` (packed .dat bound certificate). -/
theorem lpT3195306343t0000 : LpTerminalCertifiedPinned "3195306343_t0000" :=
  ⟨Kepler.LP.M05.T3195306343t0000.pin⟩

/-- `46001988737_t0000`（easy_23#931）
M-05 pin: payload module `Kepler.LP.M05.T46001988737t0000` (packed .dat bound certificate). -/
theorem lpT46001988737t0000 : LpTerminalCertifiedPinned "46001988737_t0000" :=
  ⟨Kepler.LP.M05.T46001988737t0000.pin⟩

/-- `142265137689_t0000`（easy_23#932）
M-05 pin: payload module `Kepler.LP.M05.T142265137689t0000` (packed .dat bound certificate). -/
theorem lpT142265137689t0000 : LpTerminalCertifiedPinned "142265137689_t0000" :=
  ⟨Kepler.LP.M05.T142265137689t0000.pin⟩

/-- `222922489420_t0000`（easy_23#933）
M-05 pin: payload module `Kepler.LP.M05.T222922489420t0000` (packed .dat bound certificate). -/
theorem lpT222922489420t0000 : LpTerminalCertifiedPinned "222922489420_t0000" :=
  ⟨Kepler.LP.M05.T222922489420t0000.pin⟩

/-- `228211146311_t0000`（easy_23#934）
M-05 pin: payload module `Kepler.LP.M05.T228211146311t0000` (packed .dat bound certificate). -/
theorem lpT228211146311t0000 : LpTerminalCertifiedPinned "228211146311_t0000" :=
  ⟨Kepler.LP.M05.T228211146311t0000.pin⟩

/-- `143074275910_t0000`（easy_23#935）
M-05 pin: payload module `Kepler.LP.M05.T143074275910t0000` (packed .dat bound certificate). -/
theorem lpT143074275910t0000 : LpTerminalCertifiedPinned "143074275910_t0000" :=
  ⟨Kepler.LP.M05.T143074275910t0000.pin⟩

/-- `144609373932_t0000`（easy_23#936）
M-05 pin: payload module `Kepler.LP.M05.T144609373932t0000` (packed .dat bound certificate). -/
theorem lpT144609373932t0000 : LpTerminalCertifiedPinned "144609373932_t0000" :=
  ⟨Kepler.LP.M05.T144609373932t0000.pin⟩

/-- `19122531329_t0000`（easy_23#937）
M-05 pin: payload module `Kepler.LP.M05.T19122531329t0000` (packed .dat bound certificate). -/
theorem lpT19122531329t0000 : LpTerminalCertifiedPinned "19122531329_t0000" :=
  ⟨Kepler.LP.M05.T19122531329t0000.pin⟩

/-- `88164141177_t0000`（easy_23#938）
M-05 pin: payload module `Kepler.LP.M05.T88164141177t0000` (packed .dat bound certificate). -/
theorem lpT88164141177t0000 : LpTerminalCertifiedPinned "88164141177_t0000" :=
  ⟨Kepler.LP.M05.T88164141177t0000.pin⟩

/-- `117245943081_t0000`（easy_23#939）
M-05 pin: payload module `Kepler.LP.M05.T117245943081t0000` (packed .dat bound certificate). -/
theorem lpT117245943081t0000 : LpTerminalCertifiedPinned "117245943081_t0000" :=
  ⟨Kepler.LP.M05.T117245943081t0000.pin⟩

/-- `214849612991_t0000`（easy_23#940）
M-05 pin: payload module `Kepler.LP.M05.T214849612991t0000` (packed .dat bound certificate). -/
theorem lpT214849612991t0000 : LpTerminalCertifiedPinned "214849612991_t0000" :=
  ⟨Kepler.LP.M05.T214849612991t0000.pin⟩

/-- `157147903425_t0000`（easy_23#941）
M-05 pin: payload module `Kepler.LP.M05.T157147903425t0000` (packed .dat bound certificate). -/
theorem lpT157147903425t0000 : LpTerminalCertifiedPinned "157147903425_t0000" :=
  ⟨Kepler.LP.M05.T157147903425t0000.pin⟩

/-- `102707736369_t0000`（easy_23#942）
M-05 pin: payload module `Kepler.LP.M05.T102707736369t0000` (packed .dat bound certificate). -/
theorem lpT102707736369t0000 : LpTerminalCertifiedPinned "102707736369_t0000" :=
  ⟨Kepler.LP.M05.T102707736369t0000.pin⟩

/-- `52436964034_t0000`（easy_23#943）
M-05 pin: payload module `Kepler.LP.M05.T52436964034t0000` (packed .dat bound certificate). -/
theorem lpT52436964034t0000 : LpTerminalCertifiedPinned "52436964034_t0000" :=
  ⟨Kepler.LP.M05.T52436964034t0000.pin⟩

/-- `65857826342_t0000`（easy_23#944）
M-05 pin: payload module `Kepler.LP.M05.T65857826342t0000` (packed .dat bound certificate). -/
theorem lpT65857826342t0000 : LpTerminalCertifiedPinned "65857826342_t0000" :=
  ⟨Kepler.LP.M05.T65857826342t0000.pin⟩

/-- `132445013175_t0000`（easy_23#945）
M-05 pin: payload module `Kepler.LP.M05.T132445013175t0000` (packed .dat bound certificate). -/
theorem lpT132445013175t0000 : LpTerminalCertifiedPinned "132445013175_t0000" :=
  ⟨Kepler.LP.M05.T132445013175t0000.pin⟩

/-- `131798389755_t0000`（easy_23#946）
M-05 pin: payload module `Kepler.LP.M05.T131798389755t0000` (packed .dat bound certificate). -/
theorem lpT131798389755t0000 : LpTerminalCertifiedPinned "131798389755_t0000" :=
  ⟨Kepler.LP.M05.T131798389755t0000.pin⟩

/-- `6896240695_t0000`（easy_23#947）
M-05 pin: payload module `Kepler.LP.M05.T6896240695t0000` (packed .dat bound certificate). -/
theorem lpT6896240695t0000 : LpTerminalCertifiedPinned "6896240695_t0000" :=
  ⟨Kepler.LP.M05.T6896240695t0000.pin⟩

/-- `27405456401_t0000`（easy_23#948）
M-05 pin: payload module `Kepler.LP.M05.T27405456401t0000` (packed .dat bound certificate). -/
theorem lpT27405456401t0000 : LpTerminalCertifiedPinned "27405456401_t0000" :=
  ⟨Kepler.LP.M05.T27405456401t0000.pin⟩

/-- `154580579458_t0000`（easy_23#949）
M-05 pin: payload module `Kepler.LP.M05.T154580579458t0000` (packed .dat bound certificate). -/
theorem lpT154580579458t0000 : LpTerminalCertifiedPinned "154580579458_t0000" :=
  ⟨Kepler.LP.M05.T154580579458t0000.pin⟩

/-- `125836661890_t0000`（easy_23#950）
M-05 pin: payload module `Kepler.LP.M05.T125836661890t0000` (packed .dat bound certificate). -/
theorem lpT125836661890t0000 : LpTerminalCertifiedPinned "125836661890_t0000" :=
  ⟨Kepler.LP.M05.T125836661890t0000.pin⟩

/-- `224580425049_t0000`（easy_23#951）
M-05 pin: payload module `Kepler.LP.M05.T224580425049t0000` (packed .dat bound certificate). -/
theorem lpT224580425049t0000 : LpTerminalCertifiedPinned "224580425049_t0000" :=
  ⟨Kepler.LP.M05.T224580425049t0000.pin⟩

/-- `130202901902_t0000`（easy_23#952）
M-05 pin: payload module `Kepler.LP.M05.T130202901902t0000` (packed .dat bound certificate). -/
theorem lpT130202901902t0000 : LpTerminalCertifiedPinned "130202901902_t0000" :=
  ⟨Kepler.LP.M05.T130202901902t0000.pin⟩

/-- `10693878727_t0000`（easy_23#953）
M-05 pin: payload module `Kepler.LP.M05.T10693878727t0000` (packed .dat bound certificate). -/
theorem lpT10693878727t0000 : LpTerminalCertifiedPinned "10693878727_t0000" :=
  ⟨Kepler.LP.M05.T10693878727t0000.pin⟩

/-- `172643414748_t0000`（easy_23#954）
M-05 pin: payload module `Kepler.LP.M05.T172643414748t0000` (packed .dat bound certificate). -/
theorem lpT172643414748t0000 : LpTerminalCertifiedPinned "172643414748_t0000" :=
  ⟨Kepler.LP.M05.T172643414748t0000.pin⟩

/-- `24439196187_t0000`（easy_23#955）
M-05 pin: payload module `Kepler.LP.M05.T24439196187t0000` (packed .dat bound certificate). -/
theorem lpT24439196187t0000 : LpTerminalCertifiedPinned "24439196187_t0000" :=
  ⟨Kepler.LP.M05.T24439196187t0000.pin⟩

/-- `9212340173_t0000`（easy_23#956）
M-05 pin: payload module `Kepler.LP.M05.T9212340173t0000` (packed .dat bound certificate). -/
theorem lpT9212340173t0000 : LpTerminalCertifiedPinned "9212340173_t0000" :=
  ⟨Kepler.LP.M05.T9212340173t0000.pin⟩

/-- `78745065323_t0000`（easy_23#957）
M-05 pin: payload module `Kepler.LP.M05.T78745065323t0000` (packed .dat bound certificate). -/
theorem lpT78745065323t0000 : LpTerminalCertifiedPinned "78745065323_t0000" :=
  ⟨Kepler.LP.M05.T78745065323t0000.pin⟩

/-- `28725392551_t0000`（easy_23#958）
M-05 pin: payload module `Kepler.LP.M05.T28725392551t0000` (packed .dat bound certificate). -/
theorem lpT28725392551t0000 : LpTerminalCertifiedPinned "28725392551_t0000" :=
  ⟨Kepler.LP.M05.T28725392551t0000.pin⟩

/-- `229982653839_t0000`（easy_23#959）
M-05 pin: payload module `Kepler.LP.M05.T229982653839t0000` (packed .dat bound certificate). -/
theorem lpT229982653839t0000 : LpTerminalCertifiedPinned "229982653839_t0000" :=
  ⟨Kepler.LP.M05.T229982653839t0000.pin⟩

/-- `14425740894_t0000`（easy_23#960）
M-05 pin: payload module `Kepler.LP.M05.T14425740894t0000` (packed .dat bound certificate). -/
theorem lpT14425740894t0000 : LpTerminalCertifiedPinned "14425740894_t0000" :=
  ⟨Kepler.LP.M05.T14425740894t0000.pin⟩

/-- `226155279924_t0000`（easy_23#961）
M-05 pin: payload module `Kepler.LP.M05.T226155279924t0000` (packed .dat bound certificate). -/
theorem lpT226155279924t0000 : LpTerminalCertifiedPinned "226155279924_t0000" :=
  ⟨Kepler.LP.M05.T226155279924t0000.pin⟩

/-- `174178374643_t0000`（easy_23#962）
M-05 pin: payload module `Kepler.LP.M05.T174178374643t0000` (packed .dat bound certificate). -/
theorem lpT174178374643t0000 : LpTerminalCertifiedPinned "174178374643_t0000" :=
  ⟨Kepler.LP.M05.T174178374643t0000.pin⟩

/-- `229392985105_t0000`（easy_23#963）
M-05 pin: payload module `Kepler.LP.M05.T229392985105t0000` (packed .dat bound certificate). -/
theorem lpT229392985105t0000 : LpTerminalCertifiedPinned "229392985105_t0000" :=
  ⟨Kepler.LP.M05.T229392985105t0000.pin⟩

/-- `251710774323_t0000`（easy_23#964）
M-05 pin: payload module `Kepler.LP.M05.T251710774323t0000` (packed .dat bound certificate). -/
theorem lpT251710774323t0000 : LpTerminalCertifiedPinned "251710774323_t0000" :=
  ⟨Kepler.LP.M05.T251710774323t0000.pin⟩

/-- `96274031130_t0000`（easy_23#965）
M-05 pin: payload module `Kepler.LP.M05.T96274031130t0000` (packed .dat bound certificate). -/
theorem lpT96274031130t0000 : LpTerminalCertifiedPinned "96274031130_t0000" :=
  ⟨Kepler.LP.M05.T96274031130t0000.pin⟩

/-- `133464738927_t0000`（easy_23#966）
M-05 pin: payload module `Kepler.LP.M05.T133464738927t0000` (packed .dat bound certificate). -/
theorem lpT133464738927t0000 : LpTerminalCertifiedPinned "133464738927_t0000" :=
  ⟨Kepler.LP.M05.T133464738927t0000.pin⟩

/-- `14438976267_t0000`（easy_23#967）
M-05 pin: payload module `Kepler.LP.M05.T14438976267t0000` (packed .dat bound certificate). -/
theorem lpT14438976267t0000 : LpTerminalCertifiedPinned "14438976267_t0000" :=
  ⟨Kepler.LP.M05.T14438976267t0000.pin⟩

/-- `29803374745_t0000`（easy_24#0）
M-05 pin: payload module `Kepler.LP.M05.T29803374745t0000` (packed .dat bound certificate). -/
theorem lpT29803374745t0000 : LpTerminalCertifiedPinned "29803374745_t0000" :=
  ⟨Kepler.LP.M05.T29803374745t0000.pin⟩

/-- `1050101503_t0000`（easy_24#1）
M-05 pin: payload module `Kepler.LP.M05.T1050101503t0000` (packed .dat bound certificate). -/
theorem lpT1050101503t0000 : LpTerminalCertifiedPinned "1050101503_t0000" :=
  ⟨Kepler.LP.M05.T1050101503t0000.pin⟩

/-- `163899249377_t0000`（easy_24#2）
M-05 pin: payload module `Kepler.LP.M05.T163899249377t0000` (packed .dat bound certificate). -/
theorem lpT163899249377t0000 : LpTerminalCertifiedPinned "163899249377_t0000" :=
  ⟨Kepler.LP.M05.T163899249377t0000.pin⟩

/-- `25265468541_t0000`（easy_24#3）
M-05 pin: payload module `Kepler.LP.M05.T25265468541t0000` (packed .dat bound certificate). -/
theorem lpT25265468541t0000 : LpTerminalCertifiedPinned "25265468541_t0000" :=
  ⟨Kepler.LP.M05.T25265468541t0000.pin⟩

/-- `72122737805_t0000`（easy_24#4）
M-05 pin: payload module `Kepler.LP.M05.T72122737805t0000` (packed .dat bound certificate). -/
theorem lpT72122737805t0000 : LpTerminalCertifiedPinned "72122737805_t0000" :=
  ⟨Kepler.LP.M05.T72122737805t0000.pin⟩

/-- `144551265842_t0000`（easy_24#5）
M-05 pin: payload module `Kepler.LP.M05.T144551265842t0000` (packed .dat bound certificate). -/
theorem lpT144551265842t0000 : LpTerminalCertifiedPinned "144551265842_t0000" :=
  ⟨Kepler.LP.M05.T144551265842t0000.pin⟩

/-- `142124167490_t0000`（easy_24#6）
M-05 pin: payload module `Kepler.LP.M05.T142124167490t0000` (packed .dat bound certificate). -/
theorem lpT142124167490t0000 : LpTerminalCertifiedPinned "142124167490_t0000" :=
  ⟨Kepler.LP.M05.T142124167490t0000.pin⟩

/-- `130930249767_t0000`（easy_24#7）
M-05 pin: payload module `Kepler.LP.M05.T130930249767t0000` (packed .dat bound certificate). -/
theorem lpT130930249767t0000 : LpTerminalCertifiedPinned "130930249767_t0000" :=
  ⟨Kepler.LP.M05.T130930249767t0000.pin⟩

/-- `101765332376_t0000`（easy_24#9）
M-05 pin: payload module `Kepler.LP.M05.T101765332376t0000` (packed .dat bound certificate). -/
theorem lpT101765332376t0000 : LpTerminalCertifiedPinned "101765332376_t0000" :=
  ⟨Kepler.LP.M05.T101765332376t0000.pin⟩

/-- `151136181178_t0000`（easy_24#10）
M-05 pin: payload module `Kepler.LP.M05.T151136181178t0000` (packed .dat bound certificate). -/
theorem lpT151136181178t0000 : LpTerminalCertifiedPinned "151136181178_t0000" :=
  ⟨Kepler.LP.M05.T151136181178t0000.pin⟩

/-- `135421193097_t0000`（easy_24#11）
M-05 pin: payload module `Kepler.LP.M05.T135421193097t0000` (packed .dat bound certificate). -/
theorem lpT135421193097t0000 : LpTerminalCertifiedPinned "135421193097_t0000" :=
  ⟨Kepler.LP.M05.T135421193097t0000.pin⟩

/-- `160744222416_t0000`（easy_24#12）
M-05 pin: payload module `Kepler.LP.M05.T160744222416t0000` (packed .dat bound certificate). -/
theorem lpT160744222416t0000 : LpTerminalCertifiedPinned "160744222416_t0000" :=
  ⟨Kepler.LP.M05.T160744222416t0000.pin⟩

/-- `215620529166_t0000`（easy_24#13）
M-05 pin: payload module `Kepler.LP.M05.T215620529166t0000` (packed .dat bound certificate). -/
theorem lpT215620529166t0000 : LpTerminalCertifiedPinned "215620529166_t0000" :=
  ⟨Kepler.LP.M05.T215620529166t0000.pin⟩

/-- `238914854026_t0000`（easy_24#14）
M-05 pin: payload module `Kepler.LP.M05.T238914854026t0000` (packed .dat bound certificate). -/
theorem lpT238914854026t0000 : LpTerminalCertifiedPinned "238914854026_t0000" :=
  ⟨Kepler.LP.M05.T238914854026t0000.pin⟩

/-- `50787183174_t0000`（easy_24#15）
M-05 pin: payload module `Kepler.LP.M05.T50787183174t0000` (packed .dat bound certificate). -/
theorem lpT50787183174t0000 : LpTerminalCertifiedPinned "50787183174_t0000" :=
  ⟨Kepler.LP.M05.T50787183174t0000.pin⟩

/-- `103575822538_t0000`（easy_24#16）
M-05 pin: payload module `Kepler.LP.M05.T103575822538t0000` (packed .dat bound certificate). -/
theorem lpT103575822538t0000 : LpTerminalCertifiedPinned "103575822538_t0000" :=
  ⟨Kepler.LP.M05.T103575822538t0000.pin⟩

/-- `126173370722_t0000`（easy_24#17）
M-05 pin: payload module `Kepler.LP.M05.T126173370722t0000` (packed .dat bound certificate). -/
theorem lpT126173370722t0000 : LpTerminalCertifiedPinned "126173370722_t0000" :=
  ⟨Kepler.LP.M05.T126173370722t0000.pin⟩

/-- `220348727926_t0000`（easy_24#18）
M-05 pin: payload module `Kepler.LP.M05.T220348727926t0000` (packed .dat bound certificate). -/
theorem lpT220348727926t0000 : LpTerminalCertifiedPinned "220348727926_t0000" :=
  ⟨Kepler.LP.M05.T220348727926t0000.pin⟩

/-- `168815951322_t0000`（easy_24#19）
M-05 pin: payload module `Kepler.LP.M05.T168815951322t0000` (packed .dat bound certificate). -/
theorem lpT168815951322t0000 : LpTerminalCertifiedPinned "168815951322_t0000" :=
  ⟨Kepler.LP.M05.T168815951322t0000.pin⟩

/-- `223209654290_t0000`（easy_24#20）
M-05 pin: payload module `Kepler.LP.M05.T223209654290t0000` (packed .dat bound certificate). -/
theorem lpT223209654290t0000 : LpTerminalCertifiedPinned "223209654290_t0000" :=
  ⟨Kepler.LP.M05.T223209654290t0000.pin⟩

/-- `148708415644_t0000`（easy_24#21）
M-05 pin: payload module `Kepler.LP.M05.T148708415644t0000` (packed .dat bound certificate). -/
theorem lpT148708415644t0000 : LpTerminalCertifiedPinned "148708415644_t0000" :=
  ⟨Kepler.LP.M05.T148708415644t0000.pin⟩

/-- `73246602670_t0000`（easy_24#22）
M-05 pin: payload module `Kepler.LP.M05.T73246602670t0000` (packed .dat bound certificate). -/
theorem lpT73246602670t0000 : LpTerminalCertifiedPinned "73246602670_t0000" :=
  ⟨Kepler.LP.M05.T73246602670t0000.pin⟩

/-- `25923185518_t0000`（easy_24#23）
M-05 pin: payload module `Kepler.LP.M05.T25923185518t0000` (packed .dat bound certificate). -/
theorem lpT25923185518t0000 : LpTerminalCertifiedPinned "25923185518_t0000" :=
  ⟨Kepler.LP.M05.T25923185518t0000.pin⟩

/-- `95105503065_t0000`（easy_24#24）
M-05 pin: payload module `Kepler.LP.M05.T95105503065t0000` (packed .dat bound certificate). -/
theorem lpT95105503065t0000 : LpTerminalCertifiedPinned "95105503065_t0000" :=
  ⟨Kepler.LP.M05.T95105503065t0000.pin⟩

/-- `77040483092_t0000`（easy_24#25）
M-05 pin: payload module `Kepler.LP.M05.T77040483092t0000` (packed .dat bound certificate). -/
theorem lpT77040483092t0000 : LpTerminalCertifiedPinned "77040483092_t0000" :=
  ⟨Kepler.LP.M05.T77040483092t0000.pin⟩

/-- `124372143406_t0000`（easy_24#26）
M-05 pin: payload module `Kepler.LP.M05.T124372143406t0000` (packed .dat bound certificate). -/
theorem lpT124372143406t0000 : LpTerminalCertifiedPinned "124372143406_t0000" :=
  ⟨Kepler.LP.M05.T124372143406t0000.pin⟩

/-- `84942841119_t0000`（easy_24#27）
M-05 pin: payload module `Kepler.LP.M05.T84942841119t0000` (packed .dat bound certificate). -/
theorem lpT84942841119t0000 : LpTerminalCertifiedPinned "84942841119_t0000" :=
  ⟨Kepler.LP.M05.T84942841119t0000.pin⟩

/-- `188988337807_t0000`（easy_24#28）
M-05 pin: payload module `Kepler.LP.M05.T188988337807t0000` (packed .dat bound certificate). -/
theorem lpT188988337807t0000 : LpTerminalCertifiedPinned "188988337807_t0000" :=
  ⟨Kepler.LP.M05.T188988337807t0000.pin⟩

/-- `247308158264_t0000`（easy_24#29）
M-05 pin: payload module `Kepler.LP.M05.T247308158264t0000` (packed .dat bound certificate). -/
theorem lpT247308158264t0000 : LpTerminalCertifiedPinned "247308158264_t0000" :=
  ⟨Kepler.LP.M05.T247308158264t0000.pin⟩

/-- `20999902868_t0000`（easy_24#30）
M-05 pin: payload module `Kepler.LP.M05.T20999902868t0000` (packed .dat bound certificate). -/
theorem lpT20999902868t0000 : LpTerminalCertifiedPinned "20999902868_t0000" :=
  ⟨Kepler.LP.M05.T20999902868t0000.pin⟩

/-- `211546066407_t0000`（easy_24#31）
M-05 pin: payload module `Kepler.LP.M05.T211546066407t0000` (packed .dat bound certificate). -/
theorem lpT211546066407t0000 : LpTerminalCertifiedPinned "211546066407_t0000" :=
  ⟨Kepler.LP.M05.T211546066407t0000.pin⟩

/-- `191562182951_t0000`（easy_24#32）
M-05 pin: payload module `Kepler.LP.M05.T191562182951t0000` (packed .dat bound certificate). -/
theorem lpT191562182951t0000 : LpTerminalCertifiedPinned "191562182951_t0000" :=
  ⟨Kepler.LP.M05.T191562182951t0000.pin⟩

/-- `251209732967_t0000`（easy_24#33）
M-05 pin: payload module `Kepler.LP.M05.T251209732967t0000` (packed .dat bound certificate). -/
theorem lpT251209732967t0000 : LpTerminalCertifiedPinned "251209732967_t0000" :=
  ⟨Kepler.LP.M05.T251209732967t0000.pin⟩

/-- `8210216107_t0000`（easy_24#34）
M-05 pin: payload module `Kepler.LP.M05.T8210216107t0000` (packed .dat bound certificate). -/
theorem lpT8210216107t0000 : LpTerminalCertifiedPinned "8210216107_t0000" :=
  ⟨Kepler.LP.M05.T8210216107t0000.pin⟩

/-- `88320529642_t0000`（easy_24#35）
M-05 pin: payload module `Kepler.LP.M05.T88320529642t0000` (packed .dat bound certificate). -/
theorem lpT88320529642t0000 : LpTerminalCertifiedPinned "88320529642_t0000" :=
  ⟨Kepler.LP.M05.T88320529642t0000.pin⟩

/-- `163759606302_t0000`（easy_24#36）
M-05 pin: payload module `Kepler.LP.M05.T163759606302t0000` (packed .dat bound certificate). -/
theorem lpT163759606302t0000 : LpTerminalCertifiedPinned "163759606302_t0000" :=
  ⟨Kepler.LP.M05.T163759606302t0000.pin⟩

/-- `68882576948_t0000`（easy_24#37）
M-05 pin: payload module `Kepler.LP.M05.T68882576948t0000` (packed .dat bound certificate). -/
theorem lpT68882576948t0000 : LpTerminalCertifiedPinned "68882576948_t0000" :=
  ⟨Kepler.LP.M05.T68882576948t0000.pin⟩

/-- `106168004242_t0000`（easy_24#38）
M-05 pin: payload module `Kepler.LP.M05.T106168004242t0000` (packed .dat bound certificate). -/
theorem lpT106168004242t0000 : LpTerminalCertifiedPinned "106168004242_t0000" :=
  ⟨Kepler.LP.M05.T106168004242t0000.pin⟩

/-- `128881616379_t0000`（easy_24#39）
M-05 pin: payload module `Kepler.LP.M05.T128881616379t0000` (packed .dat bound certificate). -/
theorem lpT128881616379t0000 : LpTerminalCertifiedPinned "128881616379_t0000" :=
  ⟨Kepler.LP.M05.T128881616379t0000.pin⟩

/-- `168941837467_t0000`（easy_24#40）
M-05 pin: payload module `Kepler.LP.M05.T168941837467t0000` (packed .dat bound certificate). -/
theorem lpT168941837467t0000 : LpTerminalCertifiedPinned "168941837467_t0000" :=
  ⟨Kepler.LP.M05.T168941837467t0000.pin⟩

/-- `195109012810_t0000`（easy_24#41）
M-05 pin: payload module `Kepler.LP.M05.T195109012810t0000` (packed .dat bound certificate). -/
theorem lpT195109012810t0000 : LpTerminalCertifiedPinned "195109012810_t0000" :=
  ⟨Kepler.LP.M05.T195109012810t0000.pin⟩

/-- `48961373404_t0000`（easy_24#42）
M-05 pin: payload module `Kepler.LP.M05.T48961373404t0000` (packed .dat bound certificate). -/
theorem lpT48961373404t0000 : LpTerminalCertifiedPinned "48961373404_t0000" :=
  ⟨Kepler.LP.M05.T48961373404t0000.pin⟩

/-- `3158981639_t0000`（easy_24#43）
M-05 pin: payload module `Kepler.LP.M05.T3158981639t0000` (packed .dat bound certificate). -/
theorem lpT3158981639t0000 : LpTerminalCertifiedPinned "3158981639_t0000" :=
  ⟨Kepler.LP.M05.T3158981639t0000.pin⟩

/-- `237118771020_t0000`（easy_24#44）
M-05 pin: payload module `Kepler.LP.M05.T237118771020t0000` (packed .dat bound certificate). -/
theorem lpT237118771020t0000 : LpTerminalCertifiedPinned "237118771020_t0000" :=
  ⟨Kepler.LP.M05.T237118771020t0000.pin⟩

/-- `86121540203_t0000`（easy_24#45）
M-05 pin: payload module `Kepler.LP.M05.T86121540203t0000` (packed .dat bound certificate). -/
theorem lpT86121540203t0000 : LpTerminalCertifiedPinned "86121540203_t0000" :=
  ⟨Kepler.LP.M05.T86121540203t0000.pin⟩

/-- `211202636201_t0000`（easy_24#46）
M-05 pin: payload module `Kepler.LP.M05.T211202636201t0000` (packed .dat bound certificate). -/
theorem lpT211202636201t0000 : LpTerminalCertifiedPinned "211202636201_t0000" :=
  ⟨Kepler.LP.M05.T211202636201t0000.pin⟩

/-- `65356194794_t0000`（easy_24#47）
M-05 pin: payload module `Kepler.LP.M05.T65356194794t0000` (packed .dat bound certificate). -/
theorem lpT65356194794t0000 : LpTerminalCertifiedPinned "65356194794_t0000" :=
  ⟨Kepler.LP.M05.T65356194794t0000.pin⟩

/-- `35249808201_t0000`（easy_24#48）
M-05 pin: payload module `Kepler.LP.M05.T35249808201t0000` (packed .dat bound certificate). -/
theorem lpT35249808201t0000 : LpTerminalCertifiedPinned "35249808201_t0000" :=
  ⟨Kepler.LP.M05.T35249808201t0000.pin⟩

/-- `77185543149_t0000`（easy_24#49）
M-05 pin: payload module `Kepler.LP.M05.T77185543149t0000` (packed .dat bound certificate). -/
theorem lpT77185543149t0000 : LpTerminalCertifiedPinned "77185543149_t0000" :=
  ⟨Kepler.LP.M05.T77185543149t0000.pin⟩

/-- `44618454983_t0000`（easy_24#50）
M-05 pin: payload module `Kepler.LP.M05.T44618454983t0000` (packed .dat bound certificate). -/
theorem lpT44618454983t0000 : LpTerminalCertifiedPinned "44618454983_t0000" :=
  ⟨Kepler.LP.M05.T44618454983t0000.pin⟩

/-- `126208711933_t0000`（easy_24#51）
M-05 pin: payload module `Kepler.LP.M05.T126208711933t0000` (packed .dat bound certificate). -/
theorem lpT126208711933t0000 : LpTerminalCertifiedPinned "126208711933_t0000" :=
  ⟨Kepler.LP.M05.T126208711933t0000.pin⟩

/-- `47166144886_t0000`（easy_24#52）
M-05 pin: payload module `Kepler.LP.M05.T47166144886t0000` (packed .dat bound certificate). -/
theorem lpT47166144886t0000 : LpTerminalCertifiedPinned "47166144886_t0000" :=
  ⟨Kepler.LP.M05.T47166144886t0000.pin⟩

/-- `191608643561_t0000`（easy_24#53）
M-05 pin: payload module `Kepler.LP.M05.T191608643561t0000` (packed .dat bound certificate). -/
theorem lpT191608643561t0000 : LpTerminalCertifiedPinned "191608643561_t0000" :=
  ⟨Kepler.LP.M05.T191608643561t0000.pin⟩

/-- `245847720400_t0000`（easy_24#54）
M-05 pin: payload module `Kepler.LP.M05.T245847720400t0000` (packed .dat bound certificate). -/
theorem lpT245847720400t0000 : LpTerminalCertifiedPinned "245847720400_t0000" :=
  ⟨Kepler.LP.M05.T245847720400t0000.pin⟩

/-- `173182332664_t0000`（easy_24#55）
M-05 pin: payload module `Kepler.LP.M05.T173182332664t0000` (packed .dat bound certificate). -/
theorem lpT173182332664t0000 : LpTerminalCertifiedPinned "173182332664_t0000" :=
  ⟨Kepler.LP.M05.T173182332664t0000.pin⟩

/-- `238749024455_t0000`（easy_24#56）
M-05 pin: payload module `Kepler.LP.M05.T238749024455t0000` (packed .dat bound certificate). -/
theorem lpT238749024455t0000 : LpTerminalCertifiedPinned "238749024455_t0000" :=
  ⟨Kepler.LP.M05.T238749024455t0000.pin⟩

/-- `137512782048_t0000`（easy_24#57）
M-05 pin: payload module `Kepler.LP.M05.T137512782048t0000` (packed .dat bound certificate). -/
theorem lpT137512782048t0000 : LpTerminalCertifiedPinned "137512782048_t0000" :=
  ⟨Kepler.LP.M05.T137512782048t0000.pin⟩

/-- `130006225532_t0000`（easy_24#58）
M-05 pin: payload module `Kepler.LP.M05.T130006225532t0000` (packed .dat bound certificate). -/
theorem lpT130006225532t0000 : LpTerminalCertifiedPinned "130006225532_t0000" :=
  ⟨Kepler.LP.M05.T130006225532t0000.pin⟩

/-- `84484168907_t0000`（easy_24#59）
M-05 pin: payload module `Kepler.LP.M05.T84484168907t0000` (packed .dat bound certificate). -/
theorem lpT84484168907t0000 : LpTerminalCertifiedPinned "84484168907_t0000" :=
  ⟨Kepler.LP.M05.T84484168907t0000.pin⟩

/-- `43440436069_t0000`（easy_24#60）
M-05 pin: payload module `Kepler.LP.M05.T43440436069t0000` (packed .dat bound certificate). -/
theorem lpT43440436069t0000 : LpTerminalCertifiedPinned "43440436069_t0000" :=
  ⟨Kepler.LP.M05.T43440436069t0000.pin⟩

/-- `182429269100_t0000`（easy_24#61）
M-05 pin: payload module `Kepler.LP.M05.T182429269100t0000` (packed .dat bound certificate). -/
theorem lpT182429269100t0000 : LpTerminalCertifiedPinned "182429269100_t0000" :=
  ⟨Kepler.LP.M05.T182429269100t0000.pin⟩

/-- `85964564028_t0000`（easy_24#62）
M-05 pin: payload module `Kepler.LP.M05.T85964564028t0000` (packed .dat bound certificate). -/
theorem lpT85964564028t0000 : LpTerminalCertifiedPinned "85964564028_t0000" :=
  ⟨Kepler.LP.M05.T85964564028t0000.pin⟩

/-- `174024623028_t0000`（easy_24#63）
M-05 pin: payload module `Kepler.LP.M05.T174024623028t0000` (packed .dat bound certificate). -/
theorem lpT174024623028t0000 : LpTerminalCertifiedPinned "174024623028_t0000" :=
  ⟨Kepler.LP.M05.T174024623028t0000.pin⟩

/-- `22544058670_t0000`（easy_24#64）
M-05 pin: payload module `Kepler.LP.M05.T22544058670t0000` (packed .dat bound certificate). -/
theorem lpT22544058670t0000 : LpTerminalCertifiedPinned "22544058670_t0000" :=
  ⟨Kepler.LP.M05.T22544058670t0000.pin⟩

/-- `196177273101_t0000`（easy_24#65）
M-05 pin: payload module `Kepler.LP.M05.T196177273101t0000` (packed .dat bound certificate). -/
theorem lpT196177273101t0000 : LpTerminalCertifiedPinned "196177273101_t0000" :=
  ⟨Kepler.LP.M05.T196177273101t0000.pin⟩

/-- `154594657197_t0000`（easy_24#66）
M-05 pin: payload module `Kepler.LP.M05.T154594657197t0000` (packed .dat bound certificate). -/
theorem lpT154594657197t0000 : LpTerminalCertifiedPinned "154594657197_t0000" :=
  ⟨Kepler.LP.M05.T154594657197t0000.pin⟩

/-- `113460579441_t0000`（easy_24#67）
M-05 pin: payload module `Kepler.LP.M05.T113460579441t0000` (packed .dat bound certificate). -/
theorem lpT113460579441t0000 : LpTerminalCertifiedPinned "113460579441_t0000" :=
  ⟨Kepler.LP.M05.T113460579441t0000.pin⟩

/-- `15188812039_t0000`（easy_24#68）
M-05 pin: payload module `Kepler.LP.M05.T15188812039t0000` (packed .dat bound certificate). -/
theorem lpT15188812039t0000 : LpTerminalCertifiedPinned "15188812039_t0000" :=
  ⟨Kepler.LP.M05.T15188812039t0000.pin⟩

/-- `152408428350_t0000`（easy_24#69）
M-05 pin: payload module `Kepler.LP.M05.T152408428350t0000` (packed .dat bound certificate). -/
theorem lpT152408428350t0000 : LpTerminalCertifiedPinned "152408428350_t0000" :=
  ⟨Kepler.LP.M05.T152408428350t0000.pin⟩

/-- `92066797801_t0000`（easy_24#70）
M-05 pin: payload module `Kepler.LP.M05.T92066797801t0000` (packed .dat bound certificate). -/
theorem lpT92066797801t0000 : LpTerminalCertifiedPinned "92066797801_t0000" :=
  ⟨Kepler.LP.M05.T92066797801t0000.pin⟩

/-- `233367454849_t0000`（easy_24#71）
M-05 pin: payload module `Kepler.LP.M05.T233367454849t0000` (packed .dat bound certificate). -/
theorem lpT233367454849t0000 : LpTerminalCertifiedPinned "233367454849_t0000" :=
  ⟨Kepler.LP.M05.T233367454849t0000.pin⟩

/-- `93150608480_t0000`（easy_24#72）
M-05 pin: payload module `Kepler.LP.M05.T93150608480t0000` (packed .dat bound certificate). -/
theorem lpT93150608480t0000 : LpTerminalCertifiedPinned "93150608480_t0000" :=
  ⟨Kepler.LP.M05.T93150608480t0000.pin⟩

/-- `245296047775_t0000`（easy_24#73）
M-05 pin: payload module `Kepler.LP.M05.T245296047775t0000` (packed .dat bound certificate). -/
theorem lpT245296047775t0000 : LpTerminalCertifiedPinned "245296047775_t0000" :=
  ⟨Kepler.LP.M05.T245296047775t0000.pin⟩

/-- `174102788692_t0000`（easy_24#74）
M-05 pin: payload module `Kepler.LP.M05.T174102788692t0000` (packed .dat bound certificate). -/
theorem lpT174102788692t0000 : LpTerminalCertifiedPinned "174102788692_t0000" :=
  ⟨Kepler.LP.M05.T174102788692t0000.pin⟩

/-- `231202786691_t0000`（easy_24#75）
M-05 pin: payload module `Kepler.LP.M05.T231202786691t0000` (packed .dat bound certificate). -/
theorem lpT231202786691t0000 : LpTerminalCertifiedPinned "231202786691_t0000" :=
  ⟨Kepler.LP.M05.T231202786691t0000.pin⟩

/-- `223014387899_t0000`（easy_24#76）
M-05 pin: payload module `Kepler.LP.M05.T223014387899t0000` (packed .dat bound certificate). -/
theorem lpT223014387899t0000 : LpTerminalCertifiedPinned "223014387899_t0000" :=
  ⟨Kepler.LP.M05.T223014387899t0000.pin⟩

/-- `250372705121_t0000`（easy_24#77）
M-05 pin: payload module `Kepler.LP.M05.T250372705121t0000` (packed .dat bound certificate). -/
theorem lpT250372705121t0000 : LpTerminalCertifiedPinned "250372705121_t0000" :=
  ⟨Kepler.LP.M05.T250372705121t0000.pin⟩

/-- `23139744483_t0000`（easy_24#78）
M-05 pin: payload module `Kepler.LP.M05.T23139744483t0000` (packed .dat bound certificate). -/
theorem lpT23139744483t0000 : LpTerminalCertifiedPinned "23139744483_t0000" :=
  ⟨Kepler.LP.M05.T23139744483t0000.pin⟩

/-- `32093245661_t0000`（easy_24#79）
M-05 pin: payload module `Kepler.LP.M05.T32093245661t0000` (packed .dat bound certificate). -/
theorem lpT32093245661t0000 : LpTerminalCertifiedPinned "32093245661_t0000" :=
  ⟨Kepler.LP.M05.T32093245661t0000.pin⟩

/-- `86324340346_t0000`（easy_24#80）
M-05 pin: payload module `Kepler.LP.M05.T86324340346t0000` (packed .dat bound certificate). -/
theorem lpT86324340346t0000 : LpTerminalCertifiedPinned "86324340346_t0000" :=
  ⟨Kepler.LP.M05.T86324340346t0000.pin⟩

/-- `170297150456_t0000`（easy_24#81）
M-05 pin: payload module `Kepler.LP.M05.T170297150456t0000` (packed .dat bound certificate). -/
theorem lpT170297150456t0000 : LpTerminalCertifiedPinned "170297150456_t0000" :=
  ⟨Kepler.LP.M05.T170297150456t0000.pin⟩

/-- `52296628513_t0000`（easy_24#82）
M-05 pin: payload module `Kepler.LP.M05.T52296628513t0000` (packed .dat bound certificate). -/
theorem lpT52296628513t0000 : LpTerminalCertifiedPinned "52296628513_t0000" :=
  ⟨Kepler.LP.M05.T52296628513t0000.pin⟩

/-- `164437621294_t0000`（easy_24#83）
M-05 pin: payload module `Kepler.LP.M05.T164437621294t0000` (packed .dat bound certificate). -/
theorem lpT164437621294t0000 : LpTerminalCertifiedPinned "164437621294_t0000" :=
  ⟨Kepler.LP.M05.T164437621294t0000.pin⟩

/-- `7572745847_t0000`（easy_24#84）
M-05 pin: payload module `Kepler.LP.M05.T7572745847t0000` (packed .dat bound certificate). -/
theorem lpT7572745847t0000 : LpTerminalCertifiedPinned "7572745847_t0000" :=
  ⟨Kepler.LP.M05.T7572745847t0000.pin⟩

/-- `78383829510_t0000`（easy_24#85）
M-05 pin: payload module `Kepler.LP.M05.T78383829510t0000` (packed .dat bound certificate). -/
theorem lpT78383829510t0000 : LpTerminalCertifiedPinned "78383829510_t0000" :=
  ⟨Kepler.LP.M05.T78383829510t0000.pin⟩

/-- `27194452205_t0000`（easy_24#86）
M-05 pin: payload module `Kepler.LP.M05.T27194452205t0000` (packed .dat bound certificate). -/
theorem lpT27194452205t0000 : LpTerminalCertifiedPinned "27194452205_t0000" :=
  ⟨Kepler.LP.M05.T27194452205t0000.pin⟩

/-- `30040807742_t0000`（easy_24#87）
M-05 pin: payload module `Kepler.LP.M05.T30040807742t0000` (packed .dat bound certificate). -/
theorem lpT30040807742t0000 : LpTerminalCertifiedPinned "30040807742_t0000" :=
  ⟨Kepler.LP.M05.T30040807742t0000.pin⟩

/-- `164202361427_t0000`（easy_24#88）
M-05 pin: payload module `Kepler.LP.M05.T164202361427t0000` (packed .dat bound certificate). -/
theorem lpT164202361427t0000 : LpTerminalCertifiedPinned "164202361427_t0000" :=
  ⟨Kepler.LP.M05.T164202361427t0000.pin⟩

theorem lpAllRoot52Pinned : AllLpTerminalCertifiedPinned lpRootIds52 := by
  intro id hid
  simp only [lpRootIds52, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT248944432729t0000
  rcases hid with rfl | hid
  · exact lpT148499131088t0000
  rcases hid with rfl | hid
  · exact lpT104856196733t0000
  rcases hid with rfl | hid
  · exact lpT156961640404t0000
  rcases hid with rfl | hid
  · exact lpT173938643621t0000
  rcases hid with rfl | hid
  · exact lpT167905406331t0000
  rcases hid with rfl | hid
  · exact lpT92744162160t0000
  rcases hid with rfl | hid
  · exact lpT112703311310t0000
  rcases hid with rfl | hid
  · exact lpT218109966886t0000
  rcases hid with rfl | hid
  · exact lpT98432671098t0000
  rcases hid with rfl | hid
  · exact lpT39975788790t0000
  rcases hid with rfl | hid
  · exact lpT202278146511t0000
  rcases hid with rfl | hid
  · exact lpT97286133003t0000
  rcases hid with rfl | hid
  · exact lpT194293225797t0000
  rcases hid with rfl | hid
  · exact lpT196732182352t0000
  rcases hid with rfl | hid
  · exact lpT80185357716t0000
  rcases hid with rfl | hid
  · exact lpT31925646273t0000
  rcases hid with rfl | hid
  · exact lpT237157104098t0000
  rcases hid with rfl | hid
  · exact lpT147617427936t0000
  rcases hid with rfl | hid
  · exact lpT214413824625t0000
  rcases hid with rfl | hid
  · exact lpT18374365762t0000
  rcases hid with rfl | hid
  · exact lpT56581527422t0000
  rcases hid with rfl | hid
  · exact lpT154646617178t0000
  rcases hid with rfl | hid
  · exact lpT182594816488t0000
  rcases hid with rfl | hid
  · exact lpT10216187164t0000
  rcases hid with rfl | hid
  · exact lpT65889076505t0000
  rcases hid with rfl | hid
  · exact lpT160178873251t0000
  rcases hid with rfl | hid
  · exact lpT133322074246t0000
  rcases hid with rfl | hid
  · exact lpT154061522442t0000
  rcases hid with rfl | hid
  · exact lpT49316607569t0000
  rcases hid with rfl | hid
  · exact lpT96309090284t0000
  rcases hid with rfl | hid
  · exact lpT60459136488t0000
  rcases hid with rfl | hid
  · exact lpT222639319117t0000
  rcases hid with rfl | hid
  · exact lpT179375385723t0000
  rcases hid with rfl | hid
  · exact lpT13499899758t0000
  rcases hid with rfl | hid
  · exact lpT90172142209t0000
  rcases hid with rfl | hid
  · exact lpT123179820310t0000
  rcases hid with rfl | hid
  · exact lpT104183705151t0000
  rcases hid with rfl | hid
  · exact lpT167564467208t0000
  rcases hid with rfl | hid
  · exact lpT192918798500t0000
  rcases hid with rfl | hid
  · exact lpT134721964635t0000
  rcases hid with rfl | hid
  · exact lpT250918008472t0000
  rcases hid with rfl | hid
  · exact lpT60550129111t0000
  rcases hid with rfl | hid
  · exact lpT130361279094t0000
  rcases hid with rfl | hid
  · exact lpT29396239413t0000
  rcases hid with rfl | hid
  · exact lpT50437186274t0000
  rcases hid with rfl | hid
  · exact lpT70286550637t0000
  rcases hid with rfl | hid
  · exact lpT4834013985t0000
  rcases hid with rfl | hid
  · exact lpT179959176070t0000
  rcases hid with rfl | hid
  · exact lpT231682055426t0000
  rcases hid with rfl | hid
  · exact lpT234779909352t0000
  rcases hid with rfl | hid
  · exact lpT129254087338t0000
  rcases hid with rfl | hid
  · exact lpT77147659960t0000
  rcases hid with rfl | hid
  · exact lpT67464978533t0000
  rcases hid with rfl | hid
  · exact lpT86056730028t0000
  rcases hid with rfl | hid
  · exact lpT199301919242t0000
  rcases hid with rfl | hid
  · exact lpT50470177236t0000
  rcases hid with rfl | hid
  · exact lpT163088101580t0000
  rcases hid with rfl | hid
  · exact lpT246989599637t0000
  rcases hid with rfl | hid
  · exact lpT149900812706t0000
  rcases hid with rfl | hid
  · exact lpT118546463343t0000
  rcases hid with rfl | hid
  · exact lpT157650734782t0000
  rcases hid with rfl | hid
  · exact lpT153786043733t0000
  rcases hid with rfl | hid
  · exact lpT46574011928t0000
  rcases hid with rfl | hid
  · exact lpT100870923816t0000
  rcases hid with rfl | hid
  · exact lpT184484500516t0000
  rcases hid with rfl | hid
  · exact lpT4999387051t0000
  rcases hid with rfl | hid
  · exact lpT148941013562t0000
  rcases hid with rfl | hid
  · exact lpT245574832065t0000
  rcases hid with rfl | hid
  · exact lpT167806803675t0000
  rcases hid with rfl | hid
  · exact lpT189584305669t0000
  rcases hid with rfl | hid
  · exact lpT232871850661t0000
  rcases hid with rfl | hid
  · exact lpT11583006762t0000
  rcases hid with rfl | hid
  · exact lpT152882562421t0000
  rcases hid with rfl | hid
  · exact lpT196325517797t0000
  rcases hid with rfl | hid
  · exact lpT138013542134t0000
  rcases hid with rfl | hid
  · exact lpT158839078181t0000
  rcases hid with rfl | hid
  · exact lpT146978090677t0000
  rcases hid with rfl | hid
  · exact lpT129154206078t0000
  rcases hid with rfl | hid
  · exact lpT195399441309t0000
  rcases hid with rfl | hid
  · exact lpT12672293886t0000
  rcases hid with rfl | hid
  · exact lpT181131817646t0000
  rcases hid with rfl | hid
  · exact lpT58425338324t0000
  rcases hid with rfl | hid
  · exact lpT26939105909t0000
  rcases hid with rfl | hid
  · exact lpT208192928720t0000
  rcases hid with rfl | hid
  · exact lpT122952481929t0000
  rcases hid with rfl | hid
  · exact lpT198037486480t0000
  rcases hid with rfl | hid
  · exact lpT82214932146t0000
  rcases hid with rfl | hid
  · exact lpT43302499497t0000
  rcases hid with rfl | hid
  · exact lpT154830969356t0000
  rcases hid with rfl | hid
  · exact lpT115837294058t0000
  rcases hid with rfl | hid
  · exact lpT51482755801t0000
  rcases hid with rfl | hid
  · exact lpT23181615736t0000
  rcases hid with rfl | hid
  · exact lpT109443344130t0000
  rcases hid with rfl | hid
  · exact lpT139477821657t0000
  rcases hid with rfl | hid
  · exact lpT76064274680t0000
  rcases hid with rfl | hid
  · exact lpT43543069679t0000
  rcases hid with rfl | hid
  · exact lpT188848575007t0000
  rcases hid with rfl | hid
  · exact lpT82252732214t0000
  rcases hid with rfl | hid
  · exact lpT189632428072t0000
  rcases hid with rfl | hid
  · exact lpT114123262701t0000
  rcases hid with rfl | hid
  · exact lpT38321436034t0000
  rcases hid with rfl | hid
  · exact lpT36457116401t0000
  rcases hid with rfl | hid
  · exact lpT28055658386t0000
  rcases hid with rfl | hid
  · exact lpT219582057870t0000
  rcases hid with rfl | hid
  · exact lpT233820289860t0000
  rcases hid with rfl | hid
  · exact lpT114519690772t0000
  rcases hid with rfl | hid
  · exact lpT105349443916t0000
  rcases hid with rfl | hid
  · exact lpT218713857848t0000
  rcases hid with rfl | hid
  · exact lpT192496780062t0000
  rcases hid with rfl | hid
  · exact lpT167023745986t0000
  rcases hid with rfl | hid
  · exact lpT67251845830t0000
  rcases hid with rfl | hid
  · exact lpT146201129310t0000
  rcases hid with rfl | hid
  · exact lpT146822675311t0000
  rcases hid with rfl | hid
  · exact lpT182265945592t0000
  rcases hid with rfl | hid
  · exact lpT61618476022t0000
  rcases hid with rfl | hid
  · exact lpT76705707037t0000
  rcases hid with rfl | hid
  · exact lpT164722148100t0000
  rcases hid with rfl | hid
  · exact lpT207632039315t0000
  rcases hid with rfl | hid
  · exact lpT226633112506t0000
  rcases hid with rfl | hid
  · exact lpT184127996798t0000
  rcases hid with rfl | hid
  · exact lpT127956409582t0000
  rcases hid with rfl | hid
  · exact lpT8810837271t0000
  rcases hid with rfl | hid
  · exact lpT38634190110t0000
  rcases hid with rfl | hid
  · exact lpT3195306343t0000
  rcases hid with rfl | hid
  · exact lpT46001988737t0000
  rcases hid with rfl | hid
  · exact lpT142265137689t0000
  rcases hid with rfl | hid
  · exact lpT222922489420t0000
  rcases hid with rfl | hid
  · exact lpT228211146311t0000
  rcases hid with rfl | hid
  · exact lpT143074275910t0000
  rcases hid with rfl | hid
  · exact lpT144609373932t0000
  rcases hid with rfl | hid
  · exact lpT19122531329t0000
  rcases hid with rfl | hid
  · exact lpT88164141177t0000
  rcases hid with rfl | hid
  · exact lpT117245943081t0000
  rcases hid with rfl | hid
  · exact lpT214849612991t0000
  rcases hid with rfl | hid
  · exact lpT157147903425t0000
  rcases hid with rfl | hid
  · exact lpT102707736369t0000
  rcases hid with rfl | hid
  · exact lpT52436964034t0000
  rcases hid with rfl | hid
  · exact lpT65857826342t0000
  rcases hid with rfl | hid
  · exact lpT132445013175t0000
  rcases hid with rfl | hid
  · exact lpT131798389755t0000
  rcases hid with rfl | hid
  · exact lpT6896240695t0000
  rcases hid with rfl | hid
  · exact lpT27405456401t0000
  rcases hid with rfl | hid
  · exact lpT154580579458t0000
  rcases hid with rfl | hid
  · exact lpT125836661890t0000
  rcases hid with rfl | hid
  · exact lpT224580425049t0000
  rcases hid with rfl | hid
  · exact lpT130202901902t0000
  rcases hid with rfl | hid
  · exact lpT10693878727t0000
  rcases hid with rfl | hid
  · exact lpT172643414748t0000
  rcases hid with rfl | hid
  · exact lpT24439196187t0000
  rcases hid with rfl | hid
  · exact lpT9212340173t0000
  rcases hid with rfl | hid
  · exact lpT78745065323t0000
  rcases hid with rfl | hid
  · exact lpT28725392551t0000
  rcases hid with rfl | hid
  · exact lpT229982653839t0000
  rcases hid with rfl | hid
  · exact lpT14425740894t0000
  rcases hid with rfl | hid
  · exact lpT226155279924t0000
  rcases hid with rfl | hid
  · exact lpT174178374643t0000
  rcases hid with rfl | hid
  · exact lpT229392985105t0000
  rcases hid with rfl | hid
  · exact lpT251710774323t0000
  rcases hid with rfl | hid
  · exact lpT96274031130t0000
  rcases hid with rfl | hid
  · exact lpT133464738927t0000
  rcases hid with rfl | hid
  · exact lpT14438976267t0000
  rcases hid with rfl | hid
  · exact lpT29803374745t0000
  rcases hid with rfl | hid
  · exact lpT1050101503t0000
  rcases hid with rfl | hid
  · exact lpT163899249377t0000
  rcases hid with rfl | hid
  · exact lpT25265468541t0000
  rcases hid with rfl | hid
  · exact lpT72122737805t0000
  rcases hid with rfl | hid
  · exact lpT144551265842t0000
  rcases hid with rfl | hid
  · exact lpT142124167490t0000
  rcases hid with rfl | hid
  · exact lpT130930249767t0000
  rcases hid with rfl | hid
  · exact lpT101765332376t0000
  rcases hid with rfl | hid
  · exact lpT151136181178t0000
  rcases hid with rfl | hid
  · exact lpT135421193097t0000
  rcases hid with rfl | hid
  · exact lpT160744222416t0000
  rcases hid with rfl | hid
  · exact lpT215620529166t0000
  rcases hid with rfl | hid
  · exact lpT238914854026t0000
  rcases hid with rfl | hid
  · exact lpT50787183174t0000
  rcases hid with rfl | hid
  · exact lpT103575822538t0000
  rcases hid with rfl | hid
  · exact lpT126173370722t0000
  rcases hid with rfl | hid
  · exact lpT220348727926t0000
  rcases hid with rfl | hid
  · exact lpT168815951322t0000
  rcases hid with rfl | hid
  · exact lpT223209654290t0000
  rcases hid with rfl | hid
  · exact lpT148708415644t0000
  rcases hid with rfl | hid
  · exact lpT73246602670t0000
  rcases hid with rfl | hid
  · exact lpT25923185518t0000
  rcases hid with rfl | hid
  · exact lpT95105503065t0000
  rcases hid with rfl | hid
  · exact lpT77040483092t0000
  rcases hid with rfl | hid
  · exact lpT124372143406t0000
  rcases hid with rfl | hid
  · exact lpT84942841119t0000
  rcases hid with rfl | hid
  · exact lpT188988337807t0000
  rcases hid with rfl | hid
  · exact lpT247308158264t0000
  rcases hid with rfl | hid
  · exact lpT20999902868t0000
  rcases hid with rfl | hid
  · exact lpT211546066407t0000
  rcases hid with rfl | hid
  · exact lpT191562182951t0000
  rcases hid with rfl | hid
  · exact lpT251209732967t0000
  rcases hid with rfl | hid
  · exact lpT8210216107t0000
  rcases hid with rfl | hid
  · exact lpT88320529642t0000
  rcases hid with rfl | hid
  · exact lpT163759606302t0000
  rcases hid with rfl | hid
  · exact lpT68882576948t0000
  rcases hid with rfl | hid
  · exact lpT106168004242t0000
  rcases hid with rfl | hid
  · exact lpT128881616379t0000
  rcases hid with rfl | hid
  · exact lpT168941837467t0000
  rcases hid with rfl | hid
  · exact lpT195109012810t0000
  rcases hid with rfl | hid
  · exact lpT48961373404t0000
  rcases hid with rfl | hid
  · exact lpT3158981639t0000
  rcases hid with rfl | hid
  · exact lpT237118771020t0000
  rcases hid with rfl | hid
  · exact lpT86121540203t0000
  rcases hid with rfl | hid
  · exact lpT211202636201t0000
  rcases hid with rfl | hid
  · exact lpT65356194794t0000
  rcases hid with rfl | hid
  · exact lpT35249808201t0000
  rcases hid with rfl | hid
  · exact lpT77185543149t0000
  rcases hid with rfl | hid
  · exact lpT44618454983t0000
  rcases hid with rfl | hid
  · exact lpT126208711933t0000
  rcases hid with rfl | hid
  · exact lpT47166144886t0000
  rcases hid with rfl | hid
  · exact lpT191608643561t0000
  rcases hid with rfl | hid
  · exact lpT245847720400t0000
  rcases hid with rfl | hid
  · exact lpT173182332664t0000
  rcases hid with rfl | hid
  · exact lpT238749024455t0000
  rcases hid with rfl | hid
  · exact lpT137512782048t0000
  rcases hid with rfl | hid
  · exact lpT130006225532t0000
  rcases hid with rfl | hid
  · exact lpT84484168907t0000
  rcases hid with rfl | hid
  · exact lpT43440436069t0000
  rcases hid with rfl | hid
  · exact lpT182429269100t0000
  rcases hid with rfl | hid
  · exact lpT85964564028t0000
  rcases hid with rfl | hid
  · exact lpT174024623028t0000
  rcases hid with rfl | hid
  · exact lpT22544058670t0000
  rcases hid with rfl | hid
  · exact lpT196177273101t0000
  rcases hid with rfl | hid
  · exact lpT154594657197t0000
  rcases hid with rfl | hid
  · exact lpT113460579441t0000
  rcases hid with rfl | hid
  · exact lpT15188812039t0000
  rcases hid with rfl | hid
  · exact lpT152408428350t0000
  rcases hid with rfl | hid
  · exact lpT92066797801t0000
  rcases hid with rfl | hid
  · exact lpT233367454849t0000
  rcases hid with rfl | hid
  · exact lpT93150608480t0000
  rcases hid with rfl | hid
  · exact lpT245296047775t0000
  rcases hid with rfl | hid
  · exact lpT174102788692t0000
  rcases hid with rfl | hid
  · exact lpT231202786691t0000
  rcases hid with rfl | hid
  · exact lpT223014387899t0000
  rcases hid with rfl | hid
  · exact lpT250372705121t0000
  rcases hid with rfl | hid
  · exact lpT23139744483t0000
  rcases hid with rfl | hid
  · exact lpT32093245661t0000
  rcases hid with rfl | hid
  · exact lpT86324340346t0000
  rcases hid with rfl | hid
  · exact lpT170297150456t0000
  rcases hid with rfl | hid
  · exact lpT52296628513t0000
  rcases hid with rfl | hid
  · exact lpT164437621294t0000
  rcases hid with rfl | hid
  · exact lpT7572745847t0000
  rcases hid with rfl | hid
  · exact lpT78383829510t0000
  rcases hid with rfl | hid
  · exact lpT27194452205t0000
  rcases hid with rfl | hid
  · exact lpT30040807742t0000
  rcases hid with rfl | hnil
  · exact lpT164202361427t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot52 : AllLpTerminalCertified lpRootIds52 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot52Pinned

end Kepler.Text.LP
