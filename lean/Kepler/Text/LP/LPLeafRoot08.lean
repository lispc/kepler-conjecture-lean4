/-
  Kepler/Text/LP/LPLeafRoot08 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T121167066683t0000
import Kepler.LP.M05.T19619628533t0000
import Kepler.LP.M05.T41901252173t0000
import Kepler.LP.M05.T66647795160t0000
import Kepler.LP.M05.T109524441447t0000
import Kepler.LP.M05.T249421725074t0000
import Kepler.LP.M05.T81865534133t0000
import Kepler.LP.M05.T24240114829t0000
import Kepler.LP.M05.T112509961085t0000
import Kepler.LP.M05.T238911078234t0000
import Kepler.LP.M05.T215709487471t0000
import Kepler.LP.M05.T235129139246t0000
import Kepler.LP.M05.T162868877209t0000
import Kepler.LP.M05.T83060930324t0000
import Kepler.LP.M05.T145331564932t0000
import Kepler.LP.M05.T22314017502t0000
import Kepler.LP.M05.T168755900746t0000
import Kepler.LP.M05.T85518556733t0000
import Kepler.LP.M05.T62533208584t0000
import Kepler.LP.M05.T219981448158t0000
import Kepler.LP.M05.T207460521639t0000
import Kepler.LP.M05.T165776184284t0000
import Kepler.LP.M05.T26918816962t0000
import Kepler.LP.M05.T106325761547t0000
import Kepler.LP.M05.T124094480930t0000
import Kepler.LP.M05.T232731079892t0000
import Kepler.LP.M05.T221932151527t0000
import Kepler.LP.M05.T186566179858t0000
import Kepler.LP.M05.T56814868230t0000
import Kepler.LP.M05.T23375935597t0000
import Kepler.LP.M05.T73618306932t0000
import Kepler.LP.M05.T175423315862t0000
import Kepler.LP.M05.T140687147007t0000
import Kepler.LP.M05.T134071141871t0000
import Kepler.LP.M05.T14005811171t0000
import Kepler.LP.M05.T32641992008t0000
import Kepler.LP.M05.T154102880975t0000
import Kepler.LP.M05.T245622777524t0000
import Kepler.LP.M05.T214015650373t0000
import Kepler.LP.M05.T180564075803t0000
import Kepler.LP.M05.T106896430546t0000
import Kepler.LP.M05.T9527136168t0000
import Kepler.LP.M05.T201921998259t0000
import Kepler.LP.M05.T159138128923t0000
import Kepler.LP.M05.T199103913056t0000
import Kepler.LP.M05.T171295802492t0000
import Kepler.LP.M05.T13332895927t0000
import Kepler.LP.M05.T168826455489t0000
import Kepler.LP.M05.T51146765088t0000
import Kepler.LP.M05.T167435275049t0000
import Kepler.LP.M05.T30827936362t0000
import Kepler.LP.M05.T20342949102t0000
import Kepler.LP.M05.T160290721200t0000
import Kepler.LP.M05.T85577394721t0000
import Kepler.LP.M05.T113538388722t0000
import Kepler.LP.M05.T11345299295t0000
import Kepler.LP.M05.T7283440488t0000
import Kepler.LP.M05.T131456561019t0000
import Kepler.LP.M05.T238491876578t0000
import Kepler.LP.M05.T44460800000t0000
import Kepler.LP.M05.T52201781225t0000
import Kepler.LP.M05.T18622620443t0000
import Kepler.LP.M05.T15755800174t0000
import Kepler.LP.M05.T143737866210t0000
import Kepler.LP.M05.T197640869375t0000
import Kepler.LP.M05.T120220840189t0000
import Kepler.LP.M05.T98446586073t0000
import Kepler.LP.M05.T137697252987t0000
import Kepler.LP.M05.T182304905349t0000
import Kepler.LP.M05.T37090642386t0000
import Kepler.LP.M05.T236385956720t0000
import Kepler.LP.M05.T93779901695t0000
import Kepler.LP.M05.T124964793572t0000
import Kepler.LP.M05.T206437571330t0000
import Kepler.LP.M05.T39876147358t0000
import Kepler.LP.M05.T111715157203t0000
import Kepler.LP.M05.T210466148689t0000
import Kepler.LP.M05.T242686188782t0000
import Kepler.LP.M05.T99934370892t0000
import Kepler.LP.M05.T22544035384t0000
import Kepler.LP.M05.T15441086990t0000
import Kepler.LP.M05.T21264699164t0000
import Kepler.LP.M05.T185288835265t0000
import Kepler.LP.M05.T81532378660t0000
import Kepler.LP.M05.T13442712168t0000
import Kepler.LP.M05.T9785874127t0000
import Kepler.LP.M05.T223046414874t0000
import Kepler.LP.M05.T65737175393t0000
import Kepler.LP.M05.T111713179812t0000
import Kepler.LP.M05.T232097936897t0000
import Kepler.LP.M05.T225679005437t0000
import Kepler.LP.M05.T29567660784t0000
import Kepler.LP.M05.T108965846179t0000
import Kepler.LP.M05.T55952207147t0000
import Kepler.LP.M05.T10132404226t0000
import Kepler.LP.M05.T121915924890t0000
import Kepler.LP.M05.T154038621244t0000
import Kepler.LP.M05.T143135393959t0000
import Kepler.LP.M05.T128256231448t0000
import Kepler.LP.M05.T181534058607t0000
import Kepler.LP.M05.T150168958400t0000
import Kepler.LP.M05.T214846389589t0000
import Kepler.LP.M05.T170548773789t0000
import Kepler.LP.M05.T155964391203t0000
import Kepler.LP.M05.T99239629824t0000
import Kepler.LP.M05.T91864022694t0000
import Kepler.LP.M05.T91043560103t0000
import Kepler.LP.M05.T242273490921t0000
import Kepler.LP.M05.T86350671383t0000
import Kepler.LP.M05.T181017636522t0000
import Kepler.LP.M05.T203092787983t0000
import Kepler.LP.M05.T116462509842t0000
import Kepler.LP.M05.T162715423723t0000
import Kepler.LP.M05.T215310542463t0000
import Kepler.LP.M05.T112885462068t0000
import Kepler.LP.M05.T181853499662t0000
import Kepler.LP.M05.T233493002052t0000
import Kepler.LP.M05.T129674900646t0000
import Kepler.LP.M05.T67564127094t0000
import Kepler.LP.M05.T224974549324t0000
import Kepler.LP.M05.T34421101376t0000
import Kepler.LP.M05.T203367002042t0000
import Kepler.LP.M05.T168543398738t0000
import Kepler.LP.M05.T249478194913t0000
import Kepler.LP.M05.T102881586969t0000
import Kepler.LP.M05.T72176745957t0000
import Kepler.LP.M05.T115435900249t0000
import Kepler.LP.M05.T247388797188t0000
import Kepler.LP.M05.T158366938217t0000
import Kepler.LP.M05.T70116895820t0000
import Kepler.LP.M05.T65433115556t0000
import Kepler.LP.M05.T212108617401t0000
import Kepler.LP.M05.T65824145593t0000
import Kepler.LP.M05.T127329283464t0000
import Kepler.LP.M05.T99482120798t0000
import Kepler.LP.M05.T170906535072t0000
import Kepler.LP.M05.T184099763841t0000
import Kepler.LP.M05.T213849216806t0000
import Kepler.LP.M05.T46504626623t0000
import Kepler.LP.M05.T12328461898t0000
import Kepler.LP.M05.T66194395979t0000
import Kepler.LP.M05.T59719033006t0000
import Kepler.LP.M05.T154633751115t0000
import Kepler.LP.M05.T172373510427t0000
import Kepler.LP.M05.T33200474568t0000
import Kepler.LP.M05.T208765175895t0000
import Kepler.LP.M05.T203287734603t0000
import Kepler.LP.M05.T125715160724t0000
import Kepler.LP.M05.T212445803636t0000
import Kepler.LP.M05.T93859135151t0000
import Kepler.LP.M05.T27738490125t0000
import Kepler.LP.M05.T133922721134t0000
import Kepler.LP.M05.T239603842182t0000
import Kepler.LP.M05.T109045251143t0000
import Kepler.LP.M05.T198735803151t0000
import Kepler.LP.M05.T80274106593t0000
import Kepler.LP.M05.T28041259983t0000
import Kepler.LP.M05.T148359617438t0000
import Kepler.LP.M05.T26807868909t0000
import Kepler.LP.M05.T1218286037t0000
import Kepler.LP.M05.T185379174114t0000
import Kepler.LP.M05.T231108686256t0000
import Kepler.LP.M05.T251967938546t0000
import Kepler.LP.M05.T143190015330t0000
import Kepler.LP.M05.T3527365249t0000
import Kepler.LP.M05.T218370371616t0000
import Kepler.LP.M05.T138312221728t0000
import Kepler.LP.M05.T96697884309t0000
import Kepler.LP.M05.T120198132381t0000
import Kepler.LP.M05.T74971559224t0000
import Kepler.LP.M05.T197482146385t0000
import Kepler.LP.M05.T140891678040t0000
import Kepler.LP.M05.T150952522021t0000
import Kepler.LP.M05.T175850003868t0000
import Kepler.LP.M05.T157809402309t0000
import Kepler.LP.M05.T58852648193t0000
import Kepler.LP.M05.T65747420429t0000
import Kepler.LP.M05.T67618886239t0000
import Kepler.LP.M05.T146294949870t0000
import Kepler.LP.M05.T198187058679t0000
import Kepler.LP.M05.T9598389712t0000
import Kepler.LP.M05.T231678459075t0000
import Kepler.LP.M05.T166414224269t0000
import Kepler.LP.M05.T168263228083t0000
import Kepler.LP.M05.T96864847442t0000
import Kepler.LP.M05.T241012288168t0000
import Kepler.LP.M05.T94397680943t0000
import Kepler.LP.M05.T10602090638t0000
import Kepler.LP.M05.T171382951410t0000
import Kepler.LP.M05.T218742099372t0000
import Kepler.LP.M05.T139031272816t0000
import Kepler.LP.M05.T65599371048t0000
import Kepler.LP.M05.T165441960851t0000
import Kepler.LP.M05.T189417586535t0000
import Kepler.LP.M05.T218715041874t0000
import Kepler.LP.M05.T51030204948t0000
import Kepler.LP.M05.T44358078674t0000
import Kepler.LP.M05.T232580556978t0000
import Kepler.LP.M05.T134808147552t0000
import Kepler.LP.M05.T10486198651t0000
import Kepler.LP.M05.T76337545583t0000
import Kepler.LP.M05.T232933476189t0000
import Kepler.LP.M05.T75616593600t0000
import Kepler.LP.M05.T221641787232t0000
import Kepler.LP.M05.T121573554286t0000
import Kepler.LP.M05.T157999428672t0000
import Kepler.LP.M05.T21707854732t0000
import Kepler.LP.M05.T112826515601t0000
import Kepler.LP.M05.T174650547243t0000
import Kepler.LP.M05.T45558880656t0000
import Kepler.LP.M05.T182059757334t0000
import Kepler.LP.M05.T67424352431t0000
import Kepler.LP.M05.T243177155415t0000
import Kepler.LP.M05.T7780532789t0000
import Kepler.LP.M05.T3461739865t0000
import Kepler.LP.M05.T180732211525t0000
import Kepler.LP.M05.T93279824818t0000
import Kepler.LP.M05.T2528592709t0000
import Kepler.LP.M05.T247106062030t0000
import Kepler.LP.M05.T56307156374t0000
import Kepler.LP.M05.T214631081167t0000
import Kepler.LP.M05.T210425716456t0000
import Kepler.LP.M05.T90828260962t0000
import Kepler.LP.M05.T101810217124t0000
import Kepler.LP.M05.T133149685855t0000
import Kepler.LP.M05.T63055357457t0000
import Kepler.LP.M05.T39334054525t0000
import Kepler.LP.M05.T47346230942t0000
import Kepler.LP.M05.T85979866412t0000
import Kepler.LP.M05.T46717044530t0000
import Kepler.LP.M05.T114660742415t0000
import Kepler.LP.M05.T28416503852t0000
import Kepler.LP.M05.T130533254845t0000
import Kepler.LP.M05.T37545219656t0000
import Kepler.LP.M05.T52546675122t0000
import Kepler.LP.M05.T169010098325t0000
import Kepler.LP.M05.T38590513599t0000
import Kepler.LP.M05.T214576242935t0000
import Kepler.LP.M05.T179361179173t0000
import Kepler.LP.M05.T183855377838t0000
import Kepler.LP.M05.T158576348883t0000
import Kepler.LP.M05.T28034281220t0000
import Kepler.LP.M05.T48747152445t0000
import Kepler.LP.M05.T161897310340t0000
import Kepler.LP.M05.T247393265739t0000
import Kepler.LP.M05.T108739476597t0000
import Kepler.LP.M05.T239822230468t0000
import Kepler.LP.M05.T133227249307t0000
import Kepler.LP.M05.T131280170299t0000
import Kepler.LP.M05.T193400103316t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `121167066683_t0000`（easy_11#772）
M-05 pin: payload module `Kepler.LP.M05.T121167066683t0000` (packed .dat bound certificate). -/
theorem lpT121167066683t0000 : LpTerminalCertifiedPinned "121167066683_t0000" :=
  ⟨Kepler.LP.M05.T121167066683t0000.pin⟩

/-- `19619628533_t0000`（easy_11#773）
M-05 pin: payload module `Kepler.LP.M05.T19619628533t0000` (packed .dat bound certificate). -/
theorem lpT19619628533t0000 : LpTerminalCertifiedPinned "19619628533_t0000" :=
  ⟨Kepler.LP.M05.T19619628533t0000.pin⟩

/-- `41901252173_t0000`（easy_11#774）
M-05 pin: payload module `Kepler.LP.M05.T41901252173t0000` (packed .dat bound certificate). -/
theorem lpT41901252173t0000 : LpTerminalCertifiedPinned "41901252173_t0000" :=
  ⟨Kepler.LP.M05.T41901252173t0000.pin⟩

/-- `66647795160_t0000`（easy_11#775）
M-05 pin: payload module `Kepler.LP.M05.T66647795160t0000` (packed .dat bound certificate). -/
theorem lpT66647795160t0000 : LpTerminalCertifiedPinned "66647795160_t0000" :=
  ⟨Kepler.LP.M05.T66647795160t0000.pin⟩

/-- `109524441447_t0000`（easy_11#776）
M-05 pin: payload module `Kepler.LP.M05.T109524441447t0000` (packed .dat bound certificate). -/
theorem lpT109524441447t0000 : LpTerminalCertifiedPinned "109524441447_t0000" :=
  ⟨Kepler.LP.M05.T109524441447t0000.pin⟩

/-- `249421725074_t0000`（easy_11#777）
M-05 pin: payload module `Kepler.LP.M05.T249421725074t0000` (packed .dat bound certificate). -/
theorem lpT249421725074t0000 : LpTerminalCertifiedPinned "249421725074_t0000" :=
  ⟨Kepler.LP.M05.T249421725074t0000.pin⟩

/-- `81865534133_t0000`（easy_11#778）
M-05 pin: payload module `Kepler.LP.M05.T81865534133t0000` (packed .dat bound certificate). -/
theorem lpT81865534133t0000 : LpTerminalCertifiedPinned "81865534133_t0000" :=
  ⟨Kepler.LP.M05.T81865534133t0000.pin⟩

/-- `24240114829_t0000`（easy_11#779）
M-05 pin: payload module `Kepler.LP.M05.T24240114829t0000` (packed .dat bound certificate). -/
theorem lpT24240114829t0000 : LpTerminalCertifiedPinned "24240114829_t0000" :=
  ⟨Kepler.LP.M05.T24240114829t0000.pin⟩

/-- `112509961085_t0000`（easy_11#780）
M-05 pin: payload module `Kepler.LP.M05.T112509961085t0000` (packed .dat bound certificate). -/
theorem lpT112509961085t0000 : LpTerminalCertifiedPinned "112509961085_t0000" :=
  ⟨Kepler.LP.M05.T112509961085t0000.pin⟩

/-- `238911078234_t0000`（easy_11#781）
M-05 pin: payload module `Kepler.LP.M05.T238911078234t0000` (packed .dat bound certificate). -/
theorem lpT238911078234t0000 : LpTerminalCertifiedPinned "238911078234_t0000" :=
  ⟨Kepler.LP.M05.T238911078234t0000.pin⟩

/-- `215709487471_t0000`（easy_11#782）
M-05 pin: payload module `Kepler.LP.M05.T215709487471t0000` (packed .dat bound certificate). -/
theorem lpT215709487471t0000 : LpTerminalCertifiedPinned "215709487471_t0000" :=
  ⟨Kepler.LP.M05.T215709487471t0000.pin⟩

/-- `235129139246_t0000`（easy_11#783）
M-05 pin: payload module `Kepler.LP.M05.T235129139246t0000` (packed .dat bound certificate). -/
theorem lpT235129139246t0000 : LpTerminalCertifiedPinned "235129139246_t0000" :=
  ⟨Kepler.LP.M05.T235129139246t0000.pin⟩

/-- `162868877209_t0000`（easy_11#784）
M-05 pin: payload module `Kepler.LP.M05.T162868877209t0000` (packed .dat bound certificate). -/
theorem lpT162868877209t0000 : LpTerminalCertifiedPinned "162868877209_t0000" :=
  ⟨Kepler.LP.M05.T162868877209t0000.pin⟩

/-- `83060930324_t0000`（easy_11#785）
M-05 pin: payload module `Kepler.LP.M05.T83060930324t0000` (packed .dat bound certificate). -/
theorem lpT83060930324t0000 : LpTerminalCertifiedPinned "83060930324_t0000" :=
  ⟨Kepler.LP.M05.T83060930324t0000.pin⟩

/-- `145331564932_t0000`（easy_11#786）
M-05 pin: payload module `Kepler.LP.M05.T145331564932t0000` (packed .dat bound certificate). -/
theorem lpT145331564932t0000 : LpTerminalCertifiedPinned "145331564932_t0000" :=
  ⟨Kepler.LP.M05.T145331564932t0000.pin⟩

/-- `22314017502_t0000`（easy_11#787）
M-05 pin: payload module `Kepler.LP.M05.T22314017502t0000` (packed .dat bound certificate). -/
theorem lpT22314017502t0000 : LpTerminalCertifiedPinned "22314017502_t0000" :=
  ⟨Kepler.LP.M05.T22314017502t0000.pin⟩

/-- `168755900746_t0000`（easy_11#788）
M-05 pin: payload module `Kepler.LP.M05.T168755900746t0000` (packed .dat bound certificate). -/
theorem lpT168755900746t0000 : LpTerminalCertifiedPinned "168755900746_t0000" :=
  ⟨Kepler.LP.M05.T168755900746t0000.pin⟩

/-- `85518556733_t0000`（easy_11#789）
M-05 pin: payload module `Kepler.LP.M05.T85518556733t0000` (packed .dat bound certificate). -/
theorem lpT85518556733t0000 : LpTerminalCertifiedPinned "85518556733_t0000" :=
  ⟨Kepler.LP.M05.T85518556733t0000.pin⟩

/-- `62533208584_t0000`（easy_11#790）
M-05 pin: payload module `Kepler.LP.M05.T62533208584t0000` (packed .dat bound certificate). -/
theorem lpT62533208584t0000 : LpTerminalCertifiedPinned "62533208584_t0000" :=
  ⟨Kepler.LP.M05.T62533208584t0000.pin⟩

/-- `219981448158_t0000`（easy_11#791）
M-05 pin: payload module `Kepler.LP.M05.T219981448158t0000` (packed .dat bound certificate). -/
theorem lpT219981448158t0000 : LpTerminalCertifiedPinned "219981448158_t0000" :=
  ⟨Kepler.LP.M05.T219981448158t0000.pin⟩

/-- `207460521639_t0000`（easy_11#792）
M-05 pin: payload module `Kepler.LP.M05.T207460521639t0000` (packed .dat bound certificate). -/
theorem lpT207460521639t0000 : LpTerminalCertifiedPinned "207460521639_t0000" :=
  ⟨Kepler.LP.M05.T207460521639t0000.pin⟩

/-- `165776184284_t0000`（easy_11#793）
M-05 pin: payload module `Kepler.LP.M05.T165776184284t0000` (packed .dat bound certificate). -/
theorem lpT165776184284t0000 : LpTerminalCertifiedPinned "165776184284_t0000" :=
  ⟨Kepler.LP.M05.T165776184284t0000.pin⟩

/-- `26918816962_t0000`（easy_11#794）
M-05 pin: payload module `Kepler.LP.M05.T26918816962t0000` (packed .dat bound certificate). -/
theorem lpT26918816962t0000 : LpTerminalCertifiedPinned "26918816962_t0000" :=
  ⟨Kepler.LP.M05.T26918816962t0000.pin⟩

/-- `106325761547_t0000`（easy_11#795）
M-05 pin: payload module `Kepler.LP.M05.T106325761547t0000` (packed .dat bound certificate). -/
theorem lpT106325761547t0000 : LpTerminalCertifiedPinned "106325761547_t0000" :=
  ⟨Kepler.LP.M05.T106325761547t0000.pin⟩

/-- `124094480930_t0000`（easy_11#796）
M-05 pin: payload module `Kepler.LP.M05.T124094480930t0000` (packed .dat bound certificate). -/
theorem lpT124094480930t0000 : LpTerminalCertifiedPinned "124094480930_t0000" :=
  ⟨Kepler.LP.M05.T124094480930t0000.pin⟩

/-- `232731079892_t0000`（easy_11#797）
M-05 pin: payload module `Kepler.LP.M05.T232731079892t0000` (packed .dat bound certificate). -/
theorem lpT232731079892t0000 : LpTerminalCertifiedPinned "232731079892_t0000" :=
  ⟨Kepler.LP.M05.T232731079892t0000.pin⟩

/-- `221932151527_t0000`（easy_11#798）
M-05 pin: payload module `Kepler.LP.M05.T221932151527t0000` (packed .dat bound certificate). -/
theorem lpT221932151527t0000 : LpTerminalCertifiedPinned "221932151527_t0000" :=
  ⟨Kepler.LP.M05.T221932151527t0000.pin⟩

/-- `186566179858_t0000`（easy_11#799）
M-05 pin: payload module `Kepler.LP.M05.T186566179858t0000` (packed .dat bound certificate). -/
theorem lpT186566179858t0000 : LpTerminalCertifiedPinned "186566179858_t0000" :=
  ⟨Kepler.LP.M05.T186566179858t0000.pin⟩

/-- `56814868230_t0000`（easy_11#800）
M-05 pin: payload module `Kepler.LP.M05.T56814868230t0000` (packed .dat bound certificate). -/
theorem lpT56814868230t0000 : LpTerminalCertifiedPinned "56814868230_t0000" :=
  ⟨Kepler.LP.M05.T56814868230t0000.pin⟩

/-- `23375935597_t0000`（easy_11#801）
M-05 pin: payload module `Kepler.LP.M05.T23375935597t0000` (packed .dat bound certificate). -/
theorem lpT23375935597t0000 : LpTerminalCertifiedPinned "23375935597_t0000" :=
  ⟨Kepler.LP.M05.T23375935597t0000.pin⟩

/-- `73618306932_t0000`（easy_11#802）
M-05 pin: payload module `Kepler.LP.M05.T73618306932t0000` (packed .dat bound certificate). -/
theorem lpT73618306932t0000 : LpTerminalCertifiedPinned "73618306932_t0000" :=
  ⟨Kepler.LP.M05.T73618306932t0000.pin⟩

/-- `175423315862_t0000`（easy_11#803）
M-05 pin: payload module `Kepler.LP.M05.T175423315862t0000` (packed .dat bound certificate). -/
theorem lpT175423315862t0000 : LpTerminalCertifiedPinned "175423315862_t0000" :=
  ⟨Kepler.LP.M05.T175423315862t0000.pin⟩

/-- `140687147007_t0000`（easy_11#804）
M-05 pin: payload module `Kepler.LP.M05.T140687147007t0000` (packed .dat bound certificate). -/
theorem lpT140687147007t0000 : LpTerminalCertifiedPinned "140687147007_t0000" :=
  ⟨Kepler.LP.M05.T140687147007t0000.pin⟩

/-- `134071141871_t0000`（easy_11#805）
M-05 pin: payload module `Kepler.LP.M05.T134071141871t0000` (packed .dat bound certificate). -/
theorem lpT134071141871t0000 : LpTerminalCertifiedPinned "134071141871_t0000" :=
  ⟨Kepler.LP.M05.T134071141871t0000.pin⟩

/-- `14005811171_t0000`（easy_11#806）
M-05 pin: payload module `Kepler.LP.M05.T14005811171t0000` (packed .dat bound certificate). -/
theorem lpT14005811171t0000 : LpTerminalCertifiedPinned "14005811171_t0000" :=
  ⟨Kepler.LP.M05.T14005811171t0000.pin⟩

/-- `32641992008_t0000`（easy_11#807）
M-05 pin: payload module `Kepler.LP.M05.T32641992008t0000` (packed .dat bound certificate). -/
theorem lpT32641992008t0000 : LpTerminalCertifiedPinned "32641992008_t0000" :=
  ⟨Kepler.LP.M05.T32641992008t0000.pin⟩

/-- `154102880975_t0000`（easy_11#808）
M-05 pin: payload module `Kepler.LP.M05.T154102880975t0000` (packed .dat bound certificate). -/
theorem lpT154102880975t0000 : LpTerminalCertifiedPinned "154102880975_t0000" :=
  ⟨Kepler.LP.M05.T154102880975t0000.pin⟩

/-- `245622777524_t0000`（easy_11#809）
M-05 pin: payload module `Kepler.LP.M05.T245622777524t0000` (packed .dat bound certificate). -/
theorem lpT245622777524t0000 : LpTerminalCertifiedPinned "245622777524_t0000" :=
  ⟨Kepler.LP.M05.T245622777524t0000.pin⟩

/-- `214015650373_t0000`（easy_11#810）
M-05 pin: payload module `Kepler.LP.M05.T214015650373t0000` (packed .dat bound certificate). -/
theorem lpT214015650373t0000 : LpTerminalCertifiedPinned "214015650373_t0000" :=
  ⟨Kepler.LP.M05.T214015650373t0000.pin⟩

/-- `180564075803_t0000`（easy_11#811）
M-05 pin: payload module `Kepler.LP.M05.T180564075803t0000` (packed .dat bound certificate). -/
theorem lpT180564075803t0000 : LpTerminalCertifiedPinned "180564075803_t0000" :=
  ⟨Kepler.LP.M05.T180564075803t0000.pin⟩

/-- `106896430546_t0000`（easy_11#812）
M-05 pin: payload module `Kepler.LP.M05.T106896430546t0000` (packed .dat bound certificate). -/
theorem lpT106896430546t0000 : LpTerminalCertifiedPinned "106896430546_t0000" :=
  ⟨Kepler.LP.M05.T106896430546t0000.pin⟩

/-- `9527136168_t0000`（easy_11#813）
M-05 pin: payload module `Kepler.LP.M05.T9527136168t0000` (packed .dat bound certificate). -/
theorem lpT9527136168t0000 : LpTerminalCertifiedPinned "9527136168_t0000" :=
  ⟨Kepler.LP.M05.T9527136168t0000.pin⟩

/-- `201921998259_t0000`（easy_11#814）
M-05 pin: payload module `Kepler.LP.M05.T201921998259t0000` (packed .dat bound certificate). -/
theorem lpT201921998259t0000 : LpTerminalCertifiedPinned "201921998259_t0000" :=
  ⟨Kepler.LP.M05.T201921998259t0000.pin⟩

/-- `159138128923_t0000`（easy_11#815）
M-05 pin: payload module `Kepler.LP.M05.T159138128923t0000` (packed .dat bound certificate). -/
theorem lpT159138128923t0000 : LpTerminalCertifiedPinned "159138128923_t0000" :=
  ⟨Kepler.LP.M05.T159138128923t0000.pin⟩

/-- `199103913056_t0000`（easy_11#816）
M-05 pin: payload module `Kepler.LP.M05.T199103913056t0000` (packed .dat bound certificate). -/
theorem lpT199103913056t0000 : LpTerminalCertifiedPinned "199103913056_t0000" :=
  ⟨Kepler.LP.M05.T199103913056t0000.pin⟩

/-- `171295802492_t0000`（easy_11#817）
M-05 pin: payload module `Kepler.LP.M05.T171295802492t0000` (packed .dat bound certificate). -/
theorem lpT171295802492t0000 : LpTerminalCertifiedPinned "171295802492_t0000" :=
  ⟨Kepler.LP.M05.T171295802492t0000.pin⟩

/-- `13332895927_t0000`（easy_11#818）
M-05 pin: payload module `Kepler.LP.M05.T13332895927t0000` (packed .dat bound certificate). -/
theorem lpT13332895927t0000 : LpTerminalCertifiedPinned "13332895927_t0000" :=
  ⟨Kepler.LP.M05.T13332895927t0000.pin⟩

/-- `168826455489_t0000`（easy_11#819）
M-05 pin: payload module `Kepler.LP.M05.T168826455489t0000` (packed .dat bound certificate). -/
theorem lpT168826455489t0000 : LpTerminalCertifiedPinned "168826455489_t0000" :=
  ⟨Kepler.LP.M05.T168826455489t0000.pin⟩

/-- `51146765088_t0000`（easy_11#820）
M-05 pin: payload module `Kepler.LP.M05.T51146765088t0000` (packed .dat bound certificate). -/
theorem lpT51146765088t0000 : LpTerminalCertifiedPinned "51146765088_t0000" :=
  ⟨Kepler.LP.M05.T51146765088t0000.pin⟩

/-- `167435275049_t0000`（easy_11#821）
M-05 pin: payload module `Kepler.LP.M05.T167435275049t0000` (packed .dat bound certificate). -/
theorem lpT167435275049t0000 : LpTerminalCertifiedPinned "167435275049_t0000" :=
  ⟨Kepler.LP.M05.T167435275049t0000.pin⟩

/-- `30827936362_t0000`（easy_11#822）
M-05 pin: payload module `Kepler.LP.M05.T30827936362t0000` (packed .dat bound certificate). -/
theorem lpT30827936362t0000 : LpTerminalCertifiedPinned "30827936362_t0000" :=
  ⟨Kepler.LP.M05.T30827936362t0000.pin⟩

/-- `20342949102_t0000`（easy_11#823）
M-05 pin: payload module `Kepler.LP.M05.T20342949102t0000` (packed .dat bound certificate). -/
theorem lpT20342949102t0000 : LpTerminalCertifiedPinned "20342949102_t0000" :=
  ⟨Kepler.LP.M05.T20342949102t0000.pin⟩

/-- `160290721200_t0000`（easy_11#824）
M-05 pin: payload module `Kepler.LP.M05.T160290721200t0000` (packed .dat bound certificate). -/
theorem lpT160290721200t0000 : LpTerminalCertifiedPinned "160290721200_t0000" :=
  ⟨Kepler.LP.M05.T160290721200t0000.pin⟩

/-- `85577394721_t0000`（easy_11#825）
M-05 pin: payload module `Kepler.LP.M05.T85577394721t0000` (packed .dat bound certificate). -/
theorem lpT85577394721t0000 : LpTerminalCertifiedPinned "85577394721_t0000" :=
  ⟨Kepler.LP.M05.T85577394721t0000.pin⟩

/-- `113538388722_t0000`（easy_11#826）
M-05 pin: payload module `Kepler.LP.M05.T113538388722t0000` (packed .dat bound certificate). -/
theorem lpT113538388722t0000 : LpTerminalCertifiedPinned "113538388722_t0000" :=
  ⟨Kepler.LP.M05.T113538388722t0000.pin⟩

/-- `11345299295_t0000`（easy_11#827）
M-05 pin: payload module `Kepler.LP.M05.T11345299295t0000` (packed .dat bound certificate). -/
theorem lpT11345299295t0000 : LpTerminalCertifiedPinned "11345299295_t0000" :=
  ⟨Kepler.LP.M05.T11345299295t0000.pin⟩

/-- `7283440488_t0000`（easy_11#828）
M-05 pin: payload module `Kepler.LP.M05.T7283440488t0000` (packed .dat bound certificate). -/
theorem lpT7283440488t0000 : LpTerminalCertifiedPinned "7283440488_t0000" :=
  ⟨Kepler.LP.M05.T7283440488t0000.pin⟩

/-- `131456561019_t0000`（easy_11#829）
M-05 pin: payload module `Kepler.LP.M05.T131456561019t0000` (packed .dat bound certificate). -/
theorem lpT131456561019t0000 : LpTerminalCertifiedPinned "131456561019_t0000" :=
  ⟨Kepler.LP.M05.T131456561019t0000.pin⟩

/-- `238491876578_t0000`（easy_11#830）
M-05 pin: payload module `Kepler.LP.M05.T238491876578t0000` (packed .dat bound certificate). -/
theorem lpT238491876578t0000 : LpTerminalCertifiedPinned "238491876578_t0000" :=
  ⟨Kepler.LP.M05.T238491876578t0000.pin⟩

/-- `44460800000_t0000`（easy_11#831）
M-05 pin: payload module `Kepler.LP.M05.T44460800000t0000` (packed .dat bound certificate). -/
theorem lpT44460800000t0000 : LpTerminalCertifiedPinned "44460800000_t0000" :=
  ⟨Kepler.LP.M05.T44460800000t0000.pin⟩

/-- `52201781225_t0000`（easy_11#832）
M-05 pin: payload module `Kepler.LP.M05.T52201781225t0000` (packed .dat bound certificate). -/
theorem lpT52201781225t0000 : LpTerminalCertifiedPinned "52201781225_t0000" :=
  ⟨Kepler.LP.M05.T52201781225t0000.pin⟩

/-- `18622620443_t0000`（easy_11#833）
M-05 pin: payload module `Kepler.LP.M05.T18622620443t0000` (packed .dat bound certificate). -/
theorem lpT18622620443t0000 : LpTerminalCertifiedPinned "18622620443_t0000" :=
  ⟨Kepler.LP.M05.T18622620443t0000.pin⟩

/-- `15755800174_t0000`（easy_11#834）
M-05 pin: payload module `Kepler.LP.M05.T15755800174t0000` (packed .dat bound certificate). -/
theorem lpT15755800174t0000 : LpTerminalCertifiedPinned "15755800174_t0000" :=
  ⟨Kepler.LP.M05.T15755800174t0000.pin⟩

/-- `143737866210_t0000`（easy_11#835）
M-05 pin: payload module `Kepler.LP.M05.T143737866210t0000` (packed .dat bound certificate). -/
theorem lpT143737866210t0000 : LpTerminalCertifiedPinned "143737866210_t0000" :=
  ⟨Kepler.LP.M05.T143737866210t0000.pin⟩

/-- `197640869375_t0000`（easy_11#836）
M-05 pin: payload module `Kepler.LP.M05.T197640869375t0000` (packed .dat bound certificate). -/
theorem lpT197640869375t0000 : LpTerminalCertifiedPinned "197640869375_t0000" :=
  ⟨Kepler.LP.M05.T197640869375t0000.pin⟩

/-- `120220840189_t0000`（easy_11#837）
M-05 pin: payload module `Kepler.LP.M05.T120220840189t0000` (packed .dat bound certificate). -/
theorem lpT120220840189t0000 : LpTerminalCertifiedPinned "120220840189_t0000" :=
  ⟨Kepler.LP.M05.T120220840189t0000.pin⟩

/-- `98446586073_t0000`（easy_11#838）
M-05 pin: payload module `Kepler.LP.M05.T98446586073t0000` (packed .dat bound certificate). -/
theorem lpT98446586073t0000 : LpTerminalCertifiedPinned "98446586073_t0000" :=
  ⟨Kepler.LP.M05.T98446586073t0000.pin⟩

/-- `137697252987_t0000`（easy_11#839）
M-05 pin: payload module `Kepler.LP.M05.T137697252987t0000` (packed .dat bound certificate). -/
theorem lpT137697252987t0000 : LpTerminalCertifiedPinned "137697252987_t0000" :=
  ⟨Kepler.LP.M05.T137697252987t0000.pin⟩

/-- `182304905349_t0000`（easy_11#840）
M-05 pin: payload module `Kepler.LP.M05.T182304905349t0000` (packed .dat bound certificate). -/
theorem lpT182304905349t0000 : LpTerminalCertifiedPinned "182304905349_t0000" :=
  ⟨Kepler.LP.M05.T182304905349t0000.pin⟩

/-- `37090642386_t0000`（easy_11#841）
M-05 pin: payload module `Kepler.LP.M05.T37090642386t0000` (packed .dat bound certificate). -/
theorem lpT37090642386t0000 : LpTerminalCertifiedPinned "37090642386_t0000" :=
  ⟨Kepler.LP.M05.T37090642386t0000.pin⟩

/-- `236385956720_t0000`（easy_11#842）
M-05 pin: payload module `Kepler.LP.M05.T236385956720t0000` (packed .dat bound certificate). -/
theorem lpT236385956720t0000 : LpTerminalCertifiedPinned "236385956720_t0000" :=
  ⟨Kepler.LP.M05.T236385956720t0000.pin⟩

/-- `93779901695_t0000`（easy_11#843）
M-05 pin: payload module `Kepler.LP.M05.T93779901695t0000` (packed .dat bound certificate). -/
theorem lpT93779901695t0000 : LpTerminalCertifiedPinned "93779901695_t0000" :=
  ⟨Kepler.LP.M05.T93779901695t0000.pin⟩

/-- `124964793572_t0000`（easy_11#844）
M-05 pin: payload module `Kepler.LP.M05.T124964793572t0000` (packed .dat bound certificate). -/
theorem lpT124964793572t0000 : LpTerminalCertifiedPinned "124964793572_t0000" :=
  ⟨Kepler.LP.M05.T124964793572t0000.pin⟩

/-- `206437571330_t0000`（easy_11#845）
M-05 pin: payload module `Kepler.LP.M05.T206437571330t0000` (packed .dat bound certificate). -/
theorem lpT206437571330t0000 : LpTerminalCertifiedPinned "206437571330_t0000" :=
  ⟨Kepler.LP.M05.T206437571330t0000.pin⟩

/-- `39876147358_t0000`（easy_11#846）
M-05 pin: payload module `Kepler.LP.M05.T39876147358t0000` (packed .dat bound certificate). -/
theorem lpT39876147358t0000 : LpTerminalCertifiedPinned "39876147358_t0000" :=
  ⟨Kepler.LP.M05.T39876147358t0000.pin⟩

/-- `111715157203_t0000`（easy_11#847）
M-05 pin: payload module `Kepler.LP.M05.T111715157203t0000` (packed .dat bound certificate). -/
theorem lpT111715157203t0000 : LpTerminalCertifiedPinned "111715157203_t0000" :=
  ⟨Kepler.LP.M05.T111715157203t0000.pin⟩

/-- `210466148689_t0000`（easy_11#848）
M-05 pin: payload module `Kepler.LP.M05.T210466148689t0000` (packed .dat bound certificate). -/
theorem lpT210466148689t0000 : LpTerminalCertifiedPinned "210466148689_t0000" :=
  ⟨Kepler.LP.M05.T210466148689t0000.pin⟩

/-- `242686188782_t0000`（easy_11#849）
M-05 pin: payload module `Kepler.LP.M05.T242686188782t0000` (packed .dat bound certificate). -/
theorem lpT242686188782t0000 : LpTerminalCertifiedPinned "242686188782_t0000" :=
  ⟨Kepler.LP.M05.T242686188782t0000.pin⟩

/-- `99934370892_t0000`（easy_11#850）
M-05 pin: payload module `Kepler.LP.M05.T99934370892t0000` (packed .dat bound certificate). -/
theorem lpT99934370892t0000 : LpTerminalCertifiedPinned "99934370892_t0000" :=
  ⟨Kepler.LP.M05.T99934370892t0000.pin⟩

/-- `22544035384_t0000`（easy_11#851）
M-05 pin: payload module `Kepler.LP.M05.T22544035384t0000` (packed .dat bound certificate). -/
theorem lpT22544035384t0000 : LpTerminalCertifiedPinned "22544035384_t0000" :=
  ⟨Kepler.LP.M05.T22544035384t0000.pin⟩

/-- `15441086990_t0000`（easy_11#852）
M-05 pin: payload module `Kepler.LP.M05.T15441086990t0000` (packed .dat bound certificate). -/
theorem lpT15441086990t0000 : LpTerminalCertifiedPinned "15441086990_t0000" :=
  ⟨Kepler.LP.M05.T15441086990t0000.pin⟩

/-- `21264699164_t0000`（easy_11#853）
M-05 pin: payload module `Kepler.LP.M05.T21264699164t0000` (packed .dat bound certificate). -/
theorem lpT21264699164t0000 : LpTerminalCertifiedPinned "21264699164_t0000" :=
  ⟨Kepler.LP.M05.T21264699164t0000.pin⟩

/-- `185288835265_t0000`（easy_11#854）
M-05 pin: payload module `Kepler.LP.M05.T185288835265t0000` (packed .dat bound certificate). -/
theorem lpT185288835265t0000 : LpTerminalCertifiedPinned "185288835265_t0000" :=
  ⟨Kepler.LP.M05.T185288835265t0000.pin⟩

/-- `81532378660_t0000`（easy_11#855）
M-05 pin: payload module `Kepler.LP.M05.T81532378660t0000` (packed .dat bound certificate). -/
theorem lpT81532378660t0000 : LpTerminalCertifiedPinned "81532378660_t0000" :=
  ⟨Kepler.LP.M05.T81532378660t0000.pin⟩

/-- `13442712168_t0000`（easy_11#856）
M-05 pin: payload module `Kepler.LP.M05.T13442712168t0000` (packed .dat bound certificate). -/
theorem lpT13442712168t0000 : LpTerminalCertifiedPinned "13442712168_t0000" :=
  ⟨Kepler.LP.M05.T13442712168t0000.pin⟩

/-- `9785874127_t0000`（easy_11#857）
M-05 pin: payload module `Kepler.LP.M05.T9785874127t0000` (packed .dat bound certificate). -/
theorem lpT9785874127t0000 : LpTerminalCertifiedPinned "9785874127_t0000" :=
  ⟨Kepler.LP.M05.T9785874127t0000.pin⟩

/-- `223046414874_t0000`（easy_11#858）
M-05 pin: payload module `Kepler.LP.M05.T223046414874t0000` (packed .dat bound certificate). -/
theorem lpT223046414874t0000 : LpTerminalCertifiedPinned "223046414874_t0000" :=
  ⟨Kepler.LP.M05.T223046414874t0000.pin⟩

/-- `65737175393_t0000`（easy_11#859）
M-05 pin: payload module `Kepler.LP.M05.T65737175393t0000` (packed .dat bound certificate). -/
theorem lpT65737175393t0000 : LpTerminalCertifiedPinned "65737175393_t0000" :=
  ⟨Kepler.LP.M05.T65737175393t0000.pin⟩

/-- `111713179812_t0000`（easy_11#860）
M-05 pin: payload module `Kepler.LP.M05.T111713179812t0000` (packed .dat bound certificate). -/
theorem lpT111713179812t0000 : LpTerminalCertifiedPinned "111713179812_t0000" :=
  ⟨Kepler.LP.M05.T111713179812t0000.pin⟩

/-- `232097936897_t0000`（easy_11#861）
M-05 pin: payload module `Kepler.LP.M05.T232097936897t0000` (packed .dat bound certificate). -/
theorem lpT232097936897t0000 : LpTerminalCertifiedPinned "232097936897_t0000" :=
  ⟨Kepler.LP.M05.T232097936897t0000.pin⟩

/-- `225679005437_t0000`（easy_11#862）
M-05 pin: payload module `Kepler.LP.M05.T225679005437t0000` (packed .dat bound certificate). -/
theorem lpT225679005437t0000 : LpTerminalCertifiedPinned "225679005437_t0000" :=
  ⟨Kepler.LP.M05.T225679005437t0000.pin⟩

/-- `29567660784_t0000`（easy_11#863）
M-05 pin: payload module `Kepler.LP.M05.T29567660784t0000` (packed .dat bound certificate). -/
theorem lpT29567660784t0000 : LpTerminalCertifiedPinned "29567660784_t0000" :=
  ⟨Kepler.LP.M05.T29567660784t0000.pin⟩

/-- `108965846179_t0000`（easy_11#864）
M-05 pin: payload module `Kepler.LP.M05.T108965846179t0000` (packed .dat bound certificate). -/
theorem lpT108965846179t0000 : LpTerminalCertifiedPinned "108965846179_t0000" :=
  ⟨Kepler.LP.M05.T108965846179t0000.pin⟩

/-- `55952207147_t0000`（easy_11#865）
M-05 pin: payload module `Kepler.LP.M05.T55952207147t0000` (packed .dat bound certificate). -/
theorem lpT55952207147t0000 : LpTerminalCertifiedPinned "55952207147_t0000" :=
  ⟨Kepler.LP.M05.T55952207147t0000.pin⟩

/-- `10132404226_t0000`（easy_11#866）
M-05 pin: payload module `Kepler.LP.M05.T10132404226t0000` (packed .dat bound certificate). -/
theorem lpT10132404226t0000 : LpTerminalCertifiedPinned "10132404226_t0000" :=
  ⟨Kepler.LP.M05.T10132404226t0000.pin⟩

/-- `121915924890_t0000`（easy_11#867）
M-05 pin: payload module `Kepler.LP.M05.T121915924890t0000` (packed .dat bound certificate). -/
theorem lpT121915924890t0000 : LpTerminalCertifiedPinned "121915924890_t0000" :=
  ⟨Kepler.LP.M05.T121915924890t0000.pin⟩

/-- `154038621244_t0000`（easy_11#868）
M-05 pin: payload module `Kepler.LP.M05.T154038621244t0000` (packed .dat bound certificate). -/
theorem lpT154038621244t0000 : LpTerminalCertifiedPinned "154038621244_t0000" :=
  ⟨Kepler.LP.M05.T154038621244t0000.pin⟩

/-- `143135393959_t0000`（easy_11#869）
M-05 pin: payload module `Kepler.LP.M05.T143135393959t0000` (packed .dat bound certificate). -/
theorem lpT143135393959t0000 : LpTerminalCertifiedPinned "143135393959_t0000" :=
  ⟨Kepler.LP.M05.T143135393959t0000.pin⟩

/-- `128256231448_t0000`（easy_11#870）
M-05 pin: payload module `Kepler.LP.M05.T128256231448t0000` (packed .dat bound certificate). -/
theorem lpT128256231448t0000 : LpTerminalCertifiedPinned "128256231448_t0000" :=
  ⟨Kepler.LP.M05.T128256231448t0000.pin⟩

/-- `181534058607_t0000`（easy_11#871）
M-05 pin: payload module `Kepler.LP.M05.T181534058607t0000` (packed .dat bound certificate). -/
theorem lpT181534058607t0000 : LpTerminalCertifiedPinned "181534058607_t0000" :=
  ⟨Kepler.LP.M05.T181534058607t0000.pin⟩

/-- `150168958400_t0000`（easy_11#872）
M-05 pin: payload module `Kepler.LP.M05.T150168958400t0000` (packed .dat bound certificate). -/
theorem lpT150168958400t0000 : LpTerminalCertifiedPinned "150168958400_t0000" :=
  ⟨Kepler.LP.M05.T150168958400t0000.pin⟩

/-- `214846389589_t0000`（easy_11#873）
M-05 pin: payload module `Kepler.LP.M05.T214846389589t0000` (packed .dat bound certificate). -/
theorem lpT214846389589t0000 : LpTerminalCertifiedPinned "214846389589_t0000" :=
  ⟨Kepler.LP.M05.T214846389589t0000.pin⟩

/-- `170548773789_t0000`（easy_12#0）
M-05 pin: payload module `Kepler.LP.M05.T170548773789t0000` (packed .dat bound certificate). -/
theorem lpT170548773789t0000 : LpTerminalCertifiedPinned "170548773789_t0000" :=
  ⟨Kepler.LP.M05.T170548773789t0000.pin⟩

/-- `155964391203_t0000`（easy_12#1）
M-05 pin: payload module `Kepler.LP.M05.T155964391203t0000` (packed .dat bound certificate). -/
theorem lpT155964391203t0000 : LpTerminalCertifiedPinned "155964391203_t0000" :=
  ⟨Kepler.LP.M05.T155964391203t0000.pin⟩

/-- `99239629824_t0000`（easy_12#2）
M-05 pin: payload module `Kepler.LP.M05.T99239629824t0000` (packed .dat bound certificate). -/
theorem lpT99239629824t0000 : LpTerminalCertifiedPinned "99239629824_t0000" :=
  ⟨Kepler.LP.M05.T99239629824t0000.pin⟩

/-- `91864022694_t0000`（easy_12#3）
M-05 pin: payload module `Kepler.LP.M05.T91864022694t0000` (packed .dat bound certificate). -/
theorem lpT91864022694t0000 : LpTerminalCertifiedPinned "91864022694_t0000" :=
  ⟨Kepler.LP.M05.T91864022694t0000.pin⟩

/-- `91043560103_t0000`（easy_12#4）
M-05 pin: payload module `Kepler.LP.M05.T91043560103t0000` (packed .dat bound certificate). -/
theorem lpT91043560103t0000 : LpTerminalCertifiedPinned "91043560103_t0000" :=
  ⟨Kepler.LP.M05.T91043560103t0000.pin⟩

/-- `242273490921_t0000`（easy_12#5）
M-05 pin: payload module `Kepler.LP.M05.T242273490921t0000` (packed .dat bound certificate). -/
theorem lpT242273490921t0000 : LpTerminalCertifiedPinned "242273490921_t0000" :=
  ⟨Kepler.LP.M05.T242273490921t0000.pin⟩

/-- `86350671383_t0000`（easy_12#6）
M-05 pin: payload module `Kepler.LP.M05.T86350671383t0000` (packed .dat bound certificate). -/
theorem lpT86350671383t0000 : LpTerminalCertifiedPinned "86350671383_t0000" :=
  ⟨Kepler.LP.M05.T86350671383t0000.pin⟩

/-- `181017636522_t0000`（easy_12#7）
M-05 pin: payload module `Kepler.LP.M05.T181017636522t0000` (packed .dat bound certificate). -/
theorem lpT181017636522t0000 : LpTerminalCertifiedPinned "181017636522_t0000" :=
  ⟨Kepler.LP.M05.T181017636522t0000.pin⟩

/-- `203092787983_t0000`（easy_12#8）
M-05 pin: payload module `Kepler.LP.M05.T203092787983t0000` (packed .dat bound certificate). -/
theorem lpT203092787983t0000 : LpTerminalCertifiedPinned "203092787983_t0000" :=
  ⟨Kepler.LP.M05.T203092787983t0000.pin⟩

/-- `116462509842_t0000`（easy_12#9）
M-05 pin: payload module `Kepler.LP.M05.T116462509842t0000` (packed .dat bound certificate). -/
theorem lpT116462509842t0000 : LpTerminalCertifiedPinned "116462509842_t0000" :=
  ⟨Kepler.LP.M05.T116462509842t0000.pin⟩

/-- `162715423723_t0000`（easy_12#10）
M-05 pin: payload module `Kepler.LP.M05.T162715423723t0000` (packed .dat bound certificate). -/
theorem lpT162715423723t0000 : LpTerminalCertifiedPinned "162715423723_t0000" :=
  ⟨Kepler.LP.M05.T162715423723t0000.pin⟩

/-- `215310542463_t0000`（easy_12#11）
M-05 pin: payload module `Kepler.LP.M05.T215310542463t0000` (packed .dat bound certificate). -/
theorem lpT215310542463t0000 : LpTerminalCertifiedPinned "215310542463_t0000" :=
  ⟨Kepler.LP.M05.T215310542463t0000.pin⟩

/-- `112885462068_t0000`（easy_12#12）
M-05 pin: payload module `Kepler.LP.M05.T112885462068t0000` (packed .dat bound certificate). -/
theorem lpT112885462068t0000 : LpTerminalCertifiedPinned "112885462068_t0000" :=
  ⟨Kepler.LP.M05.T112885462068t0000.pin⟩

/-- `181853499662_t0000`（easy_12#13）
M-05 pin: payload module `Kepler.LP.M05.T181853499662t0000` (packed .dat bound certificate). -/
theorem lpT181853499662t0000 : LpTerminalCertifiedPinned "181853499662_t0000" :=
  ⟨Kepler.LP.M05.T181853499662t0000.pin⟩

/-- `233493002052_t0000`（easy_12#14）
M-05 pin: payload module `Kepler.LP.M05.T233493002052t0000` (packed .dat bound certificate). -/
theorem lpT233493002052t0000 : LpTerminalCertifiedPinned "233493002052_t0000" :=
  ⟨Kepler.LP.M05.T233493002052t0000.pin⟩

/-- `129674900646_t0000`（easy_12#15）
M-05 pin: payload module `Kepler.LP.M05.T129674900646t0000` (packed .dat bound certificate). -/
theorem lpT129674900646t0000 : LpTerminalCertifiedPinned "129674900646_t0000" :=
  ⟨Kepler.LP.M05.T129674900646t0000.pin⟩

/-- `67564127094_t0000`（easy_12#16）
M-05 pin: payload module `Kepler.LP.M05.T67564127094t0000` (packed .dat bound certificate). -/
theorem lpT67564127094t0000 : LpTerminalCertifiedPinned "67564127094_t0000" :=
  ⟨Kepler.LP.M05.T67564127094t0000.pin⟩

/-- `224974549324_t0000`（easy_12#17）
M-05 pin: payload module `Kepler.LP.M05.T224974549324t0000` (packed .dat bound certificate). -/
theorem lpT224974549324t0000 : LpTerminalCertifiedPinned "224974549324_t0000" :=
  ⟨Kepler.LP.M05.T224974549324t0000.pin⟩

/-- `34421101376_t0000`（easy_12#18）
M-05 pin: payload module `Kepler.LP.M05.T34421101376t0000` (packed .dat bound certificate). -/
theorem lpT34421101376t0000 : LpTerminalCertifiedPinned "34421101376_t0000" :=
  ⟨Kepler.LP.M05.T34421101376t0000.pin⟩

/-- `203367002042_t0000`（easy_12#19）
M-05 pin: payload module `Kepler.LP.M05.T203367002042t0000` (packed .dat bound certificate). -/
theorem lpT203367002042t0000 : LpTerminalCertifiedPinned "203367002042_t0000" :=
  ⟨Kepler.LP.M05.T203367002042t0000.pin⟩

/-- `168543398738_t0000`（easy_12#20）
M-05 pin: payload module `Kepler.LP.M05.T168543398738t0000` (packed .dat bound certificate). -/
theorem lpT168543398738t0000 : LpTerminalCertifiedPinned "168543398738_t0000" :=
  ⟨Kepler.LP.M05.T168543398738t0000.pin⟩

/-- `249478194913_t0000`（easy_12#21）
M-05 pin: payload module `Kepler.LP.M05.T249478194913t0000` (packed .dat bound certificate). -/
theorem lpT249478194913t0000 : LpTerminalCertifiedPinned "249478194913_t0000" :=
  ⟨Kepler.LP.M05.T249478194913t0000.pin⟩

/-- `102881586969_t0000`（easy_12#22）
M-05 pin: payload module `Kepler.LP.M05.T102881586969t0000` (packed .dat bound certificate). -/
theorem lpT102881586969t0000 : LpTerminalCertifiedPinned "102881586969_t0000" :=
  ⟨Kepler.LP.M05.T102881586969t0000.pin⟩

/-- `72176745957_t0000`（easy_12#23）
M-05 pin: payload module `Kepler.LP.M05.T72176745957t0000` (packed .dat bound certificate). -/
theorem lpT72176745957t0000 : LpTerminalCertifiedPinned "72176745957_t0000" :=
  ⟨Kepler.LP.M05.T72176745957t0000.pin⟩

/-- `115435900249_t0000`（easy_12#24）
M-05 pin: payload module `Kepler.LP.M05.T115435900249t0000` (packed .dat bound certificate). -/
theorem lpT115435900249t0000 : LpTerminalCertifiedPinned "115435900249_t0000" :=
  ⟨Kepler.LP.M05.T115435900249t0000.pin⟩

/-- `247388797188_t0000`（easy_12#25）
M-05 pin: payload module `Kepler.LP.M05.T247388797188t0000` (packed .dat bound certificate). -/
theorem lpT247388797188t0000 : LpTerminalCertifiedPinned "247388797188_t0000" :=
  ⟨Kepler.LP.M05.T247388797188t0000.pin⟩

/-- `158366938217_t0000`（easy_12#26）
M-05 pin: payload module `Kepler.LP.M05.T158366938217t0000` (packed .dat bound certificate). -/
theorem lpT158366938217t0000 : LpTerminalCertifiedPinned "158366938217_t0000" :=
  ⟨Kepler.LP.M05.T158366938217t0000.pin⟩

/-- `70116895820_t0000`（easy_12#27）
M-05 pin: payload module `Kepler.LP.M05.T70116895820t0000` (packed .dat bound certificate). -/
theorem lpT70116895820t0000 : LpTerminalCertifiedPinned "70116895820_t0000" :=
  ⟨Kepler.LP.M05.T70116895820t0000.pin⟩

/-- `65433115556_t0000`（easy_12#28）
M-05 pin: payload module `Kepler.LP.M05.T65433115556t0000` (packed .dat bound certificate). -/
theorem lpT65433115556t0000 : LpTerminalCertifiedPinned "65433115556_t0000" :=
  ⟨Kepler.LP.M05.T65433115556t0000.pin⟩

/-- `212108617401_t0000`（easy_12#29）
M-05 pin: payload module `Kepler.LP.M05.T212108617401t0000` (packed .dat bound certificate). -/
theorem lpT212108617401t0000 : LpTerminalCertifiedPinned "212108617401_t0000" :=
  ⟨Kepler.LP.M05.T212108617401t0000.pin⟩

/-- `65824145593_t0000`（easy_12#30）
M-05 pin: payload module `Kepler.LP.M05.T65824145593t0000` (packed .dat bound certificate). -/
theorem lpT65824145593t0000 : LpTerminalCertifiedPinned "65824145593_t0000" :=
  ⟨Kepler.LP.M05.T65824145593t0000.pin⟩

/-- `127329283464_t0000`（easy_12#31）
M-05 pin: payload module `Kepler.LP.M05.T127329283464t0000` (packed .dat bound certificate). -/
theorem lpT127329283464t0000 : LpTerminalCertifiedPinned "127329283464_t0000" :=
  ⟨Kepler.LP.M05.T127329283464t0000.pin⟩

/-- `99482120798_t0000`（easy_12#32）
M-05 pin: payload module `Kepler.LP.M05.T99482120798t0000` (packed .dat bound certificate). -/
theorem lpT99482120798t0000 : LpTerminalCertifiedPinned "99482120798_t0000" :=
  ⟨Kepler.LP.M05.T99482120798t0000.pin⟩

/-- `170906535072_t0000`（easy_12#33）
M-05 pin: payload module `Kepler.LP.M05.T170906535072t0000` (packed .dat bound certificate). -/
theorem lpT170906535072t0000 : LpTerminalCertifiedPinned "170906535072_t0000" :=
  ⟨Kepler.LP.M05.T170906535072t0000.pin⟩

/-- `184099763841_t0000`（easy_12#34）
M-05 pin: payload module `Kepler.LP.M05.T184099763841t0000` (packed .dat bound certificate). -/
theorem lpT184099763841t0000 : LpTerminalCertifiedPinned "184099763841_t0000" :=
  ⟨Kepler.LP.M05.T184099763841t0000.pin⟩

/-- `213849216806_t0000`（easy_12#35）
M-05 pin: payload module `Kepler.LP.M05.T213849216806t0000` (packed .dat bound certificate). -/
theorem lpT213849216806t0000 : LpTerminalCertifiedPinned "213849216806_t0000" :=
  ⟨Kepler.LP.M05.T213849216806t0000.pin⟩

/-- `46504626623_t0000`（easy_12#36）
M-05 pin: payload module `Kepler.LP.M05.T46504626623t0000` (packed .dat bound certificate). -/
theorem lpT46504626623t0000 : LpTerminalCertifiedPinned "46504626623_t0000" :=
  ⟨Kepler.LP.M05.T46504626623t0000.pin⟩

/-- `12328461898_t0000`（easy_12#37）
M-05 pin: payload module `Kepler.LP.M05.T12328461898t0000` (packed .dat bound certificate). -/
theorem lpT12328461898t0000 : LpTerminalCertifiedPinned "12328461898_t0000" :=
  ⟨Kepler.LP.M05.T12328461898t0000.pin⟩

/-- `66194395979_t0000`（easy_12#38）
M-05 pin: payload module `Kepler.LP.M05.T66194395979t0000` (packed .dat bound certificate). -/
theorem lpT66194395979t0000 : LpTerminalCertifiedPinned "66194395979_t0000" :=
  ⟨Kepler.LP.M05.T66194395979t0000.pin⟩

/-- `59719033006_t0000`（easy_12#39）
M-05 pin: payload module `Kepler.LP.M05.T59719033006t0000` (packed .dat bound certificate). -/
theorem lpT59719033006t0000 : LpTerminalCertifiedPinned "59719033006_t0000" :=
  ⟨Kepler.LP.M05.T59719033006t0000.pin⟩

/-- `154633751115_t0000`（easy_12#40）
M-05 pin: payload module `Kepler.LP.M05.T154633751115t0000` (packed .dat bound certificate). -/
theorem lpT154633751115t0000 : LpTerminalCertifiedPinned "154633751115_t0000" :=
  ⟨Kepler.LP.M05.T154633751115t0000.pin⟩

/-- `172373510427_t0000`（easy_12#41）
M-05 pin: payload module `Kepler.LP.M05.T172373510427t0000` (packed .dat bound certificate). -/
theorem lpT172373510427t0000 : LpTerminalCertifiedPinned "172373510427_t0000" :=
  ⟨Kepler.LP.M05.T172373510427t0000.pin⟩

/-- `33200474568_t0000`（easy_12#42）
M-05 pin: payload module `Kepler.LP.M05.T33200474568t0000` (packed .dat bound certificate). -/
theorem lpT33200474568t0000 : LpTerminalCertifiedPinned "33200474568_t0000" :=
  ⟨Kepler.LP.M05.T33200474568t0000.pin⟩

/-- `208765175895_t0000`（easy_12#43）
M-05 pin: payload module `Kepler.LP.M05.T208765175895t0000` (packed .dat bound certificate). -/
theorem lpT208765175895t0000 : LpTerminalCertifiedPinned "208765175895_t0000" :=
  ⟨Kepler.LP.M05.T208765175895t0000.pin⟩

/-- `203287734603_t0000`（easy_12#44）
M-05 pin: payload module `Kepler.LP.M05.T203287734603t0000` (packed .dat bound certificate). -/
theorem lpT203287734603t0000 : LpTerminalCertifiedPinned "203287734603_t0000" :=
  ⟨Kepler.LP.M05.T203287734603t0000.pin⟩

/-- `125715160724_t0000`（easy_12#45）
M-05 pin: payload module `Kepler.LP.M05.T125715160724t0000` (packed .dat bound certificate). -/
theorem lpT125715160724t0000 : LpTerminalCertifiedPinned "125715160724_t0000" :=
  ⟨Kepler.LP.M05.T125715160724t0000.pin⟩

/-- `212445803636_t0000`（easy_12#46）
M-05 pin: payload module `Kepler.LP.M05.T212445803636t0000` (packed .dat bound certificate). -/
theorem lpT212445803636t0000 : LpTerminalCertifiedPinned "212445803636_t0000" :=
  ⟨Kepler.LP.M05.T212445803636t0000.pin⟩

/-- `93859135151_t0000`（easy_12#47）
M-05 pin: payload module `Kepler.LP.M05.T93859135151t0000` (packed .dat bound certificate). -/
theorem lpT93859135151t0000 : LpTerminalCertifiedPinned "93859135151_t0000" :=
  ⟨Kepler.LP.M05.T93859135151t0000.pin⟩

/-- `27738490125_t0000`（easy_12#48）
M-05 pin: payload module `Kepler.LP.M05.T27738490125t0000` (packed .dat bound certificate). -/
theorem lpT27738490125t0000 : LpTerminalCertifiedPinned "27738490125_t0000" :=
  ⟨Kepler.LP.M05.T27738490125t0000.pin⟩

/-- `133922721134_t0000`（easy_12#49）
M-05 pin: payload module `Kepler.LP.M05.T133922721134t0000` (packed .dat bound certificate). -/
theorem lpT133922721134t0000 : LpTerminalCertifiedPinned "133922721134_t0000" :=
  ⟨Kepler.LP.M05.T133922721134t0000.pin⟩

/-- `239603842182_t0000`（easy_12#50）
M-05 pin: payload module `Kepler.LP.M05.T239603842182t0000` (packed .dat bound certificate). -/
theorem lpT239603842182t0000 : LpTerminalCertifiedPinned "239603842182_t0000" :=
  ⟨Kepler.LP.M05.T239603842182t0000.pin⟩

/-- `109045251143_t0000`（easy_12#51）
M-05 pin: payload module `Kepler.LP.M05.T109045251143t0000` (packed .dat bound certificate). -/
theorem lpT109045251143t0000 : LpTerminalCertifiedPinned "109045251143_t0000" :=
  ⟨Kepler.LP.M05.T109045251143t0000.pin⟩

/-- `198735803151_t0000`（easy_12#52）
M-05 pin: payload module `Kepler.LP.M05.T198735803151t0000` (packed .dat bound certificate). -/
theorem lpT198735803151t0000 : LpTerminalCertifiedPinned "198735803151_t0000" :=
  ⟨Kepler.LP.M05.T198735803151t0000.pin⟩

/-- `80274106593_t0000`（easy_12#53）
M-05 pin: payload module `Kepler.LP.M05.T80274106593t0000` (packed .dat bound certificate). -/
theorem lpT80274106593t0000 : LpTerminalCertifiedPinned "80274106593_t0000" :=
  ⟨Kepler.LP.M05.T80274106593t0000.pin⟩

/-- `28041259983_t0000`（easy_12#54）
M-05 pin: payload module `Kepler.LP.M05.T28041259983t0000` (packed .dat bound certificate). -/
theorem lpT28041259983t0000 : LpTerminalCertifiedPinned "28041259983_t0000" :=
  ⟨Kepler.LP.M05.T28041259983t0000.pin⟩

/-- `148359617438_t0000`（easy_12#55）
M-05 pin: payload module `Kepler.LP.M05.T148359617438t0000` (packed .dat bound certificate). -/
theorem lpT148359617438t0000 : LpTerminalCertifiedPinned "148359617438_t0000" :=
  ⟨Kepler.LP.M05.T148359617438t0000.pin⟩

/-- `26807868909_t0000`（easy_12#56）
M-05 pin: payload module `Kepler.LP.M05.T26807868909t0000` (packed .dat bound certificate). -/
theorem lpT26807868909t0000 : LpTerminalCertifiedPinned "26807868909_t0000" :=
  ⟨Kepler.LP.M05.T26807868909t0000.pin⟩

/-- `1218286037_t0000`（easy_12#57）
M-05 pin: payload module `Kepler.LP.M05.T1218286037t0000` (packed .dat bound certificate). -/
theorem lpT1218286037t0000 : LpTerminalCertifiedPinned "1218286037_t0000" :=
  ⟨Kepler.LP.M05.T1218286037t0000.pin⟩

/-- `185379174114_t0000`（easy_12#58）
M-05 pin: payload module `Kepler.LP.M05.T185379174114t0000` (packed .dat bound certificate). -/
theorem lpT185379174114t0000 : LpTerminalCertifiedPinned "185379174114_t0000" :=
  ⟨Kepler.LP.M05.T185379174114t0000.pin⟩

/-- `231108686256_t0000`（easy_12#59）
M-05 pin: payload module `Kepler.LP.M05.T231108686256t0000` (packed .dat bound certificate). -/
theorem lpT231108686256t0000 : LpTerminalCertifiedPinned "231108686256_t0000" :=
  ⟨Kepler.LP.M05.T231108686256t0000.pin⟩

/-- `251967938546_t0000`（easy_12#60）
M-05 pin: payload module `Kepler.LP.M05.T251967938546t0000` (packed .dat bound certificate). -/
theorem lpT251967938546t0000 : LpTerminalCertifiedPinned "251967938546_t0000" :=
  ⟨Kepler.LP.M05.T251967938546t0000.pin⟩

/-- `143190015330_t0000`（easy_12#61）
M-05 pin: payload module `Kepler.LP.M05.T143190015330t0000` (packed .dat bound certificate). -/
theorem lpT143190015330t0000 : LpTerminalCertifiedPinned "143190015330_t0000" :=
  ⟨Kepler.LP.M05.T143190015330t0000.pin⟩

/-- `3527365249_t0000`（easy_12#62）
M-05 pin: payload module `Kepler.LP.M05.T3527365249t0000` (packed .dat bound certificate). -/
theorem lpT3527365249t0000 : LpTerminalCertifiedPinned "3527365249_t0000" :=
  ⟨Kepler.LP.M05.T3527365249t0000.pin⟩

/-- `218370371616_t0000`（easy_12#63）
M-05 pin: payload module `Kepler.LP.M05.T218370371616t0000` (packed .dat bound certificate). -/
theorem lpT218370371616t0000 : LpTerminalCertifiedPinned "218370371616_t0000" :=
  ⟨Kepler.LP.M05.T218370371616t0000.pin⟩

/-- `138312221728_t0000`（easy_12#64）
M-05 pin: payload module `Kepler.LP.M05.T138312221728t0000` (packed .dat bound certificate). -/
theorem lpT138312221728t0000 : LpTerminalCertifiedPinned "138312221728_t0000" :=
  ⟨Kepler.LP.M05.T138312221728t0000.pin⟩

/-- `96697884309_t0000`（easy_12#65）
M-05 pin: payload module `Kepler.LP.M05.T96697884309t0000` (packed .dat bound certificate). -/
theorem lpT96697884309t0000 : LpTerminalCertifiedPinned "96697884309_t0000" :=
  ⟨Kepler.LP.M05.T96697884309t0000.pin⟩

/-- `120198132381_t0000`（easy_12#66）
M-05 pin: payload module `Kepler.LP.M05.T120198132381t0000` (packed .dat bound certificate). -/
theorem lpT120198132381t0000 : LpTerminalCertifiedPinned "120198132381_t0000" :=
  ⟨Kepler.LP.M05.T120198132381t0000.pin⟩

/-- `74971559224_t0000`（easy_12#67）
M-05 pin: payload module `Kepler.LP.M05.T74971559224t0000` (packed .dat bound certificate). -/
theorem lpT74971559224t0000 : LpTerminalCertifiedPinned "74971559224_t0000" :=
  ⟨Kepler.LP.M05.T74971559224t0000.pin⟩

/-- `197482146385_t0000`（easy_12#68）
M-05 pin: payload module `Kepler.LP.M05.T197482146385t0000` (packed .dat bound certificate). -/
theorem lpT197482146385t0000 : LpTerminalCertifiedPinned "197482146385_t0000" :=
  ⟨Kepler.LP.M05.T197482146385t0000.pin⟩

/-- `140891678040_t0000`（easy_12#69）
M-05 pin: payload module `Kepler.LP.M05.T140891678040t0000` (packed .dat bound certificate). -/
theorem lpT140891678040t0000 : LpTerminalCertifiedPinned "140891678040_t0000" :=
  ⟨Kepler.LP.M05.T140891678040t0000.pin⟩

/-- `150952522021_t0000`（easy_12#70）
M-05 pin: payload module `Kepler.LP.M05.T150952522021t0000` (packed .dat bound certificate). -/
theorem lpT150952522021t0000 : LpTerminalCertifiedPinned "150952522021_t0000" :=
  ⟨Kepler.LP.M05.T150952522021t0000.pin⟩

/-- `175850003868_t0000`（easy_12#71）
M-05 pin: payload module `Kepler.LP.M05.T175850003868t0000` (packed .dat bound certificate). -/
theorem lpT175850003868t0000 : LpTerminalCertifiedPinned "175850003868_t0000" :=
  ⟨Kepler.LP.M05.T175850003868t0000.pin⟩

/-- `157809402309_t0000`（easy_12#72）
M-05 pin: payload module `Kepler.LP.M05.T157809402309t0000` (packed .dat bound certificate). -/
theorem lpT157809402309t0000 : LpTerminalCertifiedPinned "157809402309_t0000" :=
  ⟨Kepler.LP.M05.T157809402309t0000.pin⟩

/-- `58852648193_t0000`（easy_12#73）
M-05 pin: payload module `Kepler.LP.M05.T58852648193t0000` (packed .dat bound certificate). -/
theorem lpT58852648193t0000 : LpTerminalCertifiedPinned "58852648193_t0000" :=
  ⟨Kepler.LP.M05.T58852648193t0000.pin⟩

/-- `65747420429_t0000`（easy_12#74）
M-05 pin: payload module `Kepler.LP.M05.T65747420429t0000` (packed .dat bound certificate). -/
theorem lpT65747420429t0000 : LpTerminalCertifiedPinned "65747420429_t0000" :=
  ⟨Kepler.LP.M05.T65747420429t0000.pin⟩

/-- `67618886239_t0000`（easy_12#75）
M-05 pin: payload module `Kepler.LP.M05.T67618886239t0000` (packed .dat bound certificate). -/
theorem lpT67618886239t0000 : LpTerminalCertifiedPinned "67618886239_t0000" :=
  ⟨Kepler.LP.M05.T67618886239t0000.pin⟩

/-- `146294949870_t0000`（easy_12#76）
M-05 pin: payload module `Kepler.LP.M05.T146294949870t0000` (packed .dat bound certificate). -/
theorem lpT146294949870t0000 : LpTerminalCertifiedPinned "146294949870_t0000" :=
  ⟨Kepler.LP.M05.T146294949870t0000.pin⟩

/-- `198187058679_t0000`（easy_12#77）
M-05 pin: payload module `Kepler.LP.M05.T198187058679t0000` (packed .dat bound certificate). -/
theorem lpT198187058679t0000 : LpTerminalCertifiedPinned "198187058679_t0000" :=
  ⟨Kepler.LP.M05.T198187058679t0000.pin⟩

/-- `9598389712_t0000`（easy_12#78）
M-05 pin: payload module `Kepler.LP.M05.T9598389712t0000` (packed .dat bound certificate). -/
theorem lpT9598389712t0000 : LpTerminalCertifiedPinned "9598389712_t0000" :=
  ⟨Kepler.LP.M05.T9598389712t0000.pin⟩

/-- `231678459075_t0000`（easy_12#79）
M-05 pin: payload module `Kepler.LP.M05.T231678459075t0000` (packed .dat bound certificate). -/
theorem lpT231678459075t0000 : LpTerminalCertifiedPinned "231678459075_t0000" :=
  ⟨Kepler.LP.M05.T231678459075t0000.pin⟩

/-- `166414224269_t0000`（easy_12#80）
M-05 pin: payload module `Kepler.LP.M05.T166414224269t0000` (packed .dat bound certificate). -/
theorem lpT166414224269t0000 : LpTerminalCertifiedPinned "166414224269_t0000" :=
  ⟨Kepler.LP.M05.T166414224269t0000.pin⟩

/-- `168263228083_t0000`（easy_12#81）
M-05 pin: payload module `Kepler.LP.M05.T168263228083t0000` (packed .dat bound certificate). -/
theorem lpT168263228083t0000 : LpTerminalCertifiedPinned "168263228083_t0000" :=
  ⟨Kepler.LP.M05.T168263228083t0000.pin⟩

/-- `96864847442_t0000`（easy_12#82）
M-05 pin: payload module `Kepler.LP.M05.T96864847442t0000` (packed .dat bound certificate). -/
theorem lpT96864847442t0000 : LpTerminalCertifiedPinned "96864847442_t0000" :=
  ⟨Kepler.LP.M05.T96864847442t0000.pin⟩

/-- `241012288168_t0000`（easy_12#83）
M-05 pin: payload module `Kepler.LP.M05.T241012288168t0000` (packed .dat bound certificate). -/
theorem lpT241012288168t0000 : LpTerminalCertifiedPinned "241012288168_t0000" :=
  ⟨Kepler.LP.M05.T241012288168t0000.pin⟩

/-- `94397680943_t0000`（easy_12#84）
M-05 pin: payload module `Kepler.LP.M05.T94397680943t0000` (packed .dat bound certificate). -/
theorem lpT94397680943t0000 : LpTerminalCertifiedPinned "94397680943_t0000" :=
  ⟨Kepler.LP.M05.T94397680943t0000.pin⟩

/-- `10602090638_t0000`（easy_12#85）
M-05 pin: payload module `Kepler.LP.M05.T10602090638t0000` (packed .dat bound certificate). -/
theorem lpT10602090638t0000 : LpTerminalCertifiedPinned "10602090638_t0000" :=
  ⟨Kepler.LP.M05.T10602090638t0000.pin⟩

/-- `171382951410_t0000`（easy_12#86）
M-05 pin: payload module `Kepler.LP.M05.T171382951410t0000` (packed .dat bound certificate). -/
theorem lpT171382951410t0000 : LpTerminalCertifiedPinned "171382951410_t0000" :=
  ⟨Kepler.LP.M05.T171382951410t0000.pin⟩

/-- `218742099372_t0000`（easy_12#87）
M-05 pin: payload module `Kepler.LP.M05.T218742099372t0000` (packed .dat bound certificate). -/
theorem lpT218742099372t0000 : LpTerminalCertifiedPinned "218742099372_t0000" :=
  ⟨Kepler.LP.M05.T218742099372t0000.pin⟩

/-- `139031272816_t0000`（easy_12#88）
M-05 pin: payload module `Kepler.LP.M05.T139031272816t0000` (packed .dat bound certificate). -/
theorem lpT139031272816t0000 : LpTerminalCertifiedPinned "139031272816_t0000" :=
  ⟨Kepler.LP.M05.T139031272816t0000.pin⟩

/-- `65599371048_t0000`（easy_12#89）
M-05 pin: payload module `Kepler.LP.M05.T65599371048t0000` (packed .dat bound certificate). -/
theorem lpT65599371048t0000 : LpTerminalCertifiedPinned "65599371048_t0000" :=
  ⟨Kepler.LP.M05.T65599371048t0000.pin⟩

/-- `165441960851_t0000`（easy_12#90）
M-05 pin: payload module `Kepler.LP.M05.T165441960851t0000` (packed .dat bound certificate). -/
theorem lpT165441960851t0000 : LpTerminalCertifiedPinned "165441960851_t0000" :=
  ⟨Kepler.LP.M05.T165441960851t0000.pin⟩

/-- `189417586535_t0000`（easy_12#91）
M-05 pin: payload module `Kepler.LP.M05.T189417586535t0000` (packed .dat bound certificate). -/
theorem lpT189417586535t0000 : LpTerminalCertifiedPinned "189417586535_t0000" :=
  ⟨Kepler.LP.M05.T189417586535t0000.pin⟩

/-- `218715041874_t0000`（easy_12#92）
M-05 pin: payload module `Kepler.LP.M05.T218715041874t0000` (packed .dat bound certificate). -/
theorem lpT218715041874t0000 : LpTerminalCertifiedPinned "218715041874_t0000" :=
  ⟨Kepler.LP.M05.T218715041874t0000.pin⟩

/-- `51030204948_t0000`（easy_12#93）
M-05 pin: payload module `Kepler.LP.M05.T51030204948t0000` (packed .dat bound certificate). -/
theorem lpT51030204948t0000 : LpTerminalCertifiedPinned "51030204948_t0000" :=
  ⟨Kepler.LP.M05.T51030204948t0000.pin⟩

/-- `44358078674_t0000`（easy_12#94）
M-05 pin: payload module `Kepler.LP.M05.T44358078674t0000` (packed .dat bound certificate). -/
theorem lpT44358078674t0000 : LpTerminalCertifiedPinned "44358078674_t0000" :=
  ⟨Kepler.LP.M05.T44358078674t0000.pin⟩

/-- `232580556978_t0000`（easy_12#95）
M-05 pin: payload module `Kepler.LP.M05.T232580556978t0000` (packed .dat bound certificate). -/
theorem lpT232580556978t0000 : LpTerminalCertifiedPinned "232580556978_t0000" :=
  ⟨Kepler.LP.M05.T232580556978t0000.pin⟩

/-- `134808147552_t0000`（easy_12#96）
M-05 pin: payload module `Kepler.LP.M05.T134808147552t0000` (packed .dat bound certificate). -/
theorem lpT134808147552t0000 : LpTerminalCertifiedPinned "134808147552_t0000" :=
  ⟨Kepler.LP.M05.T134808147552t0000.pin⟩

/-- `10486198651_t0000`（easy_12#97）
M-05 pin: payload module `Kepler.LP.M05.T10486198651t0000` (packed .dat bound certificate). -/
theorem lpT10486198651t0000 : LpTerminalCertifiedPinned "10486198651_t0000" :=
  ⟨Kepler.LP.M05.T10486198651t0000.pin⟩

/-- `76337545583_t0000`（easy_12#98）
M-05 pin: payload module `Kepler.LP.M05.T76337545583t0000` (packed .dat bound certificate). -/
theorem lpT76337545583t0000 : LpTerminalCertifiedPinned "76337545583_t0000" :=
  ⟨Kepler.LP.M05.T76337545583t0000.pin⟩

/-- `232933476189_t0000`（easy_12#99）
M-05 pin: payload module `Kepler.LP.M05.T232933476189t0000` (packed .dat bound certificate). -/
theorem lpT232933476189t0000 : LpTerminalCertifiedPinned "232933476189_t0000" :=
  ⟨Kepler.LP.M05.T232933476189t0000.pin⟩

/-- `75616593600_t0000`（easy_12#100）
M-05 pin: payload module `Kepler.LP.M05.T75616593600t0000` (packed .dat bound certificate). -/
theorem lpT75616593600t0000 : LpTerminalCertifiedPinned "75616593600_t0000" :=
  ⟨Kepler.LP.M05.T75616593600t0000.pin⟩

/-- `221641787232_t0000`（easy_12#101）
M-05 pin: payload module `Kepler.LP.M05.T221641787232t0000` (packed .dat bound certificate). -/
theorem lpT221641787232t0000 : LpTerminalCertifiedPinned "221641787232_t0000" :=
  ⟨Kepler.LP.M05.T221641787232t0000.pin⟩

/-- `121573554286_t0000`（easy_12#102）
M-05 pin: payload module `Kepler.LP.M05.T121573554286t0000` (packed .dat bound certificate). -/
theorem lpT121573554286t0000 : LpTerminalCertifiedPinned "121573554286_t0000" :=
  ⟨Kepler.LP.M05.T121573554286t0000.pin⟩

/-- `157999428672_t0000`（easy_12#103）
M-05 pin: payload module `Kepler.LP.M05.T157999428672t0000` (packed .dat bound certificate). -/
theorem lpT157999428672t0000 : LpTerminalCertifiedPinned "157999428672_t0000" :=
  ⟨Kepler.LP.M05.T157999428672t0000.pin⟩

/-- `21707854732_t0000`（easy_12#104）
M-05 pin: payload module `Kepler.LP.M05.T21707854732t0000` (packed .dat bound certificate). -/
theorem lpT21707854732t0000 : LpTerminalCertifiedPinned "21707854732_t0000" :=
  ⟨Kepler.LP.M05.T21707854732t0000.pin⟩

/-- `112826515601_t0000`（easy_12#105）
M-05 pin: payload module `Kepler.LP.M05.T112826515601t0000` (packed .dat bound certificate). -/
theorem lpT112826515601t0000 : LpTerminalCertifiedPinned "112826515601_t0000" :=
  ⟨Kepler.LP.M05.T112826515601t0000.pin⟩

/-- `174650547243_t0000`（easy_12#106）
M-05 pin: payload module `Kepler.LP.M05.T174650547243t0000` (packed .dat bound certificate). -/
theorem lpT174650547243t0000 : LpTerminalCertifiedPinned "174650547243_t0000" :=
  ⟨Kepler.LP.M05.T174650547243t0000.pin⟩

/-- `45558880656_t0000`（easy_12#107）
M-05 pin: payload module `Kepler.LP.M05.T45558880656t0000` (packed .dat bound certificate). -/
theorem lpT45558880656t0000 : LpTerminalCertifiedPinned "45558880656_t0000" :=
  ⟨Kepler.LP.M05.T45558880656t0000.pin⟩

/-- `182059757334_t0000`（easy_12#108）
M-05 pin: payload module `Kepler.LP.M05.T182059757334t0000` (packed .dat bound certificate). -/
theorem lpT182059757334t0000 : LpTerminalCertifiedPinned "182059757334_t0000" :=
  ⟨Kepler.LP.M05.T182059757334t0000.pin⟩

/-- `67424352431_t0000`（easy_12#109）
M-05 pin: payload module `Kepler.LP.M05.T67424352431t0000` (packed .dat bound certificate). -/
theorem lpT67424352431t0000 : LpTerminalCertifiedPinned "67424352431_t0000" :=
  ⟨Kepler.LP.M05.T67424352431t0000.pin⟩

/-- `243177155415_t0000`（easy_12#110）
M-05 pin: payload module `Kepler.LP.M05.T243177155415t0000` (packed .dat bound certificate). -/
theorem lpT243177155415t0000 : LpTerminalCertifiedPinned "243177155415_t0000" :=
  ⟨Kepler.LP.M05.T243177155415t0000.pin⟩

/-- `7780532789_t0000`（easy_12#111）
M-05 pin: payload module `Kepler.LP.M05.T7780532789t0000` (packed .dat bound certificate). -/
theorem lpT7780532789t0000 : LpTerminalCertifiedPinned "7780532789_t0000" :=
  ⟨Kepler.LP.M05.T7780532789t0000.pin⟩

/-- `3461739865_t0000`（easy_12#112）
M-05 pin: payload module `Kepler.LP.M05.T3461739865t0000` (packed .dat bound certificate). -/
theorem lpT3461739865t0000 : LpTerminalCertifiedPinned "3461739865_t0000" :=
  ⟨Kepler.LP.M05.T3461739865t0000.pin⟩

/-- `180732211525_t0000`（easy_12#113）
M-05 pin: payload module `Kepler.LP.M05.T180732211525t0000` (packed .dat bound certificate). -/
theorem lpT180732211525t0000 : LpTerminalCertifiedPinned "180732211525_t0000" :=
  ⟨Kepler.LP.M05.T180732211525t0000.pin⟩

/-- `93279824818_t0000`（easy_12#114）
M-05 pin: payload module `Kepler.LP.M05.T93279824818t0000` (packed .dat bound certificate). -/
theorem lpT93279824818t0000 : LpTerminalCertifiedPinned "93279824818_t0000" :=
  ⟨Kepler.LP.M05.T93279824818t0000.pin⟩

/-- `2528592709_t0000`（easy_12#115）
M-05 pin: payload module `Kepler.LP.M05.T2528592709t0000` (packed .dat bound certificate). -/
theorem lpT2528592709t0000 : LpTerminalCertifiedPinned "2528592709_t0000" :=
  ⟨Kepler.LP.M05.T2528592709t0000.pin⟩

/-- `247106062030_t0000`（easy_12#116）
M-05 pin: payload module `Kepler.LP.M05.T247106062030t0000` (packed .dat bound certificate). -/
theorem lpT247106062030t0000 : LpTerminalCertifiedPinned "247106062030_t0000" :=
  ⟨Kepler.LP.M05.T247106062030t0000.pin⟩

/-- `56307156374_t0000`（easy_12#117）
M-05 pin: payload module `Kepler.LP.M05.T56307156374t0000` (packed .dat bound certificate). -/
theorem lpT56307156374t0000 : LpTerminalCertifiedPinned "56307156374_t0000" :=
  ⟨Kepler.LP.M05.T56307156374t0000.pin⟩

/-- `214631081167_t0000`（easy_12#118）
M-05 pin: payload module `Kepler.LP.M05.T214631081167t0000` (packed .dat bound certificate). -/
theorem lpT214631081167t0000 : LpTerminalCertifiedPinned "214631081167_t0000" :=
  ⟨Kepler.LP.M05.T214631081167t0000.pin⟩

/-- `210425716456_t0000`（easy_12#119）
M-05 pin: payload module `Kepler.LP.M05.T210425716456t0000` (packed .dat bound certificate). -/
theorem lpT210425716456t0000 : LpTerminalCertifiedPinned "210425716456_t0000" :=
  ⟨Kepler.LP.M05.T210425716456t0000.pin⟩

/-- `90828260962_t0000`（easy_12#120）
M-05 pin: payload module `Kepler.LP.M05.T90828260962t0000` (packed .dat bound certificate). -/
theorem lpT90828260962t0000 : LpTerminalCertifiedPinned "90828260962_t0000" :=
  ⟨Kepler.LP.M05.T90828260962t0000.pin⟩

/-- `101810217124_t0000`（easy_12#121）
M-05 pin: payload module `Kepler.LP.M05.T101810217124t0000` (packed .dat bound certificate). -/
theorem lpT101810217124t0000 : LpTerminalCertifiedPinned "101810217124_t0000" :=
  ⟨Kepler.LP.M05.T101810217124t0000.pin⟩

/-- `133149685855_t0000`（easy_12#122）
M-05 pin: payload module `Kepler.LP.M05.T133149685855t0000` (packed .dat bound certificate). -/
theorem lpT133149685855t0000 : LpTerminalCertifiedPinned "133149685855_t0000" :=
  ⟨Kepler.LP.M05.T133149685855t0000.pin⟩

/-- `63055357457_t0000`（easy_12#123）
M-05 pin: payload module `Kepler.LP.M05.T63055357457t0000` (packed .dat bound certificate). -/
theorem lpT63055357457t0000 : LpTerminalCertifiedPinned "63055357457_t0000" :=
  ⟨Kepler.LP.M05.T63055357457t0000.pin⟩

/-- `39334054525_t0000`（easy_12#124）
M-05 pin: payload module `Kepler.LP.M05.T39334054525t0000` (packed .dat bound certificate). -/
theorem lpT39334054525t0000 : LpTerminalCertifiedPinned "39334054525_t0000" :=
  ⟨Kepler.LP.M05.T39334054525t0000.pin⟩

/-- `47346230942_t0000`（easy_12#125）
M-05 pin: payload module `Kepler.LP.M05.T47346230942t0000` (packed .dat bound certificate). -/
theorem lpT47346230942t0000 : LpTerminalCertifiedPinned "47346230942_t0000" :=
  ⟨Kepler.LP.M05.T47346230942t0000.pin⟩

/-- `85979866412_t0000`（easy_12#126）
M-05 pin: payload module `Kepler.LP.M05.T85979866412t0000` (packed .dat bound certificate). -/
theorem lpT85979866412t0000 : LpTerminalCertifiedPinned "85979866412_t0000" :=
  ⟨Kepler.LP.M05.T85979866412t0000.pin⟩

/-- `46717044530_t0000`（easy_12#127）
M-05 pin: payload module `Kepler.LP.M05.T46717044530t0000` (packed .dat bound certificate). -/
theorem lpT46717044530t0000 : LpTerminalCertifiedPinned "46717044530_t0000" :=
  ⟨Kepler.LP.M05.T46717044530t0000.pin⟩

/-- `114660742415_t0000`（easy_12#128）
M-05 pin: payload module `Kepler.LP.M05.T114660742415t0000` (packed .dat bound certificate). -/
theorem lpT114660742415t0000 : LpTerminalCertifiedPinned "114660742415_t0000" :=
  ⟨Kepler.LP.M05.T114660742415t0000.pin⟩

/-- `28416503852_t0000`（easy_12#129）
M-05 pin: payload module `Kepler.LP.M05.T28416503852t0000` (packed .dat bound certificate). -/
theorem lpT28416503852t0000 : LpTerminalCertifiedPinned "28416503852_t0000" :=
  ⟨Kepler.LP.M05.T28416503852t0000.pin⟩

/-- `130533254845_t0000`（easy_12#130）
M-05 pin: payload module `Kepler.LP.M05.T130533254845t0000` (packed .dat bound certificate). -/
theorem lpT130533254845t0000 : LpTerminalCertifiedPinned "130533254845_t0000" :=
  ⟨Kepler.LP.M05.T130533254845t0000.pin⟩

/-- `37545219656_t0000`（easy_12#131）
M-05 pin: payload module `Kepler.LP.M05.T37545219656t0000` (packed .dat bound certificate). -/
theorem lpT37545219656t0000 : LpTerminalCertifiedPinned "37545219656_t0000" :=
  ⟨Kepler.LP.M05.T37545219656t0000.pin⟩

/-- `52546675122_t0000`（easy_12#132）
M-05 pin: payload module `Kepler.LP.M05.T52546675122t0000` (packed .dat bound certificate). -/
theorem lpT52546675122t0000 : LpTerminalCertifiedPinned "52546675122_t0000" :=
  ⟨Kepler.LP.M05.T52546675122t0000.pin⟩

/-- `169010098325_t0000`（easy_12#133）
M-05 pin: payload module `Kepler.LP.M05.T169010098325t0000` (packed .dat bound certificate). -/
theorem lpT169010098325t0000 : LpTerminalCertifiedPinned "169010098325_t0000" :=
  ⟨Kepler.LP.M05.T169010098325t0000.pin⟩

/-- `38590513599_t0000`（easy_12#134）
M-05 pin: payload module `Kepler.LP.M05.T38590513599t0000` (packed .dat bound certificate). -/
theorem lpT38590513599t0000 : LpTerminalCertifiedPinned "38590513599_t0000" :=
  ⟨Kepler.LP.M05.T38590513599t0000.pin⟩

/-- `214576242935_t0000`（easy_12#135）
M-05 pin: payload module `Kepler.LP.M05.T214576242935t0000` (packed .dat bound certificate). -/
theorem lpT214576242935t0000 : LpTerminalCertifiedPinned "214576242935_t0000" :=
  ⟨Kepler.LP.M05.T214576242935t0000.pin⟩

/-- `179361179173_t0000`（easy_12#136）
M-05 pin: payload module `Kepler.LP.M05.T179361179173t0000` (packed .dat bound certificate). -/
theorem lpT179361179173t0000 : LpTerminalCertifiedPinned "179361179173_t0000" :=
  ⟨Kepler.LP.M05.T179361179173t0000.pin⟩

/-- `183855377838_t0000`（easy_12#137）
M-05 pin: payload module `Kepler.LP.M05.T183855377838t0000` (packed .dat bound certificate). -/
theorem lpT183855377838t0000 : LpTerminalCertifiedPinned "183855377838_t0000" :=
  ⟨Kepler.LP.M05.T183855377838t0000.pin⟩

/-- `158576348883_t0000`（easy_12#138）
M-05 pin: payload module `Kepler.LP.M05.T158576348883t0000` (packed .dat bound certificate). -/
theorem lpT158576348883t0000 : LpTerminalCertifiedPinned "158576348883_t0000" :=
  ⟨Kepler.LP.M05.T158576348883t0000.pin⟩

/-- `28034281220_t0000`（easy_12#139）
M-05 pin: payload module `Kepler.LP.M05.T28034281220t0000` (packed .dat bound certificate). -/
theorem lpT28034281220t0000 : LpTerminalCertifiedPinned "28034281220_t0000" :=
  ⟨Kepler.LP.M05.T28034281220t0000.pin⟩

/-- `48747152445_t0000`（easy_12#140）
M-05 pin: payload module `Kepler.LP.M05.T48747152445t0000` (packed .dat bound certificate). -/
theorem lpT48747152445t0000 : LpTerminalCertifiedPinned "48747152445_t0000" :=
  ⟨Kepler.LP.M05.T48747152445t0000.pin⟩

/-- `161897310340_t0000`（easy_12#141）
M-05 pin: payload module `Kepler.LP.M05.T161897310340t0000` (packed .dat bound certificate). -/
theorem lpT161897310340t0000 : LpTerminalCertifiedPinned "161897310340_t0000" :=
  ⟨Kepler.LP.M05.T161897310340t0000.pin⟩

/-- `247393265739_t0000`（easy_12#142）
M-05 pin: payload module `Kepler.LP.M05.T247393265739t0000` (packed .dat bound certificate). -/
theorem lpT247393265739t0000 : LpTerminalCertifiedPinned "247393265739_t0000" :=
  ⟨Kepler.LP.M05.T247393265739t0000.pin⟩

/-- `108739476597_t0000`（easy_12#143）
M-05 pin: payload module `Kepler.LP.M05.T108739476597t0000` (packed .dat bound certificate). -/
theorem lpT108739476597t0000 : LpTerminalCertifiedPinned "108739476597_t0000" :=
  ⟨Kepler.LP.M05.T108739476597t0000.pin⟩

/-- `239822230468_t0000`（easy_12#144）
M-05 pin: payload module `Kepler.LP.M05.T239822230468t0000` (packed .dat bound certificate). -/
theorem lpT239822230468t0000 : LpTerminalCertifiedPinned "239822230468_t0000" :=
  ⟨Kepler.LP.M05.T239822230468t0000.pin⟩

/-- `133227249307_t0000`（easy_12#145）
M-05 pin: payload module `Kepler.LP.M05.T133227249307t0000` (packed .dat bound certificate). -/
theorem lpT133227249307t0000 : LpTerminalCertifiedPinned "133227249307_t0000" :=
  ⟨Kepler.LP.M05.T133227249307t0000.pin⟩

/-- `131280170299_t0000`（easy_12#146）
M-05 pin: payload module `Kepler.LP.M05.T131280170299t0000` (packed .dat bound certificate). -/
theorem lpT131280170299t0000 : LpTerminalCertifiedPinned "131280170299_t0000" :=
  ⟨Kepler.LP.M05.T131280170299t0000.pin⟩

/-- `193400103316_t0000`（easy_12#147）
M-05 pin: payload module `Kepler.LP.M05.T193400103316t0000` (packed .dat bound certificate). -/
theorem lpT193400103316t0000 : LpTerminalCertifiedPinned "193400103316_t0000" :=
  ⟨Kepler.LP.M05.T193400103316t0000.pin⟩

theorem lpAllRoot08Pinned : AllLpTerminalCertifiedPinned lpRootIds08 := by
  intro id hid
  simp only [lpRootIds08, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT121167066683t0000
  rcases hid with rfl | hid
  · exact lpT19619628533t0000
  rcases hid with rfl | hid
  · exact lpT41901252173t0000
  rcases hid with rfl | hid
  · exact lpT66647795160t0000
  rcases hid with rfl | hid
  · exact lpT109524441447t0000
  rcases hid with rfl | hid
  · exact lpT249421725074t0000
  rcases hid with rfl | hid
  · exact lpT81865534133t0000
  rcases hid with rfl | hid
  · exact lpT24240114829t0000
  rcases hid with rfl | hid
  · exact lpT112509961085t0000
  rcases hid with rfl | hid
  · exact lpT238911078234t0000
  rcases hid with rfl | hid
  · exact lpT215709487471t0000
  rcases hid with rfl | hid
  · exact lpT235129139246t0000
  rcases hid with rfl | hid
  · exact lpT162868877209t0000
  rcases hid with rfl | hid
  · exact lpT83060930324t0000
  rcases hid with rfl | hid
  · exact lpT145331564932t0000
  rcases hid with rfl | hid
  · exact lpT22314017502t0000
  rcases hid with rfl | hid
  · exact lpT168755900746t0000
  rcases hid with rfl | hid
  · exact lpT85518556733t0000
  rcases hid with rfl | hid
  · exact lpT62533208584t0000
  rcases hid with rfl | hid
  · exact lpT219981448158t0000
  rcases hid with rfl | hid
  · exact lpT207460521639t0000
  rcases hid with rfl | hid
  · exact lpT165776184284t0000
  rcases hid with rfl | hid
  · exact lpT26918816962t0000
  rcases hid with rfl | hid
  · exact lpT106325761547t0000
  rcases hid with rfl | hid
  · exact lpT124094480930t0000
  rcases hid with rfl | hid
  · exact lpT232731079892t0000
  rcases hid with rfl | hid
  · exact lpT221932151527t0000
  rcases hid with rfl | hid
  · exact lpT186566179858t0000
  rcases hid with rfl | hid
  · exact lpT56814868230t0000
  rcases hid with rfl | hid
  · exact lpT23375935597t0000
  rcases hid with rfl | hid
  · exact lpT73618306932t0000
  rcases hid with rfl | hid
  · exact lpT175423315862t0000
  rcases hid with rfl | hid
  · exact lpT140687147007t0000
  rcases hid with rfl | hid
  · exact lpT134071141871t0000
  rcases hid with rfl | hid
  · exact lpT14005811171t0000
  rcases hid with rfl | hid
  · exact lpT32641992008t0000
  rcases hid with rfl | hid
  · exact lpT154102880975t0000
  rcases hid with rfl | hid
  · exact lpT245622777524t0000
  rcases hid with rfl | hid
  · exact lpT214015650373t0000
  rcases hid with rfl | hid
  · exact lpT180564075803t0000
  rcases hid with rfl | hid
  · exact lpT106896430546t0000
  rcases hid with rfl | hid
  · exact lpT9527136168t0000
  rcases hid with rfl | hid
  · exact lpT201921998259t0000
  rcases hid with rfl | hid
  · exact lpT159138128923t0000
  rcases hid with rfl | hid
  · exact lpT199103913056t0000
  rcases hid with rfl | hid
  · exact lpT171295802492t0000
  rcases hid with rfl | hid
  · exact lpT13332895927t0000
  rcases hid with rfl | hid
  · exact lpT168826455489t0000
  rcases hid with rfl | hid
  · exact lpT51146765088t0000
  rcases hid with rfl | hid
  · exact lpT167435275049t0000
  rcases hid with rfl | hid
  · exact lpT30827936362t0000
  rcases hid with rfl | hid
  · exact lpT20342949102t0000
  rcases hid with rfl | hid
  · exact lpT160290721200t0000
  rcases hid with rfl | hid
  · exact lpT85577394721t0000
  rcases hid with rfl | hid
  · exact lpT113538388722t0000
  rcases hid with rfl | hid
  · exact lpT11345299295t0000
  rcases hid with rfl | hid
  · exact lpT7283440488t0000
  rcases hid with rfl | hid
  · exact lpT131456561019t0000
  rcases hid with rfl | hid
  · exact lpT238491876578t0000
  rcases hid with rfl | hid
  · exact lpT44460800000t0000
  rcases hid with rfl | hid
  · exact lpT52201781225t0000
  rcases hid with rfl | hid
  · exact lpT18622620443t0000
  rcases hid with rfl | hid
  · exact lpT15755800174t0000
  rcases hid with rfl | hid
  · exact lpT143737866210t0000
  rcases hid with rfl | hid
  · exact lpT197640869375t0000
  rcases hid with rfl | hid
  · exact lpT120220840189t0000
  rcases hid with rfl | hid
  · exact lpT98446586073t0000
  rcases hid with rfl | hid
  · exact lpT137697252987t0000
  rcases hid with rfl | hid
  · exact lpT182304905349t0000
  rcases hid with rfl | hid
  · exact lpT37090642386t0000
  rcases hid with rfl | hid
  · exact lpT236385956720t0000
  rcases hid with rfl | hid
  · exact lpT93779901695t0000
  rcases hid with rfl | hid
  · exact lpT124964793572t0000
  rcases hid with rfl | hid
  · exact lpT206437571330t0000
  rcases hid with rfl | hid
  · exact lpT39876147358t0000
  rcases hid with rfl | hid
  · exact lpT111715157203t0000
  rcases hid with rfl | hid
  · exact lpT210466148689t0000
  rcases hid with rfl | hid
  · exact lpT242686188782t0000
  rcases hid with rfl | hid
  · exact lpT99934370892t0000
  rcases hid with rfl | hid
  · exact lpT22544035384t0000
  rcases hid with rfl | hid
  · exact lpT15441086990t0000
  rcases hid with rfl | hid
  · exact lpT21264699164t0000
  rcases hid with rfl | hid
  · exact lpT185288835265t0000
  rcases hid with rfl | hid
  · exact lpT81532378660t0000
  rcases hid with rfl | hid
  · exact lpT13442712168t0000
  rcases hid with rfl | hid
  · exact lpT9785874127t0000
  rcases hid with rfl | hid
  · exact lpT223046414874t0000
  rcases hid with rfl | hid
  · exact lpT65737175393t0000
  rcases hid with rfl | hid
  · exact lpT111713179812t0000
  rcases hid with rfl | hid
  · exact lpT232097936897t0000
  rcases hid with rfl | hid
  · exact lpT225679005437t0000
  rcases hid with rfl | hid
  · exact lpT29567660784t0000
  rcases hid with rfl | hid
  · exact lpT108965846179t0000
  rcases hid with rfl | hid
  · exact lpT55952207147t0000
  rcases hid with rfl | hid
  · exact lpT10132404226t0000
  rcases hid with rfl | hid
  · exact lpT121915924890t0000
  rcases hid with rfl | hid
  · exact lpT154038621244t0000
  rcases hid with rfl | hid
  · exact lpT143135393959t0000
  rcases hid with rfl | hid
  · exact lpT128256231448t0000
  rcases hid with rfl | hid
  · exact lpT181534058607t0000
  rcases hid with rfl | hid
  · exact lpT150168958400t0000
  rcases hid with rfl | hid
  · exact lpT214846389589t0000
  rcases hid with rfl | hid
  · exact lpT170548773789t0000
  rcases hid with rfl | hid
  · exact lpT155964391203t0000
  rcases hid with rfl | hid
  · exact lpT99239629824t0000
  rcases hid with rfl | hid
  · exact lpT91864022694t0000
  rcases hid with rfl | hid
  · exact lpT91043560103t0000
  rcases hid with rfl | hid
  · exact lpT242273490921t0000
  rcases hid with rfl | hid
  · exact lpT86350671383t0000
  rcases hid with rfl | hid
  · exact lpT181017636522t0000
  rcases hid with rfl | hid
  · exact lpT203092787983t0000
  rcases hid with rfl | hid
  · exact lpT116462509842t0000
  rcases hid with rfl | hid
  · exact lpT162715423723t0000
  rcases hid with rfl | hid
  · exact lpT215310542463t0000
  rcases hid with rfl | hid
  · exact lpT112885462068t0000
  rcases hid with rfl | hid
  · exact lpT181853499662t0000
  rcases hid with rfl | hid
  · exact lpT233493002052t0000
  rcases hid with rfl | hid
  · exact lpT129674900646t0000
  rcases hid with rfl | hid
  · exact lpT67564127094t0000
  rcases hid with rfl | hid
  · exact lpT224974549324t0000
  rcases hid with rfl | hid
  · exact lpT34421101376t0000
  rcases hid with rfl | hid
  · exact lpT203367002042t0000
  rcases hid with rfl | hid
  · exact lpT168543398738t0000
  rcases hid with rfl | hid
  · exact lpT249478194913t0000
  rcases hid with rfl | hid
  · exact lpT102881586969t0000
  rcases hid with rfl | hid
  · exact lpT72176745957t0000
  rcases hid with rfl | hid
  · exact lpT115435900249t0000
  rcases hid with rfl | hid
  · exact lpT247388797188t0000
  rcases hid with rfl | hid
  · exact lpT158366938217t0000
  rcases hid with rfl | hid
  · exact lpT70116895820t0000
  rcases hid with rfl | hid
  · exact lpT65433115556t0000
  rcases hid with rfl | hid
  · exact lpT212108617401t0000
  rcases hid with rfl | hid
  · exact lpT65824145593t0000
  rcases hid with rfl | hid
  · exact lpT127329283464t0000
  rcases hid with rfl | hid
  · exact lpT99482120798t0000
  rcases hid with rfl | hid
  · exact lpT170906535072t0000
  rcases hid with rfl | hid
  · exact lpT184099763841t0000
  rcases hid with rfl | hid
  · exact lpT213849216806t0000
  rcases hid with rfl | hid
  · exact lpT46504626623t0000
  rcases hid with rfl | hid
  · exact lpT12328461898t0000
  rcases hid with rfl | hid
  · exact lpT66194395979t0000
  rcases hid with rfl | hid
  · exact lpT59719033006t0000
  rcases hid with rfl | hid
  · exact lpT154633751115t0000
  rcases hid with rfl | hid
  · exact lpT172373510427t0000
  rcases hid with rfl | hid
  · exact lpT33200474568t0000
  rcases hid with rfl | hid
  · exact lpT208765175895t0000
  rcases hid with rfl | hid
  · exact lpT203287734603t0000
  rcases hid with rfl | hid
  · exact lpT125715160724t0000
  rcases hid with rfl | hid
  · exact lpT212445803636t0000
  rcases hid with rfl | hid
  · exact lpT93859135151t0000
  rcases hid with rfl | hid
  · exact lpT27738490125t0000
  rcases hid with rfl | hid
  · exact lpT133922721134t0000
  rcases hid with rfl | hid
  · exact lpT239603842182t0000
  rcases hid with rfl | hid
  · exact lpT109045251143t0000
  rcases hid with rfl | hid
  · exact lpT198735803151t0000
  rcases hid with rfl | hid
  · exact lpT80274106593t0000
  rcases hid with rfl | hid
  · exact lpT28041259983t0000
  rcases hid with rfl | hid
  · exact lpT148359617438t0000
  rcases hid with rfl | hid
  · exact lpT26807868909t0000
  rcases hid with rfl | hid
  · exact lpT1218286037t0000
  rcases hid with rfl | hid
  · exact lpT185379174114t0000
  rcases hid with rfl | hid
  · exact lpT231108686256t0000
  rcases hid with rfl | hid
  · exact lpT251967938546t0000
  rcases hid with rfl | hid
  · exact lpT143190015330t0000
  rcases hid with rfl | hid
  · exact lpT3527365249t0000
  rcases hid with rfl | hid
  · exact lpT218370371616t0000
  rcases hid with rfl | hid
  · exact lpT138312221728t0000
  rcases hid with rfl | hid
  · exact lpT96697884309t0000
  rcases hid with rfl | hid
  · exact lpT120198132381t0000
  rcases hid with rfl | hid
  · exact lpT74971559224t0000
  rcases hid with rfl | hid
  · exact lpT197482146385t0000
  rcases hid with rfl | hid
  · exact lpT140891678040t0000
  rcases hid with rfl | hid
  · exact lpT150952522021t0000
  rcases hid with rfl | hid
  · exact lpT175850003868t0000
  rcases hid with rfl | hid
  · exact lpT157809402309t0000
  rcases hid with rfl | hid
  · exact lpT58852648193t0000
  rcases hid with rfl | hid
  · exact lpT65747420429t0000
  rcases hid with rfl | hid
  · exact lpT67618886239t0000
  rcases hid with rfl | hid
  · exact lpT146294949870t0000
  rcases hid with rfl | hid
  · exact lpT198187058679t0000
  rcases hid with rfl | hid
  · exact lpT9598389712t0000
  rcases hid with rfl | hid
  · exact lpT231678459075t0000
  rcases hid with rfl | hid
  · exact lpT166414224269t0000
  rcases hid with rfl | hid
  · exact lpT168263228083t0000
  rcases hid with rfl | hid
  · exact lpT96864847442t0000
  rcases hid with rfl | hid
  · exact lpT241012288168t0000
  rcases hid with rfl | hid
  · exact lpT94397680943t0000
  rcases hid with rfl | hid
  · exact lpT10602090638t0000
  rcases hid with rfl | hid
  · exact lpT171382951410t0000
  rcases hid with rfl | hid
  · exact lpT218742099372t0000
  rcases hid with rfl | hid
  · exact lpT139031272816t0000
  rcases hid with rfl | hid
  · exact lpT65599371048t0000
  rcases hid with rfl | hid
  · exact lpT165441960851t0000
  rcases hid with rfl | hid
  · exact lpT189417586535t0000
  rcases hid with rfl | hid
  · exact lpT218715041874t0000
  rcases hid with rfl | hid
  · exact lpT51030204948t0000
  rcases hid with rfl | hid
  · exact lpT44358078674t0000
  rcases hid with rfl | hid
  · exact lpT232580556978t0000
  rcases hid with rfl | hid
  · exact lpT134808147552t0000
  rcases hid with rfl | hid
  · exact lpT10486198651t0000
  rcases hid with rfl | hid
  · exact lpT76337545583t0000
  rcases hid with rfl | hid
  · exact lpT232933476189t0000
  rcases hid with rfl | hid
  · exact lpT75616593600t0000
  rcases hid with rfl | hid
  · exact lpT221641787232t0000
  rcases hid with rfl | hid
  · exact lpT121573554286t0000
  rcases hid with rfl | hid
  · exact lpT157999428672t0000
  rcases hid with rfl | hid
  · exact lpT21707854732t0000
  rcases hid with rfl | hid
  · exact lpT112826515601t0000
  rcases hid with rfl | hid
  · exact lpT174650547243t0000
  rcases hid with rfl | hid
  · exact lpT45558880656t0000
  rcases hid with rfl | hid
  · exact lpT182059757334t0000
  rcases hid with rfl | hid
  · exact lpT67424352431t0000
  rcases hid with rfl | hid
  · exact lpT243177155415t0000
  rcases hid with rfl | hid
  · exact lpT7780532789t0000
  rcases hid with rfl | hid
  · exact lpT3461739865t0000
  rcases hid with rfl | hid
  · exact lpT180732211525t0000
  rcases hid with rfl | hid
  · exact lpT93279824818t0000
  rcases hid with rfl | hid
  · exact lpT2528592709t0000
  rcases hid with rfl | hid
  · exact lpT247106062030t0000
  rcases hid with rfl | hid
  · exact lpT56307156374t0000
  rcases hid with rfl | hid
  · exact lpT214631081167t0000
  rcases hid with rfl | hid
  · exact lpT210425716456t0000
  rcases hid with rfl | hid
  · exact lpT90828260962t0000
  rcases hid with rfl | hid
  · exact lpT101810217124t0000
  rcases hid with rfl | hid
  · exact lpT133149685855t0000
  rcases hid with rfl | hid
  · exact lpT63055357457t0000
  rcases hid with rfl | hid
  · exact lpT39334054525t0000
  rcases hid with rfl | hid
  · exact lpT47346230942t0000
  rcases hid with rfl | hid
  · exact lpT85979866412t0000
  rcases hid with rfl | hid
  · exact lpT46717044530t0000
  rcases hid with rfl | hid
  · exact lpT114660742415t0000
  rcases hid with rfl | hid
  · exact lpT28416503852t0000
  rcases hid with rfl | hid
  · exact lpT130533254845t0000
  rcases hid with rfl | hid
  · exact lpT37545219656t0000
  rcases hid with rfl | hid
  · exact lpT52546675122t0000
  rcases hid with rfl | hid
  · exact lpT169010098325t0000
  rcases hid with rfl | hid
  · exact lpT38590513599t0000
  rcases hid with rfl | hid
  · exact lpT214576242935t0000
  rcases hid with rfl | hid
  · exact lpT179361179173t0000
  rcases hid with rfl | hid
  · exact lpT183855377838t0000
  rcases hid with rfl | hid
  · exact lpT158576348883t0000
  rcases hid with rfl | hid
  · exact lpT28034281220t0000
  rcases hid with rfl | hid
  · exact lpT48747152445t0000
  rcases hid with rfl | hid
  · exact lpT161897310340t0000
  rcases hid with rfl | hid
  · exact lpT247393265739t0000
  rcases hid with rfl | hid
  · exact lpT108739476597t0000
  rcases hid with rfl | hid
  · exact lpT239822230468t0000
  rcases hid with rfl | hid
  · exact lpT133227249307t0000
  rcases hid with rfl | hid
  · exact lpT131280170299t0000
  rcases hid with rfl | hnil
  · exact lpT193400103316t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot08 : AllLpTerminalCertified lpRootIds08 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot08Pinned

end Kepler.Text.LP
