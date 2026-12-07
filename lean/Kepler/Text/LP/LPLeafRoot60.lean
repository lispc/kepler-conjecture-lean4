/-
  Kepler/Text/LP/LPLeafRoot60 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T116576383782t0000
import Kepler.LP.M05.T199283967329t0000
import Kepler.LP.M05.T65124317149t0000
import Kepler.LP.M05.T145811607081t0000
import Kepler.LP.M05.T28419206092t0000
import Kepler.LP.M05.T146622249279t0000
import Kepler.LP.M05.T29009105885t0000
import Kepler.LP.M05.T240622740879t0000
import Kepler.LP.M05.T200595769866t0000
import Kepler.LP.M05.T172163305286t0000
import Kepler.LP.M05.T8775421730t0000
import Kepler.LP.M05.T243706418135t0000
import Kepler.LP.M05.T72707759530t0000
import Kepler.LP.M05.T228739409069t0000
import Kepler.LP.M05.T51708197174t0000
import Kepler.LP.M05.T88639237158t0000
import Kepler.LP.M05.T113043203879t0000
import Kepler.LP.M05.T231944613653t0000
import Kepler.LP.M05.T98966694595t0000
import Kepler.LP.M05.T183938945683t0000
import Kepler.LP.M05.T174754410619t0000
import Kepler.LP.M05.T247225995694t0000
import Kepler.LP.M05.T92389680613t0000
import Kepler.LP.M05.T88940616946t0000
import Kepler.LP.M05.T6837788058t0000
import Kepler.LP.M05.T164209889755t0000
import Kepler.LP.M05.T90243891615t0000
import Kepler.LP.M05.T196234590395t0000
import Kepler.LP.M05.T170783110224t0000
import Kepler.LP.M05.T207759144032t0000
import Kepler.LP.M05.T202385890457t0000
import Kepler.LP.M05.T12738698244t0000
import Kepler.LP.M05.T177302817157t0000
import Kepler.LP.M05.T75867788633t0000
import Kepler.LP.M05.T99431402807t0000
import Kepler.LP.M05.T156386529548t0000
import Kepler.LP.M05.T210741075940t0000
import Kepler.LP.M05.T222757065794t0000
import Kepler.LP.M05.T150645676902t0000
import Kepler.LP.M05.T148675260376t0000
import Kepler.LP.M05.T236749284608t0000
import Kepler.LP.M05.T195114047822t0000
import Kepler.LP.M05.T76679078486t0000
import Kepler.LP.M05.T85481075005t0000
import Kepler.LP.M05.T144235827311t0000
import Kepler.LP.M05.T64054923314t0000
import Kepler.LP.M05.T177486441407t0000
import Kepler.LP.M05.T168888497284t0000
import Kepler.LP.M05.T66307190582t0000
import Kepler.LP.M05.T25181082919t0000
import Kepler.LP.M05.T34535910599t0000
import Kepler.LP.M05.T90197128452t0000
import Kepler.LP.M05.T137979717878t0000
import Kepler.LP.M05.T188057045334t0000
import Kepler.LP.M05.T48361881199t0000
import Kepler.LP.M05.T212960227547t0000
import Kepler.LP.M05.T244879452405t0000
import Kepler.LP.M05.T99483498782t0000
import Kepler.LP.M05.T202619542119t0000
import Kepler.LP.M05.T129156769793t0000
import Kepler.LP.M05.T212592805741t0000
import Kepler.LP.M05.T119681073739t0000
import Kepler.LP.M05.T150173597295t0000
import Kepler.LP.M05.T16670271054t0000
import Kepler.LP.M05.T51191341868t0000
import Kepler.LP.M05.T188521117811t0000
import Kepler.LP.M05.T104157517589t0000
import Kepler.LP.M05.T65768390617t0000
import Kepler.LP.M05.T242601293604t0000
import Kepler.LP.M05.T88703447696t0000
import Kepler.LP.M05.T214792257651t0000
import Kepler.LP.M05.T198903373761t0000
import Kepler.LP.M05.T78435110665t0000
import Kepler.LP.M05.T58360714894t0000
import Kepler.LP.M05.T146836476772t0000
import Kepler.LP.M05.T8054795688t0000
import Kepler.LP.M05.T126587069236t0000
import Kepler.LP.M05.T118472577861t0000
import Kepler.LP.M05.T22995839393t0000
import Kepler.LP.M05.T13873304273t0000
import Kepler.LP.M05.T209198319088t0000
import Kepler.LP.M05.T248661965403t0000
import Kepler.LP.M05.T240702248078t0000
import Kepler.LP.M05.T144518377943t0000
import Kepler.LP.M05.T138155013194t0000
import Kepler.LP.M05.T165120873417t0000
import Kepler.LP.M05.T125197048375t0000
import Kepler.LP.M05.T110961808327t0000
import Kepler.LP.M05.T218749736984t0000
import Kepler.LP.M05.T145721284956t0000
import Kepler.LP.M05.T23261875540t0000
import Kepler.LP.M05.T196144419024t0000
import Kepler.LP.M05.T88454658049t0000
import Kepler.LP.M05.T67314416696t0000
import Kepler.LP.M05.T28690520288t0000
import Kepler.LP.M05.T58199189176t0000
import Kepler.LP.M05.T37783848885t0000
import Kepler.LP.M05.T30622660050t0000
import Kepler.LP.M05.T117477879059t0000
import Kepler.LP.M05.T210585997290t0000
import Kepler.LP.M05.T194133779524t0000
import Kepler.LP.M05.T37015039909t0000
import Kepler.LP.M05.T156533807299t0000
import Kepler.LP.M05.T9827476536t0000
import Kepler.LP.M05.T167165093622t0000
import Kepler.LP.M05.T32261623806t0000
import Kepler.LP.M05.T87325314514t0000
import Kepler.LP.M05.T45651889068t0000
import Kepler.LP.M05.T142237730693t0000
import Kepler.LP.M05.T164433748386t0000
import Kepler.LP.M05.T151583169584t0000
import Kepler.LP.M05.T218517984974t0000
import Kepler.LP.M05.T173152634646t0000
import Kepler.LP.M05.T183965350641t0000
import Kepler.LP.M05.T48468260326t0000
import Kepler.LP.M05.T70973274211t0000
import Kepler.LP.M05.T225274181108t0000
import Kepler.LP.M05.T93911903084t0000
import Kepler.LP.M05.T237245943006t0000
import Kepler.LP.M05.T12796253796t0000
import Kepler.LP.M05.T217315764152t0000
import Kepler.LP.M05.T66624975577t0000
import Kepler.LP.M05.T118878390604t0000
import Kepler.LP.M05.T140495683650t0000
import Kepler.LP.M05.T213445926777t0000
import Kepler.LP.M05.T27746858231t0000
import Kepler.LP.M05.T222391747433t0000
import Kepler.LP.M05.T113520798201t0000
import Kepler.LP.M05.T190171930955t0000
import Kepler.LP.M05.T164696162452t0000
import Kepler.LP.M05.T33465480939t0000
import Kepler.LP.M05.T232004476999t0000
import Kepler.LP.M05.T248947587951t0000
import Kepler.LP.M05.T173824666954t0000
import Kepler.LP.M05.T194754831821t0000
import Kepler.LP.M05.T4280244602t0000
import Kepler.LP.M05.T73992553402t0000
import Kepler.LP.M05.T242234448144t0000
import Kepler.LP.M05.T168919098870t0000
import Kepler.LP.M05.T110498508218t0000
import Kepler.LP.M05.T50848771940t0000
import Kepler.LP.M05.T109483273225t0000
import Kepler.LP.M05.T30672107566t0000
import Kepler.LP.M05.T141469120296t0000
import Kepler.LP.M05.T149632332395t0000
import Kepler.LP.M05.T83941299916t0000
import Kepler.LP.M05.T40303362350t0000
import Kepler.LP.M05.T134089348637t0000
import Kepler.LP.M05.T102861195412t0000
import Kepler.LP.M05.T238093464395t0000
import Kepler.LP.M05.T125504835623t0000
import Kepler.LP.M05.T136799360462t0000
import Kepler.LP.M05.T212449543509t0000
import Kepler.LP.M05.T56634533059t0000
import Kepler.LP.M05.T205822810924t0000
import Kepler.LP.M05.T3899541991t0000
import Kepler.LP.M05.T241734008242t0000
import Kepler.LP.M05.T93244525999t0000
import Kepler.LP.M05.T100485347241t0000
import Kepler.LP.M05.T245415179301t0000
import Kepler.LP.M05.T181228464340t0000
import Kepler.LP.M05.T107897735053t0000
import Kepler.LP.M05.T214947840916t0000
import Kepler.LP.M05.T243861263731t0000
import Kepler.LP.M05.T163501927916t0000
import Kepler.LP.M05.T16329266379t0000
import Kepler.LP.M05.T117726625416t0000
import Kepler.LP.M05.T219238918816t0000
import Kepler.LP.M05.T80818154594t0000
import Kepler.LP.M05.T163701005895t0000
import Kepler.LP.M05.T245817032986t0000
import Kepler.LP.M05.T35353114477t0000
import Kepler.LP.M05.T64579143539t0000
import Kepler.LP.M05.T124789027108t0000
import Kepler.LP.M05.T172630012274t0000
import Kepler.LP.M05.T59090255142t0000
import Kepler.LP.M05.T153532904200t0000
import Kepler.LP.M05.T16714689758t0000
import Kepler.LP.M05.T115269121574t0000
import Kepler.LP.M05.T35422075375t0000
import Kepler.LP.M05.T139437089955t0000
import Kepler.LP.M05.T69825202279t0000
import Kepler.LP.M05.T39514956625t0000
import Kepler.LP.M05.T97504643064t0000
import Kepler.LP.M05.T172355827t0000
import Kepler.LP.M05.T143300512393t0000
import Kepler.LP.M05.T73524064978t0000
import Kepler.LP.M05.T157967238326t0000
import Kepler.LP.M05.T42321977439t0000
import Kepler.LP.M05.T26310612828t0000
import Kepler.LP.M05.T226222629149t0000
import Kepler.LP.M05.T135976959272t0000
import Kepler.LP.M05.T5852706227t0000
import Kepler.LP.M05.T239135781833t0000
import Kepler.LP.M05.T201287529108t0000
import Kepler.LP.M05.T243361224803t0000
import Kepler.LP.M05.T236944072554t0000
import Kepler.LP.M05.T54915852311t0000
import Kepler.LP.M05.T201957936977t0000
import Kepler.LP.M05.T107392053641t0000
import Kepler.LP.M05.T81586802793t0000
import Kepler.LP.M05.T97817390914t0000
import Kepler.LP.M05.T81562416513t0000
import Kepler.LP.M05.T178823878300t0000
import Kepler.LP.M05.T150790238645t0000
import Kepler.LP.M05.T231868092493t0000
import Kepler.LP.M05.T211138960709t0000
import Kepler.LP.M05.T157074130405t0000
import Kepler.LP.M05.T146151144942t0000
import Kepler.LP.M05.T158555415810t0000
import Kepler.LP.M05.T160055344399t0000
import Kepler.LP.M05.T232487303146t0000
import Kepler.LP.M05.T11340377992t0000
import Kepler.LP.M05.T133056931908t0000
import Kepler.LP.M05.T167374378693t0000
import Kepler.LP.M05.T95301500263t0000
import Kepler.LP.M05.T46697471099t0000
import Kepler.LP.M05.T225552696590t0000
import Kepler.LP.M05.T171116413036t0000
import Kepler.LP.M05.T230577343093t0000
import Kepler.LP.M05.T243540922289t0000
import Kepler.LP.M05.T127431969849t0000
import Kepler.LP.M05.T2777463387t0000
import Kepler.LP.M05.T54356924596t0000
import Kepler.LP.M05.T99642670152t0000
import Kepler.LP.M05.T30314995508t0000
import Kepler.LP.M05.T85883055107t0000
import Kepler.LP.M05.T180654947387t0000
import Kepler.LP.M05.T138886801540t0000
import Kepler.LP.M05.T200687361476t0000
import Kepler.LP.M05.T99556884828t0000
import Kepler.LP.M05.T96527532864t0000
import Kepler.LP.M05.T124389853753t0000
import Kepler.LP.M05.T139720369696t0000
import Kepler.LP.M05.T65651661257t0000
import Kepler.LP.M05.T141340430976t0000
import Kepler.LP.M05.T115712674186t0000
import Kepler.LP.M05.T71719309250t0000
import Kepler.LP.M05.T140106492067t0000
import Kepler.LP.M05.T16237621155t0000
import Kepler.LP.M05.T229094974350t0000
import Kepler.LP.M05.T109565496705t0000
import Kepler.LP.M05.T69894700623t0000
import Kepler.LP.M05.T131245662162t0000
import Kepler.LP.M05.T8054087597t0000
import Kepler.LP.M05.T245269771730t0000
import Kepler.LP.M05.T204095129380t0000
import Kepler.LP.M05.T113773301806t0000
import Kepler.LP.M05.T143687197466t0000
import Kepler.LP.M05.T226628036249t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `116576383782_t0000`（easy_5#112）
M-05 pin: payload module `Kepler.LP.M05.T116576383782t0000` (packed .dat bound certificate). -/
theorem lpT116576383782t0000 : LpTerminalCertifiedPinned "116576383782_t0000" :=
  ⟨Kepler.LP.M05.T116576383782t0000.pin⟩

/-- `199283967329_t0000`（easy_5#113）
M-05 pin: payload module `Kepler.LP.M05.T199283967329t0000` (packed .dat bound certificate). -/
theorem lpT199283967329t0000 : LpTerminalCertifiedPinned "199283967329_t0000" :=
  ⟨Kepler.LP.M05.T199283967329t0000.pin⟩

/-- `65124317149_t0000`（easy_5#114）
M-05 pin: payload module `Kepler.LP.M05.T65124317149t0000` (packed .dat bound certificate). -/
theorem lpT65124317149t0000 : LpTerminalCertifiedPinned "65124317149_t0000" :=
  ⟨Kepler.LP.M05.T65124317149t0000.pin⟩

/-- `145811607081_t0000`（easy_5#115）
M-05 pin: payload module `Kepler.LP.M05.T145811607081t0000` (packed .dat bound certificate). -/
theorem lpT145811607081t0000 : LpTerminalCertifiedPinned "145811607081_t0000" :=
  ⟨Kepler.LP.M05.T145811607081t0000.pin⟩

/-- `28419206092_t0000`（easy_5#116）
M-05 pin: payload module `Kepler.LP.M05.T28419206092t0000` (packed .dat bound certificate). -/
theorem lpT28419206092t0000 : LpTerminalCertifiedPinned "28419206092_t0000" :=
  ⟨Kepler.LP.M05.T28419206092t0000.pin⟩

/-- `146622249279_t0000`（easy_5#117）
M-05 pin: payload module `Kepler.LP.M05.T146622249279t0000` (packed .dat bound certificate). -/
theorem lpT146622249279t0000 : LpTerminalCertifiedPinned "146622249279_t0000" :=
  ⟨Kepler.LP.M05.T146622249279t0000.pin⟩

/-- `29009105885_t0000`（easy_5#118）
M-05 pin: payload module `Kepler.LP.M05.T29009105885t0000` (packed .dat bound certificate). -/
theorem lpT29009105885t0000 : LpTerminalCertifiedPinned "29009105885_t0000" :=
  ⟨Kepler.LP.M05.T29009105885t0000.pin⟩

/-- `240622740879_t0000`（easy_5#119）
M-05 pin: payload module `Kepler.LP.M05.T240622740879t0000` (packed .dat bound certificate). -/
theorem lpT240622740879t0000 : LpTerminalCertifiedPinned "240622740879_t0000" :=
  ⟨Kepler.LP.M05.T240622740879t0000.pin⟩

/-- `200595769866_t0000`（easy_5#120）
M-05 pin: payload module `Kepler.LP.M05.T200595769866t0000` (packed .dat bound certificate). -/
theorem lpT200595769866t0000 : LpTerminalCertifiedPinned "200595769866_t0000" :=
  ⟨Kepler.LP.M05.T200595769866t0000.pin⟩

/-- `172163305286_t0000`（easy_5#121）
M-05 pin: payload module `Kepler.LP.M05.T172163305286t0000` (packed .dat bound certificate). -/
theorem lpT172163305286t0000 : LpTerminalCertifiedPinned "172163305286_t0000" :=
  ⟨Kepler.LP.M05.T172163305286t0000.pin⟩

/-- `8775421730_t0000`（easy_5#122）
M-05 pin: payload module `Kepler.LP.M05.T8775421730t0000` (packed .dat bound certificate). -/
theorem lpT8775421730t0000 : LpTerminalCertifiedPinned "8775421730_t0000" :=
  ⟨Kepler.LP.M05.T8775421730t0000.pin⟩

/-- `243706418135_t0000`（easy_5#123）
M-05 pin: payload module `Kepler.LP.M05.T243706418135t0000` (packed .dat bound certificate). -/
theorem lpT243706418135t0000 : LpTerminalCertifiedPinned "243706418135_t0000" :=
  ⟨Kepler.LP.M05.T243706418135t0000.pin⟩

/-- `72707759530_t0000`（easy_5#124）
M-05 pin: payload module `Kepler.LP.M05.T72707759530t0000` (packed .dat bound certificate). -/
theorem lpT72707759530t0000 : LpTerminalCertifiedPinned "72707759530_t0000" :=
  ⟨Kepler.LP.M05.T72707759530t0000.pin⟩

/-- `228739409069_t0000`（easy_5#125）
M-05 pin: payload module `Kepler.LP.M05.T228739409069t0000` (packed .dat bound certificate). -/
theorem lpT228739409069t0000 : LpTerminalCertifiedPinned "228739409069_t0000" :=
  ⟨Kepler.LP.M05.T228739409069t0000.pin⟩

/-- `51708197174_t0000`（easy_5#127）
M-05 pin: payload module `Kepler.LP.M05.T51708197174t0000` (packed .dat bound certificate). -/
theorem lpT51708197174t0000 : LpTerminalCertifiedPinned "51708197174_t0000" :=
  ⟨Kepler.LP.M05.T51708197174t0000.pin⟩

/-- `88639237158_t0000`（easy_5#128）
M-05 pin: payload module `Kepler.LP.M05.T88639237158t0000` (packed .dat bound certificate). -/
theorem lpT88639237158t0000 : LpTerminalCertifiedPinned "88639237158_t0000" :=
  ⟨Kepler.LP.M05.T88639237158t0000.pin⟩

/-- `113043203879_t0000`（easy_5#129）
M-05 pin: payload module `Kepler.LP.M05.T113043203879t0000` (packed .dat bound certificate). -/
theorem lpT113043203879t0000 : LpTerminalCertifiedPinned "113043203879_t0000" :=
  ⟨Kepler.LP.M05.T113043203879t0000.pin⟩

/-- `231944613653_t0000`（easy_5#130）
M-05 pin: payload module `Kepler.LP.M05.T231944613653t0000` (packed .dat bound certificate). -/
theorem lpT231944613653t0000 : LpTerminalCertifiedPinned "231944613653_t0000" :=
  ⟨Kepler.LP.M05.T231944613653t0000.pin⟩

/-- `98966694595_t0000`（easy_5#131）
M-05 pin: payload module `Kepler.LP.M05.T98966694595t0000` (packed .dat bound certificate). -/
theorem lpT98966694595t0000 : LpTerminalCertifiedPinned "98966694595_t0000" :=
  ⟨Kepler.LP.M05.T98966694595t0000.pin⟩

/-- `183938945683_t0000`（easy_5#132）
M-05 pin: payload module `Kepler.LP.M05.T183938945683t0000` (packed .dat bound certificate). -/
theorem lpT183938945683t0000 : LpTerminalCertifiedPinned "183938945683_t0000" :=
  ⟨Kepler.LP.M05.T183938945683t0000.pin⟩

/-- `174754410619_t0000`（easy_5#133）
M-05 pin: payload module `Kepler.LP.M05.T174754410619t0000` (packed .dat bound certificate). -/
theorem lpT174754410619t0000 : LpTerminalCertifiedPinned "174754410619_t0000" :=
  ⟨Kepler.LP.M05.T174754410619t0000.pin⟩

/-- `247225995694_t0000`（easy_5#134）
M-05 pin: payload module `Kepler.LP.M05.T247225995694t0000` (packed .dat bound certificate). -/
theorem lpT247225995694t0000 : LpTerminalCertifiedPinned "247225995694_t0000" :=
  ⟨Kepler.LP.M05.T247225995694t0000.pin⟩

/-- `92389680613_t0000`（easy_5#135）
M-05 pin: payload module `Kepler.LP.M05.T92389680613t0000` (packed .dat bound certificate). -/
theorem lpT92389680613t0000 : LpTerminalCertifiedPinned "92389680613_t0000" :=
  ⟨Kepler.LP.M05.T92389680613t0000.pin⟩

/-- `88940616946_t0000`（easy_5#136）
M-05 pin: payload module `Kepler.LP.M05.T88940616946t0000` (packed .dat bound certificate). -/
theorem lpT88940616946t0000 : LpTerminalCertifiedPinned "88940616946_t0000" :=
  ⟨Kepler.LP.M05.T88940616946t0000.pin⟩

/-- `6837788058_t0000`（easy_5#138）
M-05 pin: payload module `Kepler.LP.M05.T6837788058t0000` (packed .dat bound certificate). -/
theorem lpT6837788058t0000 : LpTerminalCertifiedPinned "6837788058_t0000" :=
  ⟨Kepler.LP.M05.T6837788058t0000.pin⟩

/-- `164209889755_t0000`（easy_5#139）
M-05 pin: payload module `Kepler.LP.M05.T164209889755t0000` (packed .dat bound certificate). -/
theorem lpT164209889755t0000 : LpTerminalCertifiedPinned "164209889755_t0000" :=
  ⟨Kepler.LP.M05.T164209889755t0000.pin⟩

/-- `90243891615_t0000`（easy_5#140）
M-05 pin: payload module `Kepler.LP.M05.T90243891615t0000` (packed .dat bound certificate). -/
theorem lpT90243891615t0000 : LpTerminalCertifiedPinned "90243891615_t0000" :=
  ⟨Kepler.LP.M05.T90243891615t0000.pin⟩

/-- `196234590395_t0000`（easy_5#141）
M-05 pin: payload module `Kepler.LP.M05.T196234590395t0000` (packed .dat bound certificate). -/
theorem lpT196234590395t0000 : LpTerminalCertifiedPinned "196234590395_t0000" :=
  ⟨Kepler.LP.M05.T196234590395t0000.pin⟩

/-- `170783110224_t0000`（easy_5#142）
M-05 pin: payload module `Kepler.LP.M05.T170783110224t0000` (packed .dat bound certificate). -/
theorem lpT170783110224t0000 : LpTerminalCertifiedPinned "170783110224_t0000" :=
  ⟨Kepler.LP.M05.T170783110224t0000.pin⟩

/-- `207759144032_t0000`（easy_5#143）
M-05 pin: payload module `Kepler.LP.M05.T207759144032t0000` (packed .dat bound certificate). -/
theorem lpT207759144032t0000 : LpTerminalCertifiedPinned "207759144032_t0000" :=
  ⟨Kepler.LP.M05.T207759144032t0000.pin⟩

/-- `202385890457_t0000`（easy_5#144）
M-05 pin: payload module `Kepler.LP.M05.T202385890457t0000` (packed .dat bound certificate). -/
theorem lpT202385890457t0000 : LpTerminalCertifiedPinned "202385890457_t0000" :=
  ⟨Kepler.LP.M05.T202385890457t0000.pin⟩

/-- `12738698244_t0000`（easy_5#145）
M-05 pin: payload module `Kepler.LP.M05.T12738698244t0000` (packed .dat bound certificate). -/
theorem lpT12738698244t0000 : LpTerminalCertifiedPinned "12738698244_t0000" :=
  ⟨Kepler.LP.M05.T12738698244t0000.pin⟩

/-- `177302817157_t0000`（easy_5#146）
M-05 pin: payload module `Kepler.LP.M05.T177302817157t0000` (packed .dat bound certificate). -/
theorem lpT177302817157t0000 : LpTerminalCertifiedPinned "177302817157_t0000" :=
  ⟨Kepler.LP.M05.T177302817157t0000.pin⟩

/-- `75867788633_t0000`（easy_5#147）
M-05 pin: payload module `Kepler.LP.M05.T75867788633t0000` (packed .dat bound certificate). -/
theorem lpT75867788633t0000 : LpTerminalCertifiedPinned "75867788633_t0000" :=
  ⟨Kepler.LP.M05.T75867788633t0000.pin⟩

/-- `99431402807_t0000`（easy_5#148）
M-05 pin: payload module `Kepler.LP.M05.T99431402807t0000` (packed .dat bound certificate). -/
theorem lpT99431402807t0000 : LpTerminalCertifiedPinned "99431402807_t0000" :=
  ⟨Kepler.LP.M05.T99431402807t0000.pin⟩

/-- `156386529548_t0000`（easy_5#149）
M-05 pin: payload module `Kepler.LP.M05.T156386529548t0000` (packed .dat bound certificate). -/
theorem lpT156386529548t0000 : LpTerminalCertifiedPinned "156386529548_t0000" :=
  ⟨Kepler.LP.M05.T156386529548t0000.pin⟩

/-- `210741075940_t0000`（easy_5#150）
M-05 pin: payload module `Kepler.LP.M05.T210741075940t0000` (packed .dat bound certificate). -/
theorem lpT210741075940t0000 : LpTerminalCertifiedPinned "210741075940_t0000" :=
  ⟨Kepler.LP.M05.T210741075940t0000.pin⟩

/-- `222757065794_t0000`（easy_5#151）
M-05 pin: payload module `Kepler.LP.M05.T222757065794t0000` (packed .dat bound certificate). -/
theorem lpT222757065794t0000 : LpTerminalCertifiedPinned "222757065794_t0000" :=
  ⟨Kepler.LP.M05.T222757065794t0000.pin⟩

/-- `150645676902_t0000`（easy_5#152）
M-05 pin: payload module `Kepler.LP.M05.T150645676902t0000` (packed .dat bound certificate). -/
theorem lpT150645676902t0000 : LpTerminalCertifiedPinned "150645676902_t0000" :=
  ⟨Kepler.LP.M05.T150645676902t0000.pin⟩

/-- `148675260376_t0000`（easy_5#153）
M-05 pin: payload module `Kepler.LP.M05.T148675260376t0000` (packed .dat bound certificate). -/
theorem lpT148675260376t0000 : LpTerminalCertifiedPinned "148675260376_t0000" :=
  ⟨Kepler.LP.M05.T148675260376t0000.pin⟩

/-- `236749284608_t0000`（easy_5#154）
M-05 pin: payload module `Kepler.LP.M05.T236749284608t0000` (packed .dat bound certificate). -/
theorem lpT236749284608t0000 : LpTerminalCertifiedPinned "236749284608_t0000" :=
  ⟨Kepler.LP.M05.T236749284608t0000.pin⟩

/-- `195114047822_t0000`（easy_5#155）
M-05 pin: payload module `Kepler.LP.M05.T195114047822t0000` (packed .dat bound certificate). -/
theorem lpT195114047822t0000 : LpTerminalCertifiedPinned "195114047822_t0000" :=
  ⟨Kepler.LP.M05.T195114047822t0000.pin⟩

/-- `76679078486_t0000`（easy_5#156）
M-05 pin: payload module `Kepler.LP.M05.T76679078486t0000` (packed .dat bound certificate). -/
theorem lpT76679078486t0000 : LpTerminalCertifiedPinned "76679078486_t0000" :=
  ⟨Kepler.LP.M05.T76679078486t0000.pin⟩

/-- `85481075005_t0000`（easy_5#157）
M-05 pin: payload module `Kepler.LP.M05.T85481075005t0000` (packed .dat bound certificate). -/
theorem lpT85481075005t0000 : LpTerminalCertifiedPinned "85481075005_t0000" :=
  ⟨Kepler.LP.M05.T85481075005t0000.pin⟩

/-- `144235827311_t0000`（easy_5#158）
M-05 pin: payload module `Kepler.LP.M05.T144235827311t0000` (packed .dat bound certificate). -/
theorem lpT144235827311t0000 : LpTerminalCertifiedPinned "144235827311_t0000" :=
  ⟨Kepler.LP.M05.T144235827311t0000.pin⟩

/-- `64054923314_t0000`（easy_5#159）
M-05 pin: payload module `Kepler.LP.M05.T64054923314t0000` (packed .dat bound certificate). -/
theorem lpT64054923314t0000 : LpTerminalCertifiedPinned "64054923314_t0000" :=
  ⟨Kepler.LP.M05.T64054923314t0000.pin⟩

/-- `177486441407_t0000`（easy_5#160）
M-05 pin: payload module `Kepler.LP.M05.T177486441407t0000` (packed .dat bound certificate). -/
theorem lpT177486441407t0000 : LpTerminalCertifiedPinned "177486441407_t0000" :=
  ⟨Kepler.LP.M05.T177486441407t0000.pin⟩

/-- `168888497284_t0000`（easy_5#161）
M-05 pin: payload module `Kepler.LP.M05.T168888497284t0000` (packed .dat bound certificate). -/
theorem lpT168888497284t0000 : LpTerminalCertifiedPinned "168888497284_t0000" :=
  ⟨Kepler.LP.M05.T168888497284t0000.pin⟩

/-- `66307190582_t0000`（easy_5#162）
M-05 pin: payload module `Kepler.LP.M05.T66307190582t0000` (packed .dat bound certificate). -/
theorem lpT66307190582t0000 : LpTerminalCertifiedPinned "66307190582_t0000" :=
  ⟨Kepler.LP.M05.T66307190582t0000.pin⟩

/-- `25181082919_t0000`（easy_5#163）
M-05 pin: payload module `Kepler.LP.M05.T25181082919t0000` (packed .dat bound certificate). -/
theorem lpT25181082919t0000 : LpTerminalCertifiedPinned "25181082919_t0000" :=
  ⟨Kepler.LP.M05.T25181082919t0000.pin⟩

/-- `34535910599_t0000`（easy_5#164）
M-05 pin: payload module `Kepler.LP.M05.T34535910599t0000` (packed .dat bound certificate). -/
theorem lpT34535910599t0000 : LpTerminalCertifiedPinned "34535910599_t0000" :=
  ⟨Kepler.LP.M05.T34535910599t0000.pin⟩

/-- `90197128452_t0000`（easy_5#165）
M-05 pin: payload module `Kepler.LP.M05.T90197128452t0000` (packed .dat bound certificate). -/
theorem lpT90197128452t0000 : LpTerminalCertifiedPinned "90197128452_t0000" :=
  ⟨Kepler.LP.M05.T90197128452t0000.pin⟩

/-- `137979717878_t0000`（easy_5#166）
M-05 pin: payload module `Kepler.LP.M05.T137979717878t0000` (packed .dat bound certificate). -/
theorem lpT137979717878t0000 : LpTerminalCertifiedPinned "137979717878_t0000" :=
  ⟨Kepler.LP.M05.T137979717878t0000.pin⟩

/-- `188057045334_t0000`（easy_5#167）
M-05 pin: payload module `Kepler.LP.M05.T188057045334t0000` (packed .dat bound certificate). -/
theorem lpT188057045334t0000 : LpTerminalCertifiedPinned "188057045334_t0000" :=
  ⟨Kepler.LP.M05.T188057045334t0000.pin⟩

/-- `48361881199_t0000`（easy_5#168）
M-05 pin: payload module `Kepler.LP.M05.T48361881199t0000` (packed .dat bound certificate). -/
theorem lpT48361881199t0000 : LpTerminalCertifiedPinned "48361881199_t0000" :=
  ⟨Kepler.LP.M05.T48361881199t0000.pin⟩

/-- `212960227547_t0000`（easy_5#169）
M-05 pin: payload module `Kepler.LP.M05.T212960227547t0000` (packed .dat bound certificate). -/
theorem lpT212960227547t0000 : LpTerminalCertifiedPinned "212960227547_t0000" :=
  ⟨Kepler.LP.M05.T212960227547t0000.pin⟩

/-- `244879452405_t0000`（easy_5#170）
M-05 pin: payload module `Kepler.LP.M05.T244879452405t0000` (packed .dat bound certificate). -/
theorem lpT244879452405t0000 : LpTerminalCertifiedPinned "244879452405_t0000" :=
  ⟨Kepler.LP.M05.T244879452405t0000.pin⟩

/-- `99483498782_t0000`（easy_5#171）
M-05 pin: payload module `Kepler.LP.M05.T99483498782t0000` (packed .dat bound certificate). -/
theorem lpT99483498782t0000 : LpTerminalCertifiedPinned "99483498782_t0000" :=
  ⟨Kepler.LP.M05.T99483498782t0000.pin⟩

/-- `202619542119_t0000`（easy_5#172）
M-05 pin: payload module `Kepler.LP.M05.T202619542119t0000` (packed .dat bound certificate). -/
theorem lpT202619542119t0000 : LpTerminalCertifiedPinned "202619542119_t0000" :=
  ⟨Kepler.LP.M05.T202619542119t0000.pin⟩

/-- `129156769793_t0000`（easy_5#173）
M-05 pin: payload module `Kepler.LP.M05.T129156769793t0000` (packed .dat bound certificate). -/
theorem lpT129156769793t0000 : LpTerminalCertifiedPinned "129156769793_t0000" :=
  ⟨Kepler.LP.M05.T129156769793t0000.pin⟩

/-- `212592805741_t0000`（easy_5#174）
M-05 pin: payload module `Kepler.LP.M05.T212592805741t0000` (packed .dat bound certificate). -/
theorem lpT212592805741t0000 : LpTerminalCertifiedPinned "212592805741_t0000" :=
  ⟨Kepler.LP.M05.T212592805741t0000.pin⟩

/-- `119681073739_t0000`（easy_5#175）
M-05 pin: payload module `Kepler.LP.M05.T119681073739t0000` (packed .dat bound certificate). -/
theorem lpT119681073739t0000 : LpTerminalCertifiedPinned "119681073739_t0000" :=
  ⟨Kepler.LP.M05.T119681073739t0000.pin⟩

/-- `150173597295_t0000`（easy_5#176）
M-05 pin: payload module `Kepler.LP.M05.T150173597295t0000` (packed .dat bound certificate). -/
theorem lpT150173597295t0000 : LpTerminalCertifiedPinned "150173597295_t0000" :=
  ⟨Kepler.LP.M05.T150173597295t0000.pin⟩

/-- `16670271054_t0000`（easy_5#177）
M-05 pin: payload module `Kepler.LP.M05.T16670271054t0000` (packed .dat bound certificate). -/
theorem lpT16670271054t0000 : LpTerminalCertifiedPinned "16670271054_t0000" :=
  ⟨Kepler.LP.M05.T16670271054t0000.pin⟩

/-- `51191341868_t0000`（easy_5#178）
M-05 pin: payload module `Kepler.LP.M05.T51191341868t0000` (packed .dat bound certificate). -/
theorem lpT51191341868t0000 : LpTerminalCertifiedPinned "51191341868_t0000" :=
  ⟨Kepler.LP.M05.T51191341868t0000.pin⟩

/-- `188521117811_t0000`（easy_5#179）
M-05 pin: payload module `Kepler.LP.M05.T188521117811t0000` (packed .dat bound certificate). -/
theorem lpT188521117811t0000 : LpTerminalCertifiedPinned "188521117811_t0000" :=
  ⟨Kepler.LP.M05.T188521117811t0000.pin⟩

/-- `104157517589_t0000`（easy_5#180）
M-05 pin: payload module `Kepler.LP.M05.T104157517589t0000` (packed .dat bound certificate). -/
theorem lpT104157517589t0000 : LpTerminalCertifiedPinned "104157517589_t0000" :=
  ⟨Kepler.LP.M05.T104157517589t0000.pin⟩

/-- `65768390617_t0000`（easy_5#181）
M-05 pin: payload module `Kepler.LP.M05.T65768390617t0000` (packed .dat bound certificate). -/
theorem lpT65768390617t0000 : LpTerminalCertifiedPinned "65768390617_t0000" :=
  ⟨Kepler.LP.M05.T65768390617t0000.pin⟩

/-- `242601293604_t0000`（easy_5#182）
M-05 pin: payload module `Kepler.LP.M05.T242601293604t0000` (packed .dat bound certificate). -/
theorem lpT242601293604t0000 : LpTerminalCertifiedPinned "242601293604_t0000" :=
  ⟨Kepler.LP.M05.T242601293604t0000.pin⟩

/-- `88703447696_t0000`（easy_5#183）
M-05 pin: payload module `Kepler.LP.M05.T88703447696t0000` (packed .dat bound certificate). -/
theorem lpT88703447696t0000 : LpTerminalCertifiedPinned "88703447696_t0000" :=
  ⟨Kepler.LP.M05.T88703447696t0000.pin⟩

/-- `214792257651_t0000`（easy_5#184）
M-05 pin: payload module `Kepler.LP.M05.T214792257651t0000` (packed .dat bound certificate). -/
theorem lpT214792257651t0000 : LpTerminalCertifiedPinned "214792257651_t0000" :=
  ⟨Kepler.LP.M05.T214792257651t0000.pin⟩

/-- `198903373761_t0000`（easy_5#185）
M-05 pin: payload module `Kepler.LP.M05.T198903373761t0000` (packed .dat bound certificate). -/
theorem lpT198903373761t0000 : LpTerminalCertifiedPinned "198903373761_t0000" :=
  ⟨Kepler.LP.M05.T198903373761t0000.pin⟩

/-- `78435110665_t0000`（easy_5#186）
M-05 pin: payload module `Kepler.LP.M05.T78435110665t0000` (packed .dat bound certificate). -/
theorem lpT78435110665t0000 : LpTerminalCertifiedPinned "78435110665_t0000" :=
  ⟨Kepler.LP.M05.T78435110665t0000.pin⟩

/-- `58360714894_t0000`（easy_5#187）
M-05 pin: payload module `Kepler.LP.M05.T58360714894t0000` (packed .dat bound certificate). -/
theorem lpT58360714894t0000 : LpTerminalCertifiedPinned "58360714894_t0000" :=
  ⟨Kepler.LP.M05.T58360714894t0000.pin⟩

/-- `146836476772_t0000`（easy_5#188）
M-05 pin: payload module `Kepler.LP.M05.T146836476772t0000` (packed .dat bound certificate). -/
theorem lpT146836476772t0000 : LpTerminalCertifiedPinned "146836476772_t0000" :=
  ⟨Kepler.LP.M05.T146836476772t0000.pin⟩

/-- `8054795688_t0000`（easy_5#189）
M-05 pin: payload module `Kepler.LP.M05.T8054795688t0000` (packed .dat bound certificate). -/
theorem lpT8054795688t0000 : LpTerminalCertifiedPinned "8054795688_t0000" :=
  ⟨Kepler.LP.M05.T8054795688t0000.pin⟩

/-- `126587069236_t0000`（easy_5#190）
M-05 pin: payload module `Kepler.LP.M05.T126587069236t0000` (packed .dat bound certificate). -/
theorem lpT126587069236t0000 : LpTerminalCertifiedPinned "126587069236_t0000" :=
  ⟨Kepler.LP.M05.T126587069236t0000.pin⟩

/-- `118472577861_t0000`（easy_5#191）
M-05 pin: payload module `Kepler.LP.M05.T118472577861t0000` (packed .dat bound certificate). -/
theorem lpT118472577861t0000 : LpTerminalCertifiedPinned "118472577861_t0000" :=
  ⟨Kepler.LP.M05.T118472577861t0000.pin⟩

/-- `22995839393_t0000`（easy_5#192）
M-05 pin: payload module `Kepler.LP.M05.T22995839393t0000` (packed .dat bound certificate). -/
theorem lpT22995839393t0000 : LpTerminalCertifiedPinned "22995839393_t0000" :=
  ⟨Kepler.LP.M05.T22995839393t0000.pin⟩

/-- `13873304273_t0000`（easy_5#193）
M-05 pin: payload module `Kepler.LP.M05.T13873304273t0000` (packed .dat bound certificate). -/
theorem lpT13873304273t0000 : LpTerminalCertifiedPinned "13873304273_t0000" :=
  ⟨Kepler.LP.M05.T13873304273t0000.pin⟩

/-- `209198319088_t0000`（easy_5#194）
M-05 pin: payload module `Kepler.LP.M05.T209198319088t0000` (packed .dat bound certificate). -/
theorem lpT209198319088t0000 : LpTerminalCertifiedPinned "209198319088_t0000" :=
  ⟨Kepler.LP.M05.T209198319088t0000.pin⟩

/-- `248661965403_t0000`（easy_5#195）
M-05 pin: payload module `Kepler.LP.M05.T248661965403t0000` (packed .dat bound certificate). -/
theorem lpT248661965403t0000 : LpTerminalCertifiedPinned "248661965403_t0000" :=
  ⟨Kepler.LP.M05.T248661965403t0000.pin⟩

/-- `240702248078_t0000`（easy_5#196）
M-05 pin: payload module `Kepler.LP.M05.T240702248078t0000` (packed .dat bound certificate). -/
theorem lpT240702248078t0000 : LpTerminalCertifiedPinned "240702248078_t0000" :=
  ⟨Kepler.LP.M05.T240702248078t0000.pin⟩

/-- `144518377943_t0000`（easy_5#197）
M-05 pin: payload module `Kepler.LP.M05.T144518377943t0000` (packed .dat bound certificate). -/
theorem lpT144518377943t0000 : LpTerminalCertifiedPinned "144518377943_t0000" :=
  ⟨Kepler.LP.M05.T144518377943t0000.pin⟩

/-- `138155013194_t0000`（easy_5#198）
M-05 pin: payload module `Kepler.LP.M05.T138155013194t0000` (packed .dat bound certificate). -/
theorem lpT138155013194t0000 : LpTerminalCertifiedPinned "138155013194_t0000" :=
  ⟨Kepler.LP.M05.T138155013194t0000.pin⟩

/-- `165120873417_t0000`（easy_5#199）
M-05 pin: payload module `Kepler.LP.M05.T165120873417t0000` (packed .dat bound certificate). -/
theorem lpT165120873417t0000 : LpTerminalCertifiedPinned "165120873417_t0000" :=
  ⟨Kepler.LP.M05.T165120873417t0000.pin⟩

/-- `125197048375_t0000`（easy_5#200）
M-05 pin: payload module `Kepler.LP.M05.T125197048375t0000` (packed .dat bound certificate). -/
theorem lpT125197048375t0000 : LpTerminalCertifiedPinned "125197048375_t0000" :=
  ⟨Kepler.LP.M05.T125197048375t0000.pin⟩

/-- `110961808327_t0000`（easy_5#201）
M-05 pin: payload module `Kepler.LP.M05.T110961808327t0000` (packed .dat bound certificate). -/
theorem lpT110961808327t0000 : LpTerminalCertifiedPinned "110961808327_t0000" :=
  ⟨Kepler.LP.M05.T110961808327t0000.pin⟩

/-- `218749736984_t0000`（easy_5#203）
M-05 pin: payload module `Kepler.LP.M05.T218749736984t0000` (packed .dat bound certificate). -/
theorem lpT218749736984t0000 : LpTerminalCertifiedPinned "218749736984_t0000" :=
  ⟨Kepler.LP.M05.T218749736984t0000.pin⟩

/-- `145721284956_t0000`（easy_5#204）
M-05 pin: payload module `Kepler.LP.M05.T145721284956t0000` (packed .dat bound certificate). -/
theorem lpT145721284956t0000 : LpTerminalCertifiedPinned "145721284956_t0000" :=
  ⟨Kepler.LP.M05.T145721284956t0000.pin⟩

/-- `23261875540_t0000`（easy_5#205）
M-05 pin: payload module `Kepler.LP.M05.T23261875540t0000` (packed .dat bound certificate). -/
theorem lpT23261875540t0000 : LpTerminalCertifiedPinned "23261875540_t0000" :=
  ⟨Kepler.LP.M05.T23261875540t0000.pin⟩

/-- `196144419024_t0000`（easy_5#206）
M-05 pin: payload module `Kepler.LP.M05.T196144419024t0000` (packed .dat bound certificate). -/
theorem lpT196144419024t0000 : LpTerminalCertifiedPinned "196144419024_t0000" :=
  ⟨Kepler.LP.M05.T196144419024t0000.pin⟩

/-- `88454658049_t0000`（easy_5#207）
M-05 pin: payload module `Kepler.LP.M05.T88454658049t0000` (packed .dat bound certificate). -/
theorem lpT88454658049t0000 : LpTerminalCertifiedPinned "88454658049_t0000" :=
  ⟨Kepler.LP.M05.T88454658049t0000.pin⟩

/-- `67314416696_t0000`（easy_5#208）
M-05 pin: payload module `Kepler.LP.M05.T67314416696t0000` (packed .dat bound certificate). -/
theorem lpT67314416696t0000 : LpTerminalCertifiedPinned "67314416696_t0000" :=
  ⟨Kepler.LP.M05.T67314416696t0000.pin⟩

/-- `28690520288_t0000`（easy_5#209）
M-05 pin: payload module `Kepler.LP.M05.T28690520288t0000` (packed .dat bound certificate). -/
theorem lpT28690520288t0000 : LpTerminalCertifiedPinned "28690520288_t0000" :=
  ⟨Kepler.LP.M05.T28690520288t0000.pin⟩

/-- `58199189176_t0000`（easy_5#210）
M-05 pin: payload module `Kepler.LP.M05.T58199189176t0000` (packed .dat bound certificate). -/
theorem lpT58199189176t0000 : LpTerminalCertifiedPinned "58199189176_t0000" :=
  ⟨Kepler.LP.M05.T58199189176t0000.pin⟩

/-- `37783848885_t0000`（easy_5#211）
M-05 pin: payload module `Kepler.LP.M05.T37783848885t0000` (packed .dat bound certificate). -/
theorem lpT37783848885t0000 : LpTerminalCertifiedPinned "37783848885_t0000" :=
  ⟨Kepler.LP.M05.T37783848885t0000.pin⟩

/-- `30622660050_t0000`（easy_5#212）
M-05 pin: payload module `Kepler.LP.M05.T30622660050t0000` (packed .dat bound certificate). -/
theorem lpT30622660050t0000 : LpTerminalCertifiedPinned "30622660050_t0000" :=
  ⟨Kepler.LP.M05.T30622660050t0000.pin⟩

/-- `117477879059_t0000`（easy_5#213）
M-05 pin: payload module `Kepler.LP.M05.T117477879059t0000` (packed .dat bound certificate). -/
theorem lpT117477879059t0000 : LpTerminalCertifiedPinned "117477879059_t0000" :=
  ⟨Kepler.LP.M05.T117477879059t0000.pin⟩

/-- `210585997290_t0000`（easy_5#214）
M-05 pin: payload module `Kepler.LP.M05.T210585997290t0000` (packed .dat bound certificate). -/
theorem lpT210585997290t0000 : LpTerminalCertifiedPinned "210585997290_t0000" :=
  ⟨Kepler.LP.M05.T210585997290t0000.pin⟩

/-- `194133779524_t0000`（easy_5#215）
M-05 pin: payload module `Kepler.LP.M05.T194133779524t0000` (packed .dat bound certificate). -/
theorem lpT194133779524t0000 : LpTerminalCertifiedPinned "194133779524_t0000" :=
  ⟨Kepler.LP.M05.T194133779524t0000.pin⟩

/-- `37015039909_t0000`（easy_5#216）
M-05 pin: payload module `Kepler.LP.M05.T37015039909t0000` (packed .dat bound certificate). -/
theorem lpT37015039909t0000 : LpTerminalCertifiedPinned "37015039909_t0000" :=
  ⟨Kepler.LP.M05.T37015039909t0000.pin⟩

/-- `156533807299_t0000`（easy_5#217）
M-05 pin: payload module `Kepler.LP.M05.T156533807299t0000` (packed .dat bound certificate). -/
theorem lpT156533807299t0000 : LpTerminalCertifiedPinned "156533807299_t0000" :=
  ⟨Kepler.LP.M05.T156533807299t0000.pin⟩

/-- `9827476536_t0000`（easy_5#218）
M-05 pin: payload module `Kepler.LP.M05.T9827476536t0000` (packed .dat bound certificate). -/
theorem lpT9827476536t0000 : LpTerminalCertifiedPinned "9827476536_t0000" :=
  ⟨Kepler.LP.M05.T9827476536t0000.pin⟩

/-- `167165093622_t0000`（easy_5#219）
M-05 pin: payload module `Kepler.LP.M05.T167165093622t0000` (packed .dat bound certificate). -/
theorem lpT167165093622t0000 : LpTerminalCertifiedPinned "167165093622_t0000" :=
  ⟨Kepler.LP.M05.T167165093622t0000.pin⟩

/-- `32261623806_t0000`（easy_5#220）
M-05 pin: payload module `Kepler.LP.M05.T32261623806t0000` (packed .dat bound certificate). -/
theorem lpT32261623806t0000 : LpTerminalCertifiedPinned "32261623806_t0000" :=
  ⟨Kepler.LP.M05.T32261623806t0000.pin⟩

/-- `87325314514_t0000`（easy_5#221）
M-05 pin: payload module `Kepler.LP.M05.T87325314514t0000` (packed .dat bound certificate). -/
theorem lpT87325314514t0000 : LpTerminalCertifiedPinned "87325314514_t0000" :=
  ⟨Kepler.LP.M05.T87325314514t0000.pin⟩

/-- `45651889068_t0000`（easy_5#222）
M-05 pin: payload module `Kepler.LP.M05.T45651889068t0000` (packed .dat bound certificate). -/
theorem lpT45651889068t0000 : LpTerminalCertifiedPinned "45651889068_t0000" :=
  ⟨Kepler.LP.M05.T45651889068t0000.pin⟩

/-- `142237730693_t0000`（easy_5#223）
M-05 pin: payload module `Kepler.LP.M05.T142237730693t0000` (packed .dat bound certificate). -/
theorem lpT142237730693t0000 : LpTerminalCertifiedPinned "142237730693_t0000" :=
  ⟨Kepler.LP.M05.T142237730693t0000.pin⟩

/-- `164433748386_t0000`（easy_5#224）
M-05 pin: payload module `Kepler.LP.M05.T164433748386t0000` (packed .dat bound certificate). -/
theorem lpT164433748386t0000 : LpTerminalCertifiedPinned "164433748386_t0000" :=
  ⟨Kepler.LP.M05.T164433748386t0000.pin⟩

/-- `151583169584_t0000`（easy_5#225）
M-05 pin: payload module `Kepler.LP.M05.T151583169584t0000` (packed .dat bound certificate). -/
theorem lpT151583169584t0000 : LpTerminalCertifiedPinned "151583169584_t0000" :=
  ⟨Kepler.LP.M05.T151583169584t0000.pin⟩

/-- `218517984974_t0000`（easy_5#226）
M-05 pin: payload module `Kepler.LP.M05.T218517984974t0000` (packed .dat bound certificate). -/
theorem lpT218517984974t0000 : LpTerminalCertifiedPinned "218517984974_t0000" :=
  ⟨Kepler.LP.M05.T218517984974t0000.pin⟩

/-- `173152634646_t0000`（easy_5#227）
M-05 pin: payload module `Kepler.LP.M05.T173152634646t0000` (packed .dat bound certificate). -/
theorem lpT173152634646t0000 : LpTerminalCertifiedPinned "173152634646_t0000" :=
  ⟨Kepler.LP.M05.T173152634646t0000.pin⟩

/-- `183965350641_t0000`（easy_5#228）
M-05 pin: payload module `Kepler.LP.M05.T183965350641t0000` (packed .dat bound certificate). -/
theorem lpT183965350641t0000 : LpTerminalCertifiedPinned "183965350641_t0000" :=
  ⟨Kepler.LP.M05.T183965350641t0000.pin⟩

/-- `48468260326_t0000`（easy_5#229）
M-05 pin: payload module `Kepler.LP.M05.T48468260326t0000` (packed .dat bound certificate). -/
theorem lpT48468260326t0000 : LpTerminalCertifiedPinned "48468260326_t0000" :=
  ⟨Kepler.LP.M05.T48468260326t0000.pin⟩

/-- `70973274211_t0000`（easy_5#230）
M-05 pin: payload module `Kepler.LP.M05.T70973274211t0000` (packed .dat bound certificate). -/
theorem lpT70973274211t0000 : LpTerminalCertifiedPinned "70973274211_t0000" :=
  ⟨Kepler.LP.M05.T70973274211t0000.pin⟩

/-- `225274181108_t0000`（easy_5#231）
M-05 pin: payload module `Kepler.LP.M05.T225274181108t0000` (packed .dat bound certificate). -/
theorem lpT225274181108t0000 : LpTerminalCertifiedPinned "225274181108_t0000" :=
  ⟨Kepler.LP.M05.T225274181108t0000.pin⟩

/-- `93911903084_t0000`（easy_5#232）
M-05 pin: payload module `Kepler.LP.M05.T93911903084t0000` (packed .dat bound certificate). -/
theorem lpT93911903084t0000 : LpTerminalCertifiedPinned "93911903084_t0000" :=
  ⟨Kepler.LP.M05.T93911903084t0000.pin⟩

/-- `237245943006_t0000`（easy_5#233）
M-05 pin: payload module `Kepler.LP.M05.T237245943006t0000` (packed .dat bound certificate). -/
theorem lpT237245943006t0000 : LpTerminalCertifiedPinned "237245943006_t0000" :=
  ⟨Kepler.LP.M05.T237245943006t0000.pin⟩

/-- `12796253796_t0000`（easy_5#234）
M-05 pin: payload module `Kepler.LP.M05.T12796253796t0000` (packed .dat bound certificate). -/
theorem lpT12796253796t0000 : LpTerminalCertifiedPinned "12796253796_t0000" :=
  ⟨Kepler.LP.M05.T12796253796t0000.pin⟩

/-- `217315764152_t0000`（easy_5#235）
M-05 pin: payload module `Kepler.LP.M05.T217315764152t0000` (packed .dat bound certificate). -/
theorem lpT217315764152t0000 : LpTerminalCertifiedPinned "217315764152_t0000" :=
  ⟨Kepler.LP.M05.T217315764152t0000.pin⟩

/-- `66624975577_t0000`（easy_5#236）
M-05 pin: payload module `Kepler.LP.M05.T66624975577t0000` (packed .dat bound certificate). -/
theorem lpT66624975577t0000 : LpTerminalCertifiedPinned "66624975577_t0000" :=
  ⟨Kepler.LP.M05.T66624975577t0000.pin⟩

/-- `118878390604_t0000`（easy_5#237）
M-05 pin: payload module `Kepler.LP.M05.T118878390604t0000` (packed .dat bound certificate). -/
theorem lpT118878390604t0000 : LpTerminalCertifiedPinned "118878390604_t0000" :=
  ⟨Kepler.LP.M05.T118878390604t0000.pin⟩

/-- `140495683650_t0000`（easy_5#238）
M-05 pin: payload module `Kepler.LP.M05.T140495683650t0000` (packed .dat bound certificate). -/
theorem lpT140495683650t0000 : LpTerminalCertifiedPinned "140495683650_t0000" :=
  ⟨Kepler.LP.M05.T140495683650t0000.pin⟩

/-- `213445926777_t0000`（easy_5#239）
M-05 pin: payload module `Kepler.LP.M05.T213445926777t0000` (packed .dat bound certificate). -/
theorem lpT213445926777t0000 : LpTerminalCertifiedPinned "213445926777_t0000" :=
  ⟨Kepler.LP.M05.T213445926777t0000.pin⟩

/-- `27746858231_t0000`（easy_5#240）
M-05 pin: payload module `Kepler.LP.M05.T27746858231t0000` (packed .dat bound certificate). -/
theorem lpT27746858231t0000 : LpTerminalCertifiedPinned "27746858231_t0000" :=
  ⟨Kepler.LP.M05.T27746858231t0000.pin⟩

/-- `222391747433_t0000`（easy_5#241）
M-05 pin: payload module `Kepler.LP.M05.T222391747433t0000` (packed .dat bound certificate). -/
theorem lpT222391747433t0000 : LpTerminalCertifiedPinned "222391747433_t0000" :=
  ⟨Kepler.LP.M05.T222391747433t0000.pin⟩

/-- `113520798201_t0000`（easy_5#242）
M-05 pin: payload module `Kepler.LP.M05.T113520798201t0000` (packed .dat bound certificate). -/
theorem lpT113520798201t0000 : LpTerminalCertifiedPinned "113520798201_t0000" :=
  ⟨Kepler.LP.M05.T113520798201t0000.pin⟩

/-- `190171930955_t0000`（easy_5#243）
M-05 pin: payload module `Kepler.LP.M05.T190171930955t0000` (packed .dat bound certificate). -/
theorem lpT190171930955t0000 : LpTerminalCertifiedPinned "190171930955_t0000" :=
  ⟨Kepler.LP.M05.T190171930955t0000.pin⟩

/-- `164696162452_t0000`（easy_5#244）
M-05 pin: payload module `Kepler.LP.M05.T164696162452t0000` (packed .dat bound certificate). -/
theorem lpT164696162452t0000 : LpTerminalCertifiedPinned "164696162452_t0000" :=
  ⟨Kepler.LP.M05.T164696162452t0000.pin⟩

/-- `33465480939_t0000`（easy_5#245）
M-05 pin: payload module `Kepler.LP.M05.T33465480939t0000` (packed .dat bound certificate). -/
theorem lpT33465480939t0000 : LpTerminalCertifiedPinned "33465480939_t0000" :=
  ⟨Kepler.LP.M05.T33465480939t0000.pin⟩

/-- `232004476999_t0000`（easy_5#246）
M-05 pin: payload module `Kepler.LP.M05.T232004476999t0000` (packed .dat bound certificate). -/
theorem lpT232004476999t0000 : LpTerminalCertifiedPinned "232004476999_t0000" :=
  ⟨Kepler.LP.M05.T232004476999t0000.pin⟩

/-- `248947587951_t0000`（easy_5#247）
M-05 pin: payload module `Kepler.LP.M05.T248947587951t0000` (packed .dat bound certificate). -/
theorem lpT248947587951t0000 : LpTerminalCertifiedPinned "248947587951_t0000" :=
  ⟨Kepler.LP.M05.T248947587951t0000.pin⟩

/-- `173824666954_t0000`（easy_5#248）
M-05 pin: payload module `Kepler.LP.M05.T173824666954t0000` (packed .dat bound certificate). -/
theorem lpT173824666954t0000 : LpTerminalCertifiedPinned "173824666954_t0000" :=
  ⟨Kepler.LP.M05.T173824666954t0000.pin⟩

/-- `194754831821_t0000`（easy_5#249）
M-05 pin: payload module `Kepler.LP.M05.T194754831821t0000` (packed .dat bound certificate). -/
theorem lpT194754831821t0000 : LpTerminalCertifiedPinned "194754831821_t0000" :=
  ⟨Kepler.LP.M05.T194754831821t0000.pin⟩

/-- `4280244602_t0000`（easy_5#250）
M-05 pin: payload module `Kepler.LP.M05.T4280244602t0000` (packed .dat bound certificate). -/
theorem lpT4280244602t0000 : LpTerminalCertifiedPinned "4280244602_t0000" :=
  ⟨Kepler.LP.M05.T4280244602t0000.pin⟩

/-- `73992553402_t0000`（easy_5#251）
M-05 pin: payload module `Kepler.LP.M05.T73992553402t0000` (packed .dat bound certificate). -/
theorem lpT73992553402t0000 : LpTerminalCertifiedPinned "73992553402_t0000" :=
  ⟨Kepler.LP.M05.T73992553402t0000.pin⟩

/-- `242234448144_t0000`（easy_5#252）
M-05 pin: payload module `Kepler.LP.M05.T242234448144t0000` (packed .dat bound certificate). -/
theorem lpT242234448144t0000 : LpTerminalCertifiedPinned "242234448144_t0000" :=
  ⟨Kepler.LP.M05.T242234448144t0000.pin⟩

/-- `168919098870_t0000`（easy_5#253）
M-05 pin: payload module `Kepler.LP.M05.T168919098870t0000` (packed .dat bound certificate). -/
theorem lpT168919098870t0000 : LpTerminalCertifiedPinned "168919098870_t0000" :=
  ⟨Kepler.LP.M05.T168919098870t0000.pin⟩

/-- `110498508218_t0000`（easy_5#254）
M-05 pin: payload module `Kepler.LP.M05.T110498508218t0000` (packed .dat bound certificate). -/
theorem lpT110498508218t0000 : LpTerminalCertifiedPinned "110498508218_t0000" :=
  ⟨Kepler.LP.M05.T110498508218t0000.pin⟩

/-- `50848771940_t0000`（easy_5#255）
M-05 pin: payload module `Kepler.LP.M05.T50848771940t0000` (packed .dat bound certificate). -/
theorem lpT50848771940t0000 : LpTerminalCertifiedPinned "50848771940_t0000" :=
  ⟨Kepler.LP.M05.T50848771940t0000.pin⟩

/-- `109483273225_t0000`（easy_5#256）
M-05 pin: payload module `Kepler.LP.M05.T109483273225t0000` (packed .dat bound certificate). -/
theorem lpT109483273225t0000 : LpTerminalCertifiedPinned "109483273225_t0000" :=
  ⟨Kepler.LP.M05.T109483273225t0000.pin⟩

/-- `30672107566_t0000`（easy_5#257）
M-05 pin: payload module `Kepler.LP.M05.T30672107566t0000` (packed .dat bound certificate). -/
theorem lpT30672107566t0000 : LpTerminalCertifiedPinned "30672107566_t0000" :=
  ⟨Kepler.LP.M05.T30672107566t0000.pin⟩

/-- `141469120296_t0000`（easy_5#258）
M-05 pin: payload module `Kepler.LP.M05.T141469120296t0000` (packed .dat bound certificate). -/
theorem lpT141469120296t0000 : LpTerminalCertifiedPinned "141469120296_t0000" :=
  ⟨Kepler.LP.M05.T141469120296t0000.pin⟩

/-- `149632332395_t0000`（easy_5#259）
M-05 pin: payload module `Kepler.LP.M05.T149632332395t0000` (packed .dat bound certificate). -/
theorem lpT149632332395t0000 : LpTerminalCertifiedPinned "149632332395_t0000" :=
  ⟨Kepler.LP.M05.T149632332395t0000.pin⟩

/-- `83941299916_t0000`（easy_5#260）
M-05 pin: payload module `Kepler.LP.M05.T83941299916t0000` (packed .dat bound certificate). -/
theorem lpT83941299916t0000 : LpTerminalCertifiedPinned "83941299916_t0000" :=
  ⟨Kepler.LP.M05.T83941299916t0000.pin⟩

/-- `40303362350_t0000`（easy_5#261）
M-05 pin: payload module `Kepler.LP.M05.T40303362350t0000` (packed .dat bound certificate). -/
theorem lpT40303362350t0000 : LpTerminalCertifiedPinned "40303362350_t0000" :=
  ⟨Kepler.LP.M05.T40303362350t0000.pin⟩

/-- `134089348637_t0000`（easy_5#262）
M-05 pin: payload module `Kepler.LP.M05.T134089348637t0000` (packed .dat bound certificate). -/
theorem lpT134089348637t0000 : LpTerminalCertifiedPinned "134089348637_t0000" :=
  ⟨Kepler.LP.M05.T134089348637t0000.pin⟩

/-- `102861195412_t0000`（easy_5#263）
M-05 pin: payload module `Kepler.LP.M05.T102861195412t0000` (packed .dat bound certificate). -/
theorem lpT102861195412t0000 : LpTerminalCertifiedPinned "102861195412_t0000" :=
  ⟨Kepler.LP.M05.T102861195412t0000.pin⟩

/-- `238093464395_t0000`（easy_5#264）
M-05 pin: payload module `Kepler.LP.M05.T238093464395t0000` (packed .dat bound certificate). -/
theorem lpT238093464395t0000 : LpTerminalCertifiedPinned "238093464395_t0000" :=
  ⟨Kepler.LP.M05.T238093464395t0000.pin⟩

/-- `125504835623_t0000`（easy_5#265）
M-05 pin: payload module `Kepler.LP.M05.T125504835623t0000` (packed .dat bound certificate). -/
theorem lpT125504835623t0000 : LpTerminalCertifiedPinned "125504835623_t0000" :=
  ⟨Kepler.LP.M05.T125504835623t0000.pin⟩

/-- `136799360462_t0000`（easy_5#266）
M-05 pin: payload module `Kepler.LP.M05.T136799360462t0000` (packed .dat bound certificate). -/
theorem lpT136799360462t0000 : LpTerminalCertifiedPinned "136799360462_t0000" :=
  ⟨Kepler.LP.M05.T136799360462t0000.pin⟩

/-- `212449543509_t0000`（easy_5#267）
M-05 pin: payload module `Kepler.LP.M05.T212449543509t0000` (packed .dat bound certificate). -/
theorem lpT212449543509t0000 : LpTerminalCertifiedPinned "212449543509_t0000" :=
  ⟨Kepler.LP.M05.T212449543509t0000.pin⟩

/-- `56634533059_t0000`（easy_5#268）
M-05 pin: payload module `Kepler.LP.M05.T56634533059t0000` (packed .dat bound certificate). -/
theorem lpT56634533059t0000 : LpTerminalCertifiedPinned "56634533059_t0000" :=
  ⟨Kepler.LP.M05.T56634533059t0000.pin⟩

/-- `205822810924_t0000`（easy_5#269）
M-05 pin: payload module `Kepler.LP.M05.T205822810924t0000` (packed .dat bound certificate). -/
theorem lpT205822810924t0000 : LpTerminalCertifiedPinned "205822810924_t0000" :=
  ⟨Kepler.LP.M05.T205822810924t0000.pin⟩

/-- `3899541991_t0000`（easy_5#270）
M-05 pin: payload module `Kepler.LP.M05.T3899541991t0000` (packed .dat bound certificate). -/
theorem lpT3899541991t0000 : LpTerminalCertifiedPinned "3899541991_t0000" :=
  ⟨Kepler.LP.M05.T3899541991t0000.pin⟩

/-- `241734008242_t0000`（easy_5#271）
M-05 pin: payload module `Kepler.LP.M05.T241734008242t0000` (packed .dat bound certificate). -/
theorem lpT241734008242t0000 : LpTerminalCertifiedPinned "241734008242_t0000" :=
  ⟨Kepler.LP.M05.T241734008242t0000.pin⟩

/-- `93244525999_t0000`（easy_5#272）
M-05 pin: payload module `Kepler.LP.M05.T93244525999t0000` (packed .dat bound certificate). -/
theorem lpT93244525999t0000 : LpTerminalCertifiedPinned "93244525999_t0000" :=
  ⟨Kepler.LP.M05.T93244525999t0000.pin⟩

/-- `100485347241_t0000`（easy_5#273）
M-05 pin: payload module `Kepler.LP.M05.T100485347241t0000` (packed .dat bound certificate). -/
theorem lpT100485347241t0000 : LpTerminalCertifiedPinned "100485347241_t0000" :=
  ⟨Kepler.LP.M05.T100485347241t0000.pin⟩

/-- `245415179301_t0000`（easy_5#274）
M-05 pin: payload module `Kepler.LP.M05.T245415179301t0000` (packed .dat bound certificate). -/
theorem lpT245415179301t0000 : LpTerminalCertifiedPinned "245415179301_t0000" :=
  ⟨Kepler.LP.M05.T245415179301t0000.pin⟩

/-- `181228464340_t0000`（easy_5#275）
M-05 pin: payload module `Kepler.LP.M05.T181228464340t0000` (packed .dat bound certificate). -/
theorem lpT181228464340t0000 : LpTerminalCertifiedPinned "181228464340_t0000" :=
  ⟨Kepler.LP.M05.T181228464340t0000.pin⟩

/-- `107897735053_t0000`（easy_5#276）
M-05 pin: payload module `Kepler.LP.M05.T107897735053t0000` (packed .dat bound certificate). -/
theorem lpT107897735053t0000 : LpTerminalCertifiedPinned "107897735053_t0000" :=
  ⟨Kepler.LP.M05.T107897735053t0000.pin⟩

/-- `214947840916_t0000`（easy_5#277）
M-05 pin: payload module `Kepler.LP.M05.T214947840916t0000` (packed .dat bound certificate). -/
theorem lpT214947840916t0000 : LpTerminalCertifiedPinned "214947840916_t0000" :=
  ⟨Kepler.LP.M05.T214947840916t0000.pin⟩

/-- `243861263731_t0000`（easy_5#278）
M-05 pin: payload module `Kepler.LP.M05.T243861263731t0000` (packed .dat bound certificate). -/
theorem lpT243861263731t0000 : LpTerminalCertifiedPinned "243861263731_t0000" :=
  ⟨Kepler.LP.M05.T243861263731t0000.pin⟩

/-- `163501927916_t0000`（easy_5#279）
M-05 pin: payload module `Kepler.LP.M05.T163501927916t0000` (packed .dat bound certificate). -/
theorem lpT163501927916t0000 : LpTerminalCertifiedPinned "163501927916_t0000" :=
  ⟨Kepler.LP.M05.T163501927916t0000.pin⟩

/-- `16329266379_t0000`（easy_5#280）
M-05 pin: payload module `Kepler.LP.M05.T16329266379t0000` (packed .dat bound certificate). -/
theorem lpT16329266379t0000 : LpTerminalCertifiedPinned "16329266379_t0000" :=
  ⟨Kepler.LP.M05.T16329266379t0000.pin⟩

/-- `117726625416_t0000`（easy_5#281）
M-05 pin: payload module `Kepler.LP.M05.T117726625416t0000` (packed .dat bound certificate). -/
theorem lpT117726625416t0000 : LpTerminalCertifiedPinned "117726625416_t0000" :=
  ⟨Kepler.LP.M05.T117726625416t0000.pin⟩

/-- `219238918816_t0000`（easy_5#282）
M-05 pin: payload module `Kepler.LP.M05.T219238918816t0000` (packed .dat bound certificate). -/
theorem lpT219238918816t0000 : LpTerminalCertifiedPinned "219238918816_t0000" :=
  ⟨Kepler.LP.M05.T219238918816t0000.pin⟩

/-- `80818154594_t0000`（easy_5#283）
M-05 pin: payload module `Kepler.LP.M05.T80818154594t0000` (packed .dat bound certificate). -/
theorem lpT80818154594t0000 : LpTerminalCertifiedPinned "80818154594_t0000" :=
  ⟨Kepler.LP.M05.T80818154594t0000.pin⟩

/-- `163701005895_t0000`（easy_5#284）
M-05 pin: payload module `Kepler.LP.M05.T163701005895t0000` (packed .dat bound certificate). -/
theorem lpT163701005895t0000 : LpTerminalCertifiedPinned "163701005895_t0000" :=
  ⟨Kepler.LP.M05.T163701005895t0000.pin⟩

/-- `245817032986_t0000`（easy_5#285）
M-05 pin: payload module `Kepler.LP.M05.T245817032986t0000` (packed .dat bound certificate). -/
theorem lpT245817032986t0000 : LpTerminalCertifiedPinned "245817032986_t0000" :=
  ⟨Kepler.LP.M05.T245817032986t0000.pin⟩

/-- `35353114477_t0000`（easy_5#286）
M-05 pin: payload module `Kepler.LP.M05.T35353114477t0000` (packed .dat bound certificate). -/
theorem lpT35353114477t0000 : LpTerminalCertifiedPinned "35353114477_t0000" :=
  ⟨Kepler.LP.M05.T35353114477t0000.pin⟩

/-- `64579143539_t0000`（easy_5#287）
M-05 pin: payload module `Kepler.LP.M05.T64579143539t0000` (packed .dat bound certificate). -/
theorem lpT64579143539t0000 : LpTerminalCertifiedPinned "64579143539_t0000" :=
  ⟨Kepler.LP.M05.T64579143539t0000.pin⟩

/-- `124789027108_t0000`（easy_5#288）
M-05 pin: payload module `Kepler.LP.M05.T124789027108t0000` (packed .dat bound certificate). -/
theorem lpT124789027108t0000 : LpTerminalCertifiedPinned "124789027108_t0000" :=
  ⟨Kepler.LP.M05.T124789027108t0000.pin⟩

/-- `172630012274_t0000`（easy_5#289）
M-05 pin: payload module `Kepler.LP.M05.T172630012274t0000` (packed .dat bound certificate). -/
theorem lpT172630012274t0000 : LpTerminalCertifiedPinned "172630012274_t0000" :=
  ⟨Kepler.LP.M05.T172630012274t0000.pin⟩

/-- `59090255142_t0000`（easy_5#290）
M-05 pin: payload module `Kepler.LP.M05.T59090255142t0000` (packed .dat bound certificate). -/
theorem lpT59090255142t0000 : LpTerminalCertifiedPinned "59090255142_t0000" :=
  ⟨Kepler.LP.M05.T59090255142t0000.pin⟩

/-- `153532904200_t0000`（easy_5#291）
M-05 pin: payload module `Kepler.LP.M05.T153532904200t0000` (packed .dat bound certificate). -/
theorem lpT153532904200t0000 : LpTerminalCertifiedPinned "153532904200_t0000" :=
  ⟨Kepler.LP.M05.T153532904200t0000.pin⟩

/-- `16714689758_t0000`（easy_5#292）
M-05 pin: payload module `Kepler.LP.M05.T16714689758t0000` (packed .dat bound certificate). -/
theorem lpT16714689758t0000 : LpTerminalCertifiedPinned "16714689758_t0000" :=
  ⟨Kepler.LP.M05.T16714689758t0000.pin⟩

/-- `115269121574_t0000`（easy_5#293）
M-05 pin: payload module `Kepler.LP.M05.T115269121574t0000` (packed .dat bound certificate). -/
theorem lpT115269121574t0000 : LpTerminalCertifiedPinned "115269121574_t0000" :=
  ⟨Kepler.LP.M05.T115269121574t0000.pin⟩

/-- `35422075375_t0000`（easy_5#294）
M-05 pin: payload module `Kepler.LP.M05.T35422075375t0000` (packed .dat bound certificate). -/
theorem lpT35422075375t0000 : LpTerminalCertifiedPinned "35422075375_t0000" :=
  ⟨Kepler.LP.M05.T35422075375t0000.pin⟩

/-- `139437089955_t0000`（easy_5#295）
M-05 pin: payload module `Kepler.LP.M05.T139437089955t0000` (packed .dat bound certificate). -/
theorem lpT139437089955t0000 : LpTerminalCertifiedPinned "139437089955_t0000" :=
  ⟨Kepler.LP.M05.T139437089955t0000.pin⟩

/-- `69825202279_t0000`（easy_5#296）
M-05 pin: payload module `Kepler.LP.M05.T69825202279t0000` (packed .dat bound certificate). -/
theorem lpT69825202279t0000 : LpTerminalCertifiedPinned "69825202279_t0000" :=
  ⟨Kepler.LP.M05.T69825202279t0000.pin⟩

/-- `39514956625_t0000`（easy_5#297）
M-05 pin: payload module `Kepler.LP.M05.T39514956625t0000` (packed .dat bound certificate). -/
theorem lpT39514956625t0000 : LpTerminalCertifiedPinned "39514956625_t0000" :=
  ⟨Kepler.LP.M05.T39514956625t0000.pin⟩

/-- `97504643064_t0000`（easy_5#298）
M-05 pin: payload module `Kepler.LP.M05.T97504643064t0000` (packed .dat bound certificate). -/
theorem lpT97504643064t0000 : LpTerminalCertifiedPinned "97504643064_t0000" :=
  ⟨Kepler.LP.M05.T97504643064t0000.pin⟩

/-- `172355827_t0000`（easy_5#299）
M-05 pin: payload module `Kepler.LP.M05.T172355827t0000` (packed .dat bound certificate). -/
theorem lpT172355827t0000 : LpTerminalCertifiedPinned "172355827_t0000" :=
  ⟨Kepler.LP.M05.T172355827t0000.pin⟩

/-- `143300512393_t0000`（easy_5#300）
M-05 pin: payload module `Kepler.LP.M05.T143300512393t0000` (packed .dat bound certificate). -/
theorem lpT143300512393t0000 : LpTerminalCertifiedPinned "143300512393_t0000" :=
  ⟨Kepler.LP.M05.T143300512393t0000.pin⟩

/-- `73524064978_t0000`（easy_5#301）
M-05 pin: payload module `Kepler.LP.M05.T73524064978t0000` (packed .dat bound certificate). -/
theorem lpT73524064978t0000 : LpTerminalCertifiedPinned "73524064978_t0000" :=
  ⟨Kepler.LP.M05.T73524064978t0000.pin⟩

/-- `157967238326_t0000`（easy_5#302）
M-05 pin: payload module `Kepler.LP.M05.T157967238326t0000` (packed .dat bound certificate). -/
theorem lpT157967238326t0000 : LpTerminalCertifiedPinned "157967238326_t0000" :=
  ⟨Kepler.LP.M05.T157967238326t0000.pin⟩

/-- `42321977439_t0000`（easy_5#304）
M-05 pin: payload module `Kepler.LP.M05.T42321977439t0000` (packed .dat bound certificate). -/
theorem lpT42321977439t0000 : LpTerminalCertifiedPinned "42321977439_t0000" :=
  ⟨Kepler.LP.M05.T42321977439t0000.pin⟩

/-- `26310612828_t0000`（easy_5#305）
M-05 pin: payload module `Kepler.LP.M05.T26310612828t0000` (packed .dat bound certificate). -/
theorem lpT26310612828t0000 : LpTerminalCertifiedPinned "26310612828_t0000" :=
  ⟨Kepler.LP.M05.T26310612828t0000.pin⟩

/-- `226222629149_t0000`（easy_5#306）
M-05 pin: payload module `Kepler.LP.M05.T226222629149t0000` (packed .dat bound certificate). -/
theorem lpT226222629149t0000 : LpTerminalCertifiedPinned "226222629149_t0000" :=
  ⟨Kepler.LP.M05.T226222629149t0000.pin⟩

/-- `135976959272_t0000`（easy_5#307）
M-05 pin: payload module `Kepler.LP.M05.T135976959272t0000` (packed .dat bound certificate). -/
theorem lpT135976959272t0000 : LpTerminalCertifiedPinned "135976959272_t0000" :=
  ⟨Kepler.LP.M05.T135976959272t0000.pin⟩

/-- `5852706227_t0000`（easy_5#308）
M-05 pin: payload module `Kepler.LP.M05.T5852706227t0000` (packed .dat bound certificate). -/
theorem lpT5852706227t0000 : LpTerminalCertifiedPinned "5852706227_t0000" :=
  ⟨Kepler.LP.M05.T5852706227t0000.pin⟩

/-- `239135781833_t0000`（easy_5#309）
M-05 pin: payload module `Kepler.LP.M05.T239135781833t0000` (packed .dat bound certificate). -/
theorem lpT239135781833t0000 : LpTerminalCertifiedPinned "239135781833_t0000" :=
  ⟨Kepler.LP.M05.T239135781833t0000.pin⟩

/-- `201287529108_t0000`（easy_5#310）
M-05 pin: payload module `Kepler.LP.M05.T201287529108t0000` (packed .dat bound certificate). -/
theorem lpT201287529108t0000 : LpTerminalCertifiedPinned "201287529108_t0000" :=
  ⟨Kepler.LP.M05.T201287529108t0000.pin⟩

/-- `243361224803_t0000`（easy_5#311）
M-05 pin: payload module `Kepler.LP.M05.T243361224803t0000` (packed .dat bound certificate). -/
theorem lpT243361224803t0000 : LpTerminalCertifiedPinned "243361224803_t0000" :=
  ⟨Kepler.LP.M05.T243361224803t0000.pin⟩

/-- `236944072554_t0000`（easy_5#312）
M-05 pin: payload module `Kepler.LP.M05.T236944072554t0000` (packed .dat bound certificate). -/
theorem lpT236944072554t0000 : LpTerminalCertifiedPinned "236944072554_t0000" :=
  ⟨Kepler.LP.M05.T236944072554t0000.pin⟩

/-- `54915852311_t0000`（easy_5#313）
M-05 pin: payload module `Kepler.LP.M05.T54915852311t0000` (packed .dat bound certificate). -/
theorem lpT54915852311t0000 : LpTerminalCertifiedPinned "54915852311_t0000" :=
  ⟨Kepler.LP.M05.T54915852311t0000.pin⟩

/-- `201957936977_t0000`（easy_5#314）
M-05 pin: payload module `Kepler.LP.M05.T201957936977t0000` (packed .dat bound certificate). -/
theorem lpT201957936977t0000 : LpTerminalCertifiedPinned "201957936977_t0000" :=
  ⟨Kepler.LP.M05.T201957936977t0000.pin⟩

/-- `107392053641_t0000`（easy_5#315）
M-05 pin: payload module `Kepler.LP.M05.T107392053641t0000` (packed .dat bound certificate). -/
theorem lpT107392053641t0000 : LpTerminalCertifiedPinned "107392053641_t0000" :=
  ⟨Kepler.LP.M05.T107392053641t0000.pin⟩

/-- `81586802793_t0000`（easy_5#316）
M-05 pin: payload module `Kepler.LP.M05.T81586802793t0000` (packed .dat bound certificate). -/
theorem lpT81586802793t0000 : LpTerminalCertifiedPinned "81586802793_t0000" :=
  ⟨Kepler.LP.M05.T81586802793t0000.pin⟩

/-- `97817390914_t0000`（easy_5#317）
M-05 pin: payload module `Kepler.LP.M05.T97817390914t0000` (packed .dat bound certificate). -/
theorem lpT97817390914t0000 : LpTerminalCertifiedPinned "97817390914_t0000" :=
  ⟨Kepler.LP.M05.T97817390914t0000.pin⟩

/-- `81562416513_t0000`（easy_5#318）
M-05 pin: payload module `Kepler.LP.M05.T81562416513t0000` (packed .dat bound certificate). -/
theorem lpT81562416513t0000 : LpTerminalCertifiedPinned "81562416513_t0000" :=
  ⟨Kepler.LP.M05.T81562416513t0000.pin⟩

/-- `178823878300_t0000`（easy_5#319）
M-05 pin: payload module `Kepler.LP.M05.T178823878300t0000` (packed .dat bound certificate). -/
theorem lpT178823878300t0000 : LpTerminalCertifiedPinned "178823878300_t0000" :=
  ⟨Kepler.LP.M05.T178823878300t0000.pin⟩

/-- `150790238645_t0000`（easy_5#320）
M-05 pin: payload module `Kepler.LP.M05.T150790238645t0000` (packed .dat bound certificate). -/
theorem lpT150790238645t0000 : LpTerminalCertifiedPinned "150790238645_t0000" :=
  ⟨Kepler.LP.M05.T150790238645t0000.pin⟩

/-- `231868092493_t0000`（easy_5#321）
M-05 pin: payload module `Kepler.LP.M05.T231868092493t0000` (packed .dat bound certificate). -/
theorem lpT231868092493t0000 : LpTerminalCertifiedPinned "231868092493_t0000" :=
  ⟨Kepler.LP.M05.T231868092493t0000.pin⟩

/-- `211138960709_t0000`（easy_5#322）
M-05 pin: payload module `Kepler.LP.M05.T211138960709t0000` (packed .dat bound certificate). -/
theorem lpT211138960709t0000 : LpTerminalCertifiedPinned "211138960709_t0000" :=
  ⟨Kepler.LP.M05.T211138960709t0000.pin⟩

/-- `157074130405_t0000`（easy_5#323）
M-05 pin: payload module `Kepler.LP.M05.T157074130405t0000` (packed .dat bound certificate). -/
theorem lpT157074130405t0000 : LpTerminalCertifiedPinned "157074130405_t0000" :=
  ⟨Kepler.LP.M05.T157074130405t0000.pin⟩

/-- `146151144942_t0000`（easy_5#324）
M-05 pin: payload module `Kepler.LP.M05.T146151144942t0000` (packed .dat bound certificate). -/
theorem lpT146151144942t0000 : LpTerminalCertifiedPinned "146151144942_t0000" :=
  ⟨Kepler.LP.M05.T146151144942t0000.pin⟩

/-- `158555415810_t0000`（easy_5#325）
M-05 pin: payload module `Kepler.LP.M05.T158555415810t0000` (packed .dat bound certificate). -/
theorem lpT158555415810t0000 : LpTerminalCertifiedPinned "158555415810_t0000" :=
  ⟨Kepler.LP.M05.T158555415810t0000.pin⟩

/-- `160055344399_t0000`（easy_5#326）
M-05 pin: payload module `Kepler.LP.M05.T160055344399t0000` (packed .dat bound certificate). -/
theorem lpT160055344399t0000 : LpTerminalCertifiedPinned "160055344399_t0000" :=
  ⟨Kepler.LP.M05.T160055344399t0000.pin⟩

/-- `232487303146_t0000`（easy_5#327）
M-05 pin: payload module `Kepler.LP.M05.T232487303146t0000` (packed .dat bound certificate). -/
theorem lpT232487303146t0000 : LpTerminalCertifiedPinned "232487303146_t0000" :=
  ⟨Kepler.LP.M05.T232487303146t0000.pin⟩

/-- `11340377992_t0000`（easy_5#328）
M-05 pin: payload module `Kepler.LP.M05.T11340377992t0000` (packed .dat bound certificate). -/
theorem lpT11340377992t0000 : LpTerminalCertifiedPinned "11340377992_t0000" :=
  ⟨Kepler.LP.M05.T11340377992t0000.pin⟩

/-- `133056931908_t0000`（easy_5#329）
M-05 pin: payload module `Kepler.LP.M05.T133056931908t0000` (packed .dat bound certificate). -/
theorem lpT133056931908t0000 : LpTerminalCertifiedPinned "133056931908_t0000" :=
  ⟨Kepler.LP.M05.T133056931908t0000.pin⟩

/-- `167374378693_t0000`（easy_5#330）
M-05 pin: payload module `Kepler.LP.M05.T167374378693t0000` (packed .dat bound certificate). -/
theorem lpT167374378693t0000 : LpTerminalCertifiedPinned "167374378693_t0000" :=
  ⟨Kepler.LP.M05.T167374378693t0000.pin⟩

/-- `95301500263_t0000`（easy_5#331）
M-05 pin: payload module `Kepler.LP.M05.T95301500263t0000` (packed .dat bound certificate). -/
theorem lpT95301500263t0000 : LpTerminalCertifiedPinned "95301500263_t0000" :=
  ⟨Kepler.LP.M05.T95301500263t0000.pin⟩

/-- `46697471099_t0000`（easy_5#332）
M-05 pin: payload module `Kepler.LP.M05.T46697471099t0000` (packed .dat bound certificate). -/
theorem lpT46697471099t0000 : LpTerminalCertifiedPinned "46697471099_t0000" :=
  ⟨Kepler.LP.M05.T46697471099t0000.pin⟩

/-- `225552696590_t0000`（easy_5#333）
M-05 pin: payload module `Kepler.LP.M05.T225552696590t0000` (packed .dat bound certificate). -/
theorem lpT225552696590t0000 : LpTerminalCertifiedPinned "225552696590_t0000" :=
  ⟨Kepler.LP.M05.T225552696590t0000.pin⟩

/-- `171116413036_t0000`（easy_5#334）
M-05 pin: payload module `Kepler.LP.M05.T171116413036t0000` (packed .dat bound certificate). -/
theorem lpT171116413036t0000 : LpTerminalCertifiedPinned "171116413036_t0000" :=
  ⟨Kepler.LP.M05.T171116413036t0000.pin⟩

/-- `230577343093_t0000`（easy_5#335）
M-05 pin: payload module `Kepler.LP.M05.T230577343093t0000` (packed .dat bound certificate). -/
theorem lpT230577343093t0000 : LpTerminalCertifiedPinned "230577343093_t0000" :=
  ⟨Kepler.LP.M05.T230577343093t0000.pin⟩

/-- `243540922289_t0000`（easy_5#336）
M-05 pin: payload module `Kepler.LP.M05.T243540922289t0000` (packed .dat bound certificate). -/
theorem lpT243540922289t0000 : LpTerminalCertifiedPinned "243540922289_t0000" :=
  ⟨Kepler.LP.M05.T243540922289t0000.pin⟩

/-- `127431969849_t0000`（easy_5#337）
M-05 pin: payload module `Kepler.LP.M05.T127431969849t0000` (packed .dat bound certificate). -/
theorem lpT127431969849t0000 : LpTerminalCertifiedPinned "127431969849_t0000" :=
  ⟨Kepler.LP.M05.T127431969849t0000.pin⟩

/-- `2777463387_t0000`（easy_5#338）
M-05 pin: payload module `Kepler.LP.M05.T2777463387t0000` (packed .dat bound certificate). -/
theorem lpT2777463387t0000 : LpTerminalCertifiedPinned "2777463387_t0000" :=
  ⟨Kepler.LP.M05.T2777463387t0000.pin⟩

/-- `54356924596_t0000`（easy_5#339）
M-05 pin: payload module `Kepler.LP.M05.T54356924596t0000` (packed .dat bound certificate). -/
theorem lpT54356924596t0000 : LpTerminalCertifiedPinned "54356924596_t0000" :=
  ⟨Kepler.LP.M05.T54356924596t0000.pin⟩

/-- `99642670152_t0000`（easy_5#340）
M-05 pin: payload module `Kepler.LP.M05.T99642670152t0000` (packed .dat bound certificate). -/
theorem lpT99642670152t0000 : LpTerminalCertifiedPinned "99642670152_t0000" :=
  ⟨Kepler.LP.M05.T99642670152t0000.pin⟩

/-- `30314995508_t0000`（easy_5#341）
M-05 pin: payload module `Kepler.LP.M05.T30314995508t0000` (packed .dat bound certificate). -/
theorem lpT30314995508t0000 : LpTerminalCertifiedPinned "30314995508_t0000" :=
  ⟨Kepler.LP.M05.T30314995508t0000.pin⟩

/-- `85883055107_t0000`（easy_5#342）
M-05 pin: payload module `Kepler.LP.M05.T85883055107t0000` (packed .dat bound certificate). -/
theorem lpT85883055107t0000 : LpTerminalCertifiedPinned "85883055107_t0000" :=
  ⟨Kepler.LP.M05.T85883055107t0000.pin⟩

/-- `180654947387_t0000`（easy_5#343）
M-05 pin: payload module `Kepler.LP.M05.T180654947387t0000` (packed .dat bound certificate). -/
theorem lpT180654947387t0000 : LpTerminalCertifiedPinned "180654947387_t0000" :=
  ⟨Kepler.LP.M05.T180654947387t0000.pin⟩

/-- `138886801540_t0000`（easy_5#344）
M-05 pin: payload module `Kepler.LP.M05.T138886801540t0000` (packed .dat bound certificate). -/
theorem lpT138886801540t0000 : LpTerminalCertifiedPinned "138886801540_t0000" :=
  ⟨Kepler.LP.M05.T138886801540t0000.pin⟩

/-- `200687361476_t0000`（easy_5#345）
M-05 pin: payload module `Kepler.LP.M05.T200687361476t0000` (packed .dat bound certificate). -/
theorem lpT200687361476t0000 : LpTerminalCertifiedPinned "200687361476_t0000" :=
  ⟨Kepler.LP.M05.T200687361476t0000.pin⟩

/-- `99556884828_t0000`（easy_5#346）
M-05 pin: payload module `Kepler.LP.M05.T99556884828t0000` (packed .dat bound certificate). -/
theorem lpT99556884828t0000 : LpTerminalCertifiedPinned "99556884828_t0000" :=
  ⟨Kepler.LP.M05.T99556884828t0000.pin⟩

/-- `96527532864_t0000`（easy_5#347）
M-05 pin: payload module `Kepler.LP.M05.T96527532864t0000` (packed .dat bound certificate). -/
theorem lpT96527532864t0000 : LpTerminalCertifiedPinned "96527532864_t0000" :=
  ⟨Kepler.LP.M05.T96527532864t0000.pin⟩

/-- `124389853753_t0000`（easy_5#348）
M-05 pin: payload module `Kepler.LP.M05.T124389853753t0000` (packed .dat bound certificate). -/
theorem lpT124389853753t0000 : LpTerminalCertifiedPinned "124389853753_t0000" :=
  ⟨Kepler.LP.M05.T124389853753t0000.pin⟩

/-- `139720369696_t0000`（easy_5#349）
M-05 pin: payload module `Kepler.LP.M05.T139720369696t0000` (packed .dat bound certificate). -/
theorem lpT139720369696t0000 : LpTerminalCertifiedPinned "139720369696_t0000" :=
  ⟨Kepler.LP.M05.T139720369696t0000.pin⟩

/-- `65651661257_t0000`（easy_5#350）
M-05 pin: payload module `Kepler.LP.M05.T65651661257t0000` (packed .dat bound certificate). -/
theorem lpT65651661257t0000 : LpTerminalCertifiedPinned "65651661257_t0000" :=
  ⟨Kepler.LP.M05.T65651661257t0000.pin⟩

/-- `141340430976_t0000`（easy_5#351）
M-05 pin: payload module `Kepler.LP.M05.T141340430976t0000` (packed .dat bound certificate). -/
theorem lpT141340430976t0000 : LpTerminalCertifiedPinned "141340430976_t0000" :=
  ⟨Kepler.LP.M05.T141340430976t0000.pin⟩

/-- `115712674186_t0000`（easy_5#352）
M-05 pin: payload module `Kepler.LP.M05.T115712674186t0000` (packed .dat bound certificate). -/
theorem lpT115712674186t0000 : LpTerminalCertifiedPinned "115712674186_t0000" :=
  ⟨Kepler.LP.M05.T115712674186t0000.pin⟩

/-- `71719309250_t0000`（easy_5#353）
M-05 pin: payload module `Kepler.LP.M05.T71719309250t0000` (packed .dat bound certificate). -/
theorem lpT71719309250t0000 : LpTerminalCertifiedPinned "71719309250_t0000" :=
  ⟨Kepler.LP.M05.T71719309250t0000.pin⟩

/-- `140106492067_t0000`（easy_5#354）
M-05 pin: payload module `Kepler.LP.M05.T140106492067t0000` (packed .dat bound certificate). -/
theorem lpT140106492067t0000 : LpTerminalCertifiedPinned "140106492067_t0000" :=
  ⟨Kepler.LP.M05.T140106492067t0000.pin⟩

/-- `16237621155_t0000`（easy_5#355）
M-05 pin: payload module `Kepler.LP.M05.T16237621155t0000` (packed .dat bound certificate). -/
theorem lpT16237621155t0000 : LpTerminalCertifiedPinned "16237621155_t0000" :=
  ⟨Kepler.LP.M05.T16237621155t0000.pin⟩

/-- `229094974350_t0000`（easy_5#356）
M-05 pin: payload module `Kepler.LP.M05.T229094974350t0000` (packed .dat bound certificate). -/
theorem lpT229094974350t0000 : LpTerminalCertifiedPinned "229094974350_t0000" :=
  ⟨Kepler.LP.M05.T229094974350t0000.pin⟩

/-- `109565496705_t0000`（easy_5#358）
M-05 pin: payload module `Kepler.LP.M05.T109565496705t0000` (packed .dat bound certificate). -/
theorem lpT109565496705t0000 : LpTerminalCertifiedPinned "109565496705_t0000" :=
  ⟨Kepler.LP.M05.T109565496705t0000.pin⟩

/-- `69894700623_t0000`（easy_5#359）
M-05 pin: payload module `Kepler.LP.M05.T69894700623t0000` (packed .dat bound certificate). -/
theorem lpT69894700623t0000 : LpTerminalCertifiedPinned "69894700623_t0000" :=
  ⟨Kepler.LP.M05.T69894700623t0000.pin⟩

/-- `131245662162_t0000`（easy_5#360）
M-05 pin: payload module `Kepler.LP.M05.T131245662162t0000` (packed .dat bound certificate). -/
theorem lpT131245662162t0000 : LpTerminalCertifiedPinned "131245662162_t0000" :=
  ⟨Kepler.LP.M05.T131245662162t0000.pin⟩

/-- `8054087597_t0000`（easy_5#361）
M-05 pin: payload module `Kepler.LP.M05.T8054087597t0000` (packed .dat bound certificate). -/
theorem lpT8054087597t0000 : LpTerminalCertifiedPinned "8054087597_t0000" :=
  ⟨Kepler.LP.M05.T8054087597t0000.pin⟩

/-- `245269771730_t0000`（easy_5#362）
M-05 pin: payload module `Kepler.LP.M05.T245269771730t0000` (packed .dat bound certificate). -/
theorem lpT245269771730t0000 : LpTerminalCertifiedPinned "245269771730_t0000" :=
  ⟨Kepler.LP.M05.T245269771730t0000.pin⟩

/-- `204095129380_t0000`（easy_5#363）
M-05 pin: payload module `Kepler.LP.M05.T204095129380t0000` (packed .dat bound certificate). -/
theorem lpT204095129380t0000 : LpTerminalCertifiedPinned "204095129380_t0000" :=
  ⟨Kepler.LP.M05.T204095129380t0000.pin⟩

/-- `113773301806_t0000`（easy_5#364）
M-05 pin: payload module `Kepler.LP.M05.T113773301806t0000` (packed .dat bound certificate). -/
theorem lpT113773301806t0000 : LpTerminalCertifiedPinned "113773301806_t0000" :=
  ⟨Kepler.LP.M05.T113773301806t0000.pin⟩

/-- `143687197466_t0000`（easy_5#365）
M-05 pin: payload module `Kepler.LP.M05.T143687197466t0000` (packed .dat bound certificate). -/
theorem lpT143687197466t0000 : LpTerminalCertifiedPinned "143687197466_t0000" :=
  ⟨Kepler.LP.M05.T143687197466t0000.pin⟩

/-- `226628036249_t0000`（easy_5#366）
M-05 pin: payload module `Kepler.LP.M05.T226628036249t0000` (packed .dat bound certificate). -/
theorem lpT226628036249t0000 : LpTerminalCertifiedPinned "226628036249_t0000" :=
  ⟨Kepler.LP.M05.T226628036249t0000.pin⟩

theorem lpAllRoot60Pinned : AllLpTerminalCertifiedPinned lpRootIds60 := by
  intro id hid
  simp only [lpRootIds60, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT116576383782t0000
  rcases hid with rfl | hid
  · exact lpT199283967329t0000
  rcases hid with rfl | hid
  · exact lpT65124317149t0000
  rcases hid with rfl | hid
  · exact lpT145811607081t0000
  rcases hid with rfl | hid
  · exact lpT28419206092t0000
  rcases hid with rfl | hid
  · exact lpT146622249279t0000
  rcases hid with rfl | hid
  · exact lpT29009105885t0000
  rcases hid with rfl | hid
  · exact lpT240622740879t0000
  rcases hid with rfl | hid
  · exact lpT200595769866t0000
  rcases hid with rfl | hid
  · exact lpT172163305286t0000
  rcases hid with rfl | hid
  · exact lpT8775421730t0000
  rcases hid with rfl | hid
  · exact lpT243706418135t0000
  rcases hid with rfl | hid
  · exact lpT72707759530t0000
  rcases hid with rfl | hid
  · exact lpT228739409069t0000
  rcases hid with rfl | hid
  · exact lpT51708197174t0000
  rcases hid with rfl | hid
  · exact lpT88639237158t0000
  rcases hid with rfl | hid
  · exact lpT113043203879t0000
  rcases hid with rfl | hid
  · exact lpT231944613653t0000
  rcases hid with rfl | hid
  · exact lpT98966694595t0000
  rcases hid with rfl | hid
  · exact lpT183938945683t0000
  rcases hid with rfl | hid
  · exact lpT174754410619t0000
  rcases hid with rfl | hid
  · exact lpT247225995694t0000
  rcases hid with rfl | hid
  · exact lpT92389680613t0000
  rcases hid with rfl | hid
  · exact lpT88940616946t0000
  rcases hid with rfl | hid
  · exact lpT6837788058t0000
  rcases hid with rfl | hid
  · exact lpT164209889755t0000
  rcases hid with rfl | hid
  · exact lpT90243891615t0000
  rcases hid with rfl | hid
  · exact lpT196234590395t0000
  rcases hid with rfl | hid
  · exact lpT170783110224t0000
  rcases hid with rfl | hid
  · exact lpT207759144032t0000
  rcases hid with rfl | hid
  · exact lpT202385890457t0000
  rcases hid with rfl | hid
  · exact lpT12738698244t0000
  rcases hid with rfl | hid
  · exact lpT177302817157t0000
  rcases hid with rfl | hid
  · exact lpT75867788633t0000
  rcases hid with rfl | hid
  · exact lpT99431402807t0000
  rcases hid with rfl | hid
  · exact lpT156386529548t0000
  rcases hid with rfl | hid
  · exact lpT210741075940t0000
  rcases hid with rfl | hid
  · exact lpT222757065794t0000
  rcases hid with rfl | hid
  · exact lpT150645676902t0000
  rcases hid with rfl | hid
  · exact lpT148675260376t0000
  rcases hid with rfl | hid
  · exact lpT236749284608t0000
  rcases hid with rfl | hid
  · exact lpT195114047822t0000
  rcases hid with rfl | hid
  · exact lpT76679078486t0000
  rcases hid with rfl | hid
  · exact lpT85481075005t0000
  rcases hid with rfl | hid
  · exact lpT144235827311t0000
  rcases hid with rfl | hid
  · exact lpT64054923314t0000
  rcases hid with rfl | hid
  · exact lpT177486441407t0000
  rcases hid with rfl | hid
  · exact lpT168888497284t0000
  rcases hid with rfl | hid
  · exact lpT66307190582t0000
  rcases hid with rfl | hid
  · exact lpT25181082919t0000
  rcases hid with rfl | hid
  · exact lpT34535910599t0000
  rcases hid with rfl | hid
  · exact lpT90197128452t0000
  rcases hid with rfl | hid
  · exact lpT137979717878t0000
  rcases hid with rfl | hid
  · exact lpT188057045334t0000
  rcases hid with rfl | hid
  · exact lpT48361881199t0000
  rcases hid with rfl | hid
  · exact lpT212960227547t0000
  rcases hid with rfl | hid
  · exact lpT244879452405t0000
  rcases hid with rfl | hid
  · exact lpT99483498782t0000
  rcases hid with rfl | hid
  · exact lpT202619542119t0000
  rcases hid with rfl | hid
  · exact lpT129156769793t0000
  rcases hid with rfl | hid
  · exact lpT212592805741t0000
  rcases hid with rfl | hid
  · exact lpT119681073739t0000
  rcases hid with rfl | hid
  · exact lpT150173597295t0000
  rcases hid with rfl | hid
  · exact lpT16670271054t0000
  rcases hid with rfl | hid
  · exact lpT51191341868t0000
  rcases hid with rfl | hid
  · exact lpT188521117811t0000
  rcases hid with rfl | hid
  · exact lpT104157517589t0000
  rcases hid with rfl | hid
  · exact lpT65768390617t0000
  rcases hid with rfl | hid
  · exact lpT242601293604t0000
  rcases hid with rfl | hid
  · exact lpT88703447696t0000
  rcases hid with rfl | hid
  · exact lpT214792257651t0000
  rcases hid with rfl | hid
  · exact lpT198903373761t0000
  rcases hid with rfl | hid
  · exact lpT78435110665t0000
  rcases hid with rfl | hid
  · exact lpT58360714894t0000
  rcases hid with rfl | hid
  · exact lpT146836476772t0000
  rcases hid with rfl | hid
  · exact lpT8054795688t0000
  rcases hid with rfl | hid
  · exact lpT126587069236t0000
  rcases hid with rfl | hid
  · exact lpT118472577861t0000
  rcases hid with rfl | hid
  · exact lpT22995839393t0000
  rcases hid with rfl | hid
  · exact lpT13873304273t0000
  rcases hid with rfl | hid
  · exact lpT209198319088t0000
  rcases hid with rfl | hid
  · exact lpT248661965403t0000
  rcases hid with rfl | hid
  · exact lpT240702248078t0000
  rcases hid with rfl | hid
  · exact lpT144518377943t0000
  rcases hid with rfl | hid
  · exact lpT138155013194t0000
  rcases hid with rfl | hid
  · exact lpT165120873417t0000
  rcases hid with rfl | hid
  · exact lpT125197048375t0000
  rcases hid with rfl | hid
  · exact lpT110961808327t0000
  rcases hid with rfl | hid
  · exact lpT218749736984t0000
  rcases hid with rfl | hid
  · exact lpT145721284956t0000
  rcases hid with rfl | hid
  · exact lpT23261875540t0000
  rcases hid with rfl | hid
  · exact lpT196144419024t0000
  rcases hid with rfl | hid
  · exact lpT88454658049t0000
  rcases hid with rfl | hid
  · exact lpT67314416696t0000
  rcases hid with rfl | hid
  · exact lpT28690520288t0000
  rcases hid with rfl | hid
  · exact lpT58199189176t0000
  rcases hid with rfl | hid
  · exact lpT37783848885t0000
  rcases hid with rfl | hid
  · exact lpT30622660050t0000
  rcases hid with rfl | hid
  · exact lpT117477879059t0000
  rcases hid with rfl | hid
  · exact lpT210585997290t0000
  rcases hid with rfl | hid
  · exact lpT194133779524t0000
  rcases hid with rfl | hid
  · exact lpT37015039909t0000
  rcases hid with rfl | hid
  · exact lpT156533807299t0000
  rcases hid with rfl | hid
  · exact lpT9827476536t0000
  rcases hid with rfl | hid
  · exact lpT167165093622t0000
  rcases hid with rfl | hid
  · exact lpT32261623806t0000
  rcases hid with rfl | hid
  · exact lpT87325314514t0000
  rcases hid with rfl | hid
  · exact lpT45651889068t0000
  rcases hid with rfl | hid
  · exact lpT142237730693t0000
  rcases hid with rfl | hid
  · exact lpT164433748386t0000
  rcases hid with rfl | hid
  · exact lpT151583169584t0000
  rcases hid with rfl | hid
  · exact lpT218517984974t0000
  rcases hid with rfl | hid
  · exact lpT173152634646t0000
  rcases hid with rfl | hid
  · exact lpT183965350641t0000
  rcases hid with rfl | hid
  · exact lpT48468260326t0000
  rcases hid with rfl | hid
  · exact lpT70973274211t0000
  rcases hid with rfl | hid
  · exact lpT225274181108t0000
  rcases hid with rfl | hid
  · exact lpT93911903084t0000
  rcases hid with rfl | hid
  · exact lpT237245943006t0000
  rcases hid with rfl | hid
  · exact lpT12796253796t0000
  rcases hid with rfl | hid
  · exact lpT217315764152t0000
  rcases hid with rfl | hid
  · exact lpT66624975577t0000
  rcases hid with rfl | hid
  · exact lpT118878390604t0000
  rcases hid with rfl | hid
  · exact lpT140495683650t0000
  rcases hid with rfl | hid
  · exact lpT213445926777t0000
  rcases hid with rfl | hid
  · exact lpT27746858231t0000
  rcases hid with rfl | hid
  · exact lpT222391747433t0000
  rcases hid with rfl | hid
  · exact lpT113520798201t0000
  rcases hid with rfl | hid
  · exact lpT190171930955t0000
  rcases hid with rfl | hid
  · exact lpT164696162452t0000
  rcases hid with rfl | hid
  · exact lpT33465480939t0000
  rcases hid with rfl | hid
  · exact lpT232004476999t0000
  rcases hid with rfl | hid
  · exact lpT248947587951t0000
  rcases hid with rfl | hid
  · exact lpT173824666954t0000
  rcases hid with rfl | hid
  · exact lpT194754831821t0000
  rcases hid with rfl | hid
  · exact lpT4280244602t0000
  rcases hid with rfl | hid
  · exact lpT73992553402t0000
  rcases hid with rfl | hid
  · exact lpT242234448144t0000
  rcases hid with rfl | hid
  · exact lpT168919098870t0000
  rcases hid with rfl | hid
  · exact lpT110498508218t0000
  rcases hid with rfl | hid
  · exact lpT50848771940t0000
  rcases hid with rfl | hid
  · exact lpT109483273225t0000
  rcases hid with rfl | hid
  · exact lpT30672107566t0000
  rcases hid with rfl | hid
  · exact lpT141469120296t0000
  rcases hid with rfl | hid
  · exact lpT149632332395t0000
  rcases hid with rfl | hid
  · exact lpT83941299916t0000
  rcases hid with rfl | hid
  · exact lpT40303362350t0000
  rcases hid with rfl | hid
  · exact lpT134089348637t0000
  rcases hid with rfl | hid
  · exact lpT102861195412t0000
  rcases hid with rfl | hid
  · exact lpT238093464395t0000
  rcases hid with rfl | hid
  · exact lpT125504835623t0000
  rcases hid with rfl | hid
  · exact lpT136799360462t0000
  rcases hid with rfl | hid
  · exact lpT212449543509t0000
  rcases hid with rfl | hid
  · exact lpT56634533059t0000
  rcases hid with rfl | hid
  · exact lpT205822810924t0000
  rcases hid with rfl | hid
  · exact lpT3899541991t0000
  rcases hid with rfl | hid
  · exact lpT241734008242t0000
  rcases hid with rfl | hid
  · exact lpT93244525999t0000
  rcases hid with rfl | hid
  · exact lpT100485347241t0000
  rcases hid with rfl | hid
  · exact lpT245415179301t0000
  rcases hid with rfl | hid
  · exact lpT181228464340t0000
  rcases hid with rfl | hid
  · exact lpT107897735053t0000
  rcases hid with rfl | hid
  · exact lpT214947840916t0000
  rcases hid with rfl | hid
  · exact lpT243861263731t0000
  rcases hid with rfl | hid
  · exact lpT163501927916t0000
  rcases hid with rfl | hid
  · exact lpT16329266379t0000
  rcases hid with rfl | hid
  · exact lpT117726625416t0000
  rcases hid with rfl | hid
  · exact lpT219238918816t0000
  rcases hid with rfl | hid
  · exact lpT80818154594t0000
  rcases hid with rfl | hid
  · exact lpT163701005895t0000
  rcases hid with rfl | hid
  · exact lpT245817032986t0000
  rcases hid with rfl | hid
  · exact lpT35353114477t0000
  rcases hid with rfl | hid
  · exact lpT64579143539t0000
  rcases hid with rfl | hid
  · exact lpT124789027108t0000
  rcases hid with rfl | hid
  · exact lpT172630012274t0000
  rcases hid with rfl | hid
  · exact lpT59090255142t0000
  rcases hid with rfl | hid
  · exact lpT153532904200t0000
  rcases hid with rfl | hid
  · exact lpT16714689758t0000
  rcases hid with rfl | hid
  · exact lpT115269121574t0000
  rcases hid with rfl | hid
  · exact lpT35422075375t0000
  rcases hid with rfl | hid
  · exact lpT139437089955t0000
  rcases hid with rfl | hid
  · exact lpT69825202279t0000
  rcases hid with rfl | hid
  · exact lpT39514956625t0000
  rcases hid with rfl | hid
  · exact lpT97504643064t0000
  rcases hid with rfl | hid
  · exact lpT172355827t0000
  rcases hid with rfl | hid
  · exact lpT143300512393t0000
  rcases hid with rfl | hid
  · exact lpT73524064978t0000
  rcases hid with rfl | hid
  · exact lpT157967238326t0000
  rcases hid with rfl | hid
  · exact lpT42321977439t0000
  rcases hid with rfl | hid
  · exact lpT26310612828t0000
  rcases hid with rfl | hid
  · exact lpT226222629149t0000
  rcases hid with rfl | hid
  · exact lpT135976959272t0000
  rcases hid with rfl | hid
  · exact lpT5852706227t0000
  rcases hid with rfl | hid
  · exact lpT239135781833t0000
  rcases hid with rfl | hid
  · exact lpT201287529108t0000
  rcases hid with rfl | hid
  · exact lpT243361224803t0000
  rcases hid with rfl | hid
  · exact lpT236944072554t0000
  rcases hid with rfl | hid
  · exact lpT54915852311t0000
  rcases hid with rfl | hid
  · exact lpT201957936977t0000
  rcases hid with rfl | hid
  · exact lpT107392053641t0000
  rcases hid with rfl | hid
  · exact lpT81586802793t0000
  rcases hid with rfl | hid
  · exact lpT97817390914t0000
  rcases hid with rfl | hid
  · exact lpT81562416513t0000
  rcases hid with rfl | hid
  · exact lpT178823878300t0000
  rcases hid with rfl | hid
  · exact lpT150790238645t0000
  rcases hid with rfl | hid
  · exact lpT231868092493t0000
  rcases hid with rfl | hid
  · exact lpT211138960709t0000
  rcases hid with rfl | hid
  · exact lpT157074130405t0000
  rcases hid with rfl | hid
  · exact lpT146151144942t0000
  rcases hid with rfl | hid
  · exact lpT158555415810t0000
  rcases hid with rfl | hid
  · exact lpT160055344399t0000
  rcases hid with rfl | hid
  · exact lpT232487303146t0000
  rcases hid with rfl | hid
  · exact lpT11340377992t0000
  rcases hid with rfl | hid
  · exact lpT133056931908t0000
  rcases hid with rfl | hid
  · exact lpT167374378693t0000
  rcases hid with rfl | hid
  · exact lpT95301500263t0000
  rcases hid with rfl | hid
  · exact lpT46697471099t0000
  rcases hid with rfl | hid
  · exact lpT225552696590t0000
  rcases hid with rfl | hid
  · exact lpT171116413036t0000
  rcases hid with rfl | hid
  · exact lpT230577343093t0000
  rcases hid with rfl | hid
  · exact lpT243540922289t0000
  rcases hid with rfl | hid
  · exact lpT127431969849t0000
  rcases hid with rfl | hid
  · exact lpT2777463387t0000
  rcases hid with rfl | hid
  · exact lpT54356924596t0000
  rcases hid with rfl | hid
  · exact lpT99642670152t0000
  rcases hid with rfl | hid
  · exact lpT30314995508t0000
  rcases hid with rfl | hid
  · exact lpT85883055107t0000
  rcases hid with rfl | hid
  · exact lpT180654947387t0000
  rcases hid with rfl | hid
  · exact lpT138886801540t0000
  rcases hid with rfl | hid
  · exact lpT200687361476t0000
  rcases hid with rfl | hid
  · exact lpT99556884828t0000
  rcases hid with rfl | hid
  · exact lpT96527532864t0000
  rcases hid with rfl | hid
  · exact lpT124389853753t0000
  rcases hid with rfl | hid
  · exact lpT139720369696t0000
  rcases hid with rfl | hid
  · exact lpT65651661257t0000
  rcases hid with rfl | hid
  · exact lpT141340430976t0000
  rcases hid with rfl | hid
  · exact lpT115712674186t0000
  rcases hid with rfl | hid
  · exact lpT71719309250t0000
  rcases hid with rfl | hid
  · exact lpT140106492067t0000
  rcases hid with rfl | hid
  · exact lpT16237621155t0000
  rcases hid with rfl | hid
  · exact lpT229094974350t0000
  rcases hid with rfl | hid
  · exact lpT109565496705t0000
  rcases hid with rfl | hid
  · exact lpT69894700623t0000
  rcases hid with rfl | hid
  · exact lpT131245662162t0000
  rcases hid with rfl | hid
  · exact lpT8054087597t0000
  rcases hid with rfl | hid
  · exact lpT245269771730t0000
  rcases hid with rfl | hid
  · exact lpT204095129380t0000
  rcases hid with rfl | hid
  · exact lpT113773301806t0000
  rcases hid with rfl | hid
  · exact lpT143687197466t0000
  rcases hid with rfl | hnil
  · exact lpT226628036249t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot60 : AllLpTerminalCertified lpRootIds60 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot60Pinned

end Kepler.Text.LP
