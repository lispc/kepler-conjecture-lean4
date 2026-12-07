/-
  Kepler/Text/LP/LPLeafRoot41 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T243802548062t0000
import Kepler.LP.M05.T215707283446t0000
import Kepler.LP.M05.T82647939417t0000
import Kepler.LP.M05.T59252503025t0000
import Kepler.LP.M05.T210585990452t0000
import Kepler.LP.M05.T52530238618t0000
import Kepler.LP.M05.T224404987567t0000
import Kepler.LP.M05.T233931341779t0000
import Kepler.LP.M05.T68882847264t0000
import Kepler.LP.M05.T21954985267t0000
import Kepler.LP.M05.T23719841937t0000
import Kepler.LP.M05.T133920621053t0000
import Kepler.LP.M05.T200110452969t0000
import Kepler.LP.M05.T248401964543t0000
import Kepler.LP.M05.T12628310519t0000
import Kepler.LP.M05.T25417588844t0000
import Kepler.LP.M05.T200239991907t0000
import Kepler.LP.M05.T190035056745t0000
import Kepler.LP.M05.T139650491334t0000
import Kepler.LP.M05.T200319117099t0000
import Kepler.LP.M05.T83523524252t0000
import Kepler.LP.M05.T731083798t0000
import Kepler.LP.M05.T15735698577t0000
import Kepler.LP.M05.T225505222787t0000
import Kepler.LP.M05.T208504187711t0000
import Kepler.LP.M05.T167484272393t0000
import Kepler.LP.M05.T219434806619t0000
import Kepler.LP.M05.T8897472442t0000
import Kepler.LP.M05.T128818756350t0000
import Kepler.LP.M05.T150040755629t0000
import Kepler.LP.M05.T201382513238t0000
import Kepler.LP.M05.T49475645466t0000
import Kepler.LP.M05.T217423679139t0000
import Kepler.LP.M05.T196969108343t0000
import Kepler.LP.M05.T116325797642t0000
import Kepler.LP.M05.T168425472272t0000
import Kepler.LP.M05.T28875191168t0000
import Kepler.LP.M05.T143022559965t0000
import Kepler.LP.M05.T147568715907t0000
import Kepler.LP.M05.T61774001934t0000
import Kepler.LP.M05.T244215862676t0000
import Kepler.LP.M05.T81730311588t0000
import Kepler.LP.M05.T80631560903t0000
import Kepler.LP.M05.T212413490099t0000
import Kepler.LP.M05.T141478386103t0000
import Kepler.LP.M05.T141354223598t0000
import Kepler.LP.M05.T135680130401t0000
import Kepler.LP.M05.T196908107471t0000
import Kepler.LP.M05.T38936065623t0000
import Kepler.LP.M05.T69668621471t0000
import Kepler.LP.M05.T7620574145t0000
import Kepler.LP.M05.T170009087735t0000
import Kepler.LP.M05.T248016558252t0000
import Kepler.LP.M05.T102132845996t0000
import Kepler.LP.M05.T117078349495t0000
import Kepler.LP.M05.T83605856392t0000
import Kepler.LP.M05.T178838499186t0000
import Kepler.LP.M05.T199414018580t0000
import Kepler.LP.M05.T125707065788t0000
import Kepler.LP.M05.T159325848889t0000
import Kepler.LP.M05.T57955456339t0000
import Kepler.LP.M05.T191316614477t0000
import Kepler.LP.M05.T175565051993t0000
import Kepler.LP.M05.T159723585718t0000
import Kepler.LP.M05.T111229890129t0000
import Kepler.LP.M05.T70264503902t0000
import Kepler.LP.M05.T104973690672t0000
import Kepler.LP.M05.T78426220344t0000
import Kepler.LP.M05.T240151417111t0000
import Kepler.LP.M05.T178004845615t0000
import Kepler.LP.M05.T58712115115t0000
import Kepler.LP.M05.T72680688846t0000
import Kepler.LP.M05.T181785926632t0000
import Kepler.LP.M05.T17913105334t0000
import Kepler.LP.M05.T104845398266t0000
import Kepler.LP.M05.T93775581979t0000
import Kepler.LP.M05.T50225184725t0000
import Kepler.LP.M05.T96605542990t0000
import Kepler.LP.M05.T51673637011t0000
import Kepler.LP.M05.T208769044624t0000
import Kepler.LP.M05.T218172227719t0000
import Kepler.LP.M05.T137726772122t0000
import Kepler.LP.M05.T62948341495t0000
import Kepler.LP.M05.T214310827311t0000
import Kepler.LP.M05.T207637696372t0000
import Kepler.LP.M05.T138739181148t0000
import Kepler.LP.M05.T147860192551t0000
import Kepler.LP.M05.T119526845834t0000
import Kepler.LP.M05.T88838664232t0000
import Kepler.LP.M05.T70058884915t0000
import Kepler.LP.M05.T36975098404t0000
import Kepler.LP.M05.T88456464651t0000
import Kepler.LP.M05.T8514727350t0000
import Kepler.LP.M05.T75409775889t0000
import Kepler.LP.M05.T152202724840t0000
import Kepler.LP.M05.T124959526587t0000
import Kepler.LP.M05.T59722879357t0000
import Kepler.LP.M05.T84290972160t0000
import Kepler.LP.M05.T22357724146t0000
import Kepler.LP.M05.T9079003611t0000
import Kepler.LP.M05.T242892221570t0000
import Kepler.LP.M05.T98159397651t0000
import Kepler.LP.M05.T115068684489t0000
import Kepler.LP.M05.T216499679653t0000
import Kepler.LP.M05.T188326599078t0000
import Kepler.LP.M05.T68751656918t0000
import Kepler.LP.M05.T159436839556t0000
import Kepler.LP.M05.T136429684511t0000
import Kepler.LP.M05.T54711370078t0000
import Kepler.LP.M05.T58756034963t0000
import Kepler.LP.M05.T142038112250t0000
import Kepler.LP.M05.T104761462427t0000
import Kepler.LP.M05.T13694592027t0000
import Kepler.LP.M05.T7991774415t0000
import Kepler.LP.M05.T142806465362t0000
import Kepler.LP.M05.T20377537772t0000
import Kepler.LP.M05.T154195450964t0000
import Kepler.LP.M05.T151256028824t0000
import Kepler.LP.M05.T196436767492t0000
import Kepler.LP.M05.T55398131908t0000
import Kepler.LP.M05.T210578763784t0000
import Kepler.LP.M05.T18615221474t0000
import Kepler.LP.M05.T179227633643t0000
import Kepler.LP.M05.T67488603746t0000
import Kepler.LP.M05.T177696000082t0000
import Kepler.LP.M05.T72606614090t0000
import Kepler.LP.M05.T185416828236t0000
import Kepler.LP.M05.T21944588906t0000
import Kepler.LP.M05.T21739426724t0000
import Kepler.LP.M05.T33150180584t0000
import Kepler.LP.M05.T112478326513t0000
import Kepler.LP.M05.T100291477490t0000
import Kepler.LP.M05.T92690215572t0000
import Kepler.LP.M05.T155692091145t0000
import Kepler.LP.M05.T159886477543t0000
import Kepler.LP.M05.T27482537105t0000
import Kepler.LP.M05.T217502399307t0000
import Kepler.LP.M05.T173313254573t0000
import Kepler.LP.M05.T123092866696t0000
import Kepler.LP.M05.T224485322007t0000
import Kepler.LP.M05.T134318412255t0000
import Kepler.LP.M05.T8627846103t0000
import Kepler.LP.M05.T124001725592t0000
import Kepler.LP.M05.T141880686044t0000
import Kepler.LP.M05.T106886501491t0000
import Kepler.LP.M05.T7846797978t0000
import Kepler.LP.M05.T184344365357t0000
import Kepler.LP.M05.T136835893355t0000
import Kepler.LP.M05.T231201611462t0000
import Kepler.LP.M05.T210464697008t0000
import Kepler.LP.M05.T49177776291t0000
import Kepler.LP.M05.T13526439599t0000
import Kepler.LP.M05.T105291366819t0000
import Kepler.LP.M05.T248811231904t0000
import Kepler.LP.M05.T150371818305t0000
import Kepler.LP.M05.T110988063182t0000
import Kepler.LP.M05.T33294116095t0000
import Kepler.LP.M05.T11314371199t0000
import Kepler.LP.M05.T12095017992t0000
import Kepler.LP.M05.T122273511313t0000
import Kepler.LP.M05.T87537084722t0000
import Kepler.LP.M05.T239219176189t0000
import Kepler.LP.M05.T3559525185t0000
import Kepler.LP.M05.T224983861543t0000
import Kepler.LP.M05.T191820053855t0000
import Kepler.LP.M05.T83549091463t0000
import Kepler.LP.M05.T175832596460t0000
import Kepler.LP.M05.T32651654938t0000
import Kepler.LP.M05.T213372077182t0000
import Kepler.LP.M05.T181707676640t0000
import Kepler.LP.M05.T154690203221t0000
import Kepler.LP.M05.T109593725286t0000
import Kepler.LP.M05.T128415846770t0000
import Kepler.LP.M05.T148766925962t0000
import Kepler.LP.M05.T117880445674t0000
import Kepler.LP.M05.T137669962166t0000
import Kepler.LP.M05.T212783684772t0000
import Kepler.LP.M05.T68569069123t0000
import Kepler.LP.M05.T40456993523t0000
import Kepler.LP.M05.T3262919708t0000
import Kepler.LP.M05.T36835803056t0000
import Kepler.LP.M05.T122038617596t0000
import Kepler.LP.M05.T25769623672t0000
import Kepler.LP.M05.T77317278038t0000
import Kepler.LP.M05.T5650049673t0000
import Kepler.LP.M05.T99225970971t0000
import Kepler.LP.M05.T96239681240t0000
import Kepler.LP.M05.T206172144919t0000
import Kepler.LP.M05.T30589202473t0000
import Kepler.LP.M05.T154286277772t0000
import Kepler.LP.M05.T169197685870t0000
import Kepler.LP.M05.T99607222354t0000
import Kepler.LP.M05.T36462288672t0000
import Kepler.LP.M05.T211405272703t0000
import Kepler.LP.M05.T209389076750t0000
import Kepler.LP.M05.T131930077134t0000
import Kepler.LP.M05.T77299804974t0000
import Kepler.LP.M05.T32504808429t0000
import Kepler.LP.M05.T22501579830t0000
import Kepler.LP.M05.T198326641035t0000
import Kepler.LP.M05.T45559762820t0000
import Kepler.LP.M05.T25929927900t0000
import Kepler.LP.M05.T69668708671t0000
import Kepler.LP.M05.T125271553127t0000
import Kepler.LP.M05.T203583832943t0000
import Kepler.LP.M05.T16135154575t0000
import Kepler.LP.M05.T9626411802t0000
import Kepler.LP.M05.T16508612268t0000
import Kepler.LP.M05.T166727892836t0000
import Kepler.LP.M05.T164903863314t0000
import Kepler.LP.M05.T8850604269t0000
import Kepler.LP.M05.T31930779828t0000
import Kepler.LP.M05.T73967906682t0000
import Kepler.LP.M05.T188866476330t0000
import Kepler.LP.M05.T28622517928t0000
import Kepler.LP.M05.T29465975845t0000
import Kepler.LP.M05.T12425594360t0000
import Kepler.LP.M05.T89162052217t0000
import Kepler.LP.M05.T194253412314t0000
import Kepler.LP.M05.T116369901151t0000
import Kepler.LP.M05.T40449041225t0000
import Kepler.LP.M05.T119950459886t0000
import Kepler.LP.M05.T174213334022t0000
import Kepler.LP.M05.T202808174904t0000
import Kepler.LP.M05.T242579386278t0000
import Kepler.LP.M05.T241888261396t0000
import Kepler.LP.M05.T8402517741t0000
import Kepler.LP.M05.T250111953991t0000
import Kepler.LP.M05.T60254350166t0000
import Kepler.LP.M05.T202745429302t0000
import Kepler.LP.M05.T37438101999t0000
import Kepler.LP.M05.T213542372451t0000
import Kepler.LP.M05.T199014801583t0000
import Kepler.LP.M05.T110935920783t0000
import Kepler.LP.M05.T124320395537t0000
import Kepler.LP.M05.T50186663126t0000
import Kepler.LP.M05.T103026690464t0000
import Kepler.LP.M05.T42247303354t0000
import Kepler.LP.M05.T240868355906t0000
import Kepler.LP.M05.T135566305693t0000
import Kepler.LP.M05.T229249967593t0000
import Kepler.LP.M05.T129549112408t0000
import Kepler.LP.M05.T35003319396t0000
import Kepler.LP.M05.T177078101427t0000
import Kepler.LP.M05.T109142907255t0000
import Kepler.LP.M05.T155505190493t0000
import Kepler.LP.M05.T171153056931t0000
import Kepler.LP.M05.T12445216214t0000
import Kepler.LP.M05.T236722739089t0000
import Kepler.LP.M05.T69033236978t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `243802548062_t0000`（easy_20#808）
M-05 pin: payload module `Kepler.LP.M05.T243802548062t0000` (packed .dat bound certificate). -/
theorem lpT243802548062t0000 : LpTerminalCertifiedPinned "243802548062_t0000" :=
  ⟨Kepler.LP.M05.T243802548062t0000.pin⟩

/-- `215707283446_t0000`（easy_20#809）
M-05 pin: payload module `Kepler.LP.M05.T215707283446t0000` (packed .dat bound certificate). -/
theorem lpT215707283446t0000 : LpTerminalCertifiedPinned "215707283446_t0000" :=
  ⟨Kepler.LP.M05.T215707283446t0000.pin⟩

/-- `82647939417_t0000`（easy_20#810）
M-05 pin: payload module `Kepler.LP.M05.T82647939417t0000` (packed .dat bound certificate). -/
theorem lpT82647939417t0000 : LpTerminalCertifiedPinned "82647939417_t0000" :=
  ⟨Kepler.LP.M05.T82647939417t0000.pin⟩

/-- `59252503025_t0000`（easy_20#811）
M-05 pin: payload module `Kepler.LP.M05.T59252503025t0000` (packed .dat bound certificate). -/
theorem lpT59252503025t0000 : LpTerminalCertifiedPinned "59252503025_t0000" :=
  ⟨Kepler.LP.M05.T59252503025t0000.pin⟩

/-- `210585990452_t0000`（easy_20#812）
M-05 pin: payload module `Kepler.LP.M05.T210585990452t0000` (packed .dat bound certificate). -/
theorem lpT210585990452t0000 : LpTerminalCertifiedPinned "210585990452_t0000" :=
  ⟨Kepler.LP.M05.T210585990452t0000.pin⟩

/-- `52530238618_t0000`（easy_20#813）
M-05 pin: payload module `Kepler.LP.M05.T52530238618t0000` (packed .dat bound certificate). -/
theorem lpT52530238618t0000 : LpTerminalCertifiedPinned "52530238618_t0000" :=
  ⟨Kepler.LP.M05.T52530238618t0000.pin⟩

/-- `224404987567_t0000`（easy_20#814）
M-05 pin: payload module `Kepler.LP.M05.T224404987567t0000` (packed .dat bound certificate). -/
theorem lpT224404987567t0000 : LpTerminalCertifiedPinned "224404987567_t0000" :=
  ⟨Kepler.LP.M05.T224404987567t0000.pin⟩

/-- `233931341779_t0000`（easy_20#815）
M-05 pin: payload module `Kepler.LP.M05.T233931341779t0000` (packed .dat bound certificate). -/
theorem lpT233931341779t0000 : LpTerminalCertifiedPinned "233931341779_t0000" :=
  ⟨Kepler.LP.M05.T233931341779t0000.pin⟩

/-- `68882847264_t0000`（easy_20#816）
M-05 pin: payload module `Kepler.LP.M05.T68882847264t0000` (packed .dat bound certificate). -/
theorem lpT68882847264t0000 : LpTerminalCertifiedPinned "68882847264_t0000" :=
  ⟨Kepler.LP.M05.T68882847264t0000.pin⟩

/-- `21954985267_t0000`（easy_20#817）
M-05 pin: payload module `Kepler.LP.M05.T21954985267t0000` (packed .dat bound certificate). -/
theorem lpT21954985267t0000 : LpTerminalCertifiedPinned "21954985267_t0000" :=
  ⟨Kepler.LP.M05.T21954985267t0000.pin⟩

/-- `23719841937_t0000`（easy_20#818）
M-05 pin: payload module `Kepler.LP.M05.T23719841937t0000` (packed .dat bound certificate). -/
theorem lpT23719841937t0000 : LpTerminalCertifiedPinned "23719841937_t0000" :=
  ⟨Kepler.LP.M05.T23719841937t0000.pin⟩

/-- `133920621053_t0000`（easy_20#819）
M-05 pin: payload module `Kepler.LP.M05.T133920621053t0000` (packed .dat bound certificate). -/
theorem lpT133920621053t0000 : LpTerminalCertifiedPinned "133920621053_t0000" :=
  ⟨Kepler.LP.M05.T133920621053t0000.pin⟩

/-- `200110452969_t0000`（easy_20#820）
M-05 pin: payload module `Kepler.LP.M05.T200110452969t0000` (packed .dat bound certificate). -/
theorem lpT200110452969t0000 : LpTerminalCertifiedPinned "200110452969_t0000" :=
  ⟨Kepler.LP.M05.T200110452969t0000.pin⟩

/-- `248401964543_t0000`（easy_20#821）
M-05 pin: payload module `Kepler.LP.M05.T248401964543t0000` (packed .dat bound certificate). -/
theorem lpT248401964543t0000 : LpTerminalCertifiedPinned "248401964543_t0000" :=
  ⟨Kepler.LP.M05.T248401964543t0000.pin⟩

/-- `12628310519_t0000`（easy_20#822）
M-05 pin: payload module `Kepler.LP.M05.T12628310519t0000` (packed .dat bound certificate). -/
theorem lpT12628310519t0000 : LpTerminalCertifiedPinned "12628310519_t0000" :=
  ⟨Kepler.LP.M05.T12628310519t0000.pin⟩

/-- `25417588844_t0000`（easy_20#823）
M-05 pin: payload module `Kepler.LP.M05.T25417588844t0000` (packed .dat bound certificate). -/
theorem lpT25417588844t0000 : LpTerminalCertifiedPinned "25417588844_t0000" :=
  ⟨Kepler.LP.M05.T25417588844t0000.pin⟩

/-- `200239991907_t0000`（easy_20#824）
M-05 pin: payload module `Kepler.LP.M05.T200239991907t0000` (packed .dat bound certificate). -/
theorem lpT200239991907t0000 : LpTerminalCertifiedPinned "200239991907_t0000" :=
  ⟨Kepler.LP.M05.T200239991907t0000.pin⟩

/-- `190035056745_t0000`（easy_20#825）
M-05 pin: payload module `Kepler.LP.M05.T190035056745t0000` (packed .dat bound certificate). -/
theorem lpT190035056745t0000 : LpTerminalCertifiedPinned "190035056745_t0000" :=
  ⟨Kepler.LP.M05.T190035056745t0000.pin⟩

/-- `139650491334_t0000`（easy_20#826）
M-05 pin: payload module `Kepler.LP.M05.T139650491334t0000` (packed .dat bound certificate). -/
theorem lpT139650491334t0000 : LpTerminalCertifiedPinned "139650491334_t0000" :=
  ⟨Kepler.LP.M05.T139650491334t0000.pin⟩

/-- `200319117099_t0000`（easy_20#827）
M-05 pin: payload module `Kepler.LP.M05.T200319117099t0000` (packed .dat bound certificate). -/
theorem lpT200319117099t0000 : LpTerminalCertifiedPinned "200319117099_t0000" :=
  ⟨Kepler.LP.M05.T200319117099t0000.pin⟩

/-- `83523524252_t0000`（easy_20#829）
M-05 pin: payload module `Kepler.LP.M05.T83523524252t0000` (packed .dat bound certificate). -/
theorem lpT83523524252t0000 : LpTerminalCertifiedPinned "83523524252_t0000" :=
  ⟨Kepler.LP.M05.T83523524252t0000.pin⟩

/-- `731083798_t0000`（easy_20#830）
M-05 pin: payload module `Kepler.LP.M05.T731083798t0000` (packed .dat bound certificate). -/
theorem lpT731083798t0000 : LpTerminalCertifiedPinned "731083798_t0000" :=
  ⟨Kepler.LP.M05.T731083798t0000.pin⟩

/-- `15735698577_t0000`（easy_20#831）
M-05 pin: payload module `Kepler.LP.M05.T15735698577t0000` (packed .dat bound certificate). -/
theorem lpT15735698577t0000 : LpTerminalCertifiedPinned "15735698577_t0000" :=
  ⟨Kepler.LP.M05.T15735698577t0000.pin⟩

/-- `225505222787_t0000`（easy_20#832）
M-05 pin: payload module `Kepler.LP.M05.T225505222787t0000` (packed .dat bound certificate). -/
theorem lpT225505222787t0000 : LpTerminalCertifiedPinned "225505222787_t0000" :=
  ⟨Kepler.LP.M05.T225505222787t0000.pin⟩

/-- `208504187711_t0000`（easy_20#833）
M-05 pin: payload module `Kepler.LP.M05.T208504187711t0000` (packed .dat bound certificate). -/
theorem lpT208504187711t0000 : LpTerminalCertifiedPinned "208504187711_t0000" :=
  ⟨Kepler.LP.M05.T208504187711t0000.pin⟩

/-- `167484272393_t0000`（easy_20#834）
M-05 pin: payload module `Kepler.LP.M05.T167484272393t0000` (packed .dat bound certificate). -/
theorem lpT167484272393t0000 : LpTerminalCertifiedPinned "167484272393_t0000" :=
  ⟨Kepler.LP.M05.T167484272393t0000.pin⟩

/-- `219434806619_t0000`（easy_20#835）
M-05 pin: payload module `Kepler.LP.M05.T219434806619t0000` (packed .dat bound certificate). -/
theorem lpT219434806619t0000 : LpTerminalCertifiedPinned "219434806619_t0000" :=
  ⟨Kepler.LP.M05.T219434806619t0000.pin⟩

/-- `8897472442_t0000`（easy_20#836）
M-05 pin: payload module `Kepler.LP.M05.T8897472442t0000` (packed .dat bound certificate). -/
theorem lpT8897472442t0000 : LpTerminalCertifiedPinned "8897472442_t0000" :=
  ⟨Kepler.LP.M05.T8897472442t0000.pin⟩

/-- `128818756350_t0000`（easy_20#837）
M-05 pin: payload module `Kepler.LP.M05.T128818756350t0000` (packed .dat bound certificate). -/
theorem lpT128818756350t0000 : LpTerminalCertifiedPinned "128818756350_t0000" :=
  ⟨Kepler.LP.M05.T128818756350t0000.pin⟩

/-- `150040755629_t0000`（easy_20#838）
M-05 pin: payload module `Kepler.LP.M05.T150040755629t0000` (packed .dat bound certificate). -/
theorem lpT150040755629t0000 : LpTerminalCertifiedPinned "150040755629_t0000" :=
  ⟨Kepler.LP.M05.T150040755629t0000.pin⟩

/-- `201382513238_t0000`（easy_20#839）
M-05 pin: payload module `Kepler.LP.M05.T201382513238t0000` (packed .dat bound certificate). -/
theorem lpT201382513238t0000 : LpTerminalCertifiedPinned "201382513238_t0000" :=
  ⟨Kepler.LP.M05.T201382513238t0000.pin⟩

/-- `49475645466_t0000`（easy_20#840）
M-05 pin: payload module `Kepler.LP.M05.T49475645466t0000` (packed .dat bound certificate). -/
theorem lpT49475645466t0000 : LpTerminalCertifiedPinned "49475645466_t0000" :=
  ⟨Kepler.LP.M05.T49475645466t0000.pin⟩

/-- `217423679139_t0000`（easy_20#841）
M-05 pin: payload module `Kepler.LP.M05.T217423679139t0000` (packed .dat bound certificate). -/
theorem lpT217423679139t0000 : LpTerminalCertifiedPinned "217423679139_t0000" :=
  ⟨Kepler.LP.M05.T217423679139t0000.pin⟩

/-- `196969108343_t0000`（easy_20#842）
M-05 pin: payload module `Kepler.LP.M05.T196969108343t0000` (packed .dat bound certificate). -/
theorem lpT196969108343t0000 : LpTerminalCertifiedPinned "196969108343_t0000" :=
  ⟨Kepler.LP.M05.T196969108343t0000.pin⟩

/-- `116325797642_t0000`（easy_20#843）
M-05 pin: payload module `Kepler.LP.M05.T116325797642t0000` (packed .dat bound certificate). -/
theorem lpT116325797642t0000 : LpTerminalCertifiedPinned "116325797642_t0000" :=
  ⟨Kepler.LP.M05.T116325797642t0000.pin⟩

/-- `168425472272_t0000`（easy_20#844）
M-05 pin: payload module `Kepler.LP.M05.T168425472272t0000` (packed .dat bound certificate). -/
theorem lpT168425472272t0000 : LpTerminalCertifiedPinned "168425472272_t0000" :=
  ⟨Kepler.LP.M05.T168425472272t0000.pin⟩

/-- `28875191168_t0000`（easy_20#845）
M-05 pin: payload module `Kepler.LP.M05.T28875191168t0000` (packed .dat bound certificate). -/
theorem lpT28875191168t0000 : LpTerminalCertifiedPinned "28875191168_t0000" :=
  ⟨Kepler.LP.M05.T28875191168t0000.pin⟩

/-- `143022559965_t0000`（easy_20#846）
M-05 pin: payload module `Kepler.LP.M05.T143022559965t0000` (packed .dat bound certificate). -/
theorem lpT143022559965t0000 : LpTerminalCertifiedPinned "143022559965_t0000" :=
  ⟨Kepler.LP.M05.T143022559965t0000.pin⟩

/-- `147568715907_t0000`（easy_20#847）
M-05 pin: payload module `Kepler.LP.M05.T147568715907t0000` (packed .dat bound certificate). -/
theorem lpT147568715907t0000 : LpTerminalCertifiedPinned "147568715907_t0000" :=
  ⟨Kepler.LP.M05.T147568715907t0000.pin⟩

/-- `61774001934_t0000`（easy_20#848）
M-05 pin: payload module `Kepler.LP.M05.T61774001934t0000` (packed .dat bound certificate). -/
theorem lpT61774001934t0000 : LpTerminalCertifiedPinned "61774001934_t0000" :=
  ⟨Kepler.LP.M05.T61774001934t0000.pin⟩

/-- `244215862676_t0000`（easy_20#849）
M-05 pin: payload module `Kepler.LP.M05.T244215862676t0000` (packed .dat bound certificate). -/
theorem lpT244215862676t0000 : LpTerminalCertifiedPinned "244215862676_t0000" :=
  ⟨Kepler.LP.M05.T244215862676t0000.pin⟩

/-- `81730311588_t0000`（easy_20#850）
M-05 pin: payload module `Kepler.LP.M05.T81730311588t0000` (packed .dat bound certificate). -/
theorem lpT81730311588t0000 : LpTerminalCertifiedPinned "81730311588_t0000" :=
  ⟨Kepler.LP.M05.T81730311588t0000.pin⟩

/-- `80631560903_t0000`（easy_20#851）
M-05 pin: payload module `Kepler.LP.M05.T80631560903t0000` (packed .dat bound certificate). -/
theorem lpT80631560903t0000 : LpTerminalCertifiedPinned "80631560903_t0000" :=
  ⟨Kepler.LP.M05.T80631560903t0000.pin⟩

/-- `212413490099_t0000`（easy_20#852）
M-05 pin: payload module `Kepler.LP.M05.T212413490099t0000` (packed .dat bound certificate). -/
theorem lpT212413490099t0000 : LpTerminalCertifiedPinned "212413490099_t0000" :=
  ⟨Kepler.LP.M05.T212413490099t0000.pin⟩

/-- `141478386103_t0000`（easy_20#853）
M-05 pin: payload module `Kepler.LP.M05.T141478386103t0000` (packed .dat bound certificate). -/
theorem lpT141478386103t0000 : LpTerminalCertifiedPinned "141478386103_t0000" :=
  ⟨Kepler.LP.M05.T141478386103t0000.pin⟩

/-- `141354223598_t0000`（easy_20#854）
M-05 pin: payload module `Kepler.LP.M05.T141354223598t0000` (packed .dat bound certificate). -/
theorem lpT141354223598t0000 : LpTerminalCertifiedPinned "141354223598_t0000" :=
  ⟨Kepler.LP.M05.T141354223598t0000.pin⟩

/-- `135680130401_t0000`（easy_20#855）
M-05 pin: payload module `Kepler.LP.M05.T135680130401t0000` (packed .dat bound certificate). -/
theorem lpT135680130401t0000 : LpTerminalCertifiedPinned "135680130401_t0000" :=
  ⟨Kepler.LP.M05.T135680130401t0000.pin⟩

/-- `196908107471_t0000`（easy_20#856）
M-05 pin: payload module `Kepler.LP.M05.T196908107471t0000` (packed .dat bound certificate). -/
theorem lpT196908107471t0000 : LpTerminalCertifiedPinned "196908107471_t0000" :=
  ⟨Kepler.LP.M05.T196908107471t0000.pin⟩

/-- `38936065623_t0000`（easy_20#857）
M-05 pin: payload module `Kepler.LP.M05.T38936065623t0000` (packed .dat bound certificate). -/
theorem lpT38936065623t0000 : LpTerminalCertifiedPinned "38936065623_t0000" :=
  ⟨Kepler.LP.M05.T38936065623t0000.pin⟩

/-- `69668621471_t0000`（easy_20#858）
M-05 pin: payload module `Kepler.LP.M05.T69668621471t0000` (packed .dat bound certificate). -/
theorem lpT69668621471t0000 : LpTerminalCertifiedPinned "69668621471_t0000" :=
  ⟨Kepler.LP.M05.T69668621471t0000.pin⟩

/-- `7620574145_t0000`（easy_20#859）
M-05 pin: payload module `Kepler.LP.M05.T7620574145t0000` (packed .dat bound certificate). -/
theorem lpT7620574145t0000 : LpTerminalCertifiedPinned "7620574145_t0000" :=
  ⟨Kepler.LP.M05.T7620574145t0000.pin⟩

/-- `170009087735_t0000`（easy_20#860）
M-05 pin: payload module `Kepler.LP.M05.T170009087735t0000` (packed .dat bound certificate). -/
theorem lpT170009087735t0000 : LpTerminalCertifiedPinned "170009087735_t0000" :=
  ⟨Kepler.LP.M05.T170009087735t0000.pin⟩

/-- `248016558252_t0000`（easy_20#861）
M-05 pin: payload module `Kepler.LP.M05.T248016558252t0000` (packed .dat bound certificate). -/
theorem lpT248016558252t0000 : LpTerminalCertifiedPinned "248016558252_t0000" :=
  ⟨Kepler.LP.M05.T248016558252t0000.pin⟩

/-- `102132845996_t0000`（easy_20#862）
M-05 pin: payload module `Kepler.LP.M05.T102132845996t0000` (packed .dat bound certificate). -/
theorem lpT102132845996t0000 : LpTerminalCertifiedPinned "102132845996_t0000" :=
  ⟨Kepler.LP.M05.T102132845996t0000.pin⟩

/-- `117078349495_t0000`（easy_20#863）
M-05 pin: payload module `Kepler.LP.M05.T117078349495t0000` (packed .dat bound certificate). -/
theorem lpT117078349495t0000 : LpTerminalCertifiedPinned "117078349495_t0000" :=
  ⟨Kepler.LP.M05.T117078349495t0000.pin⟩

/-- `83605856392_t0000`（easy_20#864）
M-05 pin: payload module `Kepler.LP.M05.T83605856392t0000` (packed .dat bound certificate). -/
theorem lpT83605856392t0000 : LpTerminalCertifiedPinned "83605856392_t0000" :=
  ⟨Kepler.LP.M05.T83605856392t0000.pin⟩

/-- `178838499186_t0000`（easy_20#865）
M-05 pin: payload module `Kepler.LP.M05.T178838499186t0000` (packed .dat bound certificate). -/
theorem lpT178838499186t0000 : LpTerminalCertifiedPinned "178838499186_t0000" :=
  ⟨Kepler.LP.M05.T178838499186t0000.pin⟩

/-- `199414018580_t0000`（easy_20#866）
M-05 pin: payload module `Kepler.LP.M05.T199414018580t0000` (packed .dat bound certificate). -/
theorem lpT199414018580t0000 : LpTerminalCertifiedPinned "199414018580_t0000" :=
  ⟨Kepler.LP.M05.T199414018580t0000.pin⟩

/-- `125707065788_t0000`（easy_20#867）
M-05 pin: payload module `Kepler.LP.M05.T125707065788t0000` (packed .dat bound certificate). -/
theorem lpT125707065788t0000 : LpTerminalCertifiedPinned "125707065788_t0000" :=
  ⟨Kepler.LP.M05.T125707065788t0000.pin⟩

/-- `159325848889_t0000`（easy_20#868）
M-05 pin: payload module `Kepler.LP.M05.T159325848889t0000` (packed .dat bound certificate). -/
theorem lpT159325848889t0000 : LpTerminalCertifiedPinned "159325848889_t0000" :=
  ⟨Kepler.LP.M05.T159325848889t0000.pin⟩

/-- `57955456339_t0000`（easy_20#869）
M-05 pin: payload module `Kepler.LP.M05.T57955456339t0000` (packed .dat bound certificate). -/
theorem lpT57955456339t0000 : LpTerminalCertifiedPinned "57955456339_t0000" :=
  ⟨Kepler.LP.M05.T57955456339t0000.pin⟩

/-- `191316614477_t0000`（easy_20#870）
M-05 pin: payload module `Kepler.LP.M05.T191316614477t0000` (packed .dat bound certificate). -/
theorem lpT191316614477t0000 : LpTerminalCertifiedPinned "191316614477_t0000" :=
  ⟨Kepler.LP.M05.T191316614477t0000.pin⟩

/-- `175565051993_t0000`（easy_20#871）
M-05 pin: payload module `Kepler.LP.M05.T175565051993t0000` (packed .dat bound certificate). -/
theorem lpT175565051993t0000 : LpTerminalCertifiedPinned "175565051993_t0000" :=
  ⟨Kepler.LP.M05.T175565051993t0000.pin⟩

/-- `159723585718_t0000`（easy_20#872）
M-05 pin: payload module `Kepler.LP.M05.T159723585718t0000` (packed .dat bound certificate). -/
theorem lpT159723585718t0000 : LpTerminalCertifiedPinned "159723585718_t0000" :=
  ⟨Kepler.LP.M05.T159723585718t0000.pin⟩

/-- `111229890129_t0000`（easy_20#873）
M-05 pin: payload module `Kepler.LP.M05.T111229890129t0000` (packed .dat bound certificate). -/
theorem lpT111229890129t0000 : LpTerminalCertifiedPinned "111229890129_t0000" :=
  ⟨Kepler.LP.M05.T111229890129t0000.pin⟩

/-- `70264503902_t0000`（easy_20#874）
M-05 pin: payload module `Kepler.LP.M05.T70264503902t0000` (packed .dat bound certificate). -/
theorem lpT70264503902t0000 : LpTerminalCertifiedPinned "70264503902_t0000" :=
  ⟨Kepler.LP.M05.T70264503902t0000.pin⟩

/-- `104973690672_t0000`（easy_20#875）
M-05 pin: payload module `Kepler.LP.M05.T104973690672t0000` (packed .dat bound certificate). -/
theorem lpT104973690672t0000 : LpTerminalCertifiedPinned "104973690672_t0000" :=
  ⟨Kepler.LP.M05.T104973690672t0000.pin⟩

/-- `78426220344_t0000`（easy_20#876）
M-05 pin: payload module `Kepler.LP.M05.T78426220344t0000` (packed .dat bound certificate). -/
theorem lpT78426220344t0000 : LpTerminalCertifiedPinned "78426220344_t0000" :=
  ⟨Kepler.LP.M05.T78426220344t0000.pin⟩

/-- `240151417111_t0000`（easy_20#877）
M-05 pin: payload module `Kepler.LP.M05.T240151417111t0000` (packed .dat bound certificate). -/
theorem lpT240151417111t0000 : LpTerminalCertifiedPinned "240151417111_t0000" :=
  ⟨Kepler.LP.M05.T240151417111t0000.pin⟩

/-- `178004845615_t0000`（easy_20#878）
M-05 pin: payload module `Kepler.LP.M05.T178004845615t0000` (packed .dat bound certificate). -/
theorem lpT178004845615t0000 : LpTerminalCertifiedPinned "178004845615_t0000" :=
  ⟨Kepler.LP.M05.T178004845615t0000.pin⟩

/-- `58712115115_t0000`（easy_20#879）
M-05 pin: payload module `Kepler.LP.M05.T58712115115t0000` (packed .dat bound certificate). -/
theorem lpT58712115115t0000 : LpTerminalCertifiedPinned "58712115115_t0000" :=
  ⟨Kepler.LP.M05.T58712115115t0000.pin⟩

/-- `72680688846_t0000`（easy_20#880）
M-05 pin: payload module `Kepler.LP.M05.T72680688846t0000` (packed .dat bound certificate). -/
theorem lpT72680688846t0000 : LpTerminalCertifiedPinned "72680688846_t0000" :=
  ⟨Kepler.LP.M05.T72680688846t0000.pin⟩

/-- `181785926632_t0000`（easy_20#881）
M-05 pin: payload module `Kepler.LP.M05.T181785926632t0000` (packed .dat bound certificate). -/
theorem lpT181785926632t0000 : LpTerminalCertifiedPinned "181785926632_t0000" :=
  ⟨Kepler.LP.M05.T181785926632t0000.pin⟩

/-- `17913105334_t0000`（easy_20#882）
M-05 pin: payload module `Kepler.LP.M05.T17913105334t0000` (packed .dat bound certificate). -/
theorem lpT17913105334t0000 : LpTerminalCertifiedPinned "17913105334_t0000" :=
  ⟨Kepler.LP.M05.T17913105334t0000.pin⟩

/-- `104845398266_t0000`（easy_20#883）
M-05 pin: payload module `Kepler.LP.M05.T104845398266t0000` (packed .dat bound certificate). -/
theorem lpT104845398266t0000 : LpTerminalCertifiedPinned "104845398266_t0000" :=
  ⟨Kepler.LP.M05.T104845398266t0000.pin⟩

/-- `93775581979_t0000`（easy_20#884）
M-05 pin: payload module `Kepler.LP.M05.T93775581979t0000` (packed .dat bound certificate). -/
theorem lpT93775581979t0000 : LpTerminalCertifiedPinned "93775581979_t0000" :=
  ⟨Kepler.LP.M05.T93775581979t0000.pin⟩

/-- `50225184725_t0000`（easy_20#885）
M-05 pin: payload module `Kepler.LP.M05.T50225184725t0000` (packed .dat bound certificate). -/
theorem lpT50225184725t0000 : LpTerminalCertifiedPinned "50225184725_t0000" :=
  ⟨Kepler.LP.M05.T50225184725t0000.pin⟩

/-- `96605542990_t0000`（easy_20#886）
M-05 pin: payload module `Kepler.LP.M05.T96605542990t0000` (packed .dat bound certificate). -/
theorem lpT96605542990t0000 : LpTerminalCertifiedPinned "96605542990_t0000" :=
  ⟨Kepler.LP.M05.T96605542990t0000.pin⟩

/-- `51673637011_t0000`（easy_20#887）
M-05 pin: payload module `Kepler.LP.M05.T51673637011t0000` (packed .dat bound certificate). -/
theorem lpT51673637011t0000 : LpTerminalCertifiedPinned "51673637011_t0000" :=
  ⟨Kepler.LP.M05.T51673637011t0000.pin⟩

/-- `208769044624_t0000`（easy_20#888）
M-05 pin: payload module `Kepler.LP.M05.T208769044624t0000` (packed .dat bound certificate). -/
theorem lpT208769044624t0000 : LpTerminalCertifiedPinned "208769044624_t0000" :=
  ⟨Kepler.LP.M05.T208769044624t0000.pin⟩

/-- `218172227719_t0000`（easy_20#889）
M-05 pin: payload module `Kepler.LP.M05.T218172227719t0000` (packed .dat bound certificate). -/
theorem lpT218172227719t0000 : LpTerminalCertifiedPinned "218172227719_t0000" :=
  ⟨Kepler.LP.M05.T218172227719t0000.pin⟩

/-- `137726772122_t0000`（easy_20#890）
M-05 pin: payload module `Kepler.LP.M05.T137726772122t0000` (packed .dat bound certificate). -/
theorem lpT137726772122t0000 : LpTerminalCertifiedPinned "137726772122_t0000" :=
  ⟨Kepler.LP.M05.T137726772122t0000.pin⟩

/-- `62948341495_t0000`（easy_20#891）
M-05 pin: payload module `Kepler.LP.M05.T62948341495t0000` (packed .dat bound certificate). -/
theorem lpT62948341495t0000 : LpTerminalCertifiedPinned "62948341495_t0000" :=
  ⟨Kepler.LP.M05.T62948341495t0000.pin⟩

/-- `214310827311_t0000`（easy_20#892）
M-05 pin: payload module `Kepler.LP.M05.T214310827311t0000` (packed .dat bound certificate). -/
theorem lpT214310827311t0000 : LpTerminalCertifiedPinned "214310827311_t0000" :=
  ⟨Kepler.LP.M05.T214310827311t0000.pin⟩

/-- `207637696372_t0000`（easy_20#893）
M-05 pin: payload module `Kepler.LP.M05.T207637696372t0000` (packed .dat bound certificate). -/
theorem lpT207637696372t0000 : LpTerminalCertifiedPinned "207637696372_t0000" :=
  ⟨Kepler.LP.M05.T207637696372t0000.pin⟩

/-- `138739181148_t0000`（easy_20#894）
M-05 pin: payload module `Kepler.LP.M05.T138739181148t0000` (packed .dat bound certificate). -/
theorem lpT138739181148t0000 : LpTerminalCertifiedPinned "138739181148_t0000" :=
  ⟨Kepler.LP.M05.T138739181148t0000.pin⟩

/-- `147860192551_t0000`（easy_20#895）
M-05 pin: payload module `Kepler.LP.M05.T147860192551t0000` (packed .dat bound certificate). -/
theorem lpT147860192551t0000 : LpTerminalCertifiedPinned "147860192551_t0000" :=
  ⟨Kepler.LP.M05.T147860192551t0000.pin⟩

/-- `119526845834_t0000`（easy_20#896）
M-05 pin: payload module `Kepler.LP.M05.T119526845834t0000` (packed .dat bound certificate). -/
theorem lpT119526845834t0000 : LpTerminalCertifiedPinned "119526845834_t0000" :=
  ⟨Kepler.LP.M05.T119526845834t0000.pin⟩

/-- `88838664232_t0000`（easy_20#897）
M-05 pin: payload module `Kepler.LP.M05.T88838664232t0000` (packed .dat bound certificate). -/
theorem lpT88838664232t0000 : LpTerminalCertifiedPinned "88838664232_t0000" :=
  ⟨Kepler.LP.M05.T88838664232t0000.pin⟩

/-- `70058884915_t0000`（easy_20#898）
M-05 pin: payload module `Kepler.LP.M05.T70058884915t0000` (packed .dat bound certificate). -/
theorem lpT70058884915t0000 : LpTerminalCertifiedPinned "70058884915_t0000" :=
  ⟨Kepler.LP.M05.T70058884915t0000.pin⟩

/-- `36975098404_t0000`（easy_20#899）
M-05 pin: payload module `Kepler.LP.M05.T36975098404t0000` (packed .dat bound certificate). -/
theorem lpT36975098404t0000 : LpTerminalCertifiedPinned "36975098404_t0000" :=
  ⟨Kepler.LP.M05.T36975098404t0000.pin⟩

/-- `88456464651_t0000`（easy_20#900）
M-05 pin: payload module `Kepler.LP.M05.T88456464651t0000` (packed .dat bound certificate). -/
theorem lpT88456464651t0000 : LpTerminalCertifiedPinned "88456464651_t0000" :=
  ⟨Kepler.LP.M05.T88456464651t0000.pin⟩

/-- `8514727350_t0000`（easy_20#901）
M-05 pin: payload module `Kepler.LP.M05.T8514727350t0000` (packed .dat bound certificate). -/
theorem lpT8514727350t0000 : LpTerminalCertifiedPinned "8514727350_t0000" :=
  ⟨Kepler.LP.M05.T8514727350t0000.pin⟩

/-- `75409775889_t0000`（easy_20#902）
M-05 pin: payload module `Kepler.LP.M05.T75409775889t0000` (packed .dat bound certificate). -/
theorem lpT75409775889t0000 : LpTerminalCertifiedPinned "75409775889_t0000" :=
  ⟨Kepler.LP.M05.T75409775889t0000.pin⟩

/-- `152202724840_t0000`（easy_20#903）
M-05 pin: payload module `Kepler.LP.M05.T152202724840t0000` (packed .dat bound certificate). -/
theorem lpT152202724840t0000 : LpTerminalCertifiedPinned "152202724840_t0000" :=
  ⟨Kepler.LP.M05.T152202724840t0000.pin⟩

/-- `124959526587_t0000`（easy_20#904）
M-05 pin: payload module `Kepler.LP.M05.T124959526587t0000` (packed .dat bound certificate). -/
theorem lpT124959526587t0000 : LpTerminalCertifiedPinned "124959526587_t0000" :=
  ⟨Kepler.LP.M05.T124959526587t0000.pin⟩

/-- `59722879357_t0000`（easy_20#905）
M-05 pin: payload module `Kepler.LP.M05.T59722879357t0000` (packed .dat bound certificate). -/
theorem lpT59722879357t0000 : LpTerminalCertifiedPinned "59722879357_t0000" :=
  ⟨Kepler.LP.M05.T59722879357t0000.pin⟩

/-- `84290972160_t0000`（easy_20#906）
M-05 pin: payload module `Kepler.LP.M05.T84290972160t0000` (packed .dat bound certificate). -/
theorem lpT84290972160t0000 : LpTerminalCertifiedPinned "84290972160_t0000" :=
  ⟨Kepler.LP.M05.T84290972160t0000.pin⟩

/-- `22357724146_t0000`（easy_20#907）
M-05 pin: payload module `Kepler.LP.M05.T22357724146t0000` (packed .dat bound certificate). -/
theorem lpT22357724146t0000 : LpTerminalCertifiedPinned "22357724146_t0000" :=
  ⟨Kepler.LP.M05.T22357724146t0000.pin⟩

/-- `9079003611_t0000`（easy_20#908）
M-05 pin: payload module `Kepler.LP.M05.T9079003611t0000` (packed .dat bound certificate). -/
theorem lpT9079003611t0000 : LpTerminalCertifiedPinned "9079003611_t0000" :=
  ⟨Kepler.LP.M05.T9079003611t0000.pin⟩

/-- `242892221570_t0000`（easy_20#909）
M-05 pin: payload module `Kepler.LP.M05.T242892221570t0000` (packed .dat bound certificate). -/
theorem lpT242892221570t0000 : LpTerminalCertifiedPinned "242892221570_t0000" :=
  ⟨Kepler.LP.M05.T242892221570t0000.pin⟩

/-- `98159397651_t0000`（easy_20#910）
M-05 pin: payload module `Kepler.LP.M05.T98159397651t0000` (packed .dat bound certificate). -/
theorem lpT98159397651t0000 : LpTerminalCertifiedPinned "98159397651_t0000" :=
  ⟨Kepler.LP.M05.T98159397651t0000.pin⟩

/-- `115068684489_t0000`（easy_20#911）
M-05 pin: payload module `Kepler.LP.M05.T115068684489t0000` (packed .dat bound certificate). -/
theorem lpT115068684489t0000 : LpTerminalCertifiedPinned "115068684489_t0000" :=
  ⟨Kepler.LP.M05.T115068684489t0000.pin⟩

/-- `216499679653_t0000`（easy_21#1）
M-05 pin: payload module `Kepler.LP.M05.T216499679653t0000` (packed .dat bound certificate). -/
theorem lpT216499679653t0000 : LpTerminalCertifiedPinned "216499679653_t0000" :=
  ⟨Kepler.LP.M05.T216499679653t0000.pin⟩

/-- `188326599078_t0000`（easy_21#2）
M-05 pin: payload module `Kepler.LP.M05.T188326599078t0000` (packed .dat bound certificate). -/
theorem lpT188326599078t0000 : LpTerminalCertifiedPinned "188326599078_t0000" :=
  ⟨Kepler.LP.M05.T188326599078t0000.pin⟩

/-- `68751656918_t0000`（easy_21#3）
M-05 pin: payload module `Kepler.LP.M05.T68751656918t0000` (packed .dat bound certificate). -/
theorem lpT68751656918t0000 : LpTerminalCertifiedPinned "68751656918_t0000" :=
  ⟨Kepler.LP.M05.T68751656918t0000.pin⟩

/-- `159436839556_t0000`（easy_21#4）
M-05 pin: payload module `Kepler.LP.M05.T159436839556t0000` (packed .dat bound certificate). -/
theorem lpT159436839556t0000 : LpTerminalCertifiedPinned "159436839556_t0000" :=
  ⟨Kepler.LP.M05.T159436839556t0000.pin⟩

/-- `136429684511_t0000`（easy_21#5）
M-05 pin: payload module `Kepler.LP.M05.T136429684511t0000` (packed .dat bound certificate). -/
theorem lpT136429684511t0000 : LpTerminalCertifiedPinned "136429684511_t0000" :=
  ⟨Kepler.LP.M05.T136429684511t0000.pin⟩

/-- `54711370078_t0000`（easy_21#6）
M-05 pin: payload module `Kepler.LP.M05.T54711370078t0000` (packed .dat bound certificate). -/
theorem lpT54711370078t0000 : LpTerminalCertifiedPinned "54711370078_t0000" :=
  ⟨Kepler.LP.M05.T54711370078t0000.pin⟩

/-- `58756034963_t0000`（easy_21#7）
M-05 pin: payload module `Kepler.LP.M05.T58756034963t0000` (packed .dat bound certificate). -/
theorem lpT58756034963t0000 : LpTerminalCertifiedPinned "58756034963_t0000" :=
  ⟨Kepler.LP.M05.T58756034963t0000.pin⟩

/-- `142038112250_t0000`（easy_21#8）
M-05 pin: payload module `Kepler.LP.M05.T142038112250t0000` (packed .dat bound certificate). -/
theorem lpT142038112250t0000 : LpTerminalCertifiedPinned "142038112250_t0000" :=
  ⟨Kepler.LP.M05.T142038112250t0000.pin⟩

/-- `104761462427_t0000`（easy_21#9）
M-05 pin: payload module `Kepler.LP.M05.T104761462427t0000` (packed .dat bound certificate). -/
theorem lpT104761462427t0000 : LpTerminalCertifiedPinned "104761462427_t0000" :=
  ⟨Kepler.LP.M05.T104761462427t0000.pin⟩

/-- `13694592027_t0000`（easy_21#10）
M-05 pin: payload module `Kepler.LP.M05.T13694592027t0000` (packed .dat bound certificate). -/
theorem lpT13694592027t0000 : LpTerminalCertifiedPinned "13694592027_t0000" :=
  ⟨Kepler.LP.M05.T13694592027t0000.pin⟩

/-- `7991774415_t0000`（easy_21#11）
M-05 pin: payload module `Kepler.LP.M05.T7991774415t0000` (packed .dat bound certificate). -/
theorem lpT7991774415t0000 : LpTerminalCertifiedPinned "7991774415_t0000" :=
  ⟨Kepler.LP.M05.T7991774415t0000.pin⟩

/-- `142806465362_t0000`（easy_21#12）
M-05 pin: payload module `Kepler.LP.M05.T142806465362t0000` (packed .dat bound certificate). -/
theorem lpT142806465362t0000 : LpTerminalCertifiedPinned "142806465362_t0000" :=
  ⟨Kepler.LP.M05.T142806465362t0000.pin⟩

/-- `20377537772_t0000`（easy_21#13）
M-05 pin: payload module `Kepler.LP.M05.T20377537772t0000` (packed .dat bound certificate). -/
theorem lpT20377537772t0000 : LpTerminalCertifiedPinned "20377537772_t0000" :=
  ⟨Kepler.LP.M05.T20377537772t0000.pin⟩

/-- `154195450964_t0000`（easy_21#14）
M-05 pin: payload module `Kepler.LP.M05.T154195450964t0000` (packed .dat bound certificate). -/
theorem lpT154195450964t0000 : LpTerminalCertifiedPinned "154195450964_t0000" :=
  ⟨Kepler.LP.M05.T154195450964t0000.pin⟩

/-- `151256028824_t0000`（easy_21#15）
M-05 pin: payload module `Kepler.LP.M05.T151256028824t0000` (packed .dat bound certificate). -/
theorem lpT151256028824t0000 : LpTerminalCertifiedPinned "151256028824_t0000" :=
  ⟨Kepler.LP.M05.T151256028824t0000.pin⟩

/-- `196436767492_t0000`（easy_21#16）
M-05 pin: payload module `Kepler.LP.M05.T196436767492t0000` (packed .dat bound certificate). -/
theorem lpT196436767492t0000 : LpTerminalCertifiedPinned "196436767492_t0000" :=
  ⟨Kepler.LP.M05.T196436767492t0000.pin⟩

/-- `55398131908_t0000`（easy_21#18）
M-05 pin: payload module `Kepler.LP.M05.T55398131908t0000` (packed .dat bound certificate). -/
theorem lpT55398131908t0000 : LpTerminalCertifiedPinned "55398131908_t0000" :=
  ⟨Kepler.LP.M05.T55398131908t0000.pin⟩

/-- `210578763784_t0000`（easy_21#19）
M-05 pin: payload module `Kepler.LP.M05.T210578763784t0000` (packed .dat bound certificate). -/
theorem lpT210578763784t0000 : LpTerminalCertifiedPinned "210578763784_t0000" :=
  ⟨Kepler.LP.M05.T210578763784t0000.pin⟩

/-- `18615221474_t0000`（easy_21#20）
M-05 pin: payload module `Kepler.LP.M05.T18615221474t0000` (packed .dat bound certificate). -/
theorem lpT18615221474t0000 : LpTerminalCertifiedPinned "18615221474_t0000" :=
  ⟨Kepler.LP.M05.T18615221474t0000.pin⟩

/-- `179227633643_t0000`（easy_21#21）
M-05 pin: payload module `Kepler.LP.M05.T179227633643t0000` (packed .dat bound certificate). -/
theorem lpT179227633643t0000 : LpTerminalCertifiedPinned "179227633643_t0000" :=
  ⟨Kepler.LP.M05.T179227633643t0000.pin⟩

/-- `67488603746_t0000`（easy_21#22）
M-05 pin: payload module `Kepler.LP.M05.T67488603746t0000` (packed .dat bound certificate). -/
theorem lpT67488603746t0000 : LpTerminalCertifiedPinned "67488603746_t0000" :=
  ⟨Kepler.LP.M05.T67488603746t0000.pin⟩

/-- `177696000082_t0000`（easy_21#23）
M-05 pin: payload module `Kepler.LP.M05.T177696000082t0000` (packed .dat bound certificate). -/
theorem lpT177696000082t0000 : LpTerminalCertifiedPinned "177696000082_t0000" :=
  ⟨Kepler.LP.M05.T177696000082t0000.pin⟩

/-- `72606614090_t0000`（easy_21#24）
M-05 pin: payload module `Kepler.LP.M05.T72606614090t0000` (packed .dat bound certificate). -/
theorem lpT72606614090t0000 : LpTerminalCertifiedPinned "72606614090_t0000" :=
  ⟨Kepler.LP.M05.T72606614090t0000.pin⟩

/-- `185416828236_t0000`（easy_21#25）
M-05 pin: payload module `Kepler.LP.M05.T185416828236t0000` (packed .dat bound certificate). -/
theorem lpT185416828236t0000 : LpTerminalCertifiedPinned "185416828236_t0000" :=
  ⟨Kepler.LP.M05.T185416828236t0000.pin⟩

/-- `21944588906_t0000`（easy_21#26）
M-05 pin: payload module `Kepler.LP.M05.T21944588906t0000` (packed .dat bound certificate). -/
theorem lpT21944588906t0000 : LpTerminalCertifiedPinned "21944588906_t0000" :=
  ⟨Kepler.LP.M05.T21944588906t0000.pin⟩

/-- `21739426724_t0000`（easy_21#27）
M-05 pin: payload module `Kepler.LP.M05.T21739426724t0000` (packed .dat bound certificate). -/
theorem lpT21739426724t0000 : LpTerminalCertifiedPinned "21739426724_t0000" :=
  ⟨Kepler.LP.M05.T21739426724t0000.pin⟩

/-- `33150180584_t0000`（easy_21#28）
M-05 pin: payload module `Kepler.LP.M05.T33150180584t0000` (packed .dat bound certificate). -/
theorem lpT33150180584t0000 : LpTerminalCertifiedPinned "33150180584_t0000" :=
  ⟨Kepler.LP.M05.T33150180584t0000.pin⟩

/-- `112478326513_t0000`（easy_21#29）
M-05 pin: payload module `Kepler.LP.M05.T112478326513t0000` (packed .dat bound certificate). -/
theorem lpT112478326513t0000 : LpTerminalCertifiedPinned "112478326513_t0000" :=
  ⟨Kepler.LP.M05.T112478326513t0000.pin⟩

/-- `100291477490_t0000`（easy_21#30）
M-05 pin: payload module `Kepler.LP.M05.T100291477490t0000` (packed .dat bound certificate). -/
theorem lpT100291477490t0000 : LpTerminalCertifiedPinned "100291477490_t0000" :=
  ⟨Kepler.LP.M05.T100291477490t0000.pin⟩

/-- `92690215572_t0000`（easy_21#31）
M-05 pin: payload module `Kepler.LP.M05.T92690215572t0000` (packed .dat bound certificate). -/
theorem lpT92690215572t0000 : LpTerminalCertifiedPinned "92690215572_t0000" :=
  ⟨Kepler.LP.M05.T92690215572t0000.pin⟩

/-- `155692091145_t0000`（easy_21#32）
M-05 pin: payload module `Kepler.LP.M05.T155692091145t0000` (packed .dat bound certificate). -/
theorem lpT155692091145t0000 : LpTerminalCertifiedPinned "155692091145_t0000" :=
  ⟨Kepler.LP.M05.T155692091145t0000.pin⟩

/-- `159886477543_t0000`（easy_21#33）
M-05 pin: payload module `Kepler.LP.M05.T159886477543t0000` (packed .dat bound certificate). -/
theorem lpT159886477543t0000 : LpTerminalCertifiedPinned "159886477543_t0000" :=
  ⟨Kepler.LP.M05.T159886477543t0000.pin⟩

/-- `27482537105_t0000`（easy_21#34）
M-05 pin: payload module `Kepler.LP.M05.T27482537105t0000` (packed .dat bound certificate). -/
theorem lpT27482537105t0000 : LpTerminalCertifiedPinned "27482537105_t0000" :=
  ⟨Kepler.LP.M05.T27482537105t0000.pin⟩

/-- `217502399307_t0000`（easy_21#35）
M-05 pin: payload module `Kepler.LP.M05.T217502399307t0000` (packed .dat bound certificate). -/
theorem lpT217502399307t0000 : LpTerminalCertifiedPinned "217502399307_t0000" :=
  ⟨Kepler.LP.M05.T217502399307t0000.pin⟩

/-- `173313254573_t0000`（easy_21#36）
M-05 pin: payload module `Kepler.LP.M05.T173313254573t0000` (packed .dat bound certificate). -/
theorem lpT173313254573t0000 : LpTerminalCertifiedPinned "173313254573_t0000" :=
  ⟨Kepler.LP.M05.T173313254573t0000.pin⟩

/-- `123092866696_t0000`（easy_21#37）
M-05 pin: payload module `Kepler.LP.M05.T123092866696t0000` (packed .dat bound certificate). -/
theorem lpT123092866696t0000 : LpTerminalCertifiedPinned "123092866696_t0000" :=
  ⟨Kepler.LP.M05.T123092866696t0000.pin⟩

/-- `224485322007_t0000`（easy_21#38）
M-05 pin: payload module `Kepler.LP.M05.T224485322007t0000` (packed .dat bound certificate). -/
theorem lpT224485322007t0000 : LpTerminalCertifiedPinned "224485322007_t0000" :=
  ⟨Kepler.LP.M05.T224485322007t0000.pin⟩

/-- `134318412255_t0000`（easy_21#39）
M-05 pin: payload module `Kepler.LP.M05.T134318412255t0000` (packed .dat bound certificate). -/
theorem lpT134318412255t0000 : LpTerminalCertifiedPinned "134318412255_t0000" :=
  ⟨Kepler.LP.M05.T134318412255t0000.pin⟩

/-- `8627846103_t0000`（easy_21#40）
M-05 pin: payload module `Kepler.LP.M05.T8627846103t0000` (packed .dat bound certificate). -/
theorem lpT8627846103t0000 : LpTerminalCertifiedPinned "8627846103_t0000" :=
  ⟨Kepler.LP.M05.T8627846103t0000.pin⟩

/-- `124001725592_t0000`（easy_21#41）
M-05 pin: payload module `Kepler.LP.M05.T124001725592t0000` (packed .dat bound certificate). -/
theorem lpT124001725592t0000 : LpTerminalCertifiedPinned "124001725592_t0000" :=
  ⟨Kepler.LP.M05.T124001725592t0000.pin⟩

/-- `141880686044_t0000`（easy_21#42）
M-05 pin: payload module `Kepler.LP.M05.T141880686044t0000` (packed .dat bound certificate). -/
theorem lpT141880686044t0000 : LpTerminalCertifiedPinned "141880686044_t0000" :=
  ⟨Kepler.LP.M05.T141880686044t0000.pin⟩

/-- `106886501491_t0000`（easy_21#43）
M-05 pin: payload module `Kepler.LP.M05.T106886501491t0000` (packed .dat bound certificate). -/
theorem lpT106886501491t0000 : LpTerminalCertifiedPinned "106886501491_t0000" :=
  ⟨Kepler.LP.M05.T106886501491t0000.pin⟩

/-- `7846797978_t0000`（easy_21#44）
M-05 pin: payload module `Kepler.LP.M05.T7846797978t0000` (packed .dat bound certificate). -/
theorem lpT7846797978t0000 : LpTerminalCertifiedPinned "7846797978_t0000" :=
  ⟨Kepler.LP.M05.T7846797978t0000.pin⟩

/-- `184344365357_t0000`（easy_21#45）
M-05 pin: payload module `Kepler.LP.M05.T184344365357t0000` (packed .dat bound certificate). -/
theorem lpT184344365357t0000 : LpTerminalCertifiedPinned "184344365357_t0000" :=
  ⟨Kepler.LP.M05.T184344365357t0000.pin⟩

/-- `136835893355_t0000`（easy_21#46）
M-05 pin: payload module `Kepler.LP.M05.T136835893355t0000` (packed .dat bound certificate). -/
theorem lpT136835893355t0000 : LpTerminalCertifiedPinned "136835893355_t0000" :=
  ⟨Kepler.LP.M05.T136835893355t0000.pin⟩

/-- `231201611462_t0000`（easy_21#47）
M-05 pin: payload module `Kepler.LP.M05.T231201611462t0000` (packed .dat bound certificate). -/
theorem lpT231201611462t0000 : LpTerminalCertifiedPinned "231201611462_t0000" :=
  ⟨Kepler.LP.M05.T231201611462t0000.pin⟩

/-- `210464697008_t0000`（easy_21#48）
M-05 pin: payload module `Kepler.LP.M05.T210464697008t0000` (packed .dat bound certificate). -/
theorem lpT210464697008t0000 : LpTerminalCertifiedPinned "210464697008_t0000" :=
  ⟨Kepler.LP.M05.T210464697008t0000.pin⟩

/-- `49177776291_t0000`（easy_21#49）
M-05 pin: payload module `Kepler.LP.M05.T49177776291t0000` (packed .dat bound certificate). -/
theorem lpT49177776291t0000 : LpTerminalCertifiedPinned "49177776291_t0000" :=
  ⟨Kepler.LP.M05.T49177776291t0000.pin⟩

/-- `13526439599_t0000`（easy_21#50）
M-05 pin: payload module `Kepler.LP.M05.T13526439599t0000` (packed .dat bound certificate). -/
theorem lpT13526439599t0000 : LpTerminalCertifiedPinned "13526439599_t0000" :=
  ⟨Kepler.LP.M05.T13526439599t0000.pin⟩

/-- `105291366819_t0000`（easy_21#51）
M-05 pin: payload module `Kepler.LP.M05.T105291366819t0000` (packed .dat bound certificate). -/
theorem lpT105291366819t0000 : LpTerminalCertifiedPinned "105291366819_t0000" :=
  ⟨Kepler.LP.M05.T105291366819t0000.pin⟩

/-- `248811231904_t0000`（easy_21#52）
M-05 pin: payload module `Kepler.LP.M05.T248811231904t0000` (packed .dat bound certificate). -/
theorem lpT248811231904t0000 : LpTerminalCertifiedPinned "248811231904_t0000" :=
  ⟨Kepler.LP.M05.T248811231904t0000.pin⟩

/-- `150371818305_t0000`（easy_21#53）
M-05 pin: payload module `Kepler.LP.M05.T150371818305t0000` (packed .dat bound certificate). -/
theorem lpT150371818305t0000 : LpTerminalCertifiedPinned "150371818305_t0000" :=
  ⟨Kepler.LP.M05.T150371818305t0000.pin⟩

/-- `110988063182_t0000`（easy_21#55）
M-05 pin: payload module `Kepler.LP.M05.T110988063182t0000` (packed .dat bound certificate). -/
theorem lpT110988063182t0000 : LpTerminalCertifiedPinned "110988063182_t0000" :=
  ⟨Kepler.LP.M05.T110988063182t0000.pin⟩

/-- `33294116095_t0000`（easy_21#56）
M-05 pin: payload module `Kepler.LP.M05.T33294116095t0000` (packed .dat bound certificate). -/
theorem lpT33294116095t0000 : LpTerminalCertifiedPinned "33294116095_t0000" :=
  ⟨Kepler.LP.M05.T33294116095t0000.pin⟩

/-- `11314371199_t0000`（easy_21#57）
M-05 pin: payload module `Kepler.LP.M05.T11314371199t0000` (packed .dat bound certificate). -/
theorem lpT11314371199t0000 : LpTerminalCertifiedPinned "11314371199_t0000" :=
  ⟨Kepler.LP.M05.T11314371199t0000.pin⟩

/-- `12095017992_t0000`（easy_21#58）
M-05 pin: payload module `Kepler.LP.M05.T12095017992t0000` (packed .dat bound certificate). -/
theorem lpT12095017992t0000 : LpTerminalCertifiedPinned "12095017992_t0000" :=
  ⟨Kepler.LP.M05.T12095017992t0000.pin⟩

/-- `122273511313_t0000`（easy_21#59）
M-05 pin: payload module `Kepler.LP.M05.T122273511313t0000` (packed .dat bound certificate). -/
theorem lpT122273511313t0000 : LpTerminalCertifiedPinned "122273511313_t0000" :=
  ⟨Kepler.LP.M05.T122273511313t0000.pin⟩

/-- `87537084722_t0000`（easy_21#60）
M-05 pin: payload module `Kepler.LP.M05.T87537084722t0000` (packed .dat bound certificate). -/
theorem lpT87537084722t0000 : LpTerminalCertifiedPinned "87537084722_t0000" :=
  ⟨Kepler.LP.M05.T87537084722t0000.pin⟩

/-- `239219176189_t0000`（easy_21#61）
M-05 pin: payload module `Kepler.LP.M05.T239219176189t0000` (packed .dat bound certificate). -/
theorem lpT239219176189t0000 : LpTerminalCertifiedPinned "239219176189_t0000" :=
  ⟨Kepler.LP.M05.T239219176189t0000.pin⟩

/-- `3559525185_t0000`（easy_21#62）
M-05 pin: payload module `Kepler.LP.M05.T3559525185t0000` (packed .dat bound certificate). -/
theorem lpT3559525185t0000 : LpTerminalCertifiedPinned "3559525185_t0000" :=
  ⟨Kepler.LP.M05.T3559525185t0000.pin⟩

/-- `224983861543_t0000`（easy_21#63）
M-05 pin: payload module `Kepler.LP.M05.T224983861543t0000` (packed .dat bound certificate). -/
theorem lpT224983861543t0000 : LpTerminalCertifiedPinned "224983861543_t0000" :=
  ⟨Kepler.LP.M05.T224983861543t0000.pin⟩

/-- `191820053855_t0000`（easy_21#64）
M-05 pin: payload module `Kepler.LP.M05.T191820053855t0000` (packed .dat bound certificate). -/
theorem lpT191820053855t0000 : LpTerminalCertifiedPinned "191820053855_t0000" :=
  ⟨Kepler.LP.M05.T191820053855t0000.pin⟩

/-- `83549091463_t0000`（easy_21#65）
M-05 pin: payload module `Kepler.LP.M05.T83549091463t0000` (packed .dat bound certificate). -/
theorem lpT83549091463t0000 : LpTerminalCertifiedPinned "83549091463_t0000" :=
  ⟨Kepler.LP.M05.T83549091463t0000.pin⟩

/-- `175832596460_t0000`（easy_21#66）
M-05 pin: payload module `Kepler.LP.M05.T175832596460t0000` (packed .dat bound certificate). -/
theorem lpT175832596460t0000 : LpTerminalCertifiedPinned "175832596460_t0000" :=
  ⟨Kepler.LP.M05.T175832596460t0000.pin⟩

/-- `32651654938_t0000`（easy_21#67）
M-05 pin: payload module `Kepler.LP.M05.T32651654938t0000` (packed .dat bound certificate). -/
theorem lpT32651654938t0000 : LpTerminalCertifiedPinned "32651654938_t0000" :=
  ⟨Kepler.LP.M05.T32651654938t0000.pin⟩

/-- `213372077182_t0000`（easy_21#68）
M-05 pin: payload module `Kepler.LP.M05.T213372077182t0000` (packed .dat bound certificate). -/
theorem lpT213372077182t0000 : LpTerminalCertifiedPinned "213372077182_t0000" :=
  ⟨Kepler.LP.M05.T213372077182t0000.pin⟩

/-- `181707676640_t0000`（easy_21#69）
M-05 pin: payload module `Kepler.LP.M05.T181707676640t0000` (packed .dat bound certificate). -/
theorem lpT181707676640t0000 : LpTerminalCertifiedPinned "181707676640_t0000" :=
  ⟨Kepler.LP.M05.T181707676640t0000.pin⟩

/-- `154690203221_t0000`（easy_21#70）
M-05 pin: payload module `Kepler.LP.M05.T154690203221t0000` (packed .dat bound certificate). -/
theorem lpT154690203221t0000 : LpTerminalCertifiedPinned "154690203221_t0000" :=
  ⟨Kepler.LP.M05.T154690203221t0000.pin⟩

/-- `109593725286_t0000`（easy_21#71）
M-05 pin: payload module `Kepler.LP.M05.T109593725286t0000` (packed .dat bound certificate). -/
theorem lpT109593725286t0000 : LpTerminalCertifiedPinned "109593725286_t0000" :=
  ⟨Kepler.LP.M05.T109593725286t0000.pin⟩

/-- `128415846770_t0000`（easy_21#72）
M-05 pin: payload module `Kepler.LP.M05.T128415846770t0000` (packed .dat bound certificate). -/
theorem lpT128415846770t0000 : LpTerminalCertifiedPinned "128415846770_t0000" :=
  ⟨Kepler.LP.M05.T128415846770t0000.pin⟩

/-- `148766925962_t0000`（easy_21#73）
M-05 pin: payload module `Kepler.LP.M05.T148766925962t0000` (packed .dat bound certificate). -/
theorem lpT148766925962t0000 : LpTerminalCertifiedPinned "148766925962_t0000" :=
  ⟨Kepler.LP.M05.T148766925962t0000.pin⟩

/-- `117880445674_t0000`（easy_21#74）
M-05 pin: payload module `Kepler.LP.M05.T117880445674t0000` (packed .dat bound certificate). -/
theorem lpT117880445674t0000 : LpTerminalCertifiedPinned "117880445674_t0000" :=
  ⟨Kepler.LP.M05.T117880445674t0000.pin⟩

/-- `137669962166_t0000`（easy_21#75）
M-05 pin: payload module `Kepler.LP.M05.T137669962166t0000` (packed .dat bound certificate). -/
theorem lpT137669962166t0000 : LpTerminalCertifiedPinned "137669962166_t0000" :=
  ⟨Kepler.LP.M05.T137669962166t0000.pin⟩

/-- `212783684772_t0000`（easy_21#76）
M-05 pin: payload module `Kepler.LP.M05.T212783684772t0000` (packed .dat bound certificate). -/
theorem lpT212783684772t0000 : LpTerminalCertifiedPinned "212783684772_t0000" :=
  ⟨Kepler.LP.M05.T212783684772t0000.pin⟩

/-- `68569069123_t0000`（easy_21#77）
M-05 pin: payload module `Kepler.LP.M05.T68569069123t0000` (packed .dat bound certificate). -/
theorem lpT68569069123t0000 : LpTerminalCertifiedPinned "68569069123_t0000" :=
  ⟨Kepler.LP.M05.T68569069123t0000.pin⟩

/-- `40456993523_t0000`（easy_21#78）
M-05 pin: payload module `Kepler.LP.M05.T40456993523t0000` (packed .dat bound certificate). -/
theorem lpT40456993523t0000 : LpTerminalCertifiedPinned "40456993523_t0000" :=
  ⟨Kepler.LP.M05.T40456993523t0000.pin⟩

/-- `3262919708_t0000`（easy_21#79）
M-05 pin: payload module `Kepler.LP.M05.T3262919708t0000` (packed .dat bound certificate). -/
theorem lpT3262919708t0000 : LpTerminalCertifiedPinned "3262919708_t0000" :=
  ⟨Kepler.LP.M05.T3262919708t0000.pin⟩

/-- `36835803056_t0000`（easy_21#80）
M-05 pin: payload module `Kepler.LP.M05.T36835803056t0000` (packed .dat bound certificate). -/
theorem lpT36835803056t0000 : LpTerminalCertifiedPinned "36835803056_t0000" :=
  ⟨Kepler.LP.M05.T36835803056t0000.pin⟩

/-- `122038617596_t0000`（easy_21#81）
M-05 pin: payload module `Kepler.LP.M05.T122038617596t0000` (packed .dat bound certificate). -/
theorem lpT122038617596t0000 : LpTerminalCertifiedPinned "122038617596_t0000" :=
  ⟨Kepler.LP.M05.T122038617596t0000.pin⟩

/-- `25769623672_t0000`（easy_21#82）
M-05 pin: payload module `Kepler.LP.M05.T25769623672t0000` (packed .dat bound certificate). -/
theorem lpT25769623672t0000 : LpTerminalCertifiedPinned "25769623672_t0000" :=
  ⟨Kepler.LP.M05.T25769623672t0000.pin⟩

/-- `77317278038_t0000`（easy_21#83）
M-05 pin: payload module `Kepler.LP.M05.T77317278038t0000` (packed .dat bound certificate). -/
theorem lpT77317278038t0000 : LpTerminalCertifiedPinned "77317278038_t0000" :=
  ⟨Kepler.LP.M05.T77317278038t0000.pin⟩

/-- `5650049673_t0000`（easy_21#84）
M-05 pin: payload module `Kepler.LP.M05.T5650049673t0000` (packed .dat bound certificate). -/
theorem lpT5650049673t0000 : LpTerminalCertifiedPinned "5650049673_t0000" :=
  ⟨Kepler.LP.M05.T5650049673t0000.pin⟩

/-- `99225970971_t0000`（easy_21#85）
M-05 pin: payload module `Kepler.LP.M05.T99225970971t0000` (packed .dat bound certificate). -/
theorem lpT99225970971t0000 : LpTerminalCertifiedPinned "99225970971_t0000" :=
  ⟨Kepler.LP.M05.T99225970971t0000.pin⟩

/-- `96239681240_t0000`（easy_21#86）
M-05 pin: payload module `Kepler.LP.M05.T96239681240t0000` (packed .dat bound certificate). -/
theorem lpT96239681240t0000 : LpTerminalCertifiedPinned "96239681240_t0000" :=
  ⟨Kepler.LP.M05.T96239681240t0000.pin⟩

/-- `206172144919_t0000`（easy_21#87）
M-05 pin: payload module `Kepler.LP.M05.T206172144919t0000` (packed .dat bound certificate). -/
theorem lpT206172144919t0000 : LpTerminalCertifiedPinned "206172144919_t0000" :=
  ⟨Kepler.LP.M05.T206172144919t0000.pin⟩

/-- `30589202473_t0000`（easy_21#88）
M-05 pin: payload module `Kepler.LP.M05.T30589202473t0000` (packed .dat bound certificate). -/
theorem lpT30589202473t0000 : LpTerminalCertifiedPinned "30589202473_t0000" :=
  ⟨Kepler.LP.M05.T30589202473t0000.pin⟩

/-- `154286277772_t0000`（easy_21#89）
M-05 pin: payload module `Kepler.LP.M05.T154286277772t0000` (packed .dat bound certificate). -/
theorem lpT154286277772t0000 : LpTerminalCertifiedPinned "154286277772_t0000" :=
  ⟨Kepler.LP.M05.T154286277772t0000.pin⟩

/-- `169197685870_t0000`（easy_21#90）
M-05 pin: payload module `Kepler.LP.M05.T169197685870t0000` (packed .dat bound certificate). -/
theorem lpT169197685870t0000 : LpTerminalCertifiedPinned "169197685870_t0000" :=
  ⟨Kepler.LP.M05.T169197685870t0000.pin⟩

/-- `99607222354_t0000`（easy_21#91）
M-05 pin: payload module `Kepler.LP.M05.T99607222354t0000` (packed .dat bound certificate). -/
theorem lpT99607222354t0000 : LpTerminalCertifiedPinned "99607222354_t0000" :=
  ⟨Kepler.LP.M05.T99607222354t0000.pin⟩

/-- `36462288672_t0000`（easy_21#92）
M-05 pin: payload module `Kepler.LP.M05.T36462288672t0000` (packed .dat bound certificate). -/
theorem lpT36462288672t0000 : LpTerminalCertifiedPinned "36462288672_t0000" :=
  ⟨Kepler.LP.M05.T36462288672t0000.pin⟩

/-- `211405272703_t0000`（easy_21#93）
M-05 pin: payload module `Kepler.LP.M05.T211405272703t0000` (packed .dat bound certificate). -/
theorem lpT211405272703t0000 : LpTerminalCertifiedPinned "211405272703_t0000" :=
  ⟨Kepler.LP.M05.T211405272703t0000.pin⟩

/-- `209389076750_t0000`（easy_21#94）
M-05 pin: payload module `Kepler.LP.M05.T209389076750t0000` (packed .dat bound certificate). -/
theorem lpT209389076750t0000 : LpTerminalCertifiedPinned "209389076750_t0000" :=
  ⟨Kepler.LP.M05.T209389076750t0000.pin⟩

/-- `131930077134_t0000`（easy_21#95）
M-05 pin: payload module `Kepler.LP.M05.T131930077134t0000` (packed .dat bound certificate). -/
theorem lpT131930077134t0000 : LpTerminalCertifiedPinned "131930077134_t0000" :=
  ⟨Kepler.LP.M05.T131930077134t0000.pin⟩

/-- `77299804974_t0000`（easy_21#96）
M-05 pin: payload module `Kepler.LP.M05.T77299804974t0000` (packed .dat bound certificate). -/
theorem lpT77299804974t0000 : LpTerminalCertifiedPinned "77299804974_t0000" :=
  ⟨Kepler.LP.M05.T77299804974t0000.pin⟩

/-- `32504808429_t0000`（easy_21#97）
M-05 pin: payload module `Kepler.LP.M05.T32504808429t0000` (packed .dat bound certificate). -/
theorem lpT32504808429t0000 : LpTerminalCertifiedPinned "32504808429_t0000" :=
  ⟨Kepler.LP.M05.T32504808429t0000.pin⟩

/-- `22501579830_t0000`（easy_21#98）
M-05 pin: payload module `Kepler.LP.M05.T22501579830t0000` (packed .dat bound certificate). -/
theorem lpT22501579830t0000 : LpTerminalCertifiedPinned "22501579830_t0000" :=
  ⟨Kepler.LP.M05.T22501579830t0000.pin⟩

/-- `198326641035_t0000`（easy_21#99）
M-05 pin: payload module `Kepler.LP.M05.T198326641035t0000` (packed .dat bound certificate). -/
theorem lpT198326641035t0000 : LpTerminalCertifiedPinned "198326641035_t0000" :=
  ⟨Kepler.LP.M05.T198326641035t0000.pin⟩

/-- `45559762820_t0000`（easy_21#100）
M-05 pin: payload module `Kepler.LP.M05.T45559762820t0000` (packed .dat bound certificate). -/
theorem lpT45559762820t0000 : LpTerminalCertifiedPinned "45559762820_t0000" :=
  ⟨Kepler.LP.M05.T45559762820t0000.pin⟩

/-- `25929927900_t0000`（easy_21#101）
M-05 pin: payload module `Kepler.LP.M05.T25929927900t0000` (packed .dat bound certificate). -/
theorem lpT25929927900t0000 : LpTerminalCertifiedPinned "25929927900_t0000" :=
  ⟨Kepler.LP.M05.T25929927900t0000.pin⟩

/-- `69668708671_t0000`（easy_21#102）
M-05 pin: payload module `Kepler.LP.M05.T69668708671t0000` (packed .dat bound certificate). -/
theorem lpT69668708671t0000 : LpTerminalCertifiedPinned "69668708671_t0000" :=
  ⟨Kepler.LP.M05.T69668708671t0000.pin⟩

/-- `125271553127_t0000`（easy_21#103）
M-05 pin: payload module `Kepler.LP.M05.T125271553127t0000` (packed .dat bound certificate). -/
theorem lpT125271553127t0000 : LpTerminalCertifiedPinned "125271553127_t0000" :=
  ⟨Kepler.LP.M05.T125271553127t0000.pin⟩

/-- `203583832943_t0000`（easy_21#104）
M-05 pin: payload module `Kepler.LP.M05.T203583832943t0000` (packed .dat bound certificate). -/
theorem lpT203583832943t0000 : LpTerminalCertifiedPinned "203583832943_t0000" :=
  ⟨Kepler.LP.M05.T203583832943t0000.pin⟩

/-- `16135154575_t0000`（easy_21#105）
M-05 pin: payload module `Kepler.LP.M05.T16135154575t0000` (packed .dat bound certificate). -/
theorem lpT16135154575t0000 : LpTerminalCertifiedPinned "16135154575_t0000" :=
  ⟨Kepler.LP.M05.T16135154575t0000.pin⟩

/-- `9626411802_t0000`（easy_21#106）
M-05 pin: payload module `Kepler.LP.M05.T9626411802t0000` (packed .dat bound certificate). -/
theorem lpT9626411802t0000 : LpTerminalCertifiedPinned "9626411802_t0000" :=
  ⟨Kepler.LP.M05.T9626411802t0000.pin⟩

/-- `16508612268_t0000`（easy_21#107）
M-05 pin: payload module `Kepler.LP.M05.T16508612268t0000` (packed .dat bound certificate). -/
theorem lpT16508612268t0000 : LpTerminalCertifiedPinned "16508612268_t0000" :=
  ⟨Kepler.LP.M05.T16508612268t0000.pin⟩

/-- `166727892836_t0000`（easy_21#108）
M-05 pin: payload module `Kepler.LP.M05.T166727892836t0000` (packed .dat bound certificate). -/
theorem lpT166727892836t0000 : LpTerminalCertifiedPinned "166727892836_t0000" :=
  ⟨Kepler.LP.M05.T166727892836t0000.pin⟩

/-- `164903863314_t0000`（easy_21#110）
M-05 pin: payload module `Kepler.LP.M05.T164903863314t0000` (packed .dat bound certificate). -/
theorem lpT164903863314t0000 : LpTerminalCertifiedPinned "164903863314_t0000" :=
  ⟨Kepler.LP.M05.T164903863314t0000.pin⟩

/-- `8850604269_t0000`（easy_21#111）
M-05 pin: payload module `Kepler.LP.M05.T8850604269t0000` (packed .dat bound certificate). -/
theorem lpT8850604269t0000 : LpTerminalCertifiedPinned "8850604269_t0000" :=
  ⟨Kepler.LP.M05.T8850604269t0000.pin⟩

/-- `31930779828_t0000`（easy_21#112）
M-05 pin: payload module `Kepler.LP.M05.T31930779828t0000` (packed .dat bound certificate). -/
theorem lpT31930779828t0000 : LpTerminalCertifiedPinned "31930779828_t0000" :=
  ⟨Kepler.LP.M05.T31930779828t0000.pin⟩

/-- `73967906682_t0000`（easy_21#113）
M-05 pin: payload module `Kepler.LP.M05.T73967906682t0000` (packed .dat bound certificate). -/
theorem lpT73967906682t0000 : LpTerminalCertifiedPinned "73967906682_t0000" :=
  ⟨Kepler.LP.M05.T73967906682t0000.pin⟩

/-- `188866476330_t0000`（easy_21#114）
M-05 pin: payload module `Kepler.LP.M05.T188866476330t0000` (packed .dat bound certificate). -/
theorem lpT188866476330t0000 : LpTerminalCertifiedPinned "188866476330_t0000" :=
  ⟨Kepler.LP.M05.T188866476330t0000.pin⟩

/-- `28622517928_t0000`（easy_21#115）
M-05 pin: payload module `Kepler.LP.M05.T28622517928t0000` (packed .dat bound certificate). -/
theorem lpT28622517928t0000 : LpTerminalCertifiedPinned "28622517928_t0000" :=
  ⟨Kepler.LP.M05.T28622517928t0000.pin⟩

/-- `29465975845_t0000`（easy_21#116）
M-05 pin: payload module `Kepler.LP.M05.T29465975845t0000` (packed .dat bound certificate). -/
theorem lpT29465975845t0000 : LpTerminalCertifiedPinned "29465975845_t0000" :=
  ⟨Kepler.LP.M05.T29465975845t0000.pin⟩

/-- `12425594360_t0000`（easy_21#117）
M-05 pin: payload module `Kepler.LP.M05.T12425594360t0000` (packed .dat bound certificate). -/
theorem lpT12425594360t0000 : LpTerminalCertifiedPinned "12425594360_t0000" :=
  ⟨Kepler.LP.M05.T12425594360t0000.pin⟩

/-- `89162052217_t0000`（easy_21#118）
M-05 pin: payload module `Kepler.LP.M05.T89162052217t0000` (packed .dat bound certificate). -/
theorem lpT89162052217t0000 : LpTerminalCertifiedPinned "89162052217_t0000" :=
  ⟨Kepler.LP.M05.T89162052217t0000.pin⟩

/-- `194253412314_t0000`（easy_21#119）
M-05 pin: payload module `Kepler.LP.M05.T194253412314t0000` (packed .dat bound certificate). -/
theorem lpT194253412314t0000 : LpTerminalCertifiedPinned "194253412314_t0000" :=
  ⟨Kepler.LP.M05.T194253412314t0000.pin⟩

/-- `116369901151_t0000`（easy_21#120）
M-05 pin: payload module `Kepler.LP.M05.T116369901151t0000` (packed .dat bound certificate). -/
theorem lpT116369901151t0000 : LpTerminalCertifiedPinned "116369901151_t0000" :=
  ⟨Kepler.LP.M05.T116369901151t0000.pin⟩

/-- `40449041225_t0000`（easy_21#121）
M-05 pin: payload module `Kepler.LP.M05.T40449041225t0000` (packed .dat bound certificate). -/
theorem lpT40449041225t0000 : LpTerminalCertifiedPinned "40449041225_t0000" :=
  ⟨Kepler.LP.M05.T40449041225t0000.pin⟩

/-- `119950459886_t0000`（easy_21#122）
M-05 pin: payload module `Kepler.LP.M05.T119950459886t0000` (packed .dat bound certificate). -/
theorem lpT119950459886t0000 : LpTerminalCertifiedPinned "119950459886_t0000" :=
  ⟨Kepler.LP.M05.T119950459886t0000.pin⟩

/-- `174213334022_t0000`（easy_21#123）
M-05 pin: payload module `Kepler.LP.M05.T174213334022t0000` (packed .dat bound certificate). -/
theorem lpT174213334022t0000 : LpTerminalCertifiedPinned "174213334022_t0000" :=
  ⟨Kepler.LP.M05.T174213334022t0000.pin⟩

/-- `202808174904_t0000`（easy_21#124）
M-05 pin: payload module `Kepler.LP.M05.T202808174904t0000` (packed .dat bound certificate). -/
theorem lpT202808174904t0000 : LpTerminalCertifiedPinned "202808174904_t0000" :=
  ⟨Kepler.LP.M05.T202808174904t0000.pin⟩

/-- `242579386278_t0000`（easy_21#125）
M-05 pin: payload module `Kepler.LP.M05.T242579386278t0000` (packed .dat bound certificate). -/
theorem lpT242579386278t0000 : LpTerminalCertifiedPinned "242579386278_t0000" :=
  ⟨Kepler.LP.M05.T242579386278t0000.pin⟩

/-- `241888261396_t0000`（easy_21#126）
M-05 pin: payload module `Kepler.LP.M05.T241888261396t0000` (packed .dat bound certificate). -/
theorem lpT241888261396t0000 : LpTerminalCertifiedPinned "241888261396_t0000" :=
  ⟨Kepler.LP.M05.T241888261396t0000.pin⟩

/-- `8402517741_t0000`（easy_21#127）
M-05 pin: payload module `Kepler.LP.M05.T8402517741t0000` (packed .dat bound certificate). -/
theorem lpT8402517741t0000 : LpTerminalCertifiedPinned "8402517741_t0000" :=
  ⟨Kepler.LP.M05.T8402517741t0000.pin⟩

/-- `250111953991_t0000`（easy_21#128）
M-05 pin: payload module `Kepler.LP.M05.T250111953991t0000` (packed .dat bound certificate). -/
theorem lpT250111953991t0000 : LpTerminalCertifiedPinned "250111953991_t0000" :=
  ⟨Kepler.LP.M05.T250111953991t0000.pin⟩

/-- `60254350166_t0000`（easy_21#129）
M-05 pin: payload module `Kepler.LP.M05.T60254350166t0000` (packed .dat bound certificate). -/
theorem lpT60254350166t0000 : LpTerminalCertifiedPinned "60254350166_t0000" :=
  ⟨Kepler.LP.M05.T60254350166t0000.pin⟩

/-- `202745429302_t0000`（easy_21#130）
M-05 pin: payload module `Kepler.LP.M05.T202745429302t0000` (packed .dat bound certificate). -/
theorem lpT202745429302t0000 : LpTerminalCertifiedPinned "202745429302_t0000" :=
  ⟨Kepler.LP.M05.T202745429302t0000.pin⟩

/-- `37438101999_t0000`（easy_21#131）
M-05 pin: payload module `Kepler.LP.M05.T37438101999t0000` (packed .dat bound certificate). -/
theorem lpT37438101999t0000 : LpTerminalCertifiedPinned "37438101999_t0000" :=
  ⟨Kepler.LP.M05.T37438101999t0000.pin⟩

/-- `213542372451_t0000`（easy_21#132）
M-05 pin: payload module `Kepler.LP.M05.T213542372451t0000` (packed .dat bound certificate). -/
theorem lpT213542372451t0000 : LpTerminalCertifiedPinned "213542372451_t0000" :=
  ⟨Kepler.LP.M05.T213542372451t0000.pin⟩

/-- `199014801583_t0000`（easy_21#133）
M-05 pin: payload module `Kepler.LP.M05.T199014801583t0000` (packed .dat bound certificate). -/
theorem lpT199014801583t0000 : LpTerminalCertifiedPinned "199014801583_t0000" :=
  ⟨Kepler.LP.M05.T199014801583t0000.pin⟩

/-- `110935920783_t0000`（easy_21#134）
M-05 pin: payload module `Kepler.LP.M05.T110935920783t0000` (packed .dat bound certificate). -/
theorem lpT110935920783t0000 : LpTerminalCertifiedPinned "110935920783_t0000" :=
  ⟨Kepler.LP.M05.T110935920783t0000.pin⟩

/-- `124320395537_t0000`（easy_21#135）
M-05 pin: payload module `Kepler.LP.M05.T124320395537t0000` (packed .dat bound certificate). -/
theorem lpT124320395537t0000 : LpTerminalCertifiedPinned "124320395537_t0000" :=
  ⟨Kepler.LP.M05.T124320395537t0000.pin⟩

/-- `50186663126_t0000`（easy_21#136）
M-05 pin: payload module `Kepler.LP.M05.T50186663126t0000` (packed .dat bound certificate). -/
theorem lpT50186663126t0000 : LpTerminalCertifiedPinned "50186663126_t0000" :=
  ⟨Kepler.LP.M05.T50186663126t0000.pin⟩

/-- `103026690464_t0000`（easy_21#137）
M-05 pin: payload module `Kepler.LP.M05.T103026690464t0000` (packed .dat bound certificate). -/
theorem lpT103026690464t0000 : LpTerminalCertifiedPinned "103026690464_t0000" :=
  ⟨Kepler.LP.M05.T103026690464t0000.pin⟩

/-- `42247303354_t0000`（easy_21#138）
M-05 pin: payload module `Kepler.LP.M05.T42247303354t0000` (packed .dat bound certificate). -/
theorem lpT42247303354t0000 : LpTerminalCertifiedPinned "42247303354_t0000" :=
  ⟨Kepler.LP.M05.T42247303354t0000.pin⟩

/-- `240868355906_t0000`（easy_21#139）
M-05 pin: payload module `Kepler.LP.M05.T240868355906t0000` (packed .dat bound certificate). -/
theorem lpT240868355906t0000 : LpTerminalCertifiedPinned "240868355906_t0000" :=
  ⟨Kepler.LP.M05.T240868355906t0000.pin⟩

/-- `135566305693_t0000`（easy_21#140）
M-05 pin: payload module `Kepler.LP.M05.T135566305693t0000` (packed .dat bound certificate). -/
theorem lpT135566305693t0000 : LpTerminalCertifiedPinned "135566305693_t0000" :=
  ⟨Kepler.LP.M05.T135566305693t0000.pin⟩

/-- `229249967593_t0000`（easy_21#141）
M-05 pin: payload module `Kepler.LP.M05.T229249967593t0000` (packed .dat bound certificate). -/
theorem lpT229249967593t0000 : LpTerminalCertifiedPinned "229249967593_t0000" :=
  ⟨Kepler.LP.M05.T229249967593t0000.pin⟩

/-- `129549112408_t0000`（easy_21#142）
M-05 pin: payload module `Kepler.LP.M05.T129549112408t0000` (packed .dat bound certificate). -/
theorem lpT129549112408t0000 : LpTerminalCertifiedPinned "129549112408_t0000" :=
  ⟨Kepler.LP.M05.T129549112408t0000.pin⟩

/-- `35003319396_t0000`（easy_21#143）
M-05 pin: payload module `Kepler.LP.M05.T35003319396t0000` (packed .dat bound certificate). -/
theorem lpT35003319396t0000 : LpTerminalCertifiedPinned "35003319396_t0000" :=
  ⟨Kepler.LP.M05.T35003319396t0000.pin⟩

/-- `177078101427_t0000`（easy_21#144）
M-05 pin: payload module `Kepler.LP.M05.T177078101427t0000` (packed .dat bound certificate). -/
theorem lpT177078101427t0000 : LpTerminalCertifiedPinned "177078101427_t0000" :=
  ⟨Kepler.LP.M05.T177078101427t0000.pin⟩

/-- `109142907255_t0000`（easy_21#145）
M-05 pin: payload module `Kepler.LP.M05.T109142907255t0000` (packed .dat bound certificate). -/
theorem lpT109142907255t0000 : LpTerminalCertifiedPinned "109142907255_t0000" :=
  ⟨Kepler.LP.M05.T109142907255t0000.pin⟩

/-- `155505190493_t0000`（easy_21#146）
M-05 pin: payload module `Kepler.LP.M05.T155505190493t0000` (packed .dat bound certificate). -/
theorem lpT155505190493t0000 : LpTerminalCertifiedPinned "155505190493_t0000" :=
  ⟨Kepler.LP.M05.T155505190493t0000.pin⟩

/-- `171153056931_t0000`（easy_21#147）
M-05 pin: payload module `Kepler.LP.M05.T171153056931t0000` (packed .dat bound certificate). -/
theorem lpT171153056931t0000 : LpTerminalCertifiedPinned "171153056931_t0000" :=
  ⟨Kepler.LP.M05.T171153056931t0000.pin⟩

/-- `12445216214_t0000`（easy_21#148）
M-05 pin: payload module `Kepler.LP.M05.T12445216214t0000` (packed .dat bound certificate). -/
theorem lpT12445216214t0000 : LpTerminalCertifiedPinned "12445216214_t0000" :=
  ⟨Kepler.LP.M05.T12445216214t0000.pin⟩

/-- `236722739089_t0000`（easy_21#149）
M-05 pin: payload module `Kepler.LP.M05.T236722739089t0000` (packed .dat bound certificate). -/
theorem lpT236722739089t0000 : LpTerminalCertifiedPinned "236722739089_t0000" :=
  ⟨Kepler.LP.M05.T236722739089t0000.pin⟩

/-- `69033236978_t0000`（easy_21#150）
M-05 pin: payload module `Kepler.LP.M05.T69033236978t0000` (packed .dat bound certificate). -/
theorem lpT69033236978t0000 : LpTerminalCertifiedPinned "69033236978_t0000" :=
  ⟨Kepler.LP.M05.T69033236978t0000.pin⟩

theorem lpAllRoot41Pinned : AllLpTerminalCertifiedPinned lpRootIds41 := by
  intro id hid
  simp only [lpRootIds41, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT243802548062t0000
  rcases hid with rfl | hid
  · exact lpT215707283446t0000
  rcases hid with rfl | hid
  · exact lpT82647939417t0000
  rcases hid with rfl | hid
  · exact lpT59252503025t0000
  rcases hid with rfl | hid
  · exact lpT210585990452t0000
  rcases hid with rfl | hid
  · exact lpT52530238618t0000
  rcases hid with rfl | hid
  · exact lpT224404987567t0000
  rcases hid with rfl | hid
  · exact lpT233931341779t0000
  rcases hid with rfl | hid
  · exact lpT68882847264t0000
  rcases hid with rfl | hid
  · exact lpT21954985267t0000
  rcases hid with rfl | hid
  · exact lpT23719841937t0000
  rcases hid with rfl | hid
  · exact lpT133920621053t0000
  rcases hid with rfl | hid
  · exact lpT200110452969t0000
  rcases hid with rfl | hid
  · exact lpT248401964543t0000
  rcases hid with rfl | hid
  · exact lpT12628310519t0000
  rcases hid with rfl | hid
  · exact lpT25417588844t0000
  rcases hid with rfl | hid
  · exact lpT200239991907t0000
  rcases hid with rfl | hid
  · exact lpT190035056745t0000
  rcases hid with rfl | hid
  · exact lpT139650491334t0000
  rcases hid with rfl | hid
  · exact lpT200319117099t0000
  rcases hid with rfl | hid
  · exact lpT83523524252t0000
  rcases hid with rfl | hid
  · exact lpT731083798t0000
  rcases hid with rfl | hid
  · exact lpT15735698577t0000
  rcases hid with rfl | hid
  · exact lpT225505222787t0000
  rcases hid with rfl | hid
  · exact lpT208504187711t0000
  rcases hid with rfl | hid
  · exact lpT167484272393t0000
  rcases hid with rfl | hid
  · exact lpT219434806619t0000
  rcases hid with rfl | hid
  · exact lpT8897472442t0000
  rcases hid with rfl | hid
  · exact lpT128818756350t0000
  rcases hid with rfl | hid
  · exact lpT150040755629t0000
  rcases hid with rfl | hid
  · exact lpT201382513238t0000
  rcases hid with rfl | hid
  · exact lpT49475645466t0000
  rcases hid with rfl | hid
  · exact lpT217423679139t0000
  rcases hid with rfl | hid
  · exact lpT196969108343t0000
  rcases hid with rfl | hid
  · exact lpT116325797642t0000
  rcases hid with rfl | hid
  · exact lpT168425472272t0000
  rcases hid with rfl | hid
  · exact lpT28875191168t0000
  rcases hid with rfl | hid
  · exact lpT143022559965t0000
  rcases hid with rfl | hid
  · exact lpT147568715907t0000
  rcases hid with rfl | hid
  · exact lpT61774001934t0000
  rcases hid with rfl | hid
  · exact lpT244215862676t0000
  rcases hid with rfl | hid
  · exact lpT81730311588t0000
  rcases hid with rfl | hid
  · exact lpT80631560903t0000
  rcases hid with rfl | hid
  · exact lpT212413490099t0000
  rcases hid with rfl | hid
  · exact lpT141478386103t0000
  rcases hid with rfl | hid
  · exact lpT141354223598t0000
  rcases hid with rfl | hid
  · exact lpT135680130401t0000
  rcases hid with rfl | hid
  · exact lpT196908107471t0000
  rcases hid with rfl | hid
  · exact lpT38936065623t0000
  rcases hid with rfl | hid
  · exact lpT69668621471t0000
  rcases hid with rfl | hid
  · exact lpT7620574145t0000
  rcases hid with rfl | hid
  · exact lpT170009087735t0000
  rcases hid with rfl | hid
  · exact lpT248016558252t0000
  rcases hid with rfl | hid
  · exact lpT102132845996t0000
  rcases hid with rfl | hid
  · exact lpT117078349495t0000
  rcases hid with rfl | hid
  · exact lpT83605856392t0000
  rcases hid with rfl | hid
  · exact lpT178838499186t0000
  rcases hid with rfl | hid
  · exact lpT199414018580t0000
  rcases hid with rfl | hid
  · exact lpT125707065788t0000
  rcases hid with rfl | hid
  · exact lpT159325848889t0000
  rcases hid with rfl | hid
  · exact lpT57955456339t0000
  rcases hid with rfl | hid
  · exact lpT191316614477t0000
  rcases hid with rfl | hid
  · exact lpT175565051993t0000
  rcases hid with rfl | hid
  · exact lpT159723585718t0000
  rcases hid with rfl | hid
  · exact lpT111229890129t0000
  rcases hid with rfl | hid
  · exact lpT70264503902t0000
  rcases hid with rfl | hid
  · exact lpT104973690672t0000
  rcases hid with rfl | hid
  · exact lpT78426220344t0000
  rcases hid with rfl | hid
  · exact lpT240151417111t0000
  rcases hid with rfl | hid
  · exact lpT178004845615t0000
  rcases hid with rfl | hid
  · exact lpT58712115115t0000
  rcases hid with rfl | hid
  · exact lpT72680688846t0000
  rcases hid with rfl | hid
  · exact lpT181785926632t0000
  rcases hid with rfl | hid
  · exact lpT17913105334t0000
  rcases hid with rfl | hid
  · exact lpT104845398266t0000
  rcases hid with rfl | hid
  · exact lpT93775581979t0000
  rcases hid with rfl | hid
  · exact lpT50225184725t0000
  rcases hid with rfl | hid
  · exact lpT96605542990t0000
  rcases hid with rfl | hid
  · exact lpT51673637011t0000
  rcases hid with rfl | hid
  · exact lpT208769044624t0000
  rcases hid with rfl | hid
  · exact lpT218172227719t0000
  rcases hid with rfl | hid
  · exact lpT137726772122t0000
  rcases hid with rfl | hid
  · exact lpT62948341495t0000
  rcases hid with rfl | hid
  · exact lpT214310827311t0000
  rcases hid with rfl | hid
  · exact lpT207637696372t0000
  rcases hid with rfl | hid
  · exact lpT138739181148t0000
  rcases hid with rfl | hid
  · exact lpT147860192551t0000
  rcases hid with rfl | hid
  · exact lpT119526845834t0000
  rcases hid with rfl | hid
  · exact lpT88838664232t0000
  rcases hid with rfl | hid
  · exact lpT70058884915t0000
  rcases hid with rfl | hid
  · exact lpT36975098404t0000
  rcases hid with rfl | hid
  · exact lpT88456464651t0000
  rcases hid with rfl | hid
  · exact lpT8514727350t0000
  rcases hid with rfl | hid
  · exact lpT75409775889t0000
  rcases hid with rfl | hid
  · exact lpT152202724840t0000
  rcases hid with rfl | hid
  · exact lpT124959526587t0000
  rcases hid with rfl | hid
  · exact lpT59722879357t0000
  rcases hid with rfl | hid
  · exact lpT84290972160t0000
  rcases hid with rfl | hid
  · exact lpT22357724146t0000
  rcases hid with rfl | hid
  · exact lpT9079003611t0000
  rcases hid with rfl | hid
  · exact lpT242892221570t0000
  rcases hid with rfl | hid
  · exact lpT98159397651t0000
  rcases hid with rfl | hid
  · exact lpT115068684489t0000
  rcases hid with rfl | hid
  · exact lpT216499679653t0000
  rcases hid with rfl | hid
  · exact lpT188326599078t0000
  rcases hid with rfl | hid
  · exact lpT68751656918t0000
  rcases hid with rfl | hid
  · exact lpT159436839556t0000
  rcases hid with rfl | hid
  · exact lpT136429684511t0000
  rcases hid with rfl | hid
  · exact lpT54711370078t0000
  rcases hid with rfl | hid
  · exact lpT58756034963t0000
  rcases hid with rfl | hid
  · exact lpT142038112250t0000
  rcases hid with rfl | hid
  · exact lpT104761462427t0000
  rcases hid with rfl | hid
  · exact lpT13694592027t0000
  rcases hid with rfl | hid
  · exact lpT7991774415t0000
  rcases hid with rfl | hid
  · exact lpT142806465362t0000
  rcases hid with rfl | hid
  · exact lpT20377537772t0000
  rcases hid with rfl | hid
  · exact lpT154195450964t0000
  rcases hid with rfl | hid
  · exact lpT151256028824t0000
  rcases hid with rfl | hid
  · exact lpT196436767492t0000
  rcases hid with rfl | hid
  · exact lpT55398131908t0000
  rcases hid with rfl | hid
  · exact lpT210578763784t0000
  rcases hid with rfl | hid
  · exact lpT18615221474t0000
  rcases hid with rfl | hid
  · exact lpT179227633643t0000
  rcases hid with rfl | hid
  · exact lpT67488603746t0000
  rcases hid with rfl | hid
  · exact lpT177696000082t0000
  rcases hid with rfl | hid
  · exact lpT72606614090t0000
  rcases hid with rfl | hid
  · exact lpT185416828236t0000
  rcases hid with rfl | hid
  · exact lpT21944588906t0000
  rcases hid with rfl | hid
  · exact lpT21739426724t0000
  rcases hid with rfl | hid
  · exact lpT33150180584t0000
  rcases hid with rfl | hid
  · exact lpT112478326513t0000
  rcases hid with rfl | hid
  · exact lpT100291477490t0000
  rcases hid with rfl | hid
  · exact lpT92690215572t0000
  rcases hid with rfl | hid
  · exact lpT155692091145t0000
  rcases hid with rfl | hid
  · exact lpT159886477543t0000
  rcases hid with rfl | hid
  · exact lpT27482537105t0000
  rcases hid with rfl | hid
  · exact lpT217502399307t0000
  rcases hid with rfl | hid
  · exact lpT173313254573t0000
  rcases hid with rfl | hid
  · exact lpT123092866696t0000
  rcases hid with rfl | hid
  · exact lpT224485322007t0000
  rcases hid with rfl | hid
  · exact lpT134318412255t0000
  rcases hid with rfl | hid
  · exact lpT8627846103t0000
  rcases hid with rfl | hid
  · exact lpT124001725592t0000
  rcases hid with rfl | hid
  · exact lpT141880686044t0000
  rcases hid with rfl | hid
  · exact lpT106886501491t0000
  rcases hid with rfl | hid
  · exact lpT7846797978t0000
  rcases hid with rfl | hid
  · exact lpT184344365357t0000
  rcases hid with rfl | hid
  · exact lpT136835893355t0000
  rcases hid with rfl | hid
  · exact lpT231201611462t0000
  rcases hid with rfl | hid
  · exact lpT210464697008t0000
  rcases hid with rfl | hid
  · exact lpT49177776291t0000
  rcases hid with rfl | hid
  · exact lpT13526439599t0000
  rcases hid with rfl | hid
  · exact lpT105291366819t0000
  rcases hid with rfl | hid
  · exact lpT248811231904t0000
  rcases hid with rfl | hid
  · exact lpT150371818305t0000
  rcases hid with rfl | hid
  · exact lpT110988063182t0000
  rcases hid with rfl | hid
  · exact lpT33294116095t0000
  rcases hid with rfl | hid
  · exact lpT11314371199t0000
  rcases hid with rfl | hid
  · exact lpT12095017992t0000
  rcases hid with rfl | hid
  · exact lpT122273511313t0000
  rcases hid with rfl | hid
  · exact lpT87537084722t0000
  rcases hid with rfl | hid
  · exact lpT239219176189t0000
  rcases hid with rfl | hid
  · exact lpT3559525185t0000
  rcases hid with rfl | hid
  · exact lpT224983861543t0000
  rcases hid with rfl | hid
  · exact lpT191820053855t0000
  rcases hid with rfl | hid
  · exact lpT83549091463t0000
  rcases hid with rfl | hid
  · exact lpT175832596460t0000
  rcases hid with rfl | hid
  · exact lpT32651654938t0000
  rcases hid with rfl | hid
  · exact lpT213372077182t0000
  rcases hid with rfl | hid
  · exact lpT181707676640t0000
  rcases hid with rfl | hid
  · exact lpT154690203221t0000
  rcases hid with rfl | hid
  · exact lpT109593725286t0000
  rcases hid with rfl | hid
  · exact lpT128415846770t0000
  rcases hid with rfl | hid
  · exact lpT148766925962t0000
  rcases hid with rfl | hid
  · exact lpT117880445674t0000
  rcases hid with rfl | hid
  · exact lpT137669962166t0000
  rcases hid with rfl | hid
  · exact lpT212783684772t0000
  rcases hid with rfl | hid
  · exact lpT68569069123t0000
  rcases hid with rfl | hid
  · exact lpT40456993523t0000
  rcases hid with rfl | hid
  · exact lpT3262919708t0000
  rcases hid with rfl | hid
  · exact lpT36835803056t0000
  rcases hid with rfl | hid
  · exact lpT122038617596t0000
  rcases hid with rfl | hid
  · exact lpT25769623672t0000
  rcases hid with rfl | hid
  · exact lpT77317278038t0000
  rcases hid with rfl | hid
  · exact lpT5650049673t0000
  rcases hid with rfl | hid
  · exact lpT99225970971t0000
  rcases hid with rfl | hid
  · exact lpT96239681240t0000
  rcases hid with rfl | hid
  · exact lpT206172144919t0000
  rcases hid with rfl | hid
  · exact lpT30589202473t0000
  rcases hid with rfl | hid
  · exact lpT154286277772t0000
  rcases hid with rfl | hid
  · exact lpT169197685870t0000
  rcases hid with rfl | hid
  · exact lpT99607222354t0000
  rcases hid with rfl | hid
  · exact lpT36462288672t0000
  rcases hid with rfl | hid
  · exact lpT211405272703t0000
  rcases hid with rfl | hid
  · exact lpT209389076750t0000
  rcases hid with rfl | hid
  · exact lpT131930077134t0000
  rcases hid with rfl | hid
  · exact lpT77299804974t0000
  rcases hid with rfl | hid
  · exact lpT32504808429t0000
  rcases hid with rfl | hid
  · exact lpT22501579830t0000
  rcases hid with rfl | hid
  · exact lpT198326641035t0000
  rcases hid with rfl | hid
  · exact lpT45559762820t0000
  rcases hid with rfl | hid
  · exact lpT25929927900t0000
  rcases hid with rfl | hid
  · exact lpT69668708671t0000
  rcases hid with rfl | hid
  · exact lpT125271553127t0000
  rcases hid with rfl | hid
  · exact lpT203583832943t0000
  rcases hid with rfl | hid
  · exact lpT16135154575t0000
  rcases hid with rfl | hid
  · exact lpT9626411802t0000
  rcases hid with rfl | hid
  · exact lpT16508612268t0000
  rcases hid with rfl | hid
  · exact lpT166727892836t0000
  rcases hid with rfl | hid
  · exact lpT164903863314t0000
  rcases hid with rfl | hid
  · exact lpT8850604269t0000
  rcases hid with rfl | hid
  · exact lpT31930779828t0000
  rcases hid with rfl | hid
  · exact lpT73967906682t0000
  rcases hid with rfl | hid
  · exact lpT188866476330t0000
  rcases hid with rfl | hid
  · exact lpT28622517928t0000
  rcases hid with rfl | hid
  · exact lpT29465975845t0000
  rcases hid with rfl | hid
  · exact lpT12425594360t0000
  rcases hid with rfl | hid
  · exact lpT89162052217t0000
  rcases hid with rfl | hid
  · exact lpT194253412314t0000
  rcases hid with rfl | hid
  · exact lpT116369901151t0000
  rcases hid with rfl | hid
  · exact lpT40449041225t0000
  rcases hid with rfl | hid
  · exact lpT119950459886t0000
  rcases hid with rfl | hid
  · exact lpT174213334022t0000
  rcases hid with rfl | hid
  · exact lpT202808174904t0000
  rcases hid with rfl | hid
  · exact lpT242579386278t0000
  rcases hid with rfl | hid
  · exact lpT241888261396t0000
  rcases hid with rfl | hid
  · exact lpT8402517741t0000
  rcases hid with rfl | hid
  · exact lpT250111953991t0000
  rcases hid with rfl | hid
  · exact lpT60254350166t0000
  rcases hid with rfl | hid
  · exact lpT202745429302t0000
  rcases hid with rfl | hid
  · exact lpT37438101999t0000
  rcases hid with rfl | hid
  · exact lpT213542372451t0000
  rcases hid with rfl | hid
  · exact lpT199014801583t0000
  rcases hid with rfl | hid
  · exact lpT110935920783t0000
  rcases hid with rfl | hid
  · exact lpT124320395537t0000
  rcases hid with rfl | hid
  · exact lpT50186663126t0000
  rcases hid with rfl | hid
  · exact lpT103026690464t0000
  rcases hid with rfl | hid
  · exact lpT42247303354t0000
  rcases hid with rfl | hid
  · exact lpT240868355906t0000
  rcases hid with rfl | hid
  · exact lpT135566305693t0000
  rcases hid with rfl | hid
  · exact lpT229249967593t0000
  rcases hid with rfl | hid
  · exact lpT129549112408t0000
  rcases hid with rfl | hid
  · exact lpT35003319396t0000
  rcases hid with rfl | hid
  · exact lpT177078101427t0000
  rcases hid with rfl | hid
  · exact lpT109142907255t0000
  rcases hid with rfl | hid
  · exact lpT155505190493t0000
  rcases hid with rfl | hid
  · exact lpT171153056931t0000
  rcases hid with rfl | hid
  · exact lpT12445216214t0000
  rcases hid with rfl | hid
  · exact lpT236722739089t0000
  rcases hid with rfl | hnil
  · exact lpT69033236978t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot41 : AllLpTerminalCertified lpRootIds41 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot41Pinned

end Kepler.Text.LP
