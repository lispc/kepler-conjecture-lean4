/-
  Kepler/Text/LP/LPLeafRoot55 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T93108535181t0000
import Kepler.LP.M05.T155394624052t0000
import Kepler.LP.M05.T154487071986t0000
import Kepler.LP.M05.T78939076734t0000
import Kepler.LP.M05.T15497399029t0000
import Kepler.LP.M05.T47712500359t0000
import Kepler.LP.M05.T62487325959t0000
import Kepler.LP.M05.T174482634053t0000
import Kepler.LP.M05.T86662581908t0000
import Kepler.LP.M05.T65533736425t0000
import Kepler.LP.M05.T205480638168t0000
import Kepler.LP.M05.T117517966050t0000
import Kepler.LP.M05.T166147050615t0000
import Kepler.LP.M05.T7634999699t0000
import Kepler.LP.M05.T64690958054t0000
import Kepler.LP.M05.T84510698979t0000
import Kepler.LP.M05.T151411806729t0000
import Kepler.LP.M05.T74555646205t0000
import Kepler.LP.M05.T135196812757t0000
import Kepler.LP.M05.T136037898570t0000
import Kepler.LP.M05.T50287843322t0000
import Kepler.LP.M05.T99951958281t0000
import Kepler.LP.M05.T139956682905t0000
import Kepler.LP.M05.T162349137993t0000
import Kepler.LP.M05.T184955710876t0000
import Kepler.LP.M05.T207509275884t0000
import Kepler.LP.M05.T4436579732t0000
import Kepler.LP.M05.T185730242495t0000
import Kepler.LP.M05.T57909799907t0000
import Kepler.LP.M05.T90301057469t0000
import Kepler.LP.M05.T89621260505t0000
import Kepler.LP.M05.T198984217937t0000
import Kepler.LP.M05.T172394768976t0000
import Kepler.LP.M05.T142560107668t0000
import Kepler.LP.M05.T105805342884t0000
import Kepler.LP.M05.T151992989601t0000
import Kepler.LP.M05.T118760185161t0000
import Kepler.LP.M05.T186154590173t0000
import Kepler.LP.M05.T184708408955t0000
import Kepler.LP.M05.T71856009802t0000
import Kepler.LP.M05.T136721142227t0000
import Kepler.LP.M05.T234507561880t0000
import Kepler.LP.M05.T88558131911t0000
import Kepler.LP.M05.T78193742603t0000
import Kepler.LP.M05.T118930653288t0000
import Kepler.LP.M05.T8235945413t0000
import Kepler.LP.M05.T17272290668t0000
import Kepler.LP.M05.T113193367152t0000
import Kepler.LP.M05.T105107299392t0000
import Kepler.LP.M05.T25752885434t0000
import Kepler.LP.M05.T224812283876t0000
import Kepler.LP.M05.T62321642123t0000
import Kepler.LP.M05.T11776212606t0000
import Kepler.LP.M05.T240016658499t0000
import Kepler.LP.M05.T156842701569t0000
import Kepler.LP.M05.T92954348781t0000
import Kepler.LP.M05.T241953274265t0000
import Kepler.LP.M05.T211669523918t0000
import Kepler.LP.M05.T99495921295t0000
import Kepler.LP.M05.T155500288768t0000
import Kepler.LP.M05.T107793375155t0000
import Kepler.LP.M05.T127118934455t0000
import Kepler.LP.M05.T85083243206t0000
import Kepler.LP.M05.T195267286243t0000
import Kepler.LP.M05.T91057093091t0000
import Kepler.LP.M05.T156304869575t0000
import Kepler.LP.M05.T237779760375t0000
import Kepler.LP.M05.T166395767822t0000
import Kepler.LP.M05.T24272310580t0000
import Kepler.LP.M05.T108332763585t0000
import Kepler.LP.M05.T63854133772t0000
import Kepler.LP.M05.T114229711676t0000
import Kepler.LP.M05.T181525145254t0000
import Kepler.LP.M05.T82652699514t0000
import Kepler.LP.M05.T138380643148t0000
import Kepler.LP.M05.T226026772995t0000
import Kepler.LP.M05.T234209313495t0000
import Kepler.LP.M05.T83273755914t0000
import Kepler.LP.M05.T154294677472t0000
import Kepler.LP.M05.T185270110110t0000
import Kepler.LP.M05.T146752762938t0000
import Kepler.LP.M05.T231041975813t0000
import Kepler.LP.M05.T249935531394t0000
import Kepler.LP.M05.T135963390609t0000
import Kepler.LP.M05.T195818795152t0000
import Kepler.LP.M05.T83797160730t0000
import Kepler.LP.M05.T110468945397t0000
import Kepler.LP.M05.T96051562619t0000
import Kepler.LP.M05.T78273782057t0000
import Kepler.LP.M05.T15547659160t0000
import Kepler.LP.M05.T15982086191t0000
import Kepler.LP.M05.T161832391637t0000
import Kepler.LP.M05.T66796561130t0000
import Kepler.LP.M05.T251634013161t0000
import Kepler.LP.M05.T221676492524t0000
import Kepler.LP.M05.T164040987295t0000
import Kepler.LP.M05.T82696665513t0000
import Kepler.LP.M05.T63626063287t0000
import Kepler.LP.M05.T19387627974t0000
import Kepler.LP.M05.T49934499068t0000
import Kepler.LP.M05.T54795426643t0000
import Kepler.LP.M05.T73344142532t0000
import Kepler.LP.M05.T204306656689t0000
import Kepler.LP.M05.T187304347935t0000
import Kepler.LP.M05.T81333161401t0000
import Kepler.LP.M05.T136834975198t0000
import Kepler.LP.M05.T120340408774t0000
import Kepler.LP.M05.T239252556798t0000
import Kepler.LP.M05.T210489426090t0000
import Kepler.LP.M05.T20841842999t0000
import Kepler.LP.M05.T156082501745t0000
import Kepler.LP.M05.T159024819799t0000
import Kepler.LP.M05.T66841103480t0000
import Kepler.LP.M05.T163629618002t0000
import Kepler.LP.M05.T34743354603t0000
import Kepler.LP.M05.T138698744541t0000
import Kepler.LP.M05.T67672569759t0000
import Kepler.LP.M05.T240708641567t0000
import Kepler.LP.M05.T184091588989t0000
import Kepler.LP.M05.T32211684446t0000
import Kepler.LP.M05.T208291342954t0000
import Kepler.LP.M05.T142110951139t0000
import Kepler.LP.M05.T169583057682t0000
import Kepler.LP.M05.T17397428292t0000
import Kepler.LP.M05.T210700857964t0000
import Kepler.LP.M05.T77104900157t0000
import Kepler.LP.M05.T102045218426t0000
import Kepler.LP.M05.T143977046264t0000
import Kepler.LP.M05.T163224054973t0000
import Kepler.LP.M05.T82534279703t0000
import Kepler.LP.M05.T166392803588t0000
import Kepler.LP.M05.T208962612162t0000
import Kepler.LP.M05.T249106871860t0000
import Kepler.LP.M05.T75509602587t0000
import Kepler.LP.M05.T128973347934t0000
import Kepler.LP.M05.T175386145289t0000
import Kepler.LP.M05.T98494157544t0000
import Kepler.LP.M05.T172878736997t0000
import Kepler.LP.M05.T159652545617t0000
import Kepler.LP.M05.T105737294826t0000
import Kepler.LP.M05.T21547896479t0000
import Kepler.LP.M05.T312385930t0000
import Kepler.LP.M05.T57362475007t0000
import Kepler.LP.M05.T157352067169t0000
import Kepler.LP.M05.T3353494511t0000
import Kepler.LP.M05.T244904961249t0000
import Kepler.LP.M05.T6500824311t0000
import Kepler.LP.M05.T13714116811t0000
import Kepler.LP.M05.T80036732050t0000
import Kepler.LP.M05.T154720780994t0000
import Kepler.LP.M05.T169884521740t0000
import Kepler.LP.M05.T68074179075t0000
import Kepler.LP.M05.T32274786526t0000
import Kepler.LP.M05.T49206393139t0000
import Kepler.LP.M05.T38595695557t0000
import Kepler.LP.M05.T189299909644t0000
import Kepler.LP.M05.T109467533830t0000
import Kepler.LP.M05.T232993599384t0000
import Kepler.LP.M05.T152494378335t0000
import Kepler.LP.M05.T206492436791t0000
import Kepler.LP.M05.T53565528361t0000
import Kepler.LP.M05.T115722535138t0000
import Kepler.LP.M05.T46320120712t0000
import Kepler.LP.M05.T250633978836t0000
import Kepler.LP.M05.T108580531097t0000
import Kepler.LP.M05.T198997147503t0000
import Kepler.LP.M05.T131290532204t0000
import Kepler.LP.M05.T169820221424t0000
import Kepler.LP.M05.T11581261240t0000
import Kepler.LP.M05.T39479092404t0000
import Kepler.LP.M05.T71778705932t0000
import Kepler.LP.M05.T44812590138t0000
import Kepler.LP.M05.T99291872844t0000
import Kepler.LP.M05.T177612428943t0000
import Kepler.LP.M05.T188765627246t0000
import Kepler.LP.M05.T24360527715t0000
import Kepler.LP.M05.T156205492364t0000
import Kepler.LP.M05.T85906474445t0000
import Kepler.LP.M05.T180066274131t0000
import Kepler.LP.M05.T92912571896t0000
import Kepler.LP.M05.T171360008990t0000
import Kepler.LP.M05.T231978402037t0000
import Kepler.LP.M05.T164449699619t0000
import Kepler.LP.M05.T105690289122t0000
import Kepler.LP.M05.T214085735280t0000
import Kepler.LP.M05.T101942059819t0000
import Kepler.LP.M05.T47629739689t0000
import Kepler.LP.M05.T133345840101t0000
import Kepler.LP.M05.T240991287030t0000
import Kepler.LP.M05.T42451936123t0000
import Kepler.LP.M05.T174441083521t0000
import Kepler.LP.M05.T153148656273t0000
import Kepler.LP.M05.T94469803172t0000
import Kepler.LP.M05.T23281167891t0000
import Kepler.LP.M05.T68284030t0000
import Kepler.LP.M05.T80755937253t0000
import Kepler.LP.M05.T102155587623t0000
import Kepler.LP.M05.T204393963717t0000
import Kepler.LP.M05.T84599609315t0000
import Kepler.LP.M05.T6628158558t0000
import Kepler.LP.M05.T17881801435t0000
import Kepler.LP.M05.T170010766524t0000
import Kepler.LP.M05.T221968027913t0000
import Kepler.LP.M05.T137531273542t0000
import Kepler.LP.M05.T167260569241t0000
import Kepler.LP.M05.T66485180940t0000
import Kepler.LP.M05.T135535770892t0000
import Kepler.LP.M05.T227907926700t0000
import Kepler.LP.M05.T59916528009t0000
import Kepler.LP.M05.T190781858621t0000
import Kepler.LP.M05.T221010004954t0000
import Kepler.LP.M05.T32672812959t0000
import Kepler.LP.M05.T119040238600t0000
import Kepler.LP.M05.T120098815297t0000
import Kepler.LP.M05.T159500051708t0000
import Kepler.LP.M05.T203984861953t0000
import Kepler.LP.M05.T151411726630t0000
import Kepler.LP.M05.T19317414606t0000
import Kepler.LP.M05.T38865351758t0000
import Kepler.LP.M05.T17623009188t0000
import Kepler.LP.M05.T63291071052t0000
import Kepler.LP.M05.T22079350285t0000
import Kepler.LP.M05.T149480083408t0000
import Kepler.LP.M05.T22726254545t0000
import Kepler.LP.M05.T63715097210t0000
import Kepler.LP.M05.T28624880552t0000
import Kepler.LP.M05.T52665337411t0000
import Kepler.LP.M05.T10285686595t0000
import Kepler.LP.M05.T81825112733t0000
import Kepler.LP.M05.T39520839730t0000
import Kepler.LP.M05.T20386351812t0000
import Kepler.LP.M05.T151410124042t0000
import Kepler.LP.M05.T239392297070t0000
import Kepler.LP.M05.T80577228569t0000
import Kepler.LP.M05.T102329032091t0000
import Kepler.LP.M05.T195594484246t0000
import Kepler.LP.M05.T85880863246t0000
import Kepler.LP.M05.T121880086682t0000
import Kepler.LP.M05.T42497732892t0000
import Kepler.LP.M05.T49278358806t0000
import Kepler.LP.M05.T4146889658t0000
import Kepler.LP.M05.T199442065044t0000
import Kepler.LP.M05.T222817237748t0000
import Kepler.LP.M05.T55217128787t0000
import Kepler.LP.M05.T146978335502t0000
import Kepler.LP.M05.T36415853144t0000
import Kepler.LP.M05.T106121085887t0000
import Kepler.LP.M05.T115568600970t0000
import Kepler.LP.M05.T67999922550t0000
import Kepler.LP.M05.T1604153357t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `93108535181_t0000`（easy_3#8）
M-05 pin: payload module `Kepler.LP.M05.T93108535181t0000` (packed .dat bound certificate). -/
theorem lpT93108535181t0000 : LpTerminalCertifiedPinned "93108535181_t0000" :=
  ⟨Kepler.LP.M05.T93108535181t0000.pin⟩

/-- `155394624052_t0000`（easy_3#9）
M-05 pin: payload module `Kepler.LP.M05.T155394624052t0000` (packed .dat bound certificate). -/
theorem lpT155394624052t0000 : LpTerminalCertifiedPinned "155394624052_t0000" :=
  ⟨Kepler.LP.M05.T155394624052t0000.pin⟩

/-- `154487071986_t0000`（easy_3#10）
M-05 pin: payload module `Kepler.LP.M05.T154487071986t0000` (packed .dat bound certificate). -/
theorem lpT154487071986t0000 : LpTerminalCertifiedPinned "154487071986_t0000" :=
  ⟨Kepler.LP.M05.T154487071986t0000.pin⟩

/-- `78939076734_t0000`（easy_3#11）
M-05 pin: payload module `Kepler.LP.M05.T78939076734t0000` (packed .dat bound certificate). -/
theorem lpT78939076734t0000 : LpTerminalCertifiedPinned "78939076734_t0000" :=
  ⟨Kepler.LP.M05.T78939076734t0000.pin⟩

/-- `15497399029_t0000`（easy_3#12）
M-05 pin: payload module `Kepler.LP.M05.T15497399029t0000` (packed .dat bound certificate). -/
theorem lpT15497399029t0000 : LpTerminalCertifiedPinned "15497399029_t0000" :=
  ⟨Kepler.LP.M05.T15497399029t0000.pin⟩

/-- `47712500359_t0000`（easy_3#13）
M-05 pin: payload module `Kepler.LP.M05.T47712500359t0000` (packed .dat bound certificate). -/
theorem lpT47712500359t0000 : LpTerminalCertifiedPinned "47712500359_t0000" :=
  ⟨Kepler.LP.M05.T47712500359t0000.pin⟩

/-- `62487325959_t0000`（easy_3#16）
M-05 pin: payload module `Kepler.LP.M05.T62487325959t0000` (packed .dat bound certificate). -/
theorem lpT62487325959t0000 : LpTerminalCertifiedPinned "62487325959_t0000" :=
  ⟨Kepler.LP.M05.T62487325959t0000.pin⟩

/-- `174482634053_t0000`（easy_3#17）
M-05 pin: payload module `Kepler.LP.M05.T174482634053t0000` (packed .dat bound certificate). -/
theorem lpT174482634053t0000 : LpTerminalCertifiedPinned "174482634053_t0000" :=
  ⟨Kepler.LP.M05.T174482634053t0000.pin⟩

/-- `86662581908_t0000`（easy_3#20）
M-05 pin: payload module `Kepler.LP.M05.T86662581908t0000` (packed .dat bound certificate). -/
theorem lpT86662581908t0000 : LpTerminalCertifiedPinned "86662581908_t0000" :=
  ⟨Kepler.LP.M05.T86662581908t0000.pin⟩

/-- `65533736425_t0000`（easy_3#22）
M-05 pin: payload module `Kepler.LP.M05.T65533736425t0000` (packed .dat bound certificate). -/
theorem lpT65533736425t0000 : LpTerminalCertifiedPinned "65533736425_t0000" :=
  ⟨Kepler.LP.M05.T65533736425t0000.pin⟩

/-- `205480638168_t0000`（easy_3#23）
M-05 pin: payload module `Kepler.LP.M05.T205480638168t0000` (packed .dat bound certificate). -/
theorem lpT205480638168t0000 : LpTerminalCertifiedPinned "205480638168_t0000" :=
  ⟨Kepler.LP.M05.T205480638168t0000.pin⟩

/-- `117517966050_t0000`（easy_3#24）
M-05 pin: payload module `Kepler.LP.M05.T117517966050t0000` (packed .dat bound certificate). -/
theorem lpT117517966050t0000 : LpTerminalCertifiedPinned "117517966050_t0000" :=
  ⟨Kepler.LP.M05.T117517966050t0000.pin⟩

/-- `166147050615_t0000`（easy_3#25）
M-05 pin: payload module `Kepler.LP.M05.T166147050615t0000` (packed .dat bound certificate). -/
theorem lpT166147050615t0000 : LpTerminalCertifiedPinned "166147050615_t0000" :=
  ⟨Kepler.LP.M05.T166147050615t0000.pin⟩

/-- `7634999699_t0000`（easy_3#26）
M-05 pin: payload module `Kepler.LP.M05.T7634999699t0000` (packed .dat bound certificate). -/
theorem lpT7634999699t0000 : LpTerminalCertifiedPinned "7634999699_t0000" :=
  ⟨Kepler.LP.M05.T7634999699t0000.pin⟩

/-- `64690958054_t0000`（easy_3#27）
M-05 pin: payload module `Kepler.LP.M05.T64690958054t0000` (packed .dat bound certificate). -/
theorem lpT64690958054t0000 : LpTerminalCertifiedPinned "64690958054_t0000" :=
  ⟨Kepler.LP.M05.T64690958054t0000.pin⟩

/-- `84510698979_t0000`（easy_3#28）
M-05 pin: payload module `Kepler.LP.M05.T84510698979t0000` (packed .dat bound certificate). -/
theorem lpT84510698979t0000 : LpTerminalCertifiedPinned "84510698979_t0000" :=
  ⟨Kepler.LP.M05.T84510698979t0000.pin⟩

/-- `151411806729_t0000`（easy_3#29）
M-05 pin: payload module `Kepler.LP.M05.T151411806729t0000` (packed .dat bound certificate). -/
theorem lpT151411806729t0000 : LpTerminalCertifiedPinned "151411806729_t0000" :=
  ⟨Kepler.LP.M05.T151411806729t0000.pin⟩

/-- `74555646205_t0000`（easy_3#30）
M-05 pin: payload module `Kepler.LP.M05.T74555646205t0000` (packed .dat bound certificate). -/
theorem lpT74555646205t0000 : LpTerminalCertifiedPinned "74555646205_t0000" :=
  ⟨Kepler.LP.M05.T74555646205t0000.pin⟩

/-- `135196812757_t0000`（easy_3#31）
M-05 pin: payload module `Kepler.LP.M05.T135196812757t0000` (packed .dat bound certificate). -/
theorem lpT135196812757t0000 : LpTerminalCertifiedPinned "135196812757_t0000" :=
  ⟨Kepler.LP.M05.T135196812757t0000.pin⟩

/-- `136037898570_t0000`（easy_3#32）
M-05 pin: payload module `Kepler.LP.M05.T136037898570t0000` (packed .dat bound certificate). -/
theorem lpT136037898570t0000 : LpTerminalCertifiedPinned "136037898570_t0000" :=
  ⟨Kepler.LP.M05.T136037898570t0000.pin⟩

/-- `50287843322_t0000`（easy_3#33）
M-05 pin: payload module `Kepler.LP.M05.T50287843322t0000` (packed .dat bound certificate). -/
theorem lpT50287843322t0000 : LpTerminalCertifiedPinned "50287843322_t0000" :=
  ⟨Kepler.LP.M05.T50287843322t0000.pin⟩

/-- `99951958281_t0000`（easy_3#35）
M-05 pin: payload module `Kepler.LP.M05.T99951958281t0000` (packed .dat bound certificate). -/
theorem lpT99951958281t0000 : LpTerminalCertifiedPinned "99951958281_t0000" :=
  ⟨Kepler.LP.M05.T99951958281t0000.pin⟩

/-- `139956682905_t0000`（easy_3#36）
M-05 pin: payload module `Kepler.LP.M05.T139956682905t0000` (packed .dat bound certificate). -/
theorem lpT139956682905t0000 : LpTerminalCertifiedPinned "139956682905_t0000" :=
  ⟨Kepler.LP.M05.T139956682905t0000.pin⟩

/-- `162349137993_t0000`（easy_3#37）
M-05 pin: payload module `Kepler.LP.M05.T162349137993t0000` (packed .dat bound certificate). -/
theorem lpT162349137993t0000 : LpTerminalCertifiedPinned "162349137993_t0000" :=
  ⟨Kepler.LP.M05.T162349137993t0000.pin⟩

/-- `184955710876_t0000`（easy_3#38）
M-05 pin: payload module `Kepler.LP.M05.T184955710876t0000` (packed .dat bound certificate). -/
theorem lpT184955710876t0000 : LpTerminalCertifiedPinned "184955710876_t0000" :=
  ⟨Kepler.LP.M05.T184955710876t0000.pin⟩

/-- `207509275884_t0000`（easy_3#39）
M-05 pin: payload module `Kepler.LP.M05.T207509275884t0000` (packed .dat bound certificate). -/
theorem lpT207509275884t0000 : LpTerminalCertifiedPinned "207509275884_t0000" :=
  ⟨Kepler.LP.M05.T207509275884t0000.pin⟩

/-- `4436579732_t0000`（easy_3#40）
M-05 pin: payload module `Kepler.LP.M05.T4436579732t0000` (packed .dat bound certificate). -/
theorem lpT4436579732t0000 : LpTerminalCertifiedPinned "4436579732_t0000" :=
  ⟨Kepler.LP.M05.T4436579732t0000.pin⟩

/-- `185730242495_t0000`（easy_3#41）
M-05 pin: payload module `Kepler.LP.M05.T185730242495t0000` (packed .dat bound certificate). -/
theorem lpT185730242495t0000 : LpTerminalCertifiedPinned "185730242495_t0000" :=
  ⟨Kepler.LP.M05.T185730242495t0000.pin⟩

/-- `57909799907_t0000`（easy_3#42）
M-05 pin: payload module `Kepler.LP.M05.T57909799907t0000` (packed .dat bound certificate). -/
theorem lpT57909799907t0000 : LpTerminalCertifiedPinned "57909799907_t0000" :=
  ⟨Kepler.LP.M05.T57909799907t0000.pin⟩

/-- `90301057469_t0000`（easy_3#43）
M-05 pin: payload module `Kepler.LP.M05.T90301057469t0000` (packed .dat bound certificate). -/
theorem lpT90301057469t0000 : LpTerminalCertifiedPinned "90301057469_t0000" :=
  ⟨Kepler.LP.M05.T90301057469t0000.pin⟩

/-- `89621260505_t0000`（easy_3#44）
M-05 pin: payload module `Kepler.LP.M05.T89621260505t0000` (packed .dat bound certificate). -/
theorem lpT89621260505t0000 : LpTerminalCertifiedPinned "89621260505_t0000" :=
  ⟨Kepler.LP.M05.T89621260505t0000.pin⟩

/-- `198984217937_t0000`（easy_3#45）
M-05 pin: payload module `Kepler.LP.M05.T198984217937t0000` (packed .dat bound certificate). -/
theorem lpT198984217937t0000 : LpTerminalCertifiedPinned "198984217937_t0000" :=
  ⟨Kepler.LP.M05.T198984217937t0000.pin⟩

/-- `172394768976_t0000`（easy_3#46）
M-05 pin: payload module `Kepler.LP.M05.T172394768976t0000` (packed .dat bound certificate). -/
theorem lpT172394768976t0000 : LpTerminalCertifiedPinned "172394768976_t0000" :=
  ⟨Kepler.LP.M05.T172394768976t0000.pin⟩

/-- `142560107668_t0000`（easy_3#48）
M-05 pin: payload module `Kepler.LP.M05.T142560107668t0000` (packed .dat bound certificate). -/
theorem lpT142560107668t0000 : LpTerminalCertifiedPinned "142560107668_t0000" :=
  ⟨Kepler.LP.M05.T142560107668t0000.pin⟩

/-- `105805342884_t0000`（easy_3#49）
M-05 pin: payload module `Kepler.LP.M05.T105805342884t0000` (packed .dat bound certificate). -/
theorem lpT105805342884t0000 : LpTerminalCertifiedPinned "105805342884_t0000" :=
  ⟨Kepler.LP.M05.T105805342884t0000.pin⟩

/-- `151992989601_t0000`（easy_3#51）
M-05 pin: payload module `Kepler.LP.M05.T151992989601t0000` (packed .dat bound certificate). -/
theorem lpT151992989601t0000 : LpTerminalCertifiedPinned "151992989601_t0000" :=
  ⟨Kepler.LP.M05.T151992989601t0000.pin⟩

/-- `118760185161_t0000`（easy_3#52）
M-05 pin: payload module `Kepler.LP.M05.T118760185161t0000` (packed .dat bound certificate). -/
theorem lpT118760185161t0000 : LpTerminalCertifiedPinned "118760185161_t0000" :=
  ⟨Kepler.LP.M05.T118760185161t0000.pin⟩

/-- `186154590173_t0000`（easy_3#53）
M-05 pin: payload module `Kepler.LP.M05.T186154590173t0000` (packed .dat bound certificate). -/
theorem lpT186154590173t0000 : LpTerminalCertifiedPinned "186154590173_t0000" :=
  ⟨Kepler.LP.M05.T186154590173t0000.pin⟩

/-- `184708408955_t0000`（easy_3#54）
M-05 pin: payload module `Kepler.LP.M05.T184708408955t0000` (packed .dat bound certificate). -/
theorem lpT184708408955t0000 : LpTerminalCertifiedPinned "184708408955_t0000" :=
  ⟨Kepler.LP.M05.T184708408955t0000.pin⟩

/-- `71856009802_t0000`（easy_3#55）
M-05 pin: payload module `Kepler.LP.M05.T71856009802t0000` (packed .dat bound certificate). -/
theorem lpT71856009802t0000 : LpTerminalCertifiedPinned "71856009802_t0000" :=
  ⟨Kepler.LP.M05.T71856009802t0000.pin⟩

/-- `136721142227_t0000`（easy_3#56）
M-05 pin: payload module `Kepler.LP.M05.T136721142227t0000` (packed .dat bound certificate). -/
theorem lpT136721142227t0000 : LpTerminalCertifiedPinned "136721142227_t0000" :=
  ⟨Kepler.LP.M05.T136721142227t0000.pin⟩

/-- `234507561880_t0000`（easy_3#57）
M-05 pin: payload module `Kepler.LP.M05.T234507561880t0000` (packed .dat bound certificate). -/
theorem lpT234507561880t0000 : LpTerminalCertifiedPinned "234507561880_t0000" :=
  ⟨Kepler.LP.M05.T234507561880t0000.pin⟩

/-- `88558131911_t0000`（easy_3#58）
M-05 pin: payload module `Kepler.LP.M05.T88558131911t0000` (packed .dat bound certificate). -/
theorem lpT88558131911t0000 : LpTerminalCertifiedPinned "88558131911_t0000" :=
  ⟨Kepler.LP.M05.T88558131911t0000.pin⟩

/-- `78193742603_t0000`（easy_3#59）
M-05 pin: payload module `Kepler.LP.M05.T78193742603t0000` (packed .dat bound certificate). -/
theorem lpT78193742603t0000 : LpTerminalCertifiedPinned "78193742603_t0000" :=
  ⟨Kepler.LP.M05.T78193742603t0000.pin⟩

/-- `118930653288_t0000`（easy_3#60）
M-05 pin: payload module `Kepler.LP.M05.T118930653288t0000` (packed .dat bound certificate). -/
theorem lpT118930653288t0000 : LpTerminalCertifiedPinned "118930653288_t0000" :=
  ⟨Kepler.LP.M05.T118930653288t0000.pin⟩

/-- `8235945413_t0000`（easy_3#61）
M-05 pin: payload module `Kepler.LP.M05.T8235945413t0000` (packed .dat bound certificate). -/
theorem lpT8235945413t0000 : LpTerminalCertifiedPinned "8235945413_t0000" :=
  ⟨Kepler.LP.M05.T8235945413t0000.pin⟩

/-- `17272290668_t0000`（easy_3#63）
M-05 pin: payload module `Kepler.LP.M05.T17272290668t0000` (packed .dat bound certificate). -/
theorem lpT17272290668t0000 : LpTerminalCertifiedPinned "17272290668_t0000" :=
  ⟨Kepler.LP.M05.T17272290668t0000.pin⟩

/-- `113193367152_t0000`（easy_3#64）
M-05 pin: payload module `Kepler.LP.M05.T113193367152t0000` (packed .dat bound certificate). -/
theorem lpT113193367152t0000 : LpTerminalCertifiedPinned "113193367152_t0000" :=
  ⟨Kepler.LP.M05.T113193367152t0000.pin⟩

/-- `105107299392_t0000`（easy_3#65）
M-05 pin: payload module `Kepler.LP.M05.T105107299392t0000` (packed .dat bound certificate). -/
theorem lpT105107299392t0000 : LpTerminalCertifiedPinned "105107299392_t0000" :=
  ⟨Kepler.LP.M05.T105107299392t0000.pin⟩

/-- `25752885434_t0000`（easy_3#70）
M-05 pin: payload module `Kepler.LP.M05.T25752885434t0000` (packed .dat bound certificate). -/
theorem lpT25752885434t0000 : LpTerminalCertifiedPinned "25752885434_t0000" :=
  ⟨Kepler.LP.M05.T25752885434t0000.pin⟩

/-- `224812283876_t0000`（easy_3#71）
M-05 pin: payload module `Kepler.LP.M05.T224812283876t0000` (packed .dat bound certificate). -/
theorem lpT224812283876t0000 : LpTerminalCertifiedPinned "224812283876_t0000" :=
  ⟨Kepler.LP.M05.T224812283876t0000.pin⟩

/-- `62321642123_t0000`（easy_3#72）
M-05 pin: payload module `Kepler.LP.M05.T62321642123t0000` (packed .dat bound certificate). -/
theorem lpT62321642123t0000 : LpTerminalCertifiedPinned "62321642123_t0000" :=
  ⟨Kepler.LP.M05.T62321642123t0000.pin⟩

/-- `11776212606_t0000`（easy_3#74）
M-05 pin: payload module `Kepler.LP.M05.T11776212606t0000` (packed .dat bound certificate). -/
theorem lpT11776212606t0000 : LpTerminalCertifiedPinned "11776212606_t0000" :=
  ⟨Kepler.LP.M05.T11776212606t0000.pin⟩

/-- `240016658499_t0000`（easy_3#75）
M-05 pin: payload module `Kepler.LP.M05.T240016658499t0000` (packed .dat bound certificate). -/
theorem lpT240016658499t0000 : LpTerminalCertifiedPinned "240016658499_t0000" :=
  ⟨Kepler.LP.M05.T240016658499t0000.pin⟩

/-- `156842701569_t0000`（easy_3#76）
M-05 pin: payload module `Kepler.LP.M05.T156842701569t0000` (packed .dat bound certificate). -/
theorem lpT156842701569t0000 : LpTerminalCertifiedPinned "156842701569_t0000" :=
  ⟨Kepler.LP.M05.T156842701569t0000.pin⟩

/-- `92954348781_t0000`（easy_3#77）
M-05 pin: payload module `Kepler.LP.M05.T92954348781t0000` (packed .dat bound certificate). -/
theorem lpT92954348781t0000 : LpTerminalCertifiedPinned "92954348781_t0000" :=
  ⟨Kepler.LP.M05.T92954348781t0000.pin⟩

/-- `241953274265_t0000`（easy_3#78）
M-05 pin: payload module `Kepler.LP.M05.T241953274265t0000` (packed .dat bound certificate). -/
theorem lpT241953274265t0000 : LpTerminalCertifiedPinned "241953274265_t0000" :=
  ⟨Kepler.LP.M05.T241953274265t0000.pin⟩

/-- `211669523918_t0000`（easy_3#79）
M-05 pin: payload module `Kepler.LP.M05.T211669523918t0000` (packed .dat bound certificate). -/
theorem lpT211669523918t0000 : LpTerminalCertifiedPinned "211669523918_t0000" :=
  ⟨Kepler.LP.M05.T211669523918t0000.pin⟩

/-- `99495921295_t0000`（easy_3#80）
M-05 pin: payload module `Kepler.LP.M05.T99495921295t0000` (packed .dat bound certificate). -/
theorem lpT99495921295t0000 : LpTerminalCertifiedPinned "99495921295_t0000" :=
  ⟨Kepler.LP.M05.T99495921295t0000.pin⟩

/-- `155500288768_t0000`（easy_3#82）
M-05 pin: payload module `Kepler.LP.M05.T155500288768t0000` (packed .dat bound certificate). -/
theorem lpT155500288768t0000 : LpTerminalCertifiedPinned "155500288768_t0000" :=
  ⟨Kepler.LP.M05.T155500288768t0000.pin⟩

/-- `107793375155_t0000`（easy_3#83）
M-05 pin: payload module `Kepler.LP.M05.T107793375155t0000` (packed .dat bound certificate). -/
theorem lpT107793375155t0000 : LpTerminalCertifiedPinned "107793375155_t0000" :=
  ⟨Kepler.LP.M05.T107793375155t0000.pin⟩

/-- `127118934455_t0000`（easy_3#85）
M-05 pin: payload module `Kepler.LP.M05.T127118934455t0000` (packed .dat bound certificate). -/
theorem lpT127118934455t0000 : LpTerminalCertifiedPinned "127118934455_t0000" :=
  ⟨Kepler.LP.M05.T127118934455t0000.pin⟩

/-- `85083243206_t0000`（easy_3#86）
M-05 pin: payload module `Kepler.LP.M05.T85083243206t0000` (packed .dat bound certificate). -/
theorem lpT85083243206t0000 : LpTerminalCertifiedPinned "85083243206_t0000" :=
  ⟨Kepler.LP.M05.T85083243206t0000.pin⟩

/-- `195267286243_t0000`（easy_3#88）
M-05 pin: payload module `Kepler.LP.M05.T195267286243t0000` (packed .dat bound certificate). -/
theorem lpT195267286243t0000 : LpTerminalCertifiedPinned "195267286243_t0000" :=
  ⟨Kepler.LP.M05.T195267286243t0000.pin⟩

/-- `91057093091_t0000`（easy_3#89）
M-05 pin: payload module `Kepler.LP.M05.T91057093091t0000` (packed .dat bound certificate). -/
theorem lpT91057093091t0000 : LpTerminalCertifiedPinned "91057093091_t0000" :=
  ⟨Kepler.LP.M05.T91057093091t0000.pin⟩

/-- `156304869575_t0000`（easy_3#90）
M-05 pin: payload module `Kepler.LP.M05.T156304869575t0000` (packed .dat bound certificate). -/
theorem lpT156304869575t0000 : LpTerminalCertifiedPinned "156304869575_t0000" :=
  ⟨Kepler.LP.M05.T156304869575t0000.pin⟩

/-- `237779760375_t0000`（easy_3#92）
M-05 pin: payload module `Kepler.LP.M05.T237779760375t0000` (packed .dat bound certificate). -/
theorem lpT237779760375t0000 : LpTerminalCertifiedPinned "237779760375_t0000" :=
  ⟨Kepler.LP.M05.T237779760375t0000.pin⟩

/-- `166395767822_t0000`（easy_3#93）
M-05 pin: payload module `Kepler.LP.M05.T166395767822t0000` (packed .dat bound certificate). -/
theorem lpT166395767822t0000 : LpTerminalCertifiedPinned "166395767822_t0000" :=
  ⟨Kepler.LP.M05.T166395767822t0000.pin⟩

/-- `24272310580_t0000`（easy_3#94）
M-05 pin: payload module `Kepler.LP.M05.T24272310580t0000` (packed .dat bound certificate). -/
theorem lpT24272310580t0000 : LpTerminalCertifiedPinned "24272310580_t0000" :=
  ⟨Kepler.LP.M05.T24272310580t0000.pin⟩

/-- `108332763585_t0000`（easy_3#95）
M-05 pin: payload module `Kepler.LP.M05.T108332763585t0000` (packed .dat bound certificate). -/
theorem lpT108332763585t0000 : LpTerminalCertifiedPinned "108332763585_t0000" :=
  ⟨Kepler.LP.M05.T108332763585t0000.pin⟩

/-- `63854133772_t0000`（easy_3#96）
M-05 pin: payload module `Kepler.LP.M05.T63854133772t0000` (packed .dat bound certificate). -/
theorem lpT63854133772t0000 : LpTerminalCertifiedPinned "63854133772_t0000" :=
  ⟨Kepler.LP.M05.T63854133772t0000.pin⟩

/-- `114229711676_t0000`（easy_3#97）
M-05 pin: payload module `Kepler.LP.M05.T114229711676t0000` (packed .dat bound certificate). -/
theorem lpT114229711676t0000 : LpTerminalCertifiedPinned "114229711676_t0000" :=
  ⟨Kepler.LP.M05.T114229711676t0000.pin⟩

/-- `181525145254_t0000`（easy_3#98）
M-05 pin: payload module `Kepler.LP.M05.T181525145254t0000` (packed .dat bound certificate). -/
theorem lpT181525145254t0000 : LpTerminalCertifiedPinned "181525145254_t0000" :=
  ⟨Kepler.LP.M05.T181525145254t0000.pin⟩

/-- `82652699514_t0000`（easy_3#100）
M-05 pin: payload module `Kepler.LP.M05.T82652699514t0000` (packed .dat bound certificate). -/
theorem lpT82652699514t0000 : LpTerminalCertifiedPinned "82652699514_t0000" :=
  ⟨Kepler.LP.M05.T82652699514t0000.pin⟩

/-- `138380643148_t0000`（easy_3#101）
M-05 pin: payload module `Kepler.LP.M05.T138380643148t0000` (packed .dat bound certificate). -/
theorem lpT138380643148t0000 : LpTerminalCertifiedPinned "138380643148_t0000" :=
  ⟨Kepler.LP.M05.T138380643148t0000.pin⟩

/-- `226026772995_t0000`（easy_3#103）
M-05 pin: payload module `Kepler.LP.M05.T226026772995t0000` (packed .dat bound certificate). -/
theorem lpT226026772995t0000 : LpTerminalCertifiedPinned "226026772995_t0000" :=
  ⟨Kepler.LP.M05.T226026772995t0000.pin⟩

/-- `234209313495_t0000`（easy_3#104）
M-05 pin: payload module `Kepler.LP.M05.T234209313495t0000` (packed .dat bound certificate). -/
theorem lpT234209313495t0000 : LpTerminalCertifiedPinned "234209313495_t0000" :=
  ⟨Kepler.LP.M05.T234209313495t0000.pin⟩

/-- `83273755914_t0000`（easy_3#105）
M-05 pin: payload module `Kepler.LP.M05.T83273755914t0000` (packed .dat bound certificate). -/
theorem lpT83273755914t0000 : LpTerminalCertifiedPinned "83273755914_t0000" :=
  ⟨Kepler.LP.M05.T83273755914t0000.pin⟩

/-- `154294677472_t0000`（easy_3#106）
M-05 pin: payload module `Kepler.LP.M05.T154294677472t0000` (packed .dat bound certificate). -/
theorem lpT154294677472t0000 : LpTerminalCertifiedPinned "154294677472_t0000" :=
  ⟨Kepler.LP.M05.T154294677472t0000.pin⟩

/-- `185270110110_t0000`（easy_3#107）
M-05 pin: payload module `Kepler.LP.M05.T185270110110t0000` (packed .dat bound certificate). -/
theorem lpT185270110110t0000 : LpTerminalCertifiedPinned "185270110110_t0000" :=
  ⟨Kepler.LP.M05.T185270110110t0000.pin⟩

/-- `146752762938_t0000`（easy_3#109）
M-05 pin: payload module `Kepler.LP.M05.T146752762938t0000` (packed .dat bound certificate). -/
theorem lpT146752762938t0000 : LpTerminalCertifiedPinned "146752762938_t0000" :=
  ⟨Kepler.LP.M05.T146752762938t0000.pin⟩

/-- `231041975813_t0000`（easy_3#110）
M-05 pin: payload module `Kepler.LP.M05.T231041975813t0000` (packed .dat bound certificate). -/
theorem lpT231041975813t0000 : LpTerminalCertifiedPinned "231041975813_t0000" :=
  ⟨Kepler.LP.M05.T231041975813t0000.pin⟩

/-- `249935531394_t0000`（easy_3#112）
M-05 pin: payload module `Kepler.LP.M05.T249935531394t0000` (packed .dat bound certificate). -/
theorem lpT249935531394t0000 : LpTerminalCertifiedPinned "249935531394_t0000" :=
  ⟨Kepler.LP.M05.T249935531394t0000.pin⟩

/-- `135963390609_t0000`（easy_3#113）
M-05 pin: payload module `Kepler.LP.M05.T135963390609t0000` (packed .dat bound certificate). -/
theorem lpT135963390609t0000 : LpTerminalCertifiedPinned "135963390609_t0000" :=
  ⟨Kepler.LP.M05.T135963390609t0000.pin⟩

/-- `195818795152_t0000`（easy_3#114）
M-05 pin: payload module `Kepler.LP.M05.T195818795152t0000` (packed .dat bound certificate). -/
theorem lpT195818795152t0000 : LpTerminalCertifiedPinned "195818795152_t0000" :=
  ⟨Kepler.LP.M05.T195818795152t0000.pin⟩

/-- `83797160730_t0000`（easy_3#115）
M-05 pin: payload module `Kepler.LP.M05.T83797160730t0000` (packed .dat bound certificate). -/
theorem lpT83797160730t0000 : LpTerminalCertifiedPinned "83797160730_t0000" :=
  ⟨Kepler.LP.M05.T83797160730t0000.pin⟩

/-- `110468945397_t0000`（easy_3#116）
M-05 pin: payload module `Kepler.LP.M05.T110468945397t0000` (packed .dat bound certificate). -/
theorem lpT110468945397t0000 : LpTerminalCertifiedPinned "110468945397_t0000" :=
  ⟨Kepler.LP.M05.T110468945397t0000.pin⟩

/-- `96051562619_t0000`（easy_3#117）
M-05 pin: payload module `Kepler.LP.M05.T96051562619t0000` (packed .dat bound certificate). -/
theorem lpT96051562619t0000 : LpTerminalCertifiedPinned "96051562619_t0000" :=
  ⟨Kepler.LP.M05.T96051562619t0000.pin⟩

/-- `78273782057_t0000`（easy_3#118）
M-05 pin: payload module `Kepler.LP.M05.T78273782057t0000` (packed .dat bound certificate). -/
theorem lpT78273782057t0000 : LpTerminalCertifiedPinned "78273782057_t0000" :=
  ⟨Kepler.LP.M05.T78273782057t0000.pin⟩

/-- `15547659160_t0000`（easy_3#119）
M-05 pin: payload module `Kepler.LP.M05.T15547659160t0000` (packed .dat bound certificate). -/
theorem lpT15547659160t0000 : LpTerminalCertifiedPinned "15547659160_t0000" :=
  ⟨Kepler.LP.M05.T15547659160t0000.pin⟩

/-- `15982086191_t0000`（easy_3#120）
M-05 pin: payload module `Kepler.LP.M05.T15982086191t0000` (packed .dat bound certificate). -/
theorem lpT15982086191t0000 : LpTerminalCertifiedPinned "15982086191_t0000" :=
  ⟨Kepler.LP.M05.T15982086191t0000.pin⟩

/-- `161832391637_t0000`（easy_3#122）
M-05 pin: payload module `Kepler.LP.M05.T161832391637t0000` (packed .dat bound certificate). -/
theorem lpT161832391637t0000 : LpTerminalCertifiedPinned "161832391637_t0000" :=
  ⟨Kepler.LP.M05.T161832391637t0000.pin⟩

/-- `66796561130_t0000`（easy_3#123）
M-05 pin: payload module `Kepler.LP.M05.T66796561130t0000` (packed .dat bound certificate). -/
theorem lpT66796561130t0000 : LpTerminalCertifiedPinned "66796561130_t0000" :=
  ⟨Kepler.LP.M05.T66796561130t0000.pin⟩

/-- `251634013161_t0000`（easy_3#124）
M-05 pin: payload module `Kepler.LP.M05.T251634013161t0000` (packed .dat bound certificate). -/
theorem lpT251634013161t0000 : LpTerminalCertifiedPinned "251634013161_t0000" :=
  ⟨Kepler.LP.M05.T251634013161t0000.pin⟩

/-- `221676492524_t0000`（easy_3#125）
M-05 pin: payload module `Kepler.LP.M05.T221676492524t0000` (packed .dat bound certificate). -/
theorem lpT221676492524t0000 : LpTerminalCertifiedPinned "221676492524_t0000" :=
  ⟨Kepler.LP.M05.T221676492524t0000.pin⟩

/-- `164040987295_t0000`（easy_3#126）
M-05 pin: payload module `Kepler.LP.M05.T164040987295t0000` (packed .dat bound certificate). -/
theorem lpT164040987295t0000 : LpTerminalCertifiedPinned "164040987295_t0000" :=
  ⟨Kepler.LP.M05.T164040987295t0000.pin⟩

/-- `82696665513_t0000`（easy_3#127）
M-05 pin: payload module `Kepler.LP.M05.T82696665513t0000` (packed .dat bound certificate). -/
theorem lpT82696665513t0000 : LpTerminalCertifiedPinned "82696665513_t0000" :=
  ⟨Kepler.LP.M05.T82696665513t0000.pin⟩

/-- `63626063287_t0000`（easy_3#128）
M-05 pin: payload module `Kepler.LP.M05.T63626063287t0000` (packed .dat bound certificate). -/
theorem lpT63626063287t0000 : LpTerminalCertifiedPinned "63626063287_t0000" :=
  ⟨Kepler.LP.M05.T63626063287t0000.pin⟩

/-- `19387627974_t0000`（easy_3#129）
M-05 pin: payload module `Kepler.LP.M05.T19387627974t0000` (packed .dat bound certificate). -/
theorem lpT19387627974t0000 : LpTerminalCertifiedPinned "19387627974_t0000" :=
  ⟨Kepler.LP.M05.T19387627974t0000.pin⟩

/-- `49934499068_t0000`（easy_3#130）
M-05 pin: payload module `Kepler.LP.M05.T49934499068t0000` (packed .dat bound certificate). -/
theorem lpT49934499068t0000 : LpTerminalCertifiedPinned "49934499068_t0000" :=
  ⟨Kepler.LP.M05.T49934499068t0000.pin⟩

/-- `54795426643_t0000`（easy_3#131）
M-05 pin: payload module `Kepler.LP.M05.T54795426643t0000` (packed .dat bound certificate). -/
theorem lpT54795426643t0000 : LpTerminalCertifiedPinned "54795426643_t0000" :=
  ⟨Kepler.LP.M05.T54795426643t0000.pin⟩

/-- `73344142532_t0000`（easy_3#132）
M-05 pin: payload module `Kepler.LP.M05.T73344142532t0000` (packed .dat bound certificate). -/
theorem lpT73344142532t0000 : LpTerminalCertifiedPinned "73344142532_t0000" :=
  ⟨Kepler.LP.M05.T73344142532t0000.pin⟩

/-- `204306656689_t0000`（easy_3#133）
M-05 pin: payload module `Kepler.LP.M05.T204306656689t0000` (packed .dat bound certificate). -/
theorem lpT204306656689t0000 : LpTerminalCertifiedPinned "204306656689_t0000" :=
  ⟨Kepler.LP.M05.T204306656689t0000.pin⟩

/-- `187304347935_t0000`（easy_3#134）
M-05 pin: payload module `Kepler.LP.M05.T187304347935t0000` (packed .dat bound certificate). -/
theorem lpT187304347935t0000 : LpTerminalCertifiedPinned "187304347935_t0000" :=
  ⟨Kepler.LP.M05.T187304347935t0000.pin⟩

/-- `81333161401_t0000`（easy_3#135）
M-05 pin: payload module `Kepler.LP.M05.T81333161401t0000` (packed .dat bound certificate). -/
theorem lpT81333161401t0000 : LpTerminalCertifiedPinned "81333161401_t0000" :=
  ⟨Kepler.LP.M05.T81333161401t0000.pin⟩

/-- `136834975198_t0000`（easy_3#136）
M-05 pin: payload module `Kepler.LP.M05.T136834975198t0000` (packed .dat bound certificate). -/
theorem lpT136834975198t0000 : LpTerminalCertifiedPinned "136834975198_t0000" :=
  ⟨Kepler.LP.M05.T136834975198t0000.pin⟩

/-- `120340408774_t0000`（easy_3#137）
M-05 pin: payload module `Kepler.LP.M05.T120340408774t0000` (packed .dat bound certificate). -/
theorem lpT120340408774t0000 : LpTerminalCertifiedPinned "120340408774_t0000" :=
  ⟨Kepler.LP.M05.T120340408774t0000.pin⟩

/-- `239252556798_t0000`（easy_3#138）
M-05 pin: payload module `Kepler.LP.M05.T239252556798t0000` (packed .dat bound certificate). -/
theorem lpT239252556798t0000 : LpTerminalCertifiedPinned "239252556798_t0000" :=
  ⟨Kepler.LP.M05.T239252556798t0000.pin⟩

/-- `210489426090_t0000`（easy_3#139）
M-05 pin: payload module `Kepler.LP.M05.T210489426090t0000` (packed .dat bound certificate). -/
theorem lpT210489426090t0000 : LpTerminalCertifiedPinned "210489426090_t0000" :=
  ⟨Kepler.LP.M05.T210489426090t0000.pin⟩

/-- `20841842999_t0000`（easy_3#140）
M-05 pin: payload module `Kepler.LP.M05.T20841842999t0000` (packed .dat bound certificate). -/
theorem lpT20841842999t0000 : LpTerminalCertifiedPinned "20841842999_t0000" :=
  ⟨Kepler.LP.M05.T20841842999t0000.pin⟩

/-- `156082501745_t0000`（easy_3#141）
M-05 pin: payload module `Kepler.LP.M05.T156082501745t0000` (packed .dat bound certificate). -/
theorem lpT156082501745t0000 : LpTerminalCertifiedPinned "156082501745_t0000" :=
  ⟨Kepler.LP.M05.T156082501745t0000.pin⟩

/-- `159024819799_t0000`（easy_3#142）
M-05 pin: payload module `Kepler.LP.M05.T159024819799t0000` (packed .dat bound certificate). -/
theorem lpT159024819799t0000 : LpTerminalCertifiedPinned "159024819799_t0000" :=
  ⟨Kepler.LP.M05.T159024819799t0000.pin⟩

/-- `66841103480_t0000`（easy_3#143）
M-05 pin: payload module `Kepler.LP.M05.T66841103480t0000` (packed .dat bound certificate). -/
theorem lpT66841103480t0000 : LpTerminalCertifiedPinned "66841103480_t0000" :=
  ⟨Kepler.LP.M05.T66841103480t0000.pin⟩

/-- `163629618002_t0000`（easy_3#144）
M-05 pin: payload module `Kepler.LP.M05.T163629618002t0000` (packed .dat bound certificate). -/
theorem lpT163629618002t0000 : LpTerminalCertifiedPinned "163629618002_t0000" :=
  ⟨Kepler.LP.M05.T163629618002t0000.pin⟩

/-- `34743354603_t0000`（easy_3#145）
M-05 pin: payload module `Kepler.LP.M05.T34743354603t0000` (packed .dat bound certificate). -/
theorem lpT34743354603t0000 : LpTerminalCertifiedPinned "34743354603_t0000" :=
  ⟨Kepler.LP.M05.T34743354603t0000.pin⟩

/-- `138698744541_t0000`（easy_3#146）
M-05 pin: payload module `Kepler.LP.M05.T138698744541t0000` (packed .dat bound certificate). -/
theorem lpT138698744541t0000 : LpTerminalCertifiedPinned "138698744541_t0000" :=
  ⟨Kepler.LP.M05.T138698744541t0000.pin⟩

/-- `67672569759_t0000`（easy_3#147）
M-05 pin: payload module `Kepler.LP.M05.T67672569759t0000` (packed .dat bound certificate). -/
theorem lpT67672569759t0000 : LpTerminalCertifiedPinned "67672569759_t0000" :=
  ⟨Kepler.LP.M05.T67672569759t0000.pin⟩

/-- `240708641567_t0000`（easy_3#148）
M-05 pin: payload module `Kepler.LP.M05.T240708641567t0000` (packed .dat bound certificate). -/
theorem lpT240708641567t0000 : LpTerminalCertifiedPinned "240708641567_t0000" :=
  ⟨Kepler.LP.M05.T240708641567t0000.pin⟩

/-- `184091588989_t0000`（easy_3#150）
M-05 pin: payload module `Kepler.LP.M05.T184091588989t0000` (packed .dat bound certificate). -/
theorem lpT184091588989t0000 : LpTerminalCertifiedPinned "184091588989_t0000" :=
  ⟨Kepler.LP.M05.T184091588989t0000.pin⟩

/-- `32211684446_t0000`（easy_3#152）
M-05 pin: payload module `Kepler.LP.M05.T32211684446t0000` (packed .dat bound certificate). -/
theorem lpT32211684446t0000 : LpTerminalCertifiedPinned "32211684446_t0000" :=
  ⟨Kepler.LP.M05.T32211684446t0000.pin⟩

/-- `208291342954_t0000`（easy_3#153）
M-05 pin: payload module `Kepler.LP.M05.T208291342954t0000` (packed .dat bound certificate). -/
theorem lpT208291342954t0000 : LpTerminalCertifiedPinned "208291342954_t0000" :=
  ⟨Kepler.LP.M05.T208291342954t0000.pin⟩

/-- `142110951139_t0000`（easy_3#154）
M-05 pin: payload module `Kepler.LP.M05.T142110951139t0000` (packed .dat bound certificate). -/
theorem lpT142110951139t0000 : LpTerminalCertifiedPinned "142110951139_t0000" :=
  ⟨Kepler.LP.M05.T142110951139t0000.pin⟩

/-- `169583057682_t0000`（easy_3#156）
M-05 pin: payload module `Kepler.LP.M05.T169583057682t0000` (packed .dat bound certificate). -/
theorem lpT169583057682t0000 : LpTerminalCertifiedPinned "169583057682_t0000" :=
  ⟨Kepler.LP.M05.T169583057682t0000.pin⟩

/-- `17397428292_t0000`（easy_3#157）
M-05 pin: payload module `Kepler.LP.M05.T17397428292t0000` (packed .dat bound certificate). -/
theorem lpT17397428292t0000 : LpTerminalCertifiedPinned "17397428292_t0000" :=
  ⟨Kepler.LP.M05.T17397428292t0000.pin⟩

/-- `210700857964_t0000`（easy_3#159）
M-05 pin: payload module `Kepler.LP.M05.T210700857964t0000` (packed .dat bound certificate). -/
theorem lpT210700857964t0000 : LpTerminalCertifiedPinned "210700857964_t0000" :=
  ⟨Kepler.LP.M05.T210700857964t0000.pin⟩

/-- `77104900157_t0000`（easy_3#160）
M-05 pin: payload module `Kepler.LP.M05.T77104900157t0000` (packed .dat bound certificate). -/
theorem lpT77104900157t0000 : LpTerminalCertifiedPinned "77104900157_t0000" :=
  ⟨Kepler.LP.M05.T77104900157t0000.pin⟩

/-- `102045218426_t0000`（easy_3#162）
M-05 pin: payload module `Kepler.LP.M05.T102045218426t0000` (packed .dat bound certificate). -/
theorem lpT102045218426t0000 : LpTerminalCertifiedPinned "102045218426_t0000" :=
  ⟨Kepler.LP.M05.T102045218426t0000.pin⟩

/-- `143977046264_t0000`（easy_3#163）
M-05 pin: payload module `Kepler.LP.M05.T143977046264t0000` (packed .dat bound certificate). -/
theorem lpT143977046264t0000 : LpTerminalCertifiedPinned "143977046264_t0000" :=
  ⟨Kepler.LP.M05.T143977046264t0000.pin⟩

/-- `163224054973_t0000`（easy_3#164）
M-05 pin: payload module `Kepler.LP.M05.T163224054973t0000` (packed .dat bound certificate). -/
theorem lpT163224054973t0000 : LpTerminalCertifiedPinned "163224054973_t0000" :=
  ⟨Kepler.LP.M05.T163224054973t0000.pin⟩

/-- `82534279703_t0000`（easy_3#165）
M-05 pin: payload module `Kepler.LP.M05.T82534279703t0000` (packed .dat bound certificate). -/
theorem lpT82534279703t0000 : LpTerminalCertifiedPinned "82534279703_t0000" :=
  ⟨Kepler.LP.M05.T82534279703t0000.pin⟩

/-- `166392803588_t0000`（easy_3#167）
M-05 pin: payload module `Kepler.LP.M05.T166392803588t0000` (packed .dat bound certificate). -/
theorem lpT166392803588t0000 : LpTerminalCertifiedPinned "166392803588_t0000" :=
  ⟨Kepler.LP.M05.T166392803588t0000.pin⟩

/-- `208962612162_t0000`（easy_3#168）
M-05 pin: payload module `Kepler.LP.M05.T208962612162t0000` (packed .dat bound certificate). -/
theorem lpT208962612162t0000 : LpTerminalCertifiedPinned "208962612162_t0000" :=
  ⟨Kepler.LP.M05.T208962612162t0000.pin⟩

/-- `249106871860_t0000`（easy_3#169）
M-05 pin: payload module `Kepler.LP.M05.T249106871860t0000` (packed .dat bound certificate). -/
theorem lpT249106871860t0000 : LpTerminalCertifiedPinned "249106871860_t0000" :=
  ⟨Kepler.LP.M05.T249106871860t0000.pin⟩

/-- `75509602587_t0000`（easy_3#170）
M-05 pin: payload module `Kepler.LP.M05.T75509602587t0000` (packed .dat bound certificate). -/
theorem lpT75509602587t0000 : LpTerminalCertifiedPinned "75509602587_t0000" :=
  ⟨Kepler.LP.M05.T75509602587t0000.pin⟩

/-- `128973347934_t0000`（easy_3#171）
M-05 pin: payload module `Kepler.LP.M05.T128973347934t0000` (packed .dat bound certificate). -/
theorem lpT128973347934t0000 : LpTerminalCertifiedPinned "128973347934_t0000" :=
  ⟨Kepler.LP.M05.T128973347934t0000.pin⟩

/-- `175386145289_t0000`（easy_3#172）
M-05 pin: payload module `Kepler.LP.M05.T175386145289t0000` (packed .dat bound certificate). -/
theorem lpT175386145289t0000 : LpTerminalCertifiedPinned "175386145289_t0000" :=
  ⟨Kepler.LP.M05.T175386145289t0000.pin⟩

/-- `98494157544_t0000`（easy_3#173）
M-05 pin: payload module `Kepler.LP.M05.T98494157544t0000` (packed .dat bound certificate). -/
theorem lpT98494157544t0000 : LpTerminalCertifiedPinned "98494157544_t0000" :=
  ⟨Kepler.LP.M05.T98494157544t0000.pin⟩

/-- `172878736997_t0000`（easy_3#174）
M-05 pin: payload module `Kepler.LP.M05.T172878736997t0000` (packed .dat bound certificate). -/
theorem lpT172878736997t0000 : LpTerminalCertifiedPinned "172878736997_t0000" :=
  ⟨Kepler.LP.M05.T172878736997t0000.pin⟩

/-- `159652545617_t0000`（easy_3#176）
M-05 pin: payload module `Kepler.LP.M05.T159652545617t0000` (packed .dat bound certificate). -/
theorem lpT159652545617t0000 : LpTerminalCertifiedPinned "159652545617_t0000" :=
  ⟨Kepler.LP.M05.T159652545617t0000.pin⟩

/-- `105737294826_t0000`（easy_3#177）
M-05 pin: payload module `Kepler.LP.M05.T105737294826t0000` (packed .dat bound certificate). -/
theorem lpT105737294826t0000 : LpTerminalCertifiedPinned "105737294826_t0000" :=
  ⟨Kepler.LP.M05.T105737294826t0000.pin⟩

/-- `21547896479_t0000`（easy_3#178）
M-05 pin: payload module `Kepler.LP.M05.T21547896479t0000` (packed .dat bound certificate). -/
theorem lpT21547896479t0000 : LpTerminalCertifiedPinned "21547896479_t0000" :=
  ⟨Kepler.LP.M05.T21547896479t0000.pin⟩

/-- `312385930_t0000`（easy_3#179）
M-05 pin: payload module `Kepler.LP.M05.T312385930t0000` (packed .dat bound certificate). -/
theorem lpT312385930t0000 : LpTerminalCertifiedPinned "312385930_t0000" :=
  ⟨Kepler.LP.M05.T312385930t0000.pin⟩

/-- `57362475007_t0000`（easy_3#180）
M-05 pin: payload module `Kepler.LP.M05.T57362475007t0000` (packed .dat bound certificate). -/
theorem lpT57362475007t0000 : LpTerminalCertifiedPinned "57362475007_t0000" :=
  ⟨Kepler.LP.M05.T57362475007t0000.pin⟩

/-- `157352067169_t0000`（easy_3#181）
M-05 pin: payload module `Kepler.LP.M05.T157352067169t0000` (packed .dat bound certificate). -/
theorem lpT157352067169t0000 : LpTerminalCertifiedPinned "157352067169_t0000" :=
  ⟨Kepler.LP.M05.T157352067169t0000.pin⟩

/-- `3353494511_t0000`（easy_3#182）
M-05 pin: payload module `Kepler.LP.M05.T3353494511t0000` (packed .dat bound certificate). -/
theorem lpT3353494511t0000 : LpTerminalCertifiedPinned "3353494511_t0000" :=
  ⟨Kepler.LP.M05.T3353494511t0000.pin⟩

/-- `244904961249_t0000`（easy_3#183）
M-05 pin: payload module `Kepler.LP.M05.T244904961249t0000` (packed .dat bound certificate). -/
theorem lpT244904961249t0000 : LpTerminalCertifiedPinned "244904961249_t0000" :=
  ⟨Kepler.LP.M05.T244904961249t0000.pin⟩

/-- `6500824311_t0000`（easy_3#184）
M-05 pin: payload module `Kepler.LP.M05.T6500824311t0000` (packed .dat bound certificate). -/
theorem lpT6500824311t0000 : LpTerminalCertifiedPinned "6500824311_t0000" :=
  ⟨Kepler.LP.M05.T6500824311t0000.pin⟩

/-- `13714116811_t0000`（easy_3#185）
M-05 pin: payload module `Kepler.LP.M05.T13714116811t0000` (packed .dat bound certificate). -/
theorem lpT13714116811t0000 : LpTerminalCertifiedPinned "13714116811_t0000" :=
  ⟨Kepler.LP.M05.T13714116811t0000.pin⟩

/-- `80036732050_t0000`（easy_3#186）
M-05 pin: payload module `Kepler.LP.M05.T80036732050t0000` (packed .dat bound certificate). -/
theorem lpT80036732050t0000 : LpTerminalCertifiedPinned "80036732050_t0000" :=
  ⟨Kepler.LP.M05.T80036732050t0000.pin⟩

/-- `154720780994_t0000`（easy_3#187）
M-05 pin: payload module `Kepler.LP.M05.T154720780994t0000` (packed .dat bound certificate). -/
theorem lpT154720780994t0000 : LpTerminalCertifiedPinned "154720780994_t0000" :=
  ⟨Kepler.LP.M05.T154720780994t0000.pin⟩

/-- `169884521740_t0000`（easy_3#188）
M-05 pin: payload module `Kepler.LP.M05.T169884521740t0000` (packed .dat bound certificate). -/
theorem lpT169884521740t0000 : LpTerminalCertifiedPinned "169884521740_t0000" :=
  ⟨Kepler.LP.M05.T169884521740t0000.pin⟩

/-- `68074179075_t0000`（easy_3#189）
M-05 pin: payload module `Kepler.LP.M05.T68074179075t0000` (packed .dat bound certificate). -/
theorem lpT68074179075t0000 : LpTerminalCertifiedPinned "68074179075_t0000" :=
  ⟨Kepler.LP.M05.T68074179075t0000.pin⟩

/-- `32274786526_t0000`（easy_3#190）
M-05 pin: payload module `Kepler.LP.M05.T32274786526t0000` (packed .dat bound certificate). -/
theorem lpT32274786526t0000 : LpTerminalCertifiedPinned "32274786526_t0000" :=
  ⟨Kepler.LP.M05.T32274786526t0000.pin⟩

/-- `49206393139_t0000`（easy_3#191）
M-05 pin: payload module `Kepler.LP.M05.T49206393139t0000` (packed .dat bound certificate). -/
theorem lpT49206393139t0000 : LpTerminalCertifiedPinned "49206393139_t0000" :=
  ⟨Kepler.LP.M05.T49206393139t0000.pin⟩

/-- `38595695557_t0000`（easy_3#192）
M-05 pin: payload module `Kepler.LP.M05.T38595695557t0000` (packed .dat bound certificate). -/
theorem lpT38595695557t0000 : LpTerminalCertifiedPinned "38595695557_t0000" :=
  ⟨Kepler.LP.M05.T38595695557t0000.pin⟩

/-- `189299909644_t0000`（easy_3#193）
M-05 pin: payload module `Kepler.LP.M05.T189299909644t0000` (packed .dat bound certificate). -/
theorem lpT189299909644t0000 : LpTerminalCertifiedPinned "189299909644_t0000" :=
  ⟨Kepler.LP.M05.T189299909644t0000.pin⟩

/-- `109467533830_t0000`（easy_3#195）
M-05 pin: payload module `Kepler.LP.M05.T109467533830t0000` (packed .dat bound certificate). -/
theorem lpT109467533830t0000 : LpTerminalCertifiedPinned "109467533830_t0000" :=
  ⟨Kepler.LP.M05.T109467533830t0000.pin⟩

/-- `232993599384_t0000`（easy_3#196）
M-05 pin: payload module `Kepler.LP.M05.T232993599384t0000` (packed .dat bound certificate). -/
theorem lpT232993599384t0000 : LpTerminalCertifiedPinned "232993599384_t0000" :=
  ⟨Kepler.LP.M05.T232993599384t0000.pin⟩

/-- `152494378335_t0000`（easy_3#197）
M-05 pin: payload module `Kepler.LP.M05.T152494378335t0000` (packed .dat bound certificate). -/
theorem lpT152494378335t0000 : LpTerminalCertifiedPinned "152494378335_t0000" :=
  ⟨Kepler.LP.M05.T152494378335t0000.pin⟩

/-- `206492436791_t0000`（easy_3#198）
M-05 pin: payload module `Kepler.LP.M05.T206492436791t0000` (packed .dat bound certificate). -/
theorem lpT206492436791t0000 : LpTerminalCertifiedPinned "206492436791_t0000" :=
  ⟨Kepler.LP.M05.T206492436791t0000.pin⟩

/-- `53565528361_t0000`（easy_3#199）
M-05 pin: payload module `Kepler.LP.M05.T53565528361t0000` (packed .dat bound certificate). -/
theorem lpT53565528361t0000 : LpTerminalCertifiedPinned "53565528361_t0000" :=
  ⟨Kepler.LP.M05.T53565528361t0000.pin⟩

/-- `115722535138_t0000`（easy_3#200）
M-05 pin: payload module `Kepler.LP.M05.T115722535138t0000` (packed .dat bound certificate). -/
theorem lpT115722535138t0000 : LpTerminalCertifiedPinned "115722535138_t0000" :=
  ⟨Kepler.LP.M05.T115722535138t0000.pin⟩

/-- `46320120712_t0000`（easy_3#201）
M-05 pin: payload module `Kepler.LP.M05.T46320120712t0000` (packed .dat bound certificate). -/
theorem lpT46320120712t0000 : LpTerminalCertifiedPinned "46320120712_t0000" :=
  ⟨Kepler.LP.M05.T46320120712t0000.pin⟩

/-- `250633978836_t0000`（easy_3#202）
M-05 pin: payload module `Kepler.LP.M05.T250633978836t0000` (packed .dat bound certificate). -/
theorem lpT250633978836t0000 : LpTerminalCertifiedPinned "250633978836_t0000" :=
  ⟨Kepler.LP.M05.T250633978836t0000.pin⟩

/-- `108580531097_t0000`（easy_3#203）
M-05 pin: payload module `Kepler.LP.M05.T108580531097t0000` (packed .dat bound certificate). -/
theorem lpT108580531097t0000 : LpTerminalCertifiedPinned "108580531097_t0000" :=
  ⟨Kepler.LP.M05.T108580531097t0000.pin⟩

/-- `198997147503_t0000`（easy_3#205）
M-05 pin: payload module `Kepler.LP.M05.T198997147503t0000` (packed .dat bound certificate). -/
theorem lpT198997147503t0000 : LpTerminalCertifiedPinned "198997147503_t0000" :=
  ⟨Kepler.LP.M05.T198997147503t0000.pin⟩

/-- `131290532204_t0000`（easy_3#206）
M-05 pin: payload module `Kepler.LP.M05.T131290532204t0000` (packed .dat bound certificate). -/
theorem lpT131290532204t0000 : LpTerminalCertifiedPinned "131290532204_t0000" :=
  ⟨Kepler.LP.M05.T131290532204t0000.pin⟩

/-- `169820221424_t0000`（easy_3#207）
M-05 pin: payload module `Kepler.LP.M05.T169820221424t0000` (packed .dat bound certificate). -/
theorem lpT169820221424t0000 : LpTerminalCertifiedPinned "169820221424_t0000" :=
  ⟨Kepler.LP.M05.T169820221424t0000.pin⟩

/-- `11581261240_t0000`（easy_3#208）
M-05 pin: payload module `Kepler.LP.M05.T11581261240t0000` (packed .dat bound certificate). -/
theorem lpT11581261240t0000 : LpTerminalCertifiedPinned "11581261240_t0000" :=
  ⟨Kepler.LP.M05.T11581261240t0000.pin⟩

/-- `39479092404_t0000`（easy_3#209）
M-05 pin: payload module `Kepler.LP.M05.T39479092404t0000` (packed .dat bound certificate). -/
theorem lpT39479092404t0000 : LpTerminalCertifiedPinned "39479092404_t0000" :=
  ⟨Kepler.LP.M05.T39479092404t0000.pin⟩

/-- `71778705932_t0000`（easy_3#210）
M-05 pin: payload module `Kepler.LP.M05.T71778705932t0000` (packed .dat bound certificate). -/
theorem lpT71778705932t0000 : LpTerminalCertifiedPinned "71778705932_t0000" :=
  ⟨Kepler.LP.M05.T71778705932t0000.pin⟩

/-- `44812590138_t0000`（easy_3#211）
M-05 pin: payload module `Kepler.LP.M05.T44812590138t0000` (packed .dat bound certificate). -/
theorem lpT44812590138t0000 : LpTerminalCertifiedPinned "44812590138_t0000" :=
  ⟨Kepler.LP.M05.T44812590138t0000.pin⟩

/-- `99291872844_t0000`（easy_3#212）
M-05 pin: payload module `Kepler.LP.M05.T99291872844t0000` (packed .dat bound certificate). -/
theorem lpT99291872844t0000 : LpTerminalCertifiedPinned "99291872844_t0000" :=
  ⟨Kepler.LP.M05.T99291872844t0000.pin⟩

/-- `177612428943_t0000`（easy_3#214）
M-05 pin: payload module `Kepler.LP.M05.T177612428943t0000` (packed .dat bound certificate). -/
theorem lpT177612428943t0000 : LpTerminalCertifiedPinned "177612428943_t0000" :=
  ⟨Kepler.LP.M05.T177612428943t0000.pin⟩

/-- `188765627246_t0000`（easy_3#215）
M-05 pin: payload module `Kepler.LP.M05.T188765627246t0000` (packed .dat bound certificate). -/
theorem lpT188765627246t0000 : LpTerminalCertifiedPinned "188765627246_t0000" :=
  ⟨Kepler.LP.M05.T188765627246t0000.pin⟩

/-- `24360527715_t0000`（easy_3#217）
M-05 pin: payload module `Kepler.LP.M05.T24360527715t0000` (packed .dat bound certificate). -/
theorem lpT24360527715t0000 : LpTerminalCertifiedPinned "24360527715_t0000" :=
  ⟨Kepler.LP.M05.T24360527715t0000.pin⟩

/-- `156205492364_t0000`（easy_3#218）
M-05 pin: payload module `Kepler.LP.M05.T156205492364t0000` (packed .dat bound certificate). -/
theorem lpT156205492364t0000 : LpTerminalCertifiedPinned "156205492364_t0000" :=
  ⟨Kepler.LP.M05.T156205492364t0000.pin⟩

/-- `85906474445_t0000`（easy_3#219）
M-05 pin: payload module `Kepler.LP.M05.T85906474445t0000` (packed .dat bound certificate). -/
theorem lpT85906474445t0000 : LpTerminalCertifiedPinned "85906474445_t0000" :=
  ⟨Kepler.LP.M05.T85906474445t0000.pin⟩

/-- `180066274131_t0000`（easy_3#220）
M-05 pin: payload module `Kepler.LP.M05.T180066274131t0000` (packed .dat bound certificate). -/
theorem lpT180066274131t0000 : LpTerminalCertifiedPinned "180066274131_t0000" :=
  ⟨Kepler.LP.M05.T180066274131t0000.pin⟩

/-- `92912571896_t0000`（easy_3#221）
M-05 pin: payload module `Kepler.LP.M05.T92912571896t0000` (packed .dat bound certificate). -/
theorem lpT92912571896t0000 : LpTerminalCertifiedPinned "92912571896_t0000" :=
  ⟨Kepler.LP.M05.T92912571896t0000.pin⟩

/-- `171360008990_t0000`（easy_3#222）
M-05 pin: payload module `Kepler.LP.M05.T171360008990t0000` (packed .dat bound certificate). -/
theorem lpT171360008990t0000 : LpTerminalCertifiedPinned "171360008990_t0000" :=
  ⟨Kepler.LP.M05.T171360008990t0000.pin⟩

/-- `231978402037_t0000`（easy_3#223）
M-05 pin: payload module `Kepler.LP.M05.T231978402037t0000` (packed .dat bound certificate). -/
theorem lpT231978402037t0000 : LpTerminalCertifiedPinned "231978402037_t0000" :=
  ⟨Kepler.LP.M05.T231978402037t0000.pin⟩

/-- `164449699619_t0000`（easy_3#224）
M-05 pin: payload module `Kepler.LP.M05.T164449699619t0000` (packed .dat bound certificate). -/
theorem lpT164449699619t0000 : LpTerminalCertifiedPinned "164449699619_t0000" :=
  ⟨Kepler.LP.M05.T164449699619t0000.pin⟩

/-- `105690289122_t0000`（easy_3#225）
M-05 pin: payload module `Kepler.LP.M05.T105690289122t0000` (packed .dat bound certificate). -/
theorem lpT105690289122t0000 : LpTerminalCertifiedPinned "105690289122_t0000" :=
  ⟨Kepler.LP.M05.T105690289122t0000.pin⟩

/-- `214085735280_t0000`（easy_3#226）
M-05 pin: payload module `Kepler.LP.M05.T214085735280t0000` (packed .dat bound certificate). -/
theorem lpT214085735280t0000 : LpTerminalCertifiedPinned "214085735280_t0000" :=
  ⟨Kepler.LP.M05.T214085735280t0000.pin⟩

/-- `101942059819_t0000`（easy_3#227）
M-05 pin: payload module `Kepler.LP.M05.T101942059819t0000` (packed .dat bound certificate). -/
theorem lpT101942059819t0000 : LpTerminalCertifiedPinned "101942059819_t0000" :=
  ⟨Kepler.LP.M05.T101942059819t0000.pin⟩

/-- `47629739689_t0000`（easy_3#228）
M-05 pin: payload module `Kepler.LP.M05.T47629739689t0000` (packed .dat bound certificate). -/
theorem lpT47629739689t0000 : LpTerminalCertifiedPinned "47629739689_t0000" :=
  ⟨Kepler.LP.M05.T47629739689t0000.pin⟩

/-- `133345840101_t0000`（easy_3#229）
M-05 pin: payload module `Kepler.LP.M05.T133345840101t0000` (packed .dat bound certificate). -/
theorem lpT133345840101t0000 : LpTerminalCertifiedPinned "133345840101_t0000" :=
  ⟨Kepler.LP.M05.T133345840101t0000.pin⟩

/-- `240991287030_t0000`（easy_3#230）
M-05 pin: payload module `Kepler.LP.M05.T240991287030t0000` (packed .dat bound certificate). -/
theorem lpT240991287030t0000 : LpTerminalCertifiedPinned "240991287030_t0000" :=
  ⟨Kepler.LP.M05.T240991287030t0000.pin⟩

/-- `42451936123_t0000`（easy_3#231）
M-05 pin: payload module `Kepler.LP.M05.T42451936123t0000` (packed .dat bound certificate). -/
theorem lpT42451936123t0000 : LpTerminalCertifiedPinned "42451936123_t0000" :=
  ⟨Kepler.LP.M05.T42451936123t0000.pin⟩

/-- `174441083521_t0000`（easy_3#232）
M-05 pin: payload module `Kepler.LP.M05.T174441083521t0000` (packed .dat bound certificate). -/
theorem lpT174441083521t0000 : LpTerminalCertifiedPinned "174441083521_t0000" :=
  ⟨Kepler.LP.M05.T174441083521t0000.pin⟩

/-- `153148656273_t0000`（easy_3#233）
M-05 pin: payload module `Kepler.LP.M05.T153148656273t0000` (packed .dat bound certificate). -/
theorem lpT153148656273t0000 : LpTerminalCertifiedPinned "153148656273_t0000" :=
  ⟨Kepler.LP.M05.T153148656273t0000.pin⟩

/-- `94469803172_t0000`（easy_3#234）
M-05 pin: payload module `Kepler.LP.M05.T94469803172t0000` (packed .dat bound certificate). -/
theorem lpT94469803172t0000 : LpTerminalCertifiedPinned "94469803172_t0000" :=
  ⟨Kepler.LP.M05.T94469803172t0000.pin⟩

/-- `23281167891_t0000`（easy_3#235）
M-05 pin: payload module `Kepler.LP.M05.T23281167891t0000` (packed .dat bound certificate). -/
theorem lpT23281167891t0000 : LpTerminalCertifiedPinned "23281167891_t0000" :=
  ⟨Kepler.LP.M05.T23281167891t0000.pin⟩

/-- `68284030_t0000`（easy_3#236）
M-05 pin: payload module `Kepler.LP.M05.T68284030t0000` (packed .dat bound certificate). -/
theorem lpT68284030t0000 : LpTerminalCertifiedPinned "68284030_t0000" :=
  ⟨Kepler.LP.M05.T68284030t0000.pin⟩

/-- `80755937253_t0000`（easy_3#237）
M-05 pin: payload module `Kepler.LP.M05.T80755937253t0000` (packed .dat bound certificate). -/
theorem lpT80755937253t0000 : LpTerminalCertifiedPinned "80755937253_t0000" :=
  ⟨Kepler.LP.M05.T80755937253t0000.pin⟩

/-- `102155587623_t0000`（easy_3#238）
M-05 pin: payload module `Kepler.LP.M05.T102155587623t0000` (packed .dat bound certificate). -/
theorem lpT102155587623t0000 : LpTerminalCertifiedPinned "102155587623_t0000" :=
  ⟨Kepler.LP.M05.T102155587623t0000.pin⟩

/-- `204393963717_t0000`（easy_3#239）
M-05 pin: payload module `Kepler.LP.M05.T204393963717t0000` (packed .dat bound certificate). -/
theorem lpT204393963717t0000 : LpTerminalCertifiedPinned "204393963717_t0000" :=
  ⟨Kepler.LP.M05.T204393963717t0000.pin⟩

/-- `84599609315_t0000`（easy_3#241）
M-05 pin: payload module `Kepler.LP.M05.T84599609315t0000` (packed .dat bound certificate). -/
theorem lpT84599609315t0000 : LpTerminalCertifiedPinned "84599609315_t0000" :=
  ⟨Kepler.LP.M05.T84599609315t0000.pin⟩

/-- `6628158558_t0000`（easy_3#243）
M-05 pin: payload module `Kepler.LP.M05.T6628158558t0000` (packed .dat bound certificate). -/
theorem lpT6628158558t0000 : LpTerminalCertifiedPinned "6628158558_t0000" :=
  ⟨Kepler.LP.M05.T6628158558t0000.pin⟩

/-- `17881801435_t0000`（easy_3#244）
M-05 pin: payload module `Kepler.LP.M05.T17881801435t0000` (packed .dat bound certificate). -/
theorem lpT17881801435t0000 : LpTerminalCertifiedPinned "17881801435_t0000" :=
  ⟨Kepler.LP.M05.T17881801435t0000.pin⟩

/-- `170010766524_t0000`（easy_3#245）
M-05 pin: payload module `Kepler.LP.M05.T170010766524t0000` (packed .dat bound certificate). -/
theorem lpT170010766524t0000 : LpTerminalCertifiedPinned "170010766524_t0000" :=
  ⟨Kepler.LP.M05.T170010766524t0000.pin⟩

/-- `221968027913_t0000`（easy_3#247）
M-05 pin: payload module `Kepler.LP.M05.T221968027913t0000` (packed .dat bound certificate). -/
theorem lpT221968027913t0000 : LpTerminalCertifiedPinned "221968027913_t0000" :=
  ⟨Kepler.LP.M05.T221968027913t0000.pin⟩

/-- `137531273542_t0000`（easy_3#248）
M-05 pin: payload module `Kepler.LP.M05.T137531273542t0000` (packed .dat bound certificate). -/
theorem lpT137531273542t0000 : LpTerminalCertifiedPinned "137531273542_t0000" :=
  ⟨Kepler.LP.M05.T137531273542t0000.pin⟩

/-- `167260569241_t0000`（easy_3#249）
M-05 pin: payload module `Kepler.LP.M05.T167260569241t0000` (packed .dat bound certificate). -/
theorem lpT167260569241t0000 : LpTerminalCertifiedPinned "167260569241_t0000" :=
  ⟨Kepler.LP.M05.T167260569241t0000.pin⟩

/-- `66485180940_t0000`（easy_3#250）
M-05 pin: payload module `Kepler.LP.M05.T66485180940t0000` (packed .dat bound certificate). -/
theorem lpT66485180940t0000 : LpTerminalCertifiedPinned "66485180940_t0000" :=
  ⟨Kepler.LP.M05.T66485180940t0000.pin⟩

/-- `135535770892_t0000`（easy_3#251）
M-05 pin: payload module `Kepler.LP.M05.T135535770892t0000` (packed .dat bound certificate). -/
theorem lpT135535770892t0000 : LpTerminalCertifiedPinned "135535770892_t0000" :=
  ⟨Kepler.LP.M05.T135535770892t0000.pin⟩

/-- `227907926700_t0000`（easy_3#253）
M-05 pin: payload module `Kepler.LP.M05.T227907926700t0000` (packed .dat bound certificate). -/
theorem lpT227907926700t0000 : LpTerminalCertifiedPinned "227907926700_t0000" :=
  ⟨Kepler.LP.M05.T227907926700t0000.pin⟩

/-- `59916528009_t0000`（easy_3#254）
M-05 pin: payload module `Kepler.LP.M05.T59916528009t0000` (packed .dat bound certificate). -/
theorem lpT59916528009t0000 : LpTerminalCertifiedPinned "59916528009_t0000" :=
  ⟨Kepler.LP.M05.T59916528009t0000.pin⟩

/-- `190781858621_t0000`（easy_3#255）
M-05 pin: payload module `Kepler.LP.M05.T190781858621t0000` (packed .dat bound certificate). -/
theorem lpT190781858621t0000 : LpTerminalCertifiedPinned "190781858621_t0000" :=
  ⟨Kepler.LP.M05.T190781858621t0000.pin⟩

/-- `221010004954_t0000`（easy_3#256）
M-05 pin: payload module `Kepler.LP.M05.T221010004954t0000` (packed .dat bound certificate). -/
theorem lpT221010004954t0000 : LpTerminalCertifiedPinned "221010004954_t0000" :=
  ⟨Kepler.LP.M05.T221010004954t0000.pin⟩

/-- `32672812959_t0000`（easy_3#258）
M-05 pin: payload module `Kepler.LP.M05.T32672812959t0000` (packed .dat bound certificate). -/
theorem lpT32672812959t0000 : LpTerminalCertifiedPinned "32672812959_t0000" :=
  ⟨Kepler.LP.M05.T32672812959t0000.pin⟩

/-- `119040238600_t0000`（easy_3#260）
M-05 pin: payload module `Kepler.LP.M05.T119040238600t0000` (packed .dat bound certificate). -/
theorem lpT119040238600t0000 : LpTerminalCertifiedPinned "119040238600_t0000" :=
  ⟨Kepler.LP.M05.T119040238600t0000.pin⟩

/-- `120098815297_t0000`（easy_3#261）
M-05 pin: payload module `Kepler.LP.M05.T120098815297t0000` (packed .dat bound certificate). -/
theorem lpT120098815297t0000 : LpTerminalCertifiedPinned "120098815297_t0000" :=
  ⟨Kepler.LP.M05.T120098815297t0000.pin⟩

/-- `159500051708_t0000`（easy_3#262）
M-05 pin: payload module `Kepler.LP.M05.T159500051708t0000` (packed .dat bound certificate). -/
theorem lpT159500051708t0000 : LpTerminalCertifiedPinned "159500051708_t0000" :=
  ⟨Kepler.LP.M05.T159500051708t0000.pin⟩

/-- `203984861953_t0000`（easy_3#263）
M-05 pin: payload module `Kepler.LP.M05.T203984861953t0000` (packed .dat bound certificate). -/
theorem lpT203984861953t0000 : LpTerminalCertifiedPinned "203984861953_t0000" :=
  ⟨Kepler.LP.M05.T203984861953t0000.pin⟩

/-- `151411726630_t0000`（easy_3#265）
M-05 pin: payload module `Kepler.LP.M05.T151411726630t0000` (packed .dat bound certificate). -/
theorem lpT151411726630t0000 : LpTerminalCertifiedPinned "151411726630_t0000" :=
  ⟨Kepler.LP.M05.T151411726630t0000.pin⟩

/-- `19317414606_t0000`（easy_3#266）
M-05 pin: payload module `Kepler.LP.M05.T19317414606t0000` (packed .dat bound certificate). -/
theorem lpT19317414606t0000 : LpTerminalCertifiedPinned "19317414606_t0000" :=
  ⟨Kepler.LP.M05.T19317414606t0000.pin⟩

/-- `38865351758_t0000`（easy_3#268）
M-05 pin: payload module `Kepler.LP.M05.T38865351758t0000` (packed .dat bound certificate). -/
theorem lpT38865351758t0000 : LpTerminalCertifiedPinned "38865351758_t0000" :=
  ⟨Kepler.LP.M05.T38865351758t0000.pin⟩

/-- `17623009188_t0000`（easy_3#269）
M-05 pin: payload module `Kepler.LP.M05.T17623009188t0000` (packed .dat bound certificate). -/
theorem lpT17623009188t0000 : LpTerminalCertifiedPinned "17623009188_t0000" :=
  ⟨Kepler.LP.M05.T17623009188t0000.pin⟩

/-- `63291071052_t0000`（easy_3#270）
M-05 pin: payload module `Kepler.LP.M05.T63291071052t0000` (packed .dat bound certificate). -/
theorem lpT63291071052t0000 : LpTerminalCertifiedPinned "63291071052_t0000" :=
  ⟨Kepler.LP.M05.T63291071052t0000.pin⟩

/-- `22079350285_t0000`（easy_3#271）
M-05 pin: payload module `Kepler.LP.M05.T22079350285t0000` (packed .dat bound certificate). -/
theorem lpT22079350285t0000 : LpTerminalCertifiedPinned "22079350285_t0000" :=
  ⟨Kepler.LP.M05.T22079350285t0000.pin⟩

/-- `149480083408_t0000`（easy_3#272）
M-05 pin: payload module `Kepler.LP.M05.T149480083408t0000` (packed .dat bound certificate). -/
theorem lpT149480083408t0000 : LpTerminalCertifiedPinned "149480083408_t0000" :=
  ⟨Kepler.LP.M05.T149480083408t0000.pin⟩

/-- `22726254545_t0000`（easy_3#275）
M-05 pin: payload module `Kepler.LP.M05.T22726254545t0000` (packed .dat bound certificate). -/
theorem lpT22726254545t0000 : LpTerminalCertifiedPinned "22726254545_t0000" :=
  ⟨Kepler.LP.M05.T22726254545t0000.pin⟩

/-- `63715097210_t0000`（easy_3#277）
M-05 pin: payload module `Kepler.LP.M05.T63715097210t0000` (packed .dat bound certificate). -/
theorem lpT63715097210t0000 : LpTerminalCertifiedPinned "63715097210_t0000" :=
  ⟨Kepler.LP.M05.T63715097210t0000.pin⟩

/-- `28624880552_t0000`（easy_3#279）
M-05 pin: payload module `Kepler.LP.M05.T28624880552t0000` (packed .dat bound certificate). -/
theorem lpT28624880552t0000 : LpTerminalCertifiedPinned "28624880552_t0000" :=
  ⟨Kepler.LP.M05.T28624880552t0000.pin⟩

/-- `52665337411_t0000`（easy_3#280）
M-05 pin: payload module `Kepler.LP.M05.T52665337411t0000` (packed .dat bound certificate). -/
theorem lpT52665337411t0000 : LpTerminalCertifiedPinned "52665337411_t0000" :=
  ⟨Kepler.LP.M05.T52665337411t0000.pin⟩

/-- `10285686595_t0000`（easy_3#281）
M-05 pin: payload module `Kepler.LP.M05.T10285686595t0000` (packed .dat bound certificate). -/
theorem lpT10285686595t0000 : LpTerminalCertifiedPinned "10285686595_t0000" :=
  ⟨Kepler.LP.M05.T10285686595t0000.pin⟩

/-- `81825112733_t0000`（easy_3#282）
M-05 pin: payload module `Kepler.LP.M05.T81825112733t0000` (packed .dat bound certificate). -/
theorem lpT81825112733t0000 : LpTerminalCertifiedPinned "81825112733_t0000" :=
  ⟨Kepler.LP.M05.T81825112733t0000.pin⟩

/-- `39520839730_t0000`（easy_3#283）
M-05 pin: payload module `Kepler.LP.M05.T39520839730t0000` (packed .dat bound certificate). -/
theorem lpT39520839730t0000 : LpTerminalCertifiedPinned "39520839730_t0000" :=
  ⟨Kepler.LP.M05.T39520839730t0000.pin⟩

/-- `20386351812_t0000`（easy_3#284）
M-05 pin: payload module `Kepler.LP.M05.T20386351812t0000` (packed .dat bound certificate). -/
theorem lpT20386351812t0000 : LpTerminalCertifiedPinned "20386351812_t0000" :=
  ⟨Kepler.LP.M05.T20386351812t0000.pin⟩

/-- `151410124042_t0000`（easy_3#285）
M-05 pin: payload module `Kepler.LP.M05.T151410124042t0000` (packed .dat bound certificate). -/
theorem lpT151410124042t0000 : LpTerminalCertifiedPinned "151410124042_t0000" :=
  ⟨Kepler.LP.M05.T151410124042t0000.pin⟩

/-- `239392297070_t0000`（easy_3#286）
M-05 pin: payload module `Kepler.LP.M05.T239392297070t0000` (packed .dat bound certificate). -/
theorem lpT239392297070t0000 : LpTerminalCertifiedPinned "239392297070_t0000" :=
  ⟨Kepler.LP.M05.T239392297070t0000.pin⟩

/-- `80577228569_t0000`（easy_3#289）
M-05 pin: payload module `Kepler.LP.M05.T80577228569t0000` (packed .dat bound certificate). -/
theorem lpT80577228569t0000 : LpTerminalCertifiedPinned "80577228569_t0000" :=
  ⟨Kepler.LP.M05.T80577228569t0000.pin⟩

/-- `102329032091_t0000`（easy_3#290）
M-05 pin: payload module `Kepler.LP.M05.T102329032091t0000` (packed .dat bound certificate). -/
theorem lpT102329032091t0000 : LpTerminalCertifiedPinned "102329032091_t0000" :=
  ⟨Kepler.LP.M05.T102329032091t0000.pin⟩

/-- `195594484246_t0000`（easy_3#292）
M-05 pin: payload module `Kepler.LP.M05.T195594484246t0000` (packed .dat bound certificate). -/
theorem lpT195594484246t0000 : LpTerminalCertifiedPinned "195594484246_t0000" :=
  ⟨Kepler.LP.M05.T195594484246t0000.pin⟩

/-- `85880863246_t0000`（easy_3#293）
M-05 pin: payload module `Kepler.LP.M05.T85880863246t0000` (packed .dat bound certificate). -/
theorem lpT85880863246t0000 : LpTerminalCertifiedPinned "85880863246_t0000" :=
  ⟨Kepler.LP.M05.T85880863246t0000.pin⟩

/-- `121880086682_t0000`（easy_3#294）
M-05 pin: payload module `Kepler.LP.M05.T121880086682t0000` (packed .dat bound certificate). -/
theorem lpT121880086682t0000 : LpTerminalCertifiedPinned "121880086682_t0000" :=
  ⟨Kepler.LP.M05.T121880086682t0000.pin⟩

/-- `42497732892_t0000`（easy_3#295）
M-05 pin: payload module `Kepler.LP.M05.T42497732892t0000` (packed .dat bound certificate). -/
theorem lpT42497732892t0000 : LpTerminalCertifiedPinned "42497732892_t0000" :=
  ⟨Kepler.LP.M05.T42497732892t0000.pin⟩

/-- `49278358806_t0000`（easy_3#296）
M-05 pin: payload module `Kepler.LP.M05.T49278358806t0000` (packed .dat bound certificate). -/
theorem lpT49278358806t0000 : LpTerminalCertifiedPinned "49278358806_t0000" :=
  ⟨Kepler.LP.M05.T49278358806t0000.pin⟩

/-- `4146889658_t0000`（easy_3#297）
M-05 pin: payload module `Kepler.LP.M05.T4146889658t0000` (packed .dat bound certificate). -/
theorem lpT4146889658t0000 : LpTerminalCertifiedPinned "4146889658_t0000" :=
  ⟨Kepler.LP.M05.T4146889658t0000.pin⟩

/-- `199442065044_t0000`（easy_3#298）
M-05 pin: payload module `Kepler.LP.M05.T199442065044t0000` (packed .dat bound certificate). -/
theorem lpT199442065044t0000 : LpTerminalCertifiedPinned "199442065044_t0000" :=
  ⟨Kepler.LP.M05.T199442065044t0000.pin⟩

/-- `222817237748_t0000`（easy_3#299）
M-05 pin: payload module `Kepler.LP.M05.T222817237748t0000` (packed .dat bound certificate). -/
theorem lpT222817237748t0000 : LpTerminalCertifiedPinned "222817237748_t0000" :=
  ⟨Kepler.LP.M05.T222817237748t0000.pin⟩

/-- `55217128787_t0000`（easy_3#300）
M-05 pin: payload module `Kepler.LP.M05.T55217128787t0000` (packed .dat bound certificate). -/
theorem lpT55217128787t0000 : LpTerminalCertifiedPinned "55217128787_t0000" :=
  ⟨Kepler.LP.M05.T55217128787t0000.pin⟩

/-- `146978335502_t0000`（easy_3#301）
M-05 pin: payload module `Kepler.LP.M05.T146978335502t0000` (packed .dat bound certificate). -/
theorem lpT146978335502t0000 : LpTerminalCertifiedPinned "146978335502_t0000" :=
  ⟨Kepler.LP.M05.T146978335502t0000.pin⟩

/-- `36415853144_t0000`（easy_3#302）
M-05 pin: payload module `Kepler.LP.M05.T36415853144t0000` (packed .dat bound certificate). -/
theorem lpT36415853144t0000 : LpTerminalCertifiedPinned "36415853144_t0000" :=
  ⟨Kepler.LP.M05.T36415853144t0000.pin⟩

/-- `106121085887_t0000`（easy_3#305）
M-05 pin: payload module `Kepler.LP.M05.T106121085887t0000` (packed .dat bound certificate). -/
theorem lpT106121085887t0000 : LpTerminalCertifiedPinned "106121085887_t0000" :=
  ⟨Kepler.LP.M05.T106121085887t0000.pin⟩

/-- `115568600970_t0000`（easy_3#307）
M-05 pin: payload module `Kepler.LP.M05.T115568600970t0000` (packed .dat bound certificate). -/
theorem lpT115568600970t0000 : LpTerminalCertifiedPinned "115568600970_t0000" :=
  ⟨Kepler.LP.M05.T115568600970t0000.pin⟩

/-- `67999922550_t0000`（easy_3#308）
M-05 pin: payload module `Kepler.LP.M05.T67999922550t0000` (packed .dat bound certificate). -/
theorem lpT67999922550t0000 : LpTerminalCertifiedPinned "67999922550_t0000" :=
  ⟨Kepler.LP.M05.T67999922550t0000.pin⟩

/-- `1604153357_t0000`（easy_3#309）
M-05 pin: payload module `Kepler.LP.M05.T1604153357t0000` (packed .dat bound certificate). -/
theorem lpT1604153357t0000 : LpTerminalCertifiedPinned "1604153357_t0000" :=
  ⟨Kepler.LP.M05.T1604153357t0000.pin⟩

theorem lpAllRoot55Pinned : AllLpTerminalCertifiedPinned lpRootIds55 := by
  intro id hid
  simp only [lpRootIds55, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT93108535181t0000
  rcases hid with rfl | hid
  · exact lpT155394624052t0000
  rcases hid with rfl | hid
  · exact lpT154487071986t0000
  rcases hid with rfl | hid
  · exact lpT78939076734t0000
  rcases hid with rfl | hid
  · exact lpT15497399029t0000
  rcases hid with rfl | hid
  · exact lpT47712500359t0000
  rcases hid with rfl | hid
  · exact lpT62487325959t0000
  rcases hid with rfl | hid
  · exact lpT174482634053t0000
  rcases hid with rfl | hid
  · exact lpT86662581908t0000
  rcases hid with rfl | hid
  · exact lpT65533736425t0000
  rcases hid with rfl | hid
  · exact lpT205480638168t0000
  rcases hid with rfl | hid
  · exact lpT117517966050t0000
  rcases hid with rfl | hid
  · exact lpT166147050615t0000
  rcases hid with rfl | hid
  · exact lpT7634999699t0000
  rcases hid with rfl | hid
  · exact lpT64690958054t0000
  rcases hid with rfl | hid
  · exact lpT84510698979t0000
  rcases hid with rfl | hid
  · exact lpT151411806729t0000
  rcases hid with rfl | hid
  · exact lpT74555646205t0000
  rcases hid with rfl | hid
  · exact lpT135196812757t0000
  rcases hid with rfl | hid
  · exact lpT136037898570t0000
  rcases hid with rfl | hid
  · exact lpT50287843322t0000
  rcases hid with rfl | hid
  · exact lpT99951958281t0000
  rcases hid with rfl | hid
  · exact lpT139956682905t0000
  rcases hid with rfl | hid
  · exact lpT162349137993t0000
  rcases hid with rfl | hid
  · exact lpT184955710876t0000
  rcases hid with rfl | hid
  · exact lpT207509275884t0000
  rcases hid with rfl | hid
  · exact lpT4436579732t0000
  rcases hid with rfl | hid
  · exact lpT185730242495t0000
  rcases hid with rfl | hid
  · exact lpT57909799907t0000
  rcases hid with rfl | hid
  · exact lpT90301057469t0000
  rcases hid with rfl | hid
  · exact lpT89621260505t0000
  rcases hid with rfl | hid
  · exact lpT198984217937t0000
  rcases hid with rfl | hid
  · exact lpT172394768976t0000
  rcases hid with rfl | hid
  · exact lpT142560107668t0000
  rcases hid with rfl | hid
  · exact lpT105805342884t0000
  rcases hid with rfl | hid
  · exact lpT151992989601t0000
  rcases hid with rfl | hid
  · exact lpT118760185161t0000
  rcases hid with rfl | hid
  · exact lpT186154590173t0000
  rcases hid with rfl | hid
  · exact lpT184708408955t0000
  rcases hid with rfl | hid
  · exact lpT71856009802t0000
  rcases hid with rfl | hid
  · exact lpT136721142227t0000
  rcases hid with rfl | hid
  · exact lpT234507561880t0000
  rcases hid with rfl | hid
  · exact lpT88558131911t0000
  rcases hid with rfl | hid
  · exact lpT78193742603t0000
  rcases hid with rfl | hid
  · exact lpT118930653288t0000
  rcases hid with rfl | hid
  · exact lpT8235945413t0000
  rcases hid with rfl | hid
  · exact lpT17272290668t0000
  rcases hid with rfl | hid
  · exact lpT113193367152t0000
  rcases hid with rfl | hid
  · exact lpT105107299392t0000
  rcases hid with rfl | hid
  · exact lpT25752885434t0000
  rcases hid with rfl | hid
  · exact lpT224812283876t0000
  rcases hid with rfl | hid
  · exact lpT62321642123t0000
  rcases hid with rfl | hid
  · exact lpT11776212606t0000
  rcases hid with rfl | hid
  · exact lpT240016658499t0000
  rcases hid with rfl | hid
  · exact lpT156842701569t0000
  rcases hid with rfl | hid
  · exact lpT92954348781t0000
  rcases hid with rfl | hid
  · exact lpT241953274265t0000
  rcases hid with rfl | hid
  · exact lpT211669523918t0000
  rcases hid with rfl | hid
  · exact lpT99495921295t0000
  rcases hid with rfl | hid
  · exact lpT155500288768t0000
  rcases hid with rfl | hid
  · exact lpT107793375155t0000
  rcases hid with rfl | hid
  · exact lpT127118934455t0000
  rcases hid with rfl | hid
  · exact lpT85083243206t0000
  rcases hid with rfl | hid
  · exact lpT195267286243t0000
  rcases hid with rfl | hid
  · exact lpT91057093091t0000
  rcases hid with rfl | hid
  · exact lpT156304869575t0000
  rcases hid with rfl | hid
  · exact lpT237779760375t0000
  rcases hid with rfl | hid
  · exact lpT166395767822t0000
  rcases hid with rfl | hid
  · exact lpT24272310580t0000
  rcases hid with rfl | hid
  · exact lpT108332763585t0000
  rcases hid with rfl | hid
  · exact lpT63854133772t0000
  rcases hid with rfl | hid
  · exact lpT114229711676t0000
  rcases hid with rfl | hid
  · exact lpT181525145254t0000
  rcases hid with rfl | hid
  · exact lpT82652699514t0000
  rcases hid with rfl | hid
  · exact lpT138380643148t0000
  rcases hid with rfl | hid
  · exact lpT226026772995t0000
  rcases hid with rfl | hid
  · exact lpT234209313495t0000
  rcases hid with rfl | hid
  · exact lpT83273755914t0000
  rcases hid with rfl | hid
  · exact lpT154294677472t0000
  rcases hid with rfl | hid
  · exact lpT185270110110t0000
  rcases hid with rfl | hid
  · exact lpT146752762938t0000
  rcases hid with rfl | hid
  · exact lpT231041975813t0000
  rcases hid with rfl | hid
  · exact lpT249935531394t0000
  rcases hid with rfl | hid
  · exact lpT135963390609t0000
  rcases hid with rfl | hid
  · exact lpT195818795152t0000
  rcases hid with rfl | hid
  · exact lpT83797160730t0000
  rcases hid with rfl | hid
  · exact lpT110468945397t0000
  rcases hid with rfl | hid
  · exact lpT96051562619t0000
  rcases hid with rfl | hid
  · exact lpT78273782057t0000
  rcases hid with rfl | hid
  · exact lpT15547659160t0000
  rcases hid with rfl | hid
  · exact lpT15982086191t0000
  rcases hid with rfl | hid
  · exact lpT161832391637t0000
  rcases hid with rfl | hid
  · exact lpT66796561130t0000
  rcases hid with rfl | hid
  · exact lpT251634013161t0000
  rcases hid with rfl | hid
  · exact lpT221676492524t0000
  rcases hid with rfl | hid
  · exact lpT164040987295t0000
  rcases hid with rfl | hid
  · exact lpT82696665513t0000
  rcases hid with rfl | hid
  · exact lpT63626063287t0000
  rcases hid with rfl | hid
  · exact lpT19387627974t0000
  rcases hid with rfl | hid
  · exact lpT49934499068t0000
  rcases hid with rfl | hid
  · exact lpT54795426643t0000
  rcases hid with rfl | hid
  · exact lpT73344142532t0000
  rcases hid with rfl | hid
  · exact lpT204306656689t0000
  rcases hid with rfl | hid
  · exact lpT187304347935t0000
  rcases hid with rfl | hid
  · exact lpT81333161401t0000
  rcases hid with rfl | hid
  · exact lpT136834975198t0000
  rcases hid with rfl | hid
  · exact lpT120340408774t0000
  rcases hid with rfl | hid
  · exact lpT239252556798t0000
  rcases hid with rfl | hid
  · exact lpT210489426090t0000
  rcases hid with rfl | hid
  · exact lpT20841842999t0000
  rcases hid with rfl | hid
  · exact lpT156082501745t0000
  rcases hid with rfl | hid
  · exact lpT159024819799t0000
  rcases hid with rfl | hid
  · exact lpT66841103480t0000
  rcases hid with rfl | hid
  · exact lpT163629618002t0000
  rcases hid with rfl | hid
  · exact lpT34743354603t0000
  rcases hid with rfl | hid
  · exact lpT138698744541t0000
  rcases hid with rfl | hid
  · exact lpT67672569759t0000
  rcases hid with rfl | hid
  · exact lpT240708641567t0000
  rcases hid with rfl | hid
  · exact lpT184091588989t0000
  rcases hid with rfl | hid
  · exact lpT32211684446t0000
  rcases hid with rfl | hid
  · exact lpT208291342954t0000
  rcases hid with rfl | hid
  · exact lpT142110951139t0000
  rcases hid with rfl | hid
  · exact lpT169583057682t0000
  rcases hid with rfl | hid
  · exact lpT17397428292t0000
  rcases hid with rfl | hid
  · exact lpT210700857964t0000
  rcases hid with rfl | hid
  · exact lpT77104900157t0000
  rcases hid with rfl | hid
  · exact lpT102045218426t0000
  rcases hid with rfl | hid
  · exact lpT143977046264t0000
  rcases hid with rfl | hid
  · exact lpT163224054973t0000
  rcases hid with rfl | hid
  · exact lpT82534279703t0000
  rcases hid with rfl | hid
  · exact lpT166392803588t0000
  rcases hid with rfl | hid
  · exact lpT208962612162t0000
  rcases hid with rfl | hid
  · exact lpT249106871860t0000
  rcases hid with rfl | hid
  · exact lpT75509602587t0000
  rcases hid with rfl | hid
  · exact lpT128973347934t0000
  rcases hid with rfl | hid
  · exact lpT175386145289t0000
  rcases hid with rfl | hid
  · exact lpT98494157544t0000
  rcases hid with rfl | hid
  · exact lpT172878736997t0000
  rcases hid with rfl | hid
  · exact lpT159652545617t0000
  rcases hid with rfl | hid
  · exact lpT105737294826t0000
  rcases hid with rfl | hid
  · exact lpT21547896479t0000
  rcases hid with rfl | hid
  · exact lpT312385930t0000
  rcases hid with rfl | hid
  · exact lpT57362475007t0000
  rcases hid with rfl | hid
  · exact lpT157352067169t0000
  rcases hid with rfl | hid
  · exact lpT3353494511t0000
  rcases hid with rfl | hid
  · exact lpT244904961249t0000
  rcases hid with rfl | hid
  · exact lpT6500824311t0000
  rcases hid with rfl | hid
  · exact lpT13714116811t0000
  rcases hid with rfl | hid
  · exact lpT80036732050t0000
  rcases hid with rfl | hid
  · exact lpT154720780994t0000
  rcases hid with rfl | hid
  · exact lpT169884521740t0000
  rcases hid with rfl | hid
  · exact lpT68074179075t0000
  rcases hid with rfl | hid
  · exact lpT32274786526t0000
  rcases hid with rfl | hid
  · exact lpT49206393139t0000
  rcases hid with rfl | hid
  · exact lpT38595695557t0000
  rcases hid with rfl | hid
  · exact lpT189299909644t0000
  rcases hid with rfl | hid
  · exact lpT109467533830t0000
  rcases hid with rfl | hid
  · exact lpT232993599384t0000
  rcases hid with rfl | hid
  · exact lpT152494378335t0000
  rcases hid with rfl | hid
  · exact lpT206492436791t0000
  rcases hid with rfl | hid
  · exact lpT53565528361t0000
  rcases hid with rfl | hid
  · exact lpT115722535138t0000
  rcases hid with rfl | hid
  · exact lpT46320120712t0000
  rcases hid with rfl | hid
  · exact lpT250633978836t0000
  rcases hid with rfl | hid
  · exact lpT108580531097t0000
  rcases hid with rfl | hid
  · exact lpT198997147503t0000
  rcases hid with rfl | hid
  · exact lpT131290532204t0000
  rcases hid with rfl | hid
  · exact lpT169820221424t0000
  rcases hid with rfl | hid
  · exact lpT11581261240t0000
  rcases hid with rfl | hid
  · exact lpT39479092404t0000
  rcases hid with rfl | hid
  · exact lpT71778705932t0000
  rcases hid with rfl | hid
  · exact lpT44812590138t0000
  rcases hid with rfl | hid
  · exact lpT99291872844t0000
  rcases hid with rfl | hid
  · exact lpT177612428943t0000
  rcases hid with rfl | hid
  · exact lpT188765627246t0000
  rcases hid with rfl | hid
  · exact lpT24360527715t0000
  rcases hid with rfl | hid
  · exact lpT156205492364t0000
  rcases hid with rfl | hid
  · exact lpT85906474445t0000
  rcases hid with rfl | hid
  · exact lpT180066274131t0000
  rcases hid with rfl | hid
  · exact lpT92912571896t0000
  rcases hid with rfl | hid
  · exact lpT171360008990t0000
  rcases hid with rfl | hid
  · exact lpT231978402037t0000
  rcases hid with rfl | hid
  · exact lpT164449699619t0000
  rcases hid with rfl | hid
  · exact lpT105690289122t0000
  rcases hid with rfl | hid
  · exact lpT214085735280t0000
  rcases hid with rfl | hid
  · exact lpT101942059819t0000
  rcases hid with rfl | hid
  · exact lpT47629739689t0000
  rcases hid with rfl | hid
  · exact lpT133345840101t0000
  rcases hid with rfl | hid
  · exact lpT240991287030t0000
  rcases hid with rfl | hid
  · exact lpT42451936123t0000
  rcases hid with rfl | hid
  · exact lpT174441083521t0000
  rcases hid with rfl | hid
  · exact lpT153148656273t0000
  rcases hid with rfl | hid
  · exact lpT94469803172t0000
  rcases hid with rfl | hid
  · exact lpT23281167891t0000
  rcases hid with rfl | hid
  · exact lpT68284030t0000
  rcases hid with rfl | hid
  · exact lpT80755937253t0000
  rcases hid with rfl | hid
  · exact lpT102155587623t0000
  rcases hid with rfl | hid
  · exact lpT204393963717t0000
  rcases hid with rfl | hid
  · exact lpT84599609315t0000
  rcases hid with rfl | hid
  · exact lpT6628158558t0000
  rcases hid with rfl | hid
  · exact lpT17881801435t0000
  rcases hid with rfl | hid
  · exact lpT170010766524t0000
  rcases hid with rfl | hid
  · exact lpT221968027913t0000
  rcases hid with rfl | hid
  · exact lpT137531273542t0000
  rcases hid with rfl | hid
  · exact lpT167260569241t0000
  rcases hid with rfl | hid
  · exact lpT66485180940t0000
  rcases hid with rfl | hid
  · exact lpT135535770892t0000
  rcases hid with rfl | hid
  · exact lpT227907926700t0000
  rcases hid with rfl | hid
  · exact lpT59916528009t0000
  rcases hid with rfl | hid
  · exact lpT190781858621t0000
  rcases hid with rfl | hid
  · exact lpT221010004954t0000
  rcases hid with rfl | hid
  · exact lpT32672812959t0000
  rcases hid with rfl | hid
  · exact lpT119040238600t0000
  rcases hid with rfl | hid
  · exact lpT120098815297t0000
  rcases hid with rfl | hid
  · exact lpT159500051708t0000
  rcases hid with rfl | hid
  · exact lpT203984861953t0000
  rcases hid with rfl | hid
  · exact lpT151411726630t0000
  rcases hid with rfl | hid
  · exact lpT19317414606t0000
  rcases hid with rfl | hid
  · exact lpT38865351758t0000
  rcases hid with rfl | hid
  · exact lpT17623009188t0000
  rcases hid with rfl | hid
  · exact lpT63291071052t0000
  rcases hid with rfl | hid
  · exact lpT22079350285t0000
  rcases hid with rfl | hid
  · exact lpT149480083408t0000
  rcases hid with rfl | hid
  · exact lpT22726254545t0000
  rcases hid with rfl | hid
  · exact lpT63715097210t0000
  rcases hid with rfl | hid
  · exact lpT28624880552t0000
  rcases hid with rfl | hid
  · exact lpT52665337411t0000
  rcases hid with rfl | hid
  · exact lpT10285686595t0000
  rcases hid with rfl | hid
  · exact lpT81825112733t0000
  rcases hid with rfl | hid
  · exact lpT39520839730t0000
  rcases hid with rfl | hid
  · exact lpT20386351812t0000
  rcases hid with rfl | hid
  · exact lpT151410124042t0000
  rcases hid with rfl | hid
  · exact lpT239392297070t0000
  rcases hid with rfl | hid
  · exact lpT80577228569t0000
  rcases hid with rfl | hid
  · exact lpT102329032091t0000
  rcases hid with rfl | hid
  · exact lpT195594484246t0000
  rcases hid with rfl | hid
  · exact lpT85880863246t0000
  rcases hid with rfl | hid
  · exact lpT121880086682t0000
  rcases hid with rfl | hid
  · exact lpT42497732892t0000
  rcases hid with rfl | hid
  · exact lpT49278358806t0000
  rcases hid with rfl | hid
  · exact lpT4146889658t0000
  rcases hid with rfl | hid
  · exact lpT199442065044t0000
  rcases hid with rfl | hid
  · exact lpT222817237748t0000
  rcases hid with rfl | hid
  · exact lpT55217128787t0000
  rcases hid with rfl | hid
  · exact lpT146978335502t0000
  rcases hid with rfl | hid
  · exact lpT36415853144t0000
  rcases hid with rfl | hid
  · exact lpT106121085887t0000
  rcases hid with rfl | hid
  · exact lpT115568600970t0000
  rcases hid with rfl | hid
  · exact lpT67999922550t0000
  rcases hid with rfl | hnil
  · exact lpT1604153357t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot55 : AllLpTerminalCertified lpRootIds55 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot55Pinned

end Kepler.Text.LP
