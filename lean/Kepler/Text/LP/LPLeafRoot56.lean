/-
  Kepler/Text/LP/LPLeafRoot56 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T197002352300t0000
import Kepler.LP.M05.T48022495526t0000
import Kepler.LP.M05.T165950391005t0000
import Kepler.LP.M05.T129334883367t0000
import Kepler.LP.M05.T122350935167t0000
import Kepler.LP.M05.T7206792256t0000
import Kepler.LP.M05.T103867622887t0000
import Kepler.LP.M05.T87857966471t0000
import Kepler.LP.M05.T115108211266t0000
import Kepler.LP.M05.T185315610494t0000
import Kepler.LP.M05.T11729845607t0000
import Kepler.LP.M05.T26646358843t0000
import Kepler.LP.M05.T71980623145t0000
import Kepler.LP.M05.T133482213294t0000
import Kepler.LP.M05.T128216003340t0000
import Kepler.LP.M05.T90600800732t0000
import Kepler.LP.M05.T132627100649t0000
import Kepler.LP.M05.T217965743242t0000
import Kepler.LP.M05.T98082103462t0000
import Kepler.LP.M05.T40424465929t0000
import Kepler.LP.M05.T152274542476t0000
import Kepler.LP.M05.T228163409446t0000
import Kepler.LP.M05.T190824869468t0000
import Kepler.LP.M05.T57159788880t0000
import Kepler.LP.M05.T73533490788t0000
import Kepler.LP.M05.T141998900531t0000
import Kepler.LP.M05.T109973532970t0000
import Kepler.LP.M05.T119025920360t0000
import Kepler.LP.M05.T135835430676t0000
import Kepler.LP.M05.T63944660805t0000
import Kepler.LP.M05.T228226771968t0000
import Kepler.LP.M05.T177518359919t0000
import Kepler.LP.M05.T113345385756t0000
import Kepler.LP.M05.T63375862979t0000
import Kepler.LP.M05.T158473424820t0000
import Kepler.LP.M05.T6583957297t0000
import Kepler.LP.M05.T57618929333t0000
import Kepler.LP.M05.T128465802526t0000
import Kepler.LP.M05.T26887791907t0000
import Kepler.LP.M05.T78453128028t0000
import Kepler.LP.M05.T245062455816t0000
import Kepler.LP.M05.T208451023440t0000
import Kepler.LP.M05.T226842548411t0000
import Kepler.LP.M05.T54703095897t0000
import Kepler.LP.M05.T199566572117t0000
import Kepler.LP.M05.T247786493700t0000
import Kepler.LP.M05.T16439486646t0000
import Kepler.LP.M05.T238394579279t0000
import Kepler.LP.M05.T35271102857t0000
import Kepler.LP.M05.T5377879006t0000
import Kepler.LP.M05.T157414176684t0000
import Kepler.LP.M05.T102117693982t0000
import Kepler.LP.M05.T152322392922t0000
import Kepler.LP.M05.T30843973834t0000
import Kepler.LP.M05.T43042803801t0000
import Kepler.LP.M05.T29351946380t0000
import Kepler.LP.M05.T157916242331t0000
import Kepler.LP.M05.T175933814829t0000
import Kepler.LP.M05.T132141241998t0000
import Kepler.LP.M05.T178881752943t0000
import Kepler.LP.M05.T14808516590t0000
import Kepler.LP.M05.T75307488921t0000
import Kepler.LP.M05.T79941272418t0000
import Kepler.LP.M05.T152379847819t0000
import Kepler.LP.M05.T147664854288t0000
import Kepler.LP.M05.T103989955746t0000
import Kepler.LP.M05.T201344469320t0000
import Kepler.LP.M05.T8600372486t0000
import Kepler.LP.M05.T58088219768t0000
import Kepler.LP.M05.T142919365038t0000
import Kepler.LP.M05.T65926710956t0000
import Kepler.LP.M05.T74224813266t0000
import Kepler.LP.M05.T108812206841t0000
import Kepler.LP.M05.T179955231537t0000
import Kepler.LP.M05.T246231646423t0000
import Kepler.LP.M05.T31872507653t0000
import Kepler.LP.M05.T33176165737t0000
import Kepler.LP.M05.T79312739214t0000
import Kepler.LP.M05.T45190426429t0000
import Kepler.LP.M05.T207304968747t0000
import Kepler.LP.M05.T89763068670t0000
import Kepler.LP.M05.T82979575172t0000
import Kepler.LP.M05.T157518848981t0000
import Kepler.LP.M05.T176406786321t0000
import Kepler.LP.M05.T68088521320t0000
import Kepler.LP.M05.T43201914796t0000
import Kepler.LP.M05.T203849422601t0000
import Kepler.LP.M05.T151423621165t0000
import Kepler.LP.M05.T79547385915t0000
import Kepler.LP.M05.T106721352852t0000
import Kepler.LP.M05.T45769473775t0000
import Kepler.LP.M05.T115246550704t0000
import Kepler.LP.M05.T24509147906t0000
import Kepler.LP.M05.T52727644508t0000
import Kepler.LP.M05.T85282781399t0000
import Kepler.LP.M05.T141927182986t0000
import Kepler.LP.M05.T51418469582t0000
import Kepler.LP.M05.T218467331296t0000
import Kepler.LP.M05.T105844038257t0000
import Kepler.LP.M05.T184076197202t0000
import Kepler.LP.M05.T179746417116t0000
import Kepler.LP.M05.T101867531387t0000
import Kepler.LP.M05.T10270649325t0000
import Kepler.LP.M05.T109304668824t0000
import Kepler.LP.M05.T96282907010t0000
import Kepler.LP.M05.T215108626263t0000
import Kepler.LP.M05.T44642570323t0000
import Kepler.LP.M05.T130427269225t0000
import Kepler.LP.M05.T240097844367t0000
import Kepler.LP.M05.T193018844334t0000
import Kepler.LP.M05.T86955794787t0000
import Kepler.LP.M05.T26303435640t0000
import Kepler.LP.M05.T96582151828t0000
import Kepler.LP.M05.T171973096190t0000
import Kepler.LP.M05.T174608551545t0000
import Kepler.LP.M05.T90254120165t0000
import Kepler.LP.M05.T46419616832t0000
import Kepler.LP.M05.T248692214935t0000
import Kepler.LP.M05.T201504201576t0000
import Kepler.LP.M05.T18978174206t0000
import Kepler.LP.M05.T167871426763t0000
import Kepler.LP.M05.T76672737970t0000
import Kepler.LP.M05.T99586389552t0000
import Kepler.LP.M05.T46490158478t0000
import Kepler.LP.M05.T73480493159t0000
import Kepler.LP.M05.T13481190504t0000
import Kepler.LP.M05.T64284301881t0000
import Kepler.LP.M05.T187401570385t0000
import Kepler.LP.M05.T109071212332t0000
import Kepler.LP.M05.T122259059449t0000
import Kepler.LP.M05.T98903313790t0000
import Kepler.LP.M05.T149249999383t0000
import Kepler.LP.M05.T77700406181t0000
import Kepler.LP.M05.T124037943996t0000
import Kepler.LP.M05.T129315497576t0000
import Kepler.LP.M05.T249529398151t0000
import Kepler.LP.M05.T223645537024t0000
import Kepler.LP.M05.T22608320290t0000
import Kepler.LP.M05.T247618953274t0000
import Kepler.LP.M05.T226297200787t0000
import Kepler.LP.M05.T231010673280t0000
import Kepler.LP.M05.T210681991620t0000
import Kepler.LP.M05.T233616589472t0000
import Kepler.LP.M05.T129860468662t0000
import Kepler.LP.M05.T142704305748t0000
import Kepler.LP.M05.T71102762567t0000
import Kepler.LP.M05.T165985516105t0000
import Kepler.LP.M05.T34170104095t0000
import Kepler.LP.M05.T77392069008t0000
import Kepler.LP.M05.T26719571025t0000
import Kepler.LP.M05.T205705453721t0000
import Kepler.LP.M05.T158586958872t0000
import Kepler.LP.M05.T115015736628t0000
import Kepler.LP.M05.T117274862159t0000
import Kepler.LP.M05.T41239757148t0000
import Kepler.LP.M05.T90922668365t0000
import Kepler.LP.M05.T167738125657t0000
import Kepler.LP.M05.T93796106457t0000
import Kepler.LP.M05.T95912369990t0000
import Kepler.LP.M05.T87554563843t0000
import Kepler.LP.M05.T100860195575t0000
import Kepler.LP.M05.T28859834093t0000
import Kepler.LP.M05.T119727895584t0000
import Kepler.LP.M05.T232286225164t0000
import Kepler.LP.M05.T226460391904t0000
import Kepler.LP.M05.T191087933568t0000
import Kepler.LP.M05.T114714402117t0000
import Kepler.LP.M05.T140655043833t0000
import Kepler.LP.M05.T235474258999t0000
import Kepler.LP.M05.T29257794763t0000
import Kepler.LP.M05.T208531258558t0000
import Kepler.LP.M05.T53439847154t0000
import Kepler.LP.M05.T166902730363t0000
import Kepler.LP.M05.T103746272220t0000
import Kepler.LP.M05.T160402791159t0000
import Kepler.LP.M05.T11687422430t0000
import Kepler.LP.M05.T136538529590t0000
import Kepler.LP.M05.T131559388320t0000
import Kepler.LP.M05.T85510684732t0000
import Kepler.LP.M05.T18680495585t0000
import Kepler.LP.M05.T119398543130t0000
import Kepler.LP.M05.T91841948048t0000
import Kepler.LP.M05.T89800046903t0000
import Kepler.LP.M05.T42645377725t0000
import Kepler.LP.M05.T177842444466t0000
import Kepler.LP.M05.T40905150330t0000
import Kepler.LP.M05.T218499646725t0000
import Kepler.LP.M05.T44051484354t0000
import Kepler.LP.M05.T231897602304t0000
import Kepler.LP.M05.T160894626724t0000
import Kepler.LP.M05.T96930432462t0000
import Kepler.LP.M05.T153957148318t0000
import Kepler.LP.M05.T76830379688t0000
import Kepler.LP.M05.T238314714883t0000
import Kepler.LP.M05.T4720916773t0000
import Kepler.LP.M05.T120178670509t0000
import Kepler.LP.M05.T5714659007t0000
import Kepler.LP.M05.T81641764823t0000
import Kepler.LP.M05.T79028582888t0000
import Kepler.LP.M05.T77346268780t0000
import Kepler.LP.M05.T188283948831t0000
import Kepler.LP.M05.T81954298974t0000
import Kepler.LP.M05.T197811725710t0000
import Kepler.LP.M05.T124331096465t0000
import Kepler.LP.M05.T180042911430t0000
import Kepler.LP.M05.T217952122175t0000
import Kepler.LP.M05.T201884040052t0000
import Kepler.LP.M05.T243240968941t0000
import Kepler.LP.M05.T41988396432t0000
import Kepler.LP.M05.T117228993152t0000
import Kepler.LP.M05.T197462144826t0000
import Kepler.LP.M05.T90226133366t0000
import Kepler.LP.M05.T156078142008t0000
import Kepler.LP.M05.T13466215932t0000
import Kepler.LP.M05.T43955317256t0000
import Kepler.LP.M05.T163172582872t0000
import Kepler.LP.M05.T57765774639t0000
import Kepler.LP.M05.T95075705989t0000
import Kepler.LP.M05.T200464861844t0000
import Kepler.LP.M05.T171747218404t0000
import Kepler.LP.M05.T129328994339t0000
import Kepler.LP.M05.T120311974603t0000
import Kepler.LP.M05.T111238875477t0000
import Kepler.LP.M05.T195227493249t0000
import Kepler.LP.M05.T182251321866t0000
import Kepler.LP.M05.T52797859147t0000
import Kepler.LP.M05.T81855410172t0000
import Kepler.LP.M05.T144887941276t0000
import Kepler.LP.M05.T148615415122t0000
import Kepler.LP.M05.T84013008821t0000
import Kepler.LP.M05.T44152659093t0000
import Kepler.LP.M05.T204947756708t0000
import Kepler.LP.M05.T147386123061t0000
import Kepler.LP.M05.T186137593470t0000
import Kepler.LP.M05.T58739852064t0000
import Kepler.LP.M05.T42401475955t0000
import Kepler.LP.M05.T237394112286t0000
import Kepler.LP.M05.T83938783190t0000
import Kepler.LP.M05.T7090095295t0000
import Kepler.LP.M05.T75108794974t0000
import Kepler.LP.M05.T54233195564t0000
import Kepler.LP.M05.T213500730186t0000
import Kepler.LP.M05.T22745926921t0000
import Kepler.LP.M05.T159216165348t0000
import Kepler.LP.M05.T131955891462t0000
import Kepler.LP.M05.T33312461815t0000
import Kepler.LP.M05.T108970299150t0000
import Kepler.LP.M05.T57397777563t0000
import Kepler.LP.M05.T22477625702t0000
import Kepler.LP.M05.T136363781738t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `197002352300_t0000`（easy_3#310）
M-05 pin: payload module `Kepler.LP.M05.T197002352300t0000` (packed .dat bound certificate). -/
theorem lpT197002352300t0000 : LpTerminalCertifiedPinned "197002352300_t0000" :=
  ⟨Kepler.LP.M05.T197002352300t0000.pin⟩

/-- `48022495526_t0000`（easy_3#312）
M-05 pin: payload module `Kepler.LP.M05.T48022495526t0000` (packed .dat bound certificate). -/
theorem lpT48022495526t0000 : LpTerminalCertifiedPinned "48022495526_t0000" :=
  ⟨Kepler.LP.M05.T48022495526t0000.pin⟩

/-- `165950391005_t0000`（easy_3#313）
M-05 pin: payload module `Kepler.LP.M05.T165950391005t0000` (packed .dat bound certificate). -/
theorem lpT165950391005t0000 : LpTerminalCertifiedPinned "165950391005_t0000" :=
  ⟨Kepler.LP.M05.T165950391005t0000.pin⟩

/-- `129334883367_t0000`（easy_3#315）
M-05 pin: payload module `Kepler.LP.M05.T129334883367t0000` (packed .dat bound certificate). -/
theorem lpT129334883367t0000 : LpTerminalCertifiedPinned "129334883367_t0000" :=
  ⟨Kepler.LP.M05.T129334883367t0000.pin⟩

/-- `122350935167_t0000`（easy_3#317）
M-05 pin: payload module `Kepler.LP.M05.T122350935167t0000` (packed .dat bound certificate). -/
theorem lpT122350935167t0000 : LpTerminalCertifiedPinned "122350935167_t0000" :=
  ⟨Kepler.LP.M05.T122350935167t0000.pin⟩

/-- `7206792256_t0000`（easy_3#318）
M-05 pin: payload module `Kepler.LP.M05.T7206792256t0000` (packed .dat bound certificate). -/
theorem lpT7206792256t0000 : LpTerminalCertifiedPinned "7206792256_t0000" :=
  ⟨Kepler.LP.M05.T7206792256t0000.pin⟩

/-- `103867622887_t0000`（easy_3#319）
M-05 pin: payload module `Kepler.LP.M05.T103867622887t0000` (packed .dat bound certificate). -/
theorem lpT103867622887t0000 : LpTerminalCertifiedPinned "103867622887_t0000" :=
  ⟨Kepler.LP.M05.T103867622887t0000.pin⟩

/-- `87857966471_t0000`（easy_3#320）
M-05 pin: payload module `Kepler.LP.M05.T87857966471t0000` (packed .dat bound certificate). -/
theorem lpT87857966471t0000 : LpTerminalCertifiedPinned "87857966471_t0000" :=
  ⟨Kepler.LP.M05.T87857966471t0000.pin⟩

/-- `115108211266_t0000`（easy_3#321）
M-05 pin: payload module `Kepler.LP.M05.T115108211266t0000` (packed .dat bound certificate). -/
theorem lpT115108211266t0000 : LpTerminalCertifiedPinned "115108211266_t0000" :=
  ⟨Kepler.LP.M05.T115108211266t0000.pin⟩

/-- `185315610494_t0000`（easy_3#322）
M-05 pin: payload module `Kepler.LP.M05.T185315610494t0000` (packed .dat bound certificate). -/
theorem lpT185315610494t0000 : LpTerminalCertifiedPinned "185315610494_t0000" :=
  ⟨Kepler.LP.M05.T185315610494t0000.pin⟩

/-- `11729845607_t0000`（easy_3#323）
M-05 pin: payload module `Kepler.LP.M05.T11729845607t0000` (packed .dat bound certificate). -/
theorem lpT11729845607t0000 : LpTerminalCertifiedPinned "11729845607_t0000" :=
  ⟨Kepler.LP.M05.T11729845607t0000.pin⟩

/-- `26646358843_t0000`（easy_3#324）
M-05 pin: payload module `Kepler.LP.M05.T26646358843t0000` (packed .dat bound certificate). -/
theorem lpT26646358843t0000 : LpTerminalCertifiedPinned "26646358843_t0000" :=
  ⟨Kepler.LP.M05.T26646358843t0000.pin⟩

/-- `71980623145_t0000`（easy_3#325）
M-05 pin: payload module `Kepler.LP.M05.T71980623145t0000` (packed .dat bound certificate). -/
theorem lpT71980623145t0000 : LpTerminalCertifiedPinned "71980623145_t0000" :=
  ⟨Kepler.LP.M05.T71980623145t0000.pin⟩

/-- `133482213294_t0000`（easy_3#326）
M-05 pin: payload module `Kepler.LP.M05.T133482213294t0000` (packed .dat bound certificate). -/
theorem lpT133482213294t0000 : LpTerminalCertifiedPinned "133482213294_t0000" :=
  ⟨Kepler.LP.M05.T133482213294t0000.pin⟩

/-- `128216003340_t0000`（easy_3#327）
M-05 pin: payload module `Kepler.LP.M05.T128216003340t0000` (packed .dat bound certificate). -/
theorem lpT128216003340t0000 : LpTerminalCertifiedPinned "128216003340_t0000" :=
  ⟨Kepler.LP.M05.T128216003340t0000.pin⟩

/-- `90600800732_t0000`（easy_3#328）
M-05 pin: payload module `Kepler.LP.M05.T90600800732t0000` (packed .dat bound certificate). -/
theorem lpT90600800732t0000 : LpTerminalCertifiedPinned "90600800732_t0000" :=
  ⟨Kepler.LP.M05.T90600800732t0000.pin⟩

/-- `132627100649_t0000`（easy_3#329）
M-05 pin: payload module `Kepler.LP.M05.T132627100649t0000` (packed .dat bound certificate). -/
theorem lpT132627100649t0000 : LpTerminalCertifiedPinned "132627100649_t0000" :=
  ⟨Kepler.LP.M05.T132627100649t0000.pin⟩

/-- `217965743242_t0000`（easy_3#330）
M-05 pin: payload module `Kepler.LP.M05.T217965743242t0000` (packed .dat bound certificate). -/
theorem lpT217965743242t0000 : LpTerminalCertifiedPinned "217965743242_t0000" :=
  ⟨Kepler.LP.M05.T217965743242t0000.pin⟩

/-- `98082103462_t0000`（easy_3#332）
M-05 pin: payload module `Kepler.LP.M05.T98082103462t0000` (packed .dat bound certificate). -/
theorem lpT98082103462t0000 : LpTerminalCertifiedPinned "98082103462_t0000" :=
  ⟨Kepler.LP.M05.T98082103462t0000.pin⟩

/-- `40424465929_t0000`（easy_3#333）
M-05 pin: payload module `Kepler.LP.M05.T40424465929t0000` (packed .dat bound certificate). -/
theorem lpT40424465929t0000 : LpTerminalCertifiedPinned "40424465929_t0000" :=
  ⟨Kepler.LP.M05.T40424465929t0000.pin⟩

/-- `152274542476_t0000`（easy_3#334）
M-05 pin: payload module `Kepler.LP.M05.T152274542476t0000` (packed .dat bound certificate). -/
theorem lpT152274542476t0000 : LpTerminalCertifiedPinned "152274542476_t0000" :=
  ⟨Kepler.LP.M05.T152274542476t0000.pin⟩

/-- `228163409446_t0000`（easy_3#335）
M-05 pin: payload module `Kepler.LP.M05.T228163409446t0000` (packed .dat bound certificate). -/
theorem lpT228163409446t0000 : LpTerminalCertifiedPinned "228163409446_t0000" :=
  ⟨Kepler.LP.M05.T228163409446t0000.pin⟩

/-- `190824869468_t0000`（easy_3#336）
M-05 pin: payload module `Kepler.LP.M05.T190824869468t0000` (packed .dat bound certificate). -/
theorem lpT190824869468t0000 : LpTerminalCertifiedPinned "190824869468_t0000" :=
  ⟨Kepler.LP.M05.T190824869468t0000.pin⟩

/-- `57159788880_t0000`（easy_3#337）
M-05 pin: payload module `Kepler.LP.M05.T57159788880t0000` (packed .dat bound certificate). -/
theorem lpT57159788880t0000 : LpTerminalCertifiedPinned "57159788880_t0000" :=
  ⟨Kepler.LP.M05.T57159788880t0000.pin⟩

/-- `73533490788_t0000`（easy_3#338）
M-05 pin: payload module `Kepler.LP.M05.T73533490788t0000` (packed .dat bound certificate). -/
theorem lpT73533490788t0000 : LpTerminalCertifiedPinned "73533490788_t0000" :=
  ⟨Kepler.LP.M05.T73533490788t0000.pin⟩

/-- `141998900531_t0000`（easy_3#339）
M-05 pin: payload module `Kepler.LP.M05.T141998900531t0000` (packed .dat bound certificate). -/
theorem lpT141998900531t0000 : LpTerminalCertifiedPinned "141998900531_t0000" :=
  ⟨Kepler.LP.M05.T141998900531t0000.pin⟩

/-- `109973532970_t0000`（easy_3#341）
M-05 pin: payload module `Kepler.LP.M05.T109973532970t0000` (packed .dat bound certificate). -/
theorem lpT109973532970t0000 : LpTerminalCertifiedPinned "109973532970_t0000" :=
  ⟨Kepler.LP.M05.T109973532970t0000.pin⟩

/-- `119025920360_t0000`（easy_3#342）
M-05 pin: payload module `Kepler.LP.M05.T119025920360t0000` (packed .dat bound certificate). -/
theorem lpT119025920360t0000 : LpTerminalCertifiedPinned "119025920360_t0000" :=
  ⟨Kepler.LP.M05.T119025920360t0000.pin⟩

/-- `135835430676_t0000`（easy_3#343）
M-05 pin: payload module `Kepler.LP.M05.T135835430676t0000` (packed .dat bound certificate). -/
theorem lpT135835430676t0000 : LpTerminalCertifiedPinned "135835430676_t0000" :=
  ⟨Kepler.LP.M05.T135835430676t0000.pin⟩

/-- `63944660805_t0000`（easy_3#344）
M-05 pin: payload module `Kepler.LP.M05.T63944660805t0000` (packed .dat bound certificate). -/
theorem lpT63944660805t0000 : LpTerminalCertifiedPinned "63944660805_t0000" :=
  ⟨Kepler.LP.M05.T63944660805t0000.pin⟩

/-- `228226771968_t0000`（easy_3#345）
M-05 pin: payload module `Kepler.LP.M05.T228226771968t0000` (packed .dat bound certificate). -/
theorem lpT228226771968t0000 : LpTerminalCertifiedPinned "228226771968_t0000" :=
  ⟨Kepler.LP.M05.T228226771968t0000.pin⟩

/-- `177518359919_t0000`（easy_3#346）
M-05 pin: payload module `Kepler.LP.M05.T177518359919t0000` (packed .dat bound certificate). -/
theorem lpT177518359919t0000 : LpTerminalCertifiedPinned "177518359919_t0000" :=
  ⟨Kepler.LP.M05.T177518359919t0000.pin⟩

/-- `113345385756_t0000`（easy_3#347）
M-05 pin: payload module `Kepler.LP.M05.T113345385756t0000` (packed .dat bound certificate). -/
theorem lpT113345385756t0000 : LpTerminalCertifiedPinned "113345385756_t0000" :=
  ⟨Kepler.LP.M05.T113345385756t0000.pin⟩

/-- `63375862979_t0000`（easy_3#348）
M-05 pin: payload module `Kepler.LP.M05.T63375862979t0000` (packed .dat bound certificate). -/
theorem lpT63375862979t0000 : LpTerminalCertifiedPinned "63375862979_t0000" :=
  ⟨Kepler.LP.M05.T63375862979t0000.pin⟩

/-- `158473424820_t0000`（easy_3#350）
M-05 pin: payload module `Kepler.LP.M05.T158473424820t0000` (packed .dat bound certificate). -/
theorem lpT158473424820t0000 : LpTerminalCertifiedPinned "158473424820_t0000" :=
  ⟨Kepler.LP.M05.T158473424820t0000.pin⟩

/-- `6583957297_t0000`（easy_3#351）
M-05 pin: payload module `Kepler.LP.M05.T6583957297t0000` (packed .dat bound certificate). -/
theorem lpT6583957297t0000 : LpTerminalCertifiedPinned "6583957297_t0000" :=
  ⟨Kepler.LP.M05.T6583957297t0000.pin⟩

/-- `57618929333_t0000`（easy_3#352）
M-05 pin: payload module `Kepler.LP.M05.T57618929333t0000` (packed .dat bound certificate). -/
theorem lpT57618929333t0000 : LpTerminalCertifiedPinned "57618929333_t0000" :=
  ⟨Kepler.LP.M05.T57618929333t0000.pin⟩

/-- `128465802526_t0000`（easy_3#353）
M-05 pin: payload module `Kepler.LP.M05.T128465802526t0000` (packed .dat bound certificate). -/
theorem lpT128465802526t0000 : LpTerminalCertifiedPinned "128465802526_t0000" :=
  ⟨Kepler.LP.M05.T128465802526t0000.pin⟩

/-- `26887791907_t0000`（easy_3#354）
M-05 pin: payload module `Kepler.LP.M05.T26887791907t0000` (packed .dat bound certificate). -/
theorem lpT26887791907t0000 : LpTerminalCertifiedPinned "26887791907_t0000" :=
  ⟨Kepler.LP.M05.T26887791907t0000.pin⟩

/-- `78453128028_t0000`（easy_3#355）
M-05 pin: payload module `Kepler.LP.M05.T78453128028t0000` (packed .dat bound certificate). -/
theorem lpT78453128028t0000 : LpTerminalCertifiedPinned "78453128028_t0000" :=
  ⟨Kepler.LP.M05.T78453128028t0000.pin⟩

/-- `245062455816_t0000`（easy_3#356）
M-05 pin: payload module `Kepler.LP.M05.T245062455816t0000` (packed .dat bound certificate). -/
theorem lpT245062455816t0000 : LpTerminalCertifiedPinned "245062455816_t0000" :=
  ⟨Kepler.LP.M05.T245062455816t0000.pin⟩

/-- `208451023440_t0000`（easy_4#0）
M-05 pin: payload module `Kepler.LP.M05.T208451023440t0000` (packed .dat bound certificate). -/
theorem lpT208451023440t0000 : LpTerminalCertifiedPinned "208451023440_t0000" :=
  ⟨Kepler.LP.M05.T208451023440t0000.pin⟩

/-- `226842548411_t0000`（easy_4#1）
M-05 pin: payload module `Kepler.LP.M05.T226842548411t0000` (packed .dat bound certificate). -/
theorem lpT226842548411t0000 : LpTerminalCertifiedPinned "226842548411_t0000" :=
  ⟨Kepler.LP.M05.T226842548411t0000.pin⟩

/-- `54703095897_t0000`（easy_4#3）
M-05 pin: payload module `Kepler.LP.M05.T54703095897t0000` (packed .dat bound certificate). -/
theorem lpT54703095897t0000 : LpTerminalCertifiedPinned "54703095897_t0000" :=
  ⟨Kepler.LP.M05.T54703095897t0000.pin⟩

/-- `199566572117_t0000`（easy_4#4）
M-05 pin: payload module `Kepler.LP.M05.T199566572117t0000` (packed .dat bound certificate). -/
theorem lpT199566572117t0000 : LpTerminalCertifiedPinned "199566572117_t0000" :=
  ⟨Kepler.LP.M05.T199566572117t0000.pin⟩

/-- `247786493700_t0000`（easy_4#5）
M-05 pin: payload module `Kepler.LP.M05.T247786493700t0000` (packed .dat bound certificate). -/
theorem lpT247786493700t0000 : LpTerminalCertifiedPinned "247786493700_t0000" :=
  ⟨Kepler.LP.M05.T247786493700t0000.pin⟩

/-- `16439486646_t0000`（easy_4#6）
M-05 pin: payload module `Kepler.LP.M05.T16439486646t0000` (packed .dat bound certificate). -/
theorem lpT16439486646t0000 : LpTerminalCertifiedPinned "16439486646_t0000" :=
  ⟨Kepler.LP.M05.T16439486646t0000.pin⟩

/-- `238394579279_t0000`（easy_4#7）
M-05 pin: payload module `Kepler.LP.M05.T238394579279t0000` (packed .dat bound certificate). -/
theorem lpT238394579279t0000 : LpTerminalCertifiedPinned "238394579279_t0000" :=
  ⟨Kepler.LP.M05.T238394579279t0000.pin⟩

/-- `35271102857_t0000`（easy_4#8）
M-05 pin: payload module `Kepler.LP.M05.T35271102857t0000` (packed .dat bound certificate). -/
theorem lpT35271102857t0000 : LpTerminalCertifiedPinned "35271102857_t0000" :=
  ⟨Kepler.LP.M05.T35271102857t0000.pin⟩

/-- `5377879006_t0000`（easy_4#9）
M-05 pin: payload module `Kepler.LP.M05.T5377879006t0000` (packed .dat bound certificate). -/
theorem lpT5377879006t0000 : LpTerminalCertifiedPinned "5377879006_t0000" :=
  ⟨Kepler.LP.M05.T5377879006t0000.pin⟩

/-- `157414176684_t0000`（easy_4#10）
M-05 pin: payload module `Kepler.LP.M05.T157414176684t0000` (packed .dat bound certificate). -/
theorem lpT157414176684t0000 : LpTerminalCertifiedPinned "157414176684_t0000" :=
  ⟨Kepler.LP.M05.T157414176684t0000.pin⟩

/-- `102117693982_t0000`（easy_4#11）
M-05 pin: payload module `Kepler.LP.M05.T102117693982t0000` (packed .dat bound certificate). -/
theorem lpT102117693982t0000 : LpTerminalCertifiedPinned "102117693982_t0000" :=
  ⟨Kepler.LP.M05.T102117693982t0000.pin⟩

/-- `152322392922_t0000`（easy_4#12）
M-05 pin: payload module `Kepler.LP.M05.T152322392922t0000` (packed .dat bound certificate). -/
theorem lpT152322392922t0000 : LpTerminalCertifiedPinned "152322392922_t0000" :=
  ⟨Kepler.LP.M05.T152322392922t0000.pin⟩

/-- `30843973834_t0000`（easy_4#13）
M-05 pin: payload module `Kepler.LP.M05.T30843973834t0000` (packed .dat bound certificate). -/
theorem lpT30843973834t0000 : LpTerminalCertifiedPinned "30843973834_t0000" :=
  ⟨Kepler.LP.M05.T30843973834t0000.pin⟩

/-- `43042803801_t0000`（easy_4#14）
M-05 pin: payload module `Kepler.LP.M05.T43042803801t0000` (packed .dat bound certificate). -/
theorem lpT43042803801t0000 : LpTerminalCertifiedPinned "43042803801_t0000" :=
  ⟨Kepler.LP.M05.T43042803801t0000.pin⟩

/-- `29351946380_t0000`（easy_4#15）
M-05 pin: payload module `Kepler.LP.M05.T29351946380t0000` (packed .dat bound certificate). -/
theorem lpT29351946380t0000 : LpTerminalCertifiedPinned "29351946380_t0000" :=
  ⟨Kepler.LP.M05.T29351946380t0000.pin⟩

/-- `157916242331_t0000`（easy_4#16）
M-05 pin: payload module `Kepler.LP.M05.T157916242331t0000` (packed .dat bound certificate). -/
theorem lpT157916242331t0000 : LpTerminalCertifiedPinned "157916242331_t0000" :=
  ⟨Kepler.LP.M05.T157916242331t0000.pin⟩

/-- `175933814829_t0000`（easy_4#17）
M-05 pin: payload module `Kepler.LP.M05.T175933814829t0000` (packed .dat bound certificate). -/
theorem lpT175933814829t0000 : LpTerminalCertifiedPinned "175933814829_t0000" :=
  ⟨Kepler.LP.M05.T175933814829t0000.pin⟩

/-- `132141241998_t0000`（easy_4#18）
M-05 pin: payload module `Kepler.LP.M05.T132141241998t0000` (packed .dat bound certificate). -/
theorem lpT132141241998t0000 : LpTerminalCertifiedPinned "132141241998_t0000" :=
  ⟨Kepler.LP.M05.T132141241998t0000.pin⟩

/-- `178881752943_t0000`（easy_4#19）
M-05 pin: payload module `Kepler.LP.M05.T178881752943t0000` (packed .dat bound certificate). -/
theorem lpT178881752943t0000 : LpTerminalCertifiedPinned "178881752943_t0000" :=
  ⟨Kepler.LP.M05.T178881752943t0000.pin⟩

/-- `14808516590_t0000`（easy_4#20）
M-05 pin: payload module `Kepler.LP.M05.T14808516590t0000` (packed .dat bound certificate). -/
theorem lpT14808516590t0000 : LpTerminalCertifiedPinned "14808516590_t0000" :=
  ⟨Kepler.LP.M05.T14808516590t0000.pin⟩

/-- `75307488921_t0000`（easy_4#21）
M-05 pin: payload module `Kepler.LP.M05.T75307488921t0000` (packed .dat bound certificate). -/
theorem lpT75307488921t0000 : LpTerminalCertifiedPinned "75307488921_t0000" :=
  ⟨Kepler.LP.M05.T75307488921t0000.pin⟩

/-- `79941272418_t0000`（easy_4#22）
M-05 pin: payload module `Kepler.LP.M05.T79941272418t0000` (packed .dat bound certificate). -/
theorem lpT79941272418t0000 : LpTerminalCertifiedPinned "79941272418_t0000" :=
  ⟨Kepler.LP.M05.T79941272418t0000.pin⟩

/-- `152379847819_t0000`（easy_4#23）
M-05 pin: payload module `Kepler.LP.M05.T152379847819t0000` (packed .dat bound certificate). -/
theorem lpT152379847819t0000 : LpTerminalCertifiedPinned "152379847819_t0000" :=
  ⟨Kepler.LP.M05.T152379847819t0000.pin⟩

/-- `147664854288_t0000`（easy_4#24）
M-05 pin: payload module `Kepler.LP.M05.T147664854288t0000` (packed .dat bound certificate). -/
theorem lpT147664854288t0000 : LpTerminalCertifiedPinned "147664854288_t0000" :=
  ⟨Kepler.LP.M05.T147664854288t0000.pin⟩

/-- `103989955746_t0000`（easy_4#25）
M-05 pin: payload module `Kepler.LP.M05.T103989955746t0000` (packed .dat bound certificate). -/
theorem lpT103989955746t0000 : LpTerminalCertifiedPinned "103989955746_t0000" :=
  ⟨Kepler.LP.M05.T103989955746t0000.pin⟩

/-- `201344469320_t0000`（easy_4#26）
M-05 pin: payload module `Kepler.LP.M05.T201344469320t0000` (packed .dat bound certificate). -/
theorem lpT201344469320t0000 : LpTerminalCertifiedPinned "201344469320_t0000" :=
  ⟨Kepler.LP.M05.T201344469320t0000.pin⟩

/-- `8600372486_t0000`（easy_4#27）
M-05 pin: payload module `Kepler.LP.M05.T8600372486t0000` (packed .dat bound certificate). -/
theorem lpT8600372486t0000 : LpTerminalCertifiedPinned "8600372486_t0000" :=
  ⟨Kepler.LP.M05.T8600372486t0000.pin⟩

/-- `58088219768_t0000`（easy_4#28）
M-05 pin: payload module `Kepler.LP.M05.T58088219768t0000` (packed .dat bound certificate). -/
theorem lpT58088219768t0000 : LpTerminalCertifiedPinned "58088219768_t0000" :=
  ⟨Kepler.LP.M05.T58088219768t0000.pin⟩

/-- `142919365038_t0000`（easy_4#29）
M-05 pin: payload module `Kepler.LP.M05.T142919365038t0000` (packed .dat bound certificate). -/
theorem lpT142919365038t0000 : LpTerminalCertifiedPinned "142919365038_t0000" :=
  ⟨Kepler.LP.M05.T142919365038t0000.pin⟩

/-- `65926710956_t0000`（easy_4#30）
M-05 pin: payload module `Kepler.LP.M05.T65926710956t0000` (packed .dat bound certificate). -/
theorem lpT65926710956t0000 : LpTerminalCertifiedPinned "65926710956_t0000" :=
  ⟨Kepler.LP.M05.T65926710956t0000.pin⟩

/-- `74224813266_t0000`（easy_4#31）
M-05 pin: payload module `Kepler.LP.M05.T74224813266t0000` (packed .dat bound certificate). -/
theorem lpT74224813266t0000 : LpTerminalCertifiedPinned "74224813266_t0000" :=
  ⟨Kepler.LP.M05.T74224813266t0000.pin⟩

/-- `108812206841_t0000`（easy_4#32）
M-05 pin: payload module `Kepler.LP.M05.T108812206841t0000` (packed .dat bound certificate). -/
theorem lpT108812206841t0000 : LpTerminalCertifiedPinned "108812206841_t0000" :=
  ⟨Kepler.LP.M05.T108812206841t0000.pin⟩

/-- `179955231537_t0000`（easy_4#33）
M-05 pin: payload module `Kepler.LP.M05.T179955231537t0000` (packed .dat bound certificate). -/
theorem lpT179955231537t0000 : LpTerminalCertifiedPinned "179955231537_t0000" :=
  ⟨Kepler.LP.M05.T179955231537t0000.pin⟩

/-- `246231646423_t0000`（easy_4#34）
M-05 pin: payload module `Kepler.LP.M05.T246231646423t0000` (packed .dat bound certificate). -/
theorem lpT246231646423t0000 : LpTerminalCertifiedPinned "246231646423_t0000" :=
  ⟨Kepler.LP.M05.T246231646423t0000.pin⟩

/-- `31872507653_t0000`（easy_4#35）
M-05 pin: payload module `Kepler.LP.M05.T31872507653t0000` (packed .dat bound certificate). -/
theorem lpT31872507653t0000 : LpTerminalCertifiedPinned "31872507653_t0000" :=
  ⟨Kepler.LP.M05.T31872507653t0000.pin⟩

/-- `33176165737_t0000`（easy_4#36）
M-05 pin: payload module `Kepler.LP.M05.T33176165737t0000` (packed .dat bound certificate). -/
theorem lpT33176165737t0000 : LpTerminalCertifiedPinned "33176165737_t0000" :=
  ⟨Kepler.LP.M05.T33176165737t0000.pin⟩

/-- `79312739214_t0000`（easy_4#37）
M-05 pin: payload module `Kepler.LP.M05.T79312739214t0000` (packed .dat bound certificate). -/
theorem lpT79312739214t0000 : LpTerminalCertifiedPinned "79312739214_t0000" :=
  ⟨Kepler.LP.M05.T79312739214t0000.pin⟩

/-- `45190426429_t0000`（easy_4#38）
M-05 pin: payload module `Kepler.LP.M05.T45190426429t0000` (packed .dat bound certificate). -/
theorem lpT45190426429t0000 : LpTerminalCertifiedPinned "45190426429_t0000" :=
  ⟨Kepler.LP.M05.T45190426429t0000.pin⟩

/-- `207304968747_t0000`（easy_4#39）
M-05 pin: payload module `Kepler.LP.M05.T207304968747t0000` (packed .dat bound certificate). -/
theorem lpT207304968747t0000 : LpTerminalCertifiedPinned "207304968747_t0000" :=
  ⟨Kepler.LP.M05.T207304968747t0000.pin⟩

/-- `89763068670_t0000`（easy_4#40）
M-05 pin: payload module `Kepler.LP.M05.T89763068670t0000` (packed .dat bound certificate). -/
theorem lpT89763068670t0000 : LpTerminalCertifiedPinned "89763068670_t0000" :=
  ⟨Kepler.LP.M05.T89763068670t0000.pin⟩

/-- `82979575172_t0000`（easy_4#41）
M-05 pin: payload module `Kepler.LP.M05.T82979575172t0000` (packed .dat bound certificate). -/
theorem lpT82979575172t0000 : LpTerminalCertifiedPinned "82979575172_t0000" :=
  ⟨Kepler.LP.M05.T82979575172t0000.pin⟩

/-- `157518848981_t0000`（easy_4#42）
M-05 pin: payload module `Kepler.LP.M05.T157518848981t0000` (packed .dat bound certificate). -/
theorem lpT157518848981t0000 : LpTerminalCertifiedPinned "157518848981_t0000" :=
  ⟨Kepler.LP.M05.T157518848981t0000.pin⟩

/-- `176406786321_t0000`（easy_4#43）
M-05 pin: payload module `Kepler.LP.M05.T176406786321t0000` (packed .dat bound certificate). -/
theorem lpT176406786321t0000 : LpTerminalCertifiedPinned "176406786321_t0000" :=
  ⟨Kepler.LP.M05.T176406786321t0000.pin⟩

/-- `68088521320_t0000`（easy_4#44）
M-05 pin: payload module `Kepler.LP.M05.T68088521320t0000` (packed .dat bound certificate). -/
theorem lpT68088521320t0000 : LpTerminalCertifiedPinned "68088521320_t0000" :=
  ⟨Kepler.LP.M05.T68088521320t0000.pin⟩

/-- `43201914796_t0000`（easy_4#45）
M-05 pin: payload module `Kepler.LP.M05.T43201914796t0000` (packed .dat bound certificate). -/
theorem lpT43201914796t0000 : LpTerminalCertifiedPinned "43201914796_t0000" :=
  ⟨Kepler.LP.M05.T43201914796t0000.pin⟩

/-- `203849422601_t0000`（easy_4#46）
M-05 pin: payload module `Kepler.LP.M05.T203849422601t0000` (packed .dat bound certificate). -/
theorem lpT203849422601t0000 : LpTerminalCertifiedPinned "203849422601_t0000" :=
  ⟨Kepler.LP.M05.T203849422601t0000.pin⟩

/-- `151423621165_t0000`（easy_4#47）
M-05 pin: payload module `Kepler.LP.M05.T151423621165t0000` (packed .dat bound certificate). -/
theorem lpT151423621165t0000 : LpTerminalCertifiedPinned "151423621165_t0000" :=
  ⟨Kepler.LP.M05.T151423621165t0000.pin⟩

/-- `79547385915_t0000`（easy_4#48）
M-05 pin: payload module `Kepler.LP.M05.T79547385915t0000` (packed .dat bound certificate). -/
theorem lpT79547385915t0000 : LpTerminalCertifiedPinned "79547385915_t0000" :=
  ⟨Kepler.LP.M05.T79547385915t0000.pin⟩

/-- `106721352852_t0000`（easy_4#49）
M-05 pin: payload module `Kepler.LP.M05.T106721352852t0000` (packed .dat bound certificate). -/
theorem lpT106721352852t0000 : LpTerminalCertifiedPinned "106721352852_t0000" :=
  ⟨Kepler.LP.M05.T106721352852t0000.pin⟩

/-- `45769473775_t0000`（easy_4#50）
M-05 pin: payload module `Kepler.LP.M05.T45769473775t0000` (packed .dat bound certificate). -/
theorem lpT45769473775t0000 : LpTerminalCertifiedPinned "45769473775_t0000" :=
  ⟨Kepler.LP.M05.T45769473775t0000.pin⟩

/-- `115246550704_t0000`（easy_4#51）
M-05 pin: payload module `Kepler.LP.M05.T115246550704t0000` (packed .dat bound certificate). -/
theorem lpT115246550704t0000 : LpTerminalCertifiedPinned "115246550704_t0000" :=
  ⟨Kepler.LP.M05.T115246550704t0000.pin⟩

/-- `24509147906_t0000`（easy_4#52）
M-05 pin: payload module `Kepler.LP.M05.T24509147906t0000` (packed .dat bound certificate). -/
theorem lpT24509147906t0000 : LpTerminalCertifiedPinned "24509147906_t0000" :=
  ⟨Kepler.LP.M05.T24509147906t0000.pin⟩

/-- `52727644508_t0000`（easy_4#53）
M-05 pin: payload module `Kepler.LP.M05.T52727644508t0000` (packed .dat bound certificate). -/
theorem lpT52727644508t0000 : LpTerminalCertifiedPinned "52727644508_t0000" :=
  ⟨Kepler.LP.M05.T52727644508t0000.pin⟩

/-- `85282781399_t0000`（easy_4#54）
M-05 pin: payload module `Kepler.LP.M05.T85282781399t0000` (packed .dat bound certificate). -/
theorem lpT85282781399t0000 : LpTerminalCertifiedPinned "85282781399_t0000" :=
  ⟨Kepler.LP.M05.T85282781399t0000.pin⟩

/-- `141927182986_t0000`（easy_4#55）
M-05 pin: payload module `Kepler.LP.M05.T141927182986t0000` (packed .dat bound certificate). -/
theorem lpT141927182986t0000 : LpTerminalCertifiedPinned "141927182986_t0000" :=
  ⟨Kepler.LP.M05.T141927182986t0000.pin⟩

/-- `51418469582_t0000`（easy_4#56）
M-05 pin: payload module `Kepler.LP.M05.T51418469582t0000` (packed .dat bound certificate). -/
theorem lpT51418469582t0000 : LpTerminalCertifiedPinned "51418469582_t0000" :=
  ⟨Kepler.LP.M05.T51418469582t0000.pin⟩

/-- `218467331296_t0000`（easy_4#57）
M-05 pin: payload module `Kepler.LP.M05.T218467331296t0000` (packed .dat bound certificate). -/
theorem lpT218467331296t0000 : LpTerminalCertifiedPinned "218467331296_t0000" :=
  ⟨Kepler.LP.M05.T218467331296t0000.pin⟩

/-- `105844038257_t0000`（easy_4#58）
M-05 pin: payload module `Kepler.LP.M05.T105844038257t0000` (packed .dat bound certificate). -/
theorem lpT105844038257t0000 : LpTerminalCertifiedPinned "105844038257_t0000" :=
  ⟨Kepler.LP.M05.T105844038257t0000.pin⟩

/-- `184076197202_t0000`（easy_4#59）
M-05 pin: payload module `Kepler.LP.M05.T184076197202t0000` (packed .dat bound certificate). -/
theorem lpT184076197202t0000 : LpTerminalCertifiedPinned "184076197202_t0000" :=
  ⟨Kepler.LP.M05.T184076197202t0000.pin⟩

/-- `179746417116_t0000`（easy_4#60）
M-05 pin: payload module `Kepler.LP.M05.T179746417116t0000` (packed .dat bound certificate). -/
theorem lpT179746417116t0000 : LpTerminalCertifiedPinned "179746417116_t0000" :=
  ⟨Kepler.LP.M05.T179746417116t0000.pin⟩

/-- `101867531387_t0000`（easy_4#61）
M-05 pin: payload module `Kepler.LP.M05.T101867531387t0000` (packed .dat bound certificate). -/
theorem lpT101867531387t0000 : LpTerminalCertifiedPinned "101867531387_t0000" :=
  ⟨Kepler.LP.M05.T101867531387t0000.pin⟩

/-- `10270649325_t0000`（easy_4#62）
M-05 pin: payload module `Kepler.LP.M05.T10270649325t0000` (packed .dat bound certificate). -/
theorem lpT10270649325t0000 : LpTerminalCertifiedPinned "10270649325_t0000" :=
  ⟨Kepler.LP.M05.T10270649325t0000.pin⟩

/-- `109304668824_t0000`（easy_4#63）
M-05 pin: payload module `Kepler.LP.M05.T109304668824t0000` (packed .dat bound certificate). -/
theorem lpT109304668824t0000 : LpTerminalCertifiedPinned "109304668824_t0000" :=
  ⟨Kepler.LP.M05.T109304668824t0000.pin⟩

/-- `96282907010_t0000`（easy_4#64）
M-05 pin: payload module `Kepler.LP.M05.T96282907010t0000` (packed .dat bound certificate). -/
theorem lpT96282907010t0000 : LpTerminalCertifiedPinned "96282907010_t0000" :=
  ⟨Kepler.LP.M05.T96282907010t0000.pin⟩

/-- `215108626263_t0000`（easy_4#65）
M-05 pin: payload module `Kepler.LP.M05.T215108626263t0000` (packed .dat bound certificate). -/
theorem lpT215108626263t0000 : LpTerminalCertifiedPinned "215108626263_t0000" :=
  ⟨Kepler.LP.M05.T215108626263t0000.pin⟩

/-- `44642570323_t0000`（easy_4#66）
M-05 pin: payload module `Kepler.LP.M05.T44642570323t0000` (packed .dat bound certificate). -/
theorem lpT44642570323t0000 : LpTerminalCertifiedPinned "44642570323_t0000" :=
  ⟨Kepler.LP.M05.T44642570323t0000.pin⟩

/-- `130427269225_t0000`（easy_4#67）
M-05 pin: payload module `Kepler.LP.M05.T130427269225t0000` (packed .dat bound certificate). -/
theorem lpT130427269225t0000 : LpTerminalCertifiedPinned "130427269225_t0000" :=
  ⟨Kepler.LP.M05.T130427269225t0000.pin⟩

/-- `240097844367_t0000`（easy_4#68）
M-05 pin: payload module `Kepler.LP.M05.T240097844367t0000` (packed .dat bound certificate). -/
theorem lpT240097844367t0000 : LpTerminalCertifiedPinned "240097844367_t0000" :=
  ⟨Kepler.LP.M05.T240097844367t0000.pin⟩

/-- `193018844334_t0000`（easy_4#69）
M-05 pin: payload module `Kepler.LP.M05.T193018844334t0000` (packed .dat bound certificate). -/
theorem lpT193018844334t0000 : LpTerminalCertifiedPinned "193018844334_t0000" :=
  ⟨Kepler.LP.M05.T193018844334t0000.pin⟩

/-- `86955794787_t0000`（easy_4#70）
M-05 pin: payload module `Kepler.LP.M05.T86955794787t0000` (packed .dat bound certificate). -/
theorem lpT86955794787t0000 : LpTerminalCertifiedPinned "86955794787_t0000" :=
  ⟨Kepler.LP.M05.T86955794787t0000.pin⟩

/-- `26303435640_t0000`（easy_4#71）
M-05 pin: payload module `Kepler.LP.M05.T26303435640t0000` (packed .dat bound certificate). -/
theorem lpT26303435640t0000 : LpTerminalCertifiedPinned "26303435640_t0000" :=
  ⟨Kepler.LP.M05.T26303435640t0000.pin⟩

/-- `96582151828_t0000`（easy_4#72）
M-05 pin: payload module `Kepler.LP.M05.T96582151828t0000` (packed .dat bound certificate). -/
theorem lpT96582151828t0000 : LpTerminalCertifiedPinned "96582151828_t0000" :=
  ⟨Kepler.LP.M05.T96582151828t0000.pin⟩

/-- `171973096190_t0000`（easy_4#73）
M-05 pin: payload module `Kepler.LP.M05.T171973096190t0000` (packed .dat bound certificate). -/
theorem lpT171973096190t0000 : LpTerminalCertifiedPinned "171973096190_t0000" :=
  ⟨Kepler.LP.M05.T171973096190t0000.pin⟩

/-- `174608551545_t0000`（easy_4#74）
M-05 pin: payload module `Kepler.LP.M05.T174608551545t0000` (packed .dat bound certificate). -/
theorem lpT174608551545t0000 : LpTerminalCertifiedPinned "174608551545_t0000" :=
  ⟨Kepler.LP.M05.T174608551545t0000.pin⟩

/-- `90254120165_t0000`（easy_4#75）
M-05 pin: payload module `Kepler.LP.M05.T90254120165t0000` (packed .dat bound certificate). -/
theorem lpT90254120165t0000 : LpTerminalCertifiedPinned "90254120165_t0000" :=
  ⟨Kepler.LP.M05.T90254120165t0000.pin⟩

/-- `46419616832_t0000`（easy_4#76）
M-05 pin: payload module `Kepler.LP.M05.T46419616832t0000` (packed .dat bound certificate). -/
theorem lpT46419616832t0000 : LpTerminalCertifiedPinned "46419616832_t0000" :=
  ⟨Kepler.LP.M05.T46419616832t0000.pin⟩

/-- `248692214935_t0000`（easy_4#77）
M-05 pin: payload module `Kepler.LP.M05.T248692214935t0000` (packed .dat bound certificate). -/
theorem lpT248692214935t0000 : LpTerminalCertifiedPinned "248692214935_t0000" :=
  ⟨Kepler.LP.M05.T248692214935t0000.pin⟩

/-- `201504201576_t0000`（easy_4#78）
M-05 pin: payload module `Kepler.LP.M05.T201504201576t0000` (packed .dat bound certificate). -/
theorem lpT201504201576t0000 : LpTerminalCertifiedPinned "201504201576_t0000" :=
  ⟨Kepler.LP.M05.T201504201576t0000.pin⟩

/-- `18978174206_t0000`（easy_4#79）
M-05 pin: payload module `Kepler.LP.M05.T18978174206t0000` (packed .dat bound certificate). -/
theorem lpT18978174206t0000 : LpTerminalCertifiedPinned "18978174206_t0000" :=
  ⟨Kepler.LP.M05.T18978174206t0000.pin⟩

/-- `167871426763_t0000`（easy_4#80）
M-05 pin: payload module `Kepler.LP.M05.T167871426763t0000` (packed .dat bound certificate). -/
theorem lpT167871426763t0000 : LpTerminalCertifiedPinned "167871426763_t0000" :=
  ⟨Kepler.LP.M05.T167871426763t0000.pin⟩

/-- `76672737970_t0000`（easy_4#81）
M-05 pin: payload module `Kepler.LP.M05.T76672737970t0000` (packed .dat bound certificate). -/
theorem lpT76672737970t0000 : LpTerminalCertifiedPinned "76672737970_t0000" :=
  ⟨Kepler.LP.M05.T76672737970t0000.pin⟩

/-- `99586389552_t0000`（easy_4#82）
M-05 pin: payload module `Kepler.LP.M05.T99586389552t0000` (packed .dat bound certificate). -/
theorem lpT99586389552t0000 : LpTerminalCertifiedPinned "99586389552_t0000" :=
  ⟨Kepler.LP.M05.T99586389552t0000.pin⟩

/-- `46490158478_t0000`（easy_4#83）
M-05 pin: payload module `Kepler.LP.M05.T46490158478t0000` (packed .dat bound certificate). -/
theorem lpT46490158478t0000 : LpTerminalCertifiedPinned "46490158478_t0000" :=
  ⟨Kepler.LP.M05.T46490158478t0000.pin⟩

/-- `73480493159_t0000`（easy_4#84）
M-05 pin: payload module `Kepler.LP.M05.T73480493159t0000` (packed .dat bound certificate). -/
theorem lpT73480493159t0000 : LpTerminalCertifiedPinned "73480493159_t0000" :=
  ⟨Kepler.LP.M05.T73480493159t0000.pin⟩

/-- `13481190504_t0000`（easy_4#85）
M-05 pin: payload module `Kepler.LP.M05.T13481190504t0000` (packed .dat bound certificate). -/
theorem lpT13481190504t0000 : LpTerminalCertifiedPinned "13481190504_t0000" :=
  ⟨Kepler.LP.M05.T13481190504t0000.pin⟩

/-- `64284301881_t0000`（easy_4#86）
M-05 pin: payload module `Kepler.LP.M05.T64284301881t0000` (packed .dat bound certificate). -/
theorem lpT64284301881t0000 : LpTerminalCertifiedPinned "64284301881_t0000" :=
  ⟨Kepler.LP.M05.T64284301881t0000.pin⟩

/-- `187401570385_t0000`（easy_4#87）
M-05 pin: payload module `Kepler.LP.M05.T187401570385t0000` (packed .dat bound certificate). -/
theorem lpT187401570385t0000 : LpTerminalCertifiedPinned "187401570385_t0000" :=
  ⟨Kepler.LP.M05.T187401570385t0000.pin⟩

/-- `109071212332_t0000`（easy_4#88）
M-05 pin: payload module `Kepler.LP.M05.T109071212332t0000` (packed .dat bound certificate). -/
theorem lpT109071212332t0000 : LpTerminalCertifiedPinned "109071212332_t0000" :=
  ⟨Kepler.LP.M05.T109071212332t0000.pin⟩

/-- `122259059449_t0000`（easy_4#89）
M-05 pin: payload module `Kepler.LP.M05.T122259059449t0000` (packed .dat bound certificate). -/
theorem lpT122259059449t0000 : LpTerminalCertifiedPinned "122259059449_t0000" :=
  ⟨Kepler.LP.M05.T122259059449t0000.pin⟩

/-- `98903313790_t0000`（easy_4#90）
M-05 pin: payload module `Kepler.LP.M05.T98903313790t0000` (packed .dat bound certificate). -/
theorem lpT98903313790t0000 : LpTerminalCertifiedPinned "98903313790_t0000" :=
  ⟨Kepler.LP.M05.T98903313790t0000.pin⟩

/-- `149249999383_t0000`（easy_4#91）
M-05 pin: payload module `Kepler.LP.M05.T149249999383t0000` (packed .dat bound certificate). -/
theorem lpT149249999383t0000 : LpTerminalCertifiedPinned "149249999383_t0000" :=
  ⟨Kepler.LP.M05.T149249999383t0000.pin⟩

/-- `77700406181_t0000`（easy_4#92）
M-05 pin: payload module `Kepler.LP.M05.T77700406181t0000` (packed .dat bound certificate). -/
theorem lpT77700406181t0000 : LpTerminalCertifiedPinned "77700406181_t0000" :=
  ⟨Kepler.LP.M05.T77700406181t0000.pin⟩

/-- `124037943996_t0000`（easy_4#93）
M-05 pin: payload module `Kepler.LP.M05.T124037943996t0000` (packed .dat bound certificate). -/
theorem lpT124037943996t0000 : LpTerminalCertifiedPinned "124037943996_t0000" :=
  ⟨Kepler.LP.M05.T124037943996t0000.pin⟩

/-- `129315497576_t0000`（easy_4#94）
M-05 pin: payload module `Kepler.LP.M05.T129315497576t0000` (packed .dat bound certificate). -/
theorem lpT129315497576t0000 : LpTerminalCertifiedPinned "129315497576_t0000" :=
  ⟨Kepler.LP.M05.T129315497576t0000.pin⟩

/-- `249529398151_t0000`（easy_4#95）
M-05 pin: payload module `Kepler.LP.M05.T249529398151t0000` (packed .dat bound certificate). -/
theorem lpT249529398151t0000 : LpTerminalCertifiedPinned "249529398151_t0000" :=
  ⟨Kepler.LP.M05.T249529398151t0000.pin⟩

/-- `223645537024_t0000`（easy_4#96）
M-05 pin: payload module `Kepler.LP.M05.T223645537024t0000` (packed .dat bound certificate). -/
theorem lpT223645537024t0000 : LpTerminalCertifiedPinned "223645537024_t0000" :=
  ⟨Kepler.LP.M05.T223645537024t0000.pin⟩

/-- `22608320290_t0000`（easy_4#97）
M-05 pin: payload module `Kepler.LP.M05.T22608320290t0000` (packed .dat bound certificate). -/
theorem lpT22608320290t0000 : LpTerminalCertifiedPinned "22608320290_t0000" :=
  ⟨Kepler.LP.M05.T22608320290t0000.pin⟩

/-- `247618953274_t0000`（easy_4#98）
M-05 pin: payload module `Kepler.LP.M05.T247618953274t0000` (packed .dat bound certificate). -/
theorem lpT247618953274t0000 : LpTerminalCertifiedPinned "247618953274_t0000" :=
  ⟨Kepler.LP.M05.T247618953274t0000.pin⟩

/-- `226297200787_t0000`（easy_4#99）
M-05 pin: payload module `Kepler.LP.M05.T226297200787t0000` (packed .dat bound certificate). -/
theorem lpT226297200787t0000 : LpTerminalCertifiedPinned "226297200787_t0000" :=
  ⟨Kepler.LP.M05.T226297200787t0000.pin⟩

/-- `231010673280_t0000`（easy_4#100）
M-05 pin: payload module `Kepler.LP.M05.T231010673280t0000` (packed .dat bound certificate). -/
theorem lpT231010673280t0000 : LpTerminalCertifiedPinned "231010673280_t0000" :=
  ⟨Kepler.LP.M05.T231010673280t0000.pin⟩

/-- `210681991620_t0000`（easy_4#101）
M-05 pin: payload module `Kepler.LP.M05.T210681991620t0000` (packed .dat bound certificate). -/
theorem lpT210681991620t0000 : LpTerminalCertifiedPinned "210681991620_t0000" :=
  ⟨Kepler.LP.M05.T210681991620t0000.pin⟩

/-- `233616589472_t0000`（easy_4#102）
M-05 pin: payload module `Kepler.LP.M05.T233616589472t0000` (packed .dat bound certificate). -/
theorem lpT233616589472t0000 : LpTerminalCertifiedPinned "233616589472_t0000" :=
  ⟨Kepler.LP.M05.T233616589472t0000.pin⟩

/-- `129860468662_t0000`（easy_4#104）
M-05 pin: payload module `Kepler.LP.M05.T129860468662t0000` (packed .dat bound certificate). -/
theorem lpT129860468662t0000 : LpTerminalCertifiedPinned "129860468662_t0000" :=
  ⟨Kepler.LP.M05.T129860468662t0000.pin⟩

/-- `142704305748_t0000`（easy_4#105）
M-05 pin: payload module `Kepler.LP.M05.T142704305748t0000` (packed .dat bound certificate). -/
theorem lpT142704305748t0000 : LpTerminalCertifiedPinned "142704305748_t0000" :=
  ⟨Kepler.LP.M05.T142704305748t0000.pin⟩

/-- `71102762567_t0000`（easy_4#106）
M-05 pin: payload module `Kepler.LP.M05.T71102762567t0000` (packed .dat bound certificate). -/
theorem lpT71102762567t0000 : LpTerminalCertifiedPinned "71102762567_t0000" :=
  ⟨Kepler.LP.M05.T71102762567t0000.pin⟩

/-- `165985516105_t0000`（easy_4#107）
M-05 pin: payload module `Kepler.LP.M05.T165985516105t0000` (packed .dat bound certificate). -/
theorem lpT165985516105t0000 : LpTerminalCertifiedPinned "165985516105_t0000" :=
  ⟨Kepler.LP.M05.T165985516105t0000.pin⟩

/-- `34170104095_t0000`（easy_4#108）
M-05 pin: payload module `Kepler.LP.M05.T34170104095t0000` (packed .dat bound certificate). -/
theorem lpT34170104095t0000 : LpTerminalCertifiedPinned "34170104095_t0000" :=
  ⟨Kepler.LP.M05.T34170104095t0000.pin⟩

/-- `77392069008_t0000`（easy_4#109）
M-05 pin: payload module `Kepler.LP.M05.T77392069008t0000` (packed .dat bound certificate). -/
theorem lpT77392069008t0000 : LpTerminalCertifiedPinned "77392069008_t0000" :=
  ⟨Kepler.LP.M05.T77392069008t0000.pin⟩

/-- `26719571025_t0000`（easy_4#110）
M-05 pin: payload module `Kepler.LP.M05.T26719571025t0000` (packed .dat bound certificate). -/
theorem lpT26719571025t0000 : LpTerminalCertifiedPinned "26719571025_t0000" :=
  ⟨Kepler.LP.M05.T26719571025t0000.pin⟩

/-- `205705453721_t0000`（easy_4#111）
M-05 pin: payload module `Kepler.LP.M05.T205705453721t0000` (packed .dat bound certificate). -/
theorem lpT205705453721t0000 : LpTerminalCertifiedPinned "205705453721_t0000" :=
  ⟨Kepler.LP.M05.T205705453721t0000.pin⟩

/-- `158586958872_t0000`（easy_4#112）
M-05 pin: payload module `Kepler.LP.M05.T158586958872t0000` (packed .dat bound certificate). -/
theorem lpT158586958872t0000 : LpTerminalCertifiedPinned "158586958872_t0000" :=
  ⟨Kepler.LP.M05.T158586958872t0000.pin⟩

/-- `115015736628_t0000`（easy_4#113）
M-05 pin: payload module `Kepler.LP.M05.T115015736628t0000` (packed .dat bound certificate). -/
theorem lpT115015736628t0000 : LpTerminalCertifiedPinned "115015736628_t0000" :=
  ⟨Kepler.LP.M05.T115015736628t0000.pin⟩

/-- `117274862159_t0000`（easy_4#114）
M-05 pin: payload module `Kepler.LP.M05.T117274862159t0000` (packed .dat bound certificate). -/
theorem lpT117274862159t0000 : LpTerminalCertifiedPinned "117274862159_t0000" :=
  ⟨Kepler.LP.M05.T117274862159t0000.pin⟩

/-- `41239757148_t0000`（easy_4#115）
M-05 pin: payload module `Kepler.LP.M05.T41239757148t0000` (packed .dat bound certificate). -/
theorem lpT41239757148t0000 : LpTerminalCertifiedPinned "41239757148_t0000" :=
  ⟨Kepler.LP.M05.T41239757148t0000.pin⟩

/-- `90922668365_t0000`（easy_4#116）
M-05 pin: payload module `Kepler.LP.M05.T90922668365t0000` (packed .dat bound certificate). -/
theorem lpT90922668365t0000 : LpTerminalCertifiedPinned "90922668365_t0000" :=
  ⟨Kepler.LP.M05.T90922668365t0000.pin⟩

/-- `167738125657_t0000`（easy_4#117）
M-05 pin: payload module `Kepler.LP.M05.T167738125657t0000` (packed .dat bound certificate). -/
theorem lpT167738125657t0000 : LpTerminalCertifiedPinned "167738125657_t0000" :=
  ⟨Kepler.LP.M05.T167738125657t0000.pin⟩

/-- `93796106457_t0000`（easy_4#118）
M-05 pin: payload module `Kepler.LP.M05.T93796106457t0000` (packed .dat bound certificate). -/
theorem lpT93796106457t0000 : LpTerminalCertifiedPinned "93796106457_t0000" :=
  ⟨Kepler.LP.M05.T93796106457t0000.pin⟩

/-- `95912369990_t0000`（easy_4#119）
M-05 pin: payload module `Kepler.LP.M05.T95912369990t0000` (packed .dat bound certificate). -/
theorem lpT95912369990t0000 : LpTerminalCertifiedPinned "95912369990_t0000" :=
  ⟨Kepler.LP.M05.T95912369990t0000.pin⟩

/-- `87554563843_t0000`（easy_4#120）
M-05 pin: payload module `Kepler.LP.M05.T87554563843t0000` (packed .dat bound certificate). -/
theorem lpT87554563843t0000 : LpTerminalCertifiedPinned "87554563843_t0000" :=
  ⟨Kepler.LP.M05.T87554563843t0000.pin⟩

/-- `100860195575_t0000`（easy_4#121）
M-05 pin: payload module `Kepler.LP.M05.T100860195575t0000` (packed .dat bound certificate). -/
theorem lpT100860195575t0000 : LpTerminalCertifiedPinned "100860195575_t0000" :=
  ⟨Kepler.LP.M05.T100860195575t0000.pin⟩

/-- `28859834093_t0000`（easy_4#122）
M-05 pin: payload module `Kepler.LP.M05.T28859834093t0000` (packed .dat bound certificate). -/
theorem lpT28859834093t0000 : LpTerminalCertifiedPinned "28859834093_t0000" :=
  ⟨Kepler.LP.M05.T28859834093t0000.pin⟩

/-- `119727895584_t0000`（easy_4#123）
M-05 pin: payload module `Kepler.LP.M05.T119727895584t0000` (packed .dat bound certificate). -/
theorem lpT119727895584t0000 : LpTerminalCertifiedPinned "119727895584_t0000" :=
  ⟨Kepler.LP.M05.T119727895584t0000.pin⟩

/-- `232286225164_t0000`（easy_4#125）
M-05 pin: payload module `Kepler.LP.M05.T232286225164t0000` (packed .dat bound certificate). -/
theorem lpT232286225164t0000 : LpTerminalCertifiedPinned "232286225164_t0000" :=
  ⟨Kepler.LP.M05.T232286225164t0000.pin⟩

/-- `226460391904_t0000`（easy_4#126）
M-05 pin: payload module `Kepler.LP.M05.T226460391904t0000` (packed .dat bound certificate). -/
theorem lpT226460391904t0000 : LpTerminalCertifiedPinned "226460391904_t0000" :=
  ⟨Kepler.LP.M05.T226460391904t0000.pin⟩

/-- `191087933568_t0000`（easy_4#127）
M-05 pin: payload module `Kepler.LP.M05.T191087933568t0000` (packed .dat bound certificate). -/
theorem lpT191087933568t0000 : LpTerminalCertifiedPinned "191087933568_t0000" :=
  ⟨Kepler.LP.M05.T191087933568t0000.pin⟩

/-- `114714402117_t0000`（easy_4#128）
M-05 pin: payload module `Kepler.LP.M05.T114714402117t0000` (packed .dat bound certificate). -/
theorem lpT114714402117t0000 : LpTerminalCertifiedPinned "114714402117_t0000" :=
  ⟨Kepler.LP.M05.T114714402117t0000.pin⟩

/-- `140655043833_t0000`（easy_4#129）
M-05 pin: payload module `Kepler.LP.M05.T140655043833t0000` (packed .dat bound certificate). -/
theorem lpT140655043833t0000 : LpTerminalCertifiedPinned "140655043833_t0000" :=
  ⟨Kepler.LP.M05.T140655043833t0000.pin⟩

/-- `235474258999_t0000`（easy_4#130）
M-05 pin: payload module `Kepler.LP.M05.T235474258999t0000` (packed .dat bound certificate). -/
theorem lpT235474258999t0000 : LpTerminalCertifiedPinned "235474258999_t0000" :=
  ⟨Kepler.LP.M05.T235474258999t0000.pin⟩

/-- `29257794763_t0000`（easy_4#131）
M-05 pin: payload module `Kepler.LP.M05.T29257794763t0000` (packed .dat bound certificate). -/
theorem lpT29257794763t0000 : LpTerminalCertifiedPinned "29257794763_t0000" :=
  ⟨Kepler.LP.M05.T29257794763t0000.pin⟩

/-- `208531258558_t0000`（easy_4#132）
M-05 pin: payload module `Kepler.LP.M05.T208531258558t0000` (packed .dat bound certificate). -/
theorem lpT208531258558t0000 : LpTerminalCertifiedPinned "208531258558_t0000" :=
  ⟨Kepler.LP.M05.T208531258558t0000.pin⟩

/-- `53439847154_t0000`（easy_4#133）
M-05 pin: payload module `Kepler.LP.M05.T53439847154t0000` (packed .dat bound certificate). -/
theorem lpT53439847154t0000 : LpTerminalCertifiedPinned "53439847154_t0000" :=
  ⟨Kepler.LP.M05.T53439847154t0000.pin⟩

/-- `166902730363_t0000`（easy_4#134）
M-05 pin: payload module `Kepler.LP.M05.T166902730363t0000` (packed .dat bound certificate). -/
theorem lpT166902730363t0000 : LpTerminalCertifiedPinned "166902730363_t0000" :=
  ⟨Kepler.LP.M05.T166902730363t0000.pin⟩

/-- `103746272220_t0000`（easy_4#135）
M-05 pin: payload module `Kepler.LP.M05.T103746272220t0000` (packed .dat bound certificate). -/
theorem lpT103746272220t0000 : LpTerminalCertifiedPinned "103746272220_t0000" :=
  ⟨Kepler.LP.M05.T103746272220t0000.pin⟩

/-- `160402791159_t0000`（easy_4#136）
M-05 pin: payload module `Kepler.LP.M05.T160402791159t0000` (packed .dat bound certificate). -/
theorem lpT160402791159t0000 : LpTerminalCertifiedPinned "160402791159_t0000" :=
  ⟨Kepler.LP.M05.T160402791159t0000.pin⟩

/-- `11687422430_t0000`（easy_4#137）
M-05 pin: payload module `Kepler.LP.M05.T11687422430t0000` (packed .dat bound certificate). -/
theorem lpT11687422430t0000 : LpTerminalCertifiedPinned "11687422430_t0000" :=
  ⟨Kepler.LP.M05.T11687422430t0000.pin⟩

/-- `136538529590_t0000`（easy_4#138）
M-05 pin: payload module `Kepler.LP.M05.T136538529590t0000` (packed .dat bound certificate). -/
theorem lpT136538529590t0000 : LpTerminalCertifiedPinned "136538529590_t0000" :=
  ⟨Kepler.LP.M05.T136538529590t0000.pin⟩

/-- `131559388320_t0000`（easy_4#139）
M-05 pin: payload module `Kepler.LP.M05.T131559388320t0000` (packed .dat bound certificate). -/
theorem lpT131559388320t0000 : LpTerminalCertifiedPinned "131559388320_t0000" :=
  ⟨Kepler.LP.M05.T131559388320t0000.pin⟩

/-- `85510684732_t0000`（easy_4#140）
M-05 pin: payload module `Kepler.LP.M05.T85510684732t0000` (packed .dat bound certificate). -/
theorem lpT85510684732t0000 : LpTerminalCertifiedPinned "85510684732_t0000" :=
  ⟨Kepler.LP.M05.T85510684732t0000.pin⟩

/-- `18680495585_t0000`（easy_4#141）
M-05 pin: payload module `Kepler.LP.M05.T18680495585t0000` (packed .dat bound certificate). -/
theorem lpT18680495585t0000 : LpTerminalCertifiedPinned "18680495585_t0000" :=
  ⟨Kepler.LP.M05.T18680495585t0000.pin⟩

/-- `119398543130_t0000`（easy_4#142）
M-05 pin: payload module `Kepler.LP.M05.T119398543130t0000` (packed .dat bound certificate). -/
theorem lpT119398543130t0000 : LpTerminalCertifiedPinned "119398543130_t0000" :=
  ⟨Kepler.LP.M05.T119398543130t0000.pin⟩

/-- `91841948048_t0000`（easy_4#143）
M-05 pin: payload module `Kepler.LP.M05.T91841948048t0000` (packed .dat bound certificate). -/
theorem lpT91841948048t0000 : LpTerminalCertifiedPinned "91841948048_t0000" :=
  ⟨Kepler.LP.M05.T91841948048t0000.pin⟩

/-- `89800046903_t0000`（easy_4#144）
M-05 pin: payload module `Kepler.LP.M05.T89800046903t0000` (packed .dat bound certificate). -/
theorem lpT89800046903t0000 : LpTerminalCertifiedPinned "89800046903_t0000" :=
  ⟨Kepler.LP.M05.T89800046903t0000.pin⟩

/-- `42645377725_t0000`（easy_4#145）
M-05 pin: payload module `Kepler.LP.M05.T42645377725t0000` (packed .dat bound certificate). -/
theorem lpT42645377725t0000 : LpTerminalCertifiedPinned "42645377725_t0000" :=
  ⟨Kepler.LP.M05.T42645377725t0000.pin⟩

/-- `177842444466_t0000`（easy_4#146）
M-05 pin: payload module `Kepler.LP.M05.T177842444466t0000` (packed .dat bound certificate). -/
theorem lpT177842444466t0000 : LpTerminalCertifiedPinned "177842444466_t0000" :=
  ⟨Kepler.LP.M05.T177842444466t0000.pin⟩

/-- `40905150330_t0000`（easy_4#147）
M-05 pin: payload module `Kepler.LP.M05.T40905150330t0000` (packed .dat bound certificate). -/
theorem lpT40905150330t0000 : LpTerminalCertifiedPinned "40905150330_t0000" :=
  ⟨Kepler.LP.M05.T40905150330t0000.pin⟩

/-- `218499646725_t0000`（easy_4#148）
M-05 pin: payload module `Kepler.LP.M05.T218499646725t0000` (packed .dat bound certificate). -/
theorem lpT218499646725t0000 : LpTerminalCertifiedPinned "218499646725_t0000" :=
  ⟨Kepler.LP.M05.T218499646725t0000.pin⟩

/-- `44051484354_t0000`（easy_4#149）
M-05 pin: payload module `Kepler.LP.M05.T44051484354t0000` (packed .dat bound certificate). -/
theorem lpT44051484354t0000 : LpTerminalCertifiedPinned "44051484354_t0000" :=
  ⟨Kepler.LP.M05.T44051484354t0000.pin⟩

/-- `231897602304_t0000`（easy_4#150）
M-05 pin: payload module `Kepler.LP.M05.T231897602304t0000` (packed .dat bound certificate). -/
theorem lpT231897602304t0000 : LpTerminalCertifiedPinned "231897602304_t0000" :=
  ⟨Kepler.LP.M05.T231897602304t0000.pin⟩

/-- `160894626724_t0000`（easy_4#151）
M-05 pin: payload module `Kepler.LP.M05.T160894626724t0000` (packed .dat bound certificate). -/
theorem lpT160894626724t0000 : LpTerminalCertifiedPinned "160894626724_t0000" :=
  ⟨Kepler.LP.M05.T160894626724t0000.pin⟩

/-- `96930432462_t0000`（easy_4#152）
M-05 pin: payload module `Kepler.LP.M05.T96930432462t0000` (packed .dat bound certificate). -/
theorem lpT96930432462t0000 : LpTerminalCertifiedPinned "96930432462_t0000" :=
  ⟨Kepler.LP.M05.T96930432462t0000.pin⟩

/-- `153957148318_t0000`（easy_4#153）
M-05 pin: payload module `Kepler.LP.M05.T153957148318t0000` (packed .dat bound certificate). -/
theorem lpT153957148318t0000 : LpTerminalCertifiedPinned "153957148318_t0000" :=
  ⟨Kepler.LP.M05.T153957148318t0000.pin⟩

/-- `76830379688_t0000`（easy_4#154）
M-05 pin: payload module `Kepler.LP.M05.T76830379688t0000` (packed .dat bound certificate). -/
theorem lpT76830379688t0000 : LpTerminalCertifiedPinned "76830379688_t0000" :=
  ⟨Kepler.LP.M05.T76830379688t0000.pin⟩

/-- `238314714883_t0000`（easy_4#155）
M-05 pin: payload module `Kepler.LP.M05.T238314714883t0000` (packed .dat bound certificate). -/
theorem lpT238314714883t0000 : LpTerminalCertifiedPinned "238314714883_t0000" :=
  ⟨Kepler.LP.M05.T238314714883t0000.pin⟩

/-- `4720916773_t0000`（easy_4#156）
M-05 pin: payload module `Kepler.LP.M05.T4720916773t0000` (packed .dat bound certificate). -/
theorem lpT4720916773t0000 : LpTerminalCertifiedPinned "4720916773_t0000" :=
  ⟨Kepler.LP.M05.T4720916773t0000.pin⟩

/-- `120178670509_t0000`（easy_4#157）
M-05 pin: payload module `Kepler.LP.M05.T120178670509t0000` (packed .dat bound certificate). -/
theorem lpT120178670509t0000 : LpTerminalCertifiedPinned "120178670509_t0000" :=
  ⟨Kepler.LP.M05.T120178670509t0000.pin⟩

/-- `5714659007_t0000`（easy_4#158）
M-05 pin: payload module `Kepler.LP.M05.T5714659007t0000` (packed .dat bound certificate). -/
theorem lpT5714659007t0000 : LpTerminalCertifiedPinned "5714659007_t0000" :=
  ⟨Kepler.LP.M05.T5714659007t0000.pin⟩

/-- `81641764823_t0000`（easy_4#159）
M-05 pin: payload module `Kepler.LP.M05.T81641764823t0000` (packed .dat bound certificate). -/
theorem lpT81641764823t0000 : LpTerminalCertifiedPinned "81641764823_t0000" :=
  ⟨Kepler.LP.M05.T81641764823t0000.pin⟩

/-- `79028582888_t0000`（easy_4#160）
M-05 pin: payload module `Kepler.LP.M05.T79028582888t0000` (packed .dat bound certificate). -/
theorem lpT79028582888t0000 : LpTerminalCertifiedPinned "79028582888_t0000" :=
  ⟨Kepler.LP.M05.T79028582888t0000.pin⟩

/-- `77346268780_t0000`（easy_4#161）
M-05 pin: payload module `Kepler.LP.M05.T77346268780t0000` (packed .dat bound certificate). -/
theorem lpT77346268780t0000 : LpTerminalCertifiedPinned "77346268780_t0000" :=
  ⟨Kepler.LP.M05.T77346268780t0000.pin⟩

/-- `188283948831_t0000`（easy_4#162）
M-05 pin: payload module `Kepler.LP.M05.T188283948831t0000` (packed .dat bound certificate). -/
theorem lpT188283948831t0000 : LpTerminalCertifiedPinned "188283948831_t0000" :=
  ⟨Kepler.LP.M05.T188283948831t0000.pin⟩

/-- `81954298974_t0000`（easy_4#163）
M-05 pin: payload module `Kepler.LP.M05.T81954298974t0000` (packed .dat bound certificate). -/
theorem lpT81954298974t0000 : LpTerminalCertifiedPinned "81954298974_t0000" :=
  ⟨Kepler.LP.M05.T81954298974t0000.pin⟩

/-- `197811725710_t0000`（easy_4#164）
M-05 pin: payload module `Kepler.LP.M05.T197811725710t0000` (packed .dat bound certificate). -/
theorem lpT197811725710t0000 : LpTerminalCertifiedPinned "197811725710_t0000" :=
  ⟨Kepler.LP.M05.T197811725710t0000.pin⟩

/-- `124331096465_t0000`（easy_4#165）
M-05 pin: payload module `Kepler.LP.M05.T124331096465t0000` (packed .dat bound certificate). -/
theorem lpT124331096465t0000 : LpTerminalCertifiedPinned "124331096465_t0000" :=
  ⟨Kepler.LP.M05.T124331096465t0000.pin⟩

/-- `180042911430_t0000`（easy_4#166）
M-05 pin: payload module `Kepler.LP.M05.T180042911430t0000` (packed .dat bound certificate). -/
theorem lpT180042911430t0000 : LpTerminalCertifiedPinned "180042911430_t0000" :=
  ⟨Kepler.LP.M05.T180042911430t0000.pin⟩

/-- `217952122175_t0000`（easy_4#167）
M-05 pin: payload module `Kepler.LP.M05.T217952122175t0000` (packed .dat bound certificate). -/
theorem lpT217952122175t0000 : LpTerminalCertifiedPinned "217952122175_t0000" :=
  ⟨Kepler.LP.M05.T217952122175t0000.pin⟩

/-- `201884040052_t0000`（easy_4#168）
M-05 pin: payload module `Kepler.LP.M05.T201884040052t0000` (packed .dat bound certificate). -/
theorem lpT201884040052t0000 : LpTerminalCertifiedPinned "201884040052_t0000" :=
  ⟨Kepler.LP.M05.T201884040052t0000.pin⟩

/-- `243240968941_t0000`（easy_4#169）
M-05 pin: payload module `Kepler.LP.M05.T243240968941t0000` (packed .dat bound certificate). -/
theorem lpT243240968941t0000 : LpTerminalCertifiedPinned "243240968941_t0000" :=
  ⟨Kepler.LP.M05.T243240968941t0000.pin⟩

/-- `41988396432_t0000`（easy_4#170）
M-05 pin: payload module `Kepler.LP.M05.T41988396432t0000` (packed .dat bound certificate). -/
theorem lpT41988396432t0000 : LpTerminalCertifiedPinned "41988396432_t0000" :=
  ⟨Kepler.LP.M05.T41988396432t0000.pin⟩

/-- `117228993152_t0000`（easy_4#171）
M-05 pin: payload module `Kepler.LP.M05.T117228993152t0000` (packed .dat bound certificate). -/
theorem lpT117228993152t0000 : LpTerminalCertifiedPinned "117228993152_t0000" :=
  ⟨Kepler.LP.M05.T117228993152t0000.pin⟩

/-- `197462144826_t0000`（easy_4#172）
M-05 pin: payload module `Kepler.LP.M05.T197462144826t0000` (packed .dat bound certificate). -/
theorem lpT197462144826t0000 : LpTerminalCertifiedPinned "197462144826_t0000" :=
  ⟨Kepler.LP.M05.T197462144826t0000.pin⟩

/-- `90226133366_t0000`（easy_4#173）
M-05 pin: payload module `Kepler.LP.M05.T90226133366t0000` (packed .dat bound certificate). -/
theorem lpT90226133366t0000 : LpTerminalCertifiedPinned "90226133366_t0000" :=
  ⟨Kepler.LP.M05.T90226133366t0000.pin⟩

/-- `156078142008_t0000`（easy_4#174）
M-05 pin: payload module `Kepler.LP.M05.T156078142008t0000` (packed .dat bound certificate). -/
theorem lpT156078142008t0000 : LpTerminalCertifiedPinned "156078142008_t0000" :=
  ⟨Kepler.LP.M05.T156078142008t0000.pin⟩

/-- `13466215932_t0000`（easy_4#175）
M-05 pin: payload module `Kepler.LP.M05.T13466215932t0000` (packed .dat bound certificate). -/
theorem lpT13466215932t0000 : LpTerminalCertifiedPinned "13466215932_t0000" :=
  ⟨Kepler.LP.M05.T13466215932t0000.pin⟩

/-- `43955317256_t0000`（easy_4#176）
M-05 pin: payload module `Kepler.LP.M05.T43955317256t0000` (packed .dat bound certificate). -/
theorem lpT43955317256t0000 : LpTerminalCertifiedPinned "43955317256_t0000" :=
  ⟨Kepler.LP.M05.T43955317256t0000.pin⟩

/-- `163172582872_t0000`（easy_4#177）
M-05 pin: payload module `Kepler.LP.M05.T163172582872t0000` (packed .dat bound certificate). -/
theorem lpT163172582872t0000 : LpTerminalCertifiedPinned "163172582872_t0000" :=
  ⟨Kepler.LP.M05.T163172582872t0000.pin⟩

/-- `57765774639_t0000`（easy_4#178）
M-05 pin: payload module `Kepler.LP.M05.T57765774639t0000` (packed .dat bound certificate). -/
theorem lpT57765774639t0000 : LpTerminalCertifiedPinned "57765774639_t0000" :=
  ⟨Kepler.LP.M05.T57765774639t0000.pin⟩

/-- `95075705989_t0000`（easy_4#179）
M-05 pin: payload module `Kepler.LP.M05.T95075705989t0000` (packed .dat bound certificate). -/
theorem lpT95075705989t0000 : LpTerminalCertifiedPinned "95075705989_t0000" :=
  ⟨Kepler.LP.M05.T95075705989t0000.pin⟩

/-- `200464861844_t0000`（easy_4#180）
M-05 pin: payload module `Kepler.LP.M05.T200464861844t0000` (packed .dat bound certificate). -/
theorem lpT200464861844t0000 : LpTerminalCertifiedPinned "200464861844_t0000" :=
  ⟨Kepler.LP.M05.T200464861844t0000.pin⟩

/-- `171747218404_t0000`（easy_4#181）
M-05 pin: payload module `Kepler.LP.M05.T171747218404t0000` (packed .dat bound certificate). -/
theorem lpT171747218404t0000 : LpTerminalCertifiedPinned "171747218404_t0000" :=
  ⟨Kepler.LP.M05.T171747218404t0000.pin⟩

/-- `129328994339_t0000`（easy_4#182）
M-05 pin: payload module `Kepler.LP.M05.T129328994339t0000` (packed .dat bound certificate). -/
theorem lpT129328994339t0000 : LpTerminalCertifiedPinned "129328994339_t0000" :=
  ⟨Kepler.LP.M05.T129328994339t0000.pin⟩

/-- `120311974603_t0000`（easy_4#183）
M-05 pin: payload module `Kepler.LP.M05.T120311974603t0000` (packed .dat bound certificate). -/
theorem lpT120311974603t0000 : LpTerminalCertifiedPinned "120311974603_t0000" :=
  ⟨Kepler.LP.M05.T120311974603t0000.pin⟩

/-- `111238875477_t0000`（easy_4#184）
M-05 pin: payload module `Kepler.LP.M05.T111238875477t0000` (packed .dat bound certificate). -/
theorem lpT111238875477t0000 : LpTerminalCertifiedPinned "111238875477_t0000" :=
  ⟨Kepler.LP.M05.T111238875477t0000.pin⟩

/-- `195227493249_t0000`（easy_4#185）
M-05 pin: payload module `Kepler.LP.M05.T195227493249t0000` (packed .dat bound certificate). -/
theorem lpT195227493249t0000 : LpTerminalCertifiedPinned "195227493249_t0000" :=
  ⟨Kepler.LP.M05.T195227493249t0000.pin⟩

/-- `182251321866_t0000`（easy_4#186）
M-05 pin: payload module `Kepler.LP.M05.T182251321866t0000` (packed .dat bound certificate). -/
theorem lpT182251321866t0000 : LpTerminalCertifiedPinned "182251321866_t0000" :=
  ⟨Kepler.LP.M05.T182251321866t0000.pin⟩

/-- `52797859147_t0000`（easy_4#187）
M-05 pin: payload module `Kepler.LP.M05.T52797859147t0000` (packed .dat bound certificate). -/
theorem lpT52797859147t0000 : LpTerminalCertifiedPinned "52797859147_t0000" :=
  ⟨Kepler.LP.M05.T52797859147t0000.pin⟩

/-- `81855410172_t0000`（easy_4#188）
M-05 pin: payload module `Kepler.LP.M05.T81855410172t0000` (packed .dat bound certificate). -/
theorem lpT81855410172t0000 : LpTerminalCertifiedPinned "81855410172_t0000" :=
  ⟨Kepler.LP.M05.T81855410172t0000.pin⟩

/-- `144887941276_t0000`（easy_4#190）
M-05 pin: payload module `Kepler.LP.M05.T144887941276t0000` (packed .dat bound certificate). -/
theorem lpT144887941276t0000 : LpTerminalCertifiedPinned "144887941276_t0000" :=
  ⟨Kepler.LP.M05.T144887941276t0000.pin⟩

/-- `148615415122_t0000`（easy_4#191）
M-05 pin: payload module `Kepler.LP.M05.T148615415122t0000` (packed .dat bound certificate). -/
theorem lpT148615415122t0000 : LpTerminalCertifiedPinned "148615415122_t0000" :=
  ⟨Kepler.LP.M05.T148615415122t0000.pin⟩

/-- `84013008821_t0000`（easy_4#192）
M-05 pin: payload module `Kepler.LP.M05.T84013008821t0000` (packed .dat bound certificate). -/
theorem lpT84013008821t0000 : LpTerminalCertifiedPinned "84013008821_t0000" :=
  ⟨Kepler.LP.M05.T84013008821t0000.pin⟩

/-- `44152659093_t0000`（easy_4#193）
M-05 pin: payload module `Kepler.LP.M05.T44152659093t0000` (packed .dat bound certificate). -/
theorem lpT44152659093t0000 : LpTerminalCertifiedPinned "44152659093_t0000" :=
  ⟨Kepler.LP.M05.T44152659093t0000.pin⟩

/-- `204947756708_t0000`（easy_4#194）
M-05 pin: payload module `Kepler.LP.M05.T204947756708t0000` (packed .dat bound certificate). -/
theorem lpT204947756708t0000 : LpTerminalCertifiedPinned "204947756708_t0000" :=
  ⟨Kepler.LP.M05.T204947756708t0000.pin⟩

/-- `147386123061_t0000`（easy_4#195）
M-05 pin: payload module `Kepler.LP.M05.T147386123061t0000` (packed .dat bound certificate). -/
theorem lpT147386123061t0000 : LpTerminalCertifiedPinned "147386123061_t0000" :=
  ⟨Kepler.LP.M05.T147386123061t0000.pin⟩

/-- `186137593470_t0000`（easy_4#196）
M-05 pin: payload module `Kepler.LP.M05.T186137593470t0000` (packed .dat bound certificate). -/
theorem lpT186137593470t0000 : LpTerminalCertifiedPinned "186137593470_t0000" :=
  ⟨Kepler.LP.M05.T186137593470t0000.pin⟩

/-- `58739852064_t0000`（easy_4#197）
M-05 pin: payload module `Kepler.LP.M05.T58739852064t0000` (packed .dat bound certificate). -/
theorem lpT58739852064t0000 : LpTerminalCertifiedPinned "58739852064_t0000" :=
  ⟨Kepler.LP.M05.T58739852064t0000.pin⟩

/-- `42401475955_t0000`（easy_4#198）
M-05 pin: payload module `Kepler.LP.M05.T42401475955t0000` (packed .dat bound certificate). -/
theorem lpT42401475955t0000 : LpTerminalCertifiedPinned "42401475955_t0000" :=
  ⟨Kepler.LP.M05.T42401475955t0000.pin⟩

/-- `237394112286_t0000`（easy_4#199）
M-05 pin: payload module `Kepler.LP.M05.T237394112286t0000` (packed .dat bound certificate). -/
theorem lpT237394112286t0000 : LpTerminalCertifiedPinned "237394112286_t0000" :=
  ⟨Kepler.LP.M05.T237394112286t0000.pin⟩

/-- `83938783190_t0000`（easy_4#200）
M-05 pin: payload module `Kepler.LP.M05.T83938783190t0000` (packed .dat bound certificate). -/
theorem lpT83938783190t0000 : LpTerminalCertifiedPinned "83938783190_t0000" :=
  ⟨Kepler.LP.M05.T83938783190t0000.pin⟩

/-- `7090095295_t0000`（easy_4#201）
M-05 pin: payload module `Kepler.LP.M05.T7090095295t0000` (packed .dat bound certificate). -/
theorem lpT7090095295t0000 : LpTerminalCertifiedPinned "7090095295_t0000" :=
  ⟨Kepler.LP.M05.T7090095295t0000.pin⟩

/-- `75108794974_t0000`（easy_4#202）
M-05 pin: payload module `Kepler.LP.M05.T75108794974t0000` (packed .dat bound certificate). -/
theorem lpT75108794974t0000 : LpTerminalCertifiedPinned "75108794974_t0000" :=
  ⟨Kepler.LP.M05.T75108794974t0000.pin⟩

/-- `54233195564_t0000`（easy_4#203）
M-05 pin: payload module `Kepler.LP.M05.T54233195564t0000` (packed .dat bound certificate). -/
theorem lpT54233195564t0000 : LpTerminalCertifiedPinned "54233195564_t0000" :=
  ⟨Kepler.LP.M05.T54233195564t0000.pin⟩

/-- `213500730186_t0000`（easy_4#204）
M-05 pin: payload module `Kepler.LP.M05.T213500730186t0000` (packed .dat bound certificate). -/
theorem lpT213500730186t0000 : LpTerminalCertifiedPinned "213500730186_t0000" :=
  ⟨Kepler.LP.M05.T213500730186t0000.pin⟩

/-- `22745926921_t0000`（easy_4#205）
M-05 pin: payload module `Kepler.LP.M05.T22745926921t0000` (packed .dat bound certificate). -/
theorem lpT22745926921t0000 : LpTerminalCertifiedPinned "22745926921_t0000" :=
  ⟨Kepler.LP.M05.T22745926921t0000.pin⟩

/-- `159216165348_t0000`（easy_4#206）
M-05 pin: payload module `Kepler.LP.M05.T159216165348t0000` (packed .dat bound certificate). -/
theorem lpT159216165348t0000 : LpTerminalCertifiedPinned "159216165348_t0000" :=
  ⟨Kepler.LP.M05.T159216165348t0000.pin⟩

/-- `131955891462_t0000`（easy_4#207）
M-05 pin: payload module `Kepler.LP.M05.T131955891462t0000` (packed .dat bound certificate). -/
theorem lpT131955891462t0000 : LpTerminalCertifiedPinned "131955891462_t0000" :=
  ⟨Kepler.LP.M05.T131955891462t0000.pin⟩

/-- `33312461815_t0000`（easy_4#208）
M-05 pin: payload module `Kepler.LP.M05.T33312461815t0000` (packed .dat bound certificate). -/
theorem lpT33312461815t0000 : LpTerminalCertifiedPinned "33312461815_t0000" :=
  ⟨Kepler.LP.M05.T33312461815t0000.pin⟩

/-- `108970299150_t0000`（easy_4#209）
M-05 pin: payload module `Kepler.LP.M05.T108970299150t0000` (packed .dat bound certificate). -/
theorem lpT108970299150t0000 : LpTerminalCertifiedPinned "108970299150_t0000" :=
  ⟨Kepler.LP.M05.T108970299150t0000.pin⟩

/-- `57397777563_t0000`（easy_4#210）
M-05 pin: payload module `Kepler.LP.M05.T57397777563t0000` (packed .dat bound certificate). -/
theorem lpT57397777563t0000 : LpTerminalCertifiedPinned "57397777563_t0000" :=
  ⟨Kepler.LP.M05.T57397777563t0000.pin⟩

/-- `22477625702_t0000`（easy_4#211）
M-05 pin: payload module `Kepler.LP.M05.T22477625702t0000` (packed .dat bound certificate). -/
theorem lpT22477625702t0000 : LpTerminalCertifiedPinned "22477625702_t0000" :=
  ⟨Kepler.LP.M05.T22477625702t0000.pin⟩

/-- `136363781738_t0000`（easy_4#212）
M-05 pin: payload module `Kepler.LP.M05.T136363781738t0000` (packed .dat bound certificate). -/
theorem lpT136363781738t0000 : LpTerminalCertifiedPinned "136363781738_t0000" :=
  ⟨Kepler.LP.M05.T136363781738t0000.pin⟩

theorem lpAllRoot56Pinned : AllLpTerminalCertifiedPinned lpRootIds56 := by
  intro id hid
  simp only [lpRootIds56, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT197002352300t0000
  rcases hid with rfl | hid
  · exact lpT48022495526t0000
  rcases hid with rfl | hid
  · exact lpT165950391005t0000
  rcases hid with rfl | hid
  · exact lpT129334883367t0000
  rcases hid with rfl | hid
  · exact lpT122350935167t0000
  rcases hid with rfl | hid
  · exact lpT7206792256t0000
  rcases hid with rfl | hid
  · exact lpT103867622887t0000
  rcases hid with rfl | hid
  · exact lpT87857966471t0000
  rcases hid with rfl | hid
  · exact lpT115108211266t0000
  rcases hid with rfl | hid
  · exact lpT185315610494t0000
  rcases hid with rfl | hid
  · exact lpT11729845607t0000
  rcases hid with rfl | hid
  · exact lpT26646358843t0000
  rcases hid with rfl | hid
  · exact lpT71980623145t0000
  rcases hid with rfl | hid
  · exact lpT133482213294t0000
  rcases hid with rfl | hid
  · exact lpT128216003340t0000
  rcases hid with rfl | hid
  · exact lpT90600800732t0000
  rcases hid with rfl | hid
  · exact lpT132627100649t0000
  rcases hid with rfl | hid
  · exact lpT217965743242t0000
  rcases hid with rfl | hid
  · exact lpT98082103462t0000
  rcases hid with rfl | hid
  · exact lpT40424465929t0000
  rcases hid with rfl | hid
  · exact lpT152274542476t0000
  rcases hid with rfl | hid
  · exact lpT228163409446t0000
  rcases hid with rfl | hid
  · exact lpT190824869468t0000
  rcases hid with rfl | hid
  · exact lpT57159788880t0000
  rcases hid with rfl | hid
  · exact lpT73533490788t0000
  rcases hid with rfl | hid
  · exact lpT141998900531t0000
  rcases hid with rfl | hid
  · exact lpT109973532970t0000
  rcases hid with rfl | hid
  · exact lpT119025920360t0000
  rcases hid with rfl | hid
  · exact lpT135835430676t0000
  rcases hid with rfl | hid
  · exact lpT63944660805t0000
  rcases hid with rfl | hid
  · exact lpT228226771968t0000
  rcases hid with rfl | hid
  · exact lpT177518359919t0000
  rcases hid with rfl | hid
  · exact lpT113345385756t0000
  rcases hid with rfl | hid
  · exact lpT63375862979t0000
  rcases hid with rfl | hid
  · exact lpT158473424820t0000
  rcases hid with rfl | hid
  · exact lpT6583957297t0000
  rcases hid with rfl | hid
  · exact lpT57618929333t0000
  rcases hid with rfl | hid
  · exact lpT128465802526t0000
  rcases hid with rfl | hid
  · exact lpT26887791907t0000
  rcases hid with rfl | hid
  · exact lpT78453128028t0000
  rcases hid with rfl | hid
  · exact lpT245062455816t0000
  rcases hid with rfl | hid
  · exact lpT208451023440t0000
  rcases hid with rfl | hid
  · exact lpT226842548411t0000
  rcases hid with rfl | hid
  · exact lpT54703095897t0000
  rcases hid with rfl | hid
  · exact lpT199566572117t0000
  rcases hid with rfl | hid
  · exact lpT247786493700t0000
  rcases hid with rfl | hid
  · exact lpT16439486646t0000
  rcases hid with rfl | hid
  · exact lpT238394579279t0000
  rcases hid with rfl | hid
  · exact lpT35271102857t0000
  rcases hid with rfl | hid
  · exact lpT5377879006t0000
  rcases hid with rfl | hid
  · exact lpT157414176684t0000
  rcases hid with rfl | hid
  · exact lpT102117693982t0000
  rcases hid with rfl | hid
  · exact lpT152322392922t0000
  rcases hid with rfl | hid
  · exact lpT30843973834t0000
  rcases hid with rfl | hid
  · exact lpT43042803801t0000
  rcases hid with rfl | hid
  · exact lpT29351946380t0000
  rcases hid with rfl | hid
  · exact lpT157916242331t0000
  rcases hid with rfl | hid
  · exact lpT175933814829t0000
  rcases hid with rfl | hid
  · exact lpT132141241998t0000
  rcases hid with rfl | hid
  · exact lpT178881752943t0000
  rcases hid with rfl | hid
  · exact lpT14808516590t0000
  rcases hid with rfl | hid
  · exact lpT75307488921t0000
  rcases hid with rfl | hid
  · exact lpT79941272418t0000
  rcases hid with rfl | hid
  · exact lpT152379847819t0000
  rcases hid with rfl | hid
  · exact lpT147664854288t0000
  rcases hid with rfl | hid
  · exact lpT103989955746t0000
  rcases hid with rfl | hid
  · exact lpT201344469320t0000
  rcases hid with rfl | hid
  · exact lpT8600372486t0000
  rcases hid with rfl | hid
  · exact lpT58088219768t0000
  rcases hid with rfl | hid
  · exact lpT142919365038t0000
  rcases hid with rfl | hid
  · exact lpT65926710956t0000
  rcases hid with rfl | hid
  · exact lpT74224813266t0000
  rcases hid with rfl | hid
  · exact lpT108812206841t0000
  rcases hid with rfl | hid
  · exact lpT179955231537t0000
  rcases hid with rfl | hid
  · exact lpT246231646423t0000
  rcases hid with rfl | hid
  · exact lpT31872507653t0000
  rcases hid with rfl | hid
  · exact lpT33176165737t0000
  rcases hid with rfl | hid
  · exact lpT79312739214t0000
  rcases hid with rfl | hid
  · exact lpT45190426429t0000
  rcases hid with rfl | hid
  · exact lpT207304968747t0000
  rcases hid with rfl | hid
  · exact lpT89763068670t0000
  rcases hid with rfl | hid
  · exact lpT82979575172t0000
  rcases hid with rfl | hid
  · exact lpT157518848981t0000
  rcases hid with rfl | hid
  · exact lpT176406786321t0000
  rcases hid with rfl | hid
  · exact lpT68088521320t0000
  rcases hid with rfl | hid
  · exact lpT43201914796t0000
  rcases hid with rfl | hid
  · exact lpT203849422601t0000
  rcases hid with rfl | hid
  · exact lpT151423621165t0000
  rcases hid with rfl | hid
  · exact lpT79547385915t0000
  rcases hid with rfl | hid
  · exact lpT106721352852t0000
  rcases hid with rfl | hid
  · exact lpT45769473775t0000
  rcases hid with rfl | hid
  · exact lpT115246550704t0000
  rcases hid with rfl | hid
  · exact lpT24509147906t0000
  rcases hid with rfl | hid
  · exact lpT52727644508t0000
  rcases hid with rfl | hid
  · exact lpT85282781399t0000
  rcases hid with rfl | hid
  · exact lpT141927182986t0000
  rcases hid with rfl | hid
  · exact lpT51418469582t0000
  rcases hid with rfl | hid
  · exact lpT218467331296t0000
  rcases hid with rfl | hid
  · exact lpT105844038257t0000
  rcases hid with rfl | hid
  · exact lpT184076197202t0000
  rcases hid with rfl | hid
  · exact lpT179746417116t0000
  rcases hid with rfl | hid
  · exact lpT101867531387t0000
  rcases hid with rfl | hid
  · exact lpT10270649325t0000
  rcases hid with rfl | hid
  · exact lpT109304668824t0000
  rcases hid with rfl | hid
  · exact lpT96282907010t0000
  rcases hid with rfl | hid
  · exact lpT215108626263t0000
  rcases hid with rfl | hid
  · exact lpT44642570323t0000
  rcases hid with rfl | hid
  · exact lpT130427269225t0000
  rcases hid with rfl | hid
  · exact lpT240097844367t0000
  rcases hid with rfl | hid
  · exact lpT193018844334t0000
  rcases hid with rfl | hid
  · exact lpT86955794787t0000
  rcases hid with rfl | hid
  · exact lpT26303435640t0000
  rcases hid with rfl | hid
  · exact lpT96582151828t0000
  rcases hid with rfl | hid
  · exact lpT171973096190t0000
  rcases hid with rfl | hid
  · exact lpT174608551545t0000
  rcases hid with rfl | hid
  · exact lpT90254120165t0000
  rcases hid with rfl | hid
  · exact lpT46419616832t0000
  rcases hid with rfl | hid
  · exact lpT248692214935t0000
  rcases hid with rfl | hid
  · exact lpT201504201576t0000
  rcases hid with rfl | hid
  · exact lpT18978174206t0000
  rcases hid with rfl | hid
  · exact lpT167871426763t0000
  rcases hid with rfl | hid
  · exact lpT76672737970t0000
  rcases hid with rfl | hid
  · exact lpT99586389552t0000
  rcases hid with rfl | hid
  · exact lpT46490158478t0000
  rcases hid with rfl | hid
  · exact lpT73480493159t0000
  rcases hid with rfl | hid
  · exact lpT13481190504t0000
  rcases hid with rfl | hid
  · exact lpT64284301881t0000
  rcases hid with rfl | hid
  · exact lpT187401570385t0000
  rcases hid with rfl | hid
  · exact lpT109071212332t0000
  rcases hid with rfl | hid
  · exact lpT122259059449t0000
  rcases hid with rfl | hid
  · exact lpT98903313790t0000
  rcases hid with rfl | hid
  · exact lpT149249999383t0000
  rcases hid with rfl | hid
  · exact lpT77700406181t0000
  rcases hid with rfl | hid
  · exact lpT124037943996t0000
  rcases hid with rfl | hid
  · exact lpT129315497576t0000
  rcases hid with rfl | hid
  · exact lpT249529398151t0000
  rcases hid with rfl | hid
  · exact lpT223645537024t0000
  rcases hid with rfl | hid
  · exact lpT22608320290t0000
  rcases hid with rfl | hid
  · exact lpT247618953274t0000
  rcases hid with rfl | hid
  · exact lpT226297200787t0000
  rcases hid with rfl | hid
  · exact lpT231010673280t0000
  rcases hid with rfl | hid
  · exact lpT210681991620t0000
  rcases hid with rfl | hid
  · exact lpT233616589472t0000
  rcases hid with rfl | hid
  · exact lpT129860468662t0000
  rcases hid with rfl | hid
  · exact lpT142704305748t0000
  rcases hid with rfl | hid
  · exact lpT71102762567t0000
  rcases hid with rfl | hid
  · exact lpT165985516105t0000
  rcases hid with rfl | hid
  · exact lpT34170104095t0000
  rcases hid with rfl | hid
  · exact lpT77392069008t0000
  rcases hid with rfl | hid
  · exact lpT26719571025t0000
  rcases hid with rfl | hid
  · exact lpT205705453721t0000
  rcases hid with rfl | hid
  · exact lpT158586958872t0000
  rcases hid with rfl | hid
  · exact lpT115015736628t0000
  rcases hid with rfl | hid
  · exact lpT117274862159t0000
  rcases hid with rfl | hid
  · exact lpT41239757148t0000
  rcases hid with rfl | hid
  · exact lpT90922668365t0000
  rcases hid with rfl | hid
  · exact lpT167738125657t0000
  rcases hid with rfl | hid
  · exact lpT93796106457t0000
  rcases hid with rfl | hid
  · exact lpT95912369990t0000
  rcases hid with rfl | hid
  · exact lpT87554563843t0000
  rcases hid with rfl | hid
  · exact lpT100860195575t0000
  rcases hid with rfl | hid
  · exact lpT28859834093t0000
  rcases hid with rfl | hid
  · exact lpT119727895584t0000
  rcases hid with rfl | hid
  · exact lpT232286225164t0000
  rcases hid with rfl | hid
  · exact lpT226460391904t0000
  rcases hid with rfl | hid
  · exact lpT191087933568t0000
  rcases hid with rfl | hid
  · exact lpT114714402117t0000
  rcases hid with rfl | hid
  · exact lpT140655043833t0000
  rcases hid with rfl | hid
  · exact lpT235474258999t0000
  rcases hid with rfl | hid
  · exact lpT29257794763t0000
  rcases hid with rfl | hid
  · exact lpT208531258558t0000
  rcases hid with rfl | hid
  · exact lpT53439847154t0000
  rcases hid with rfl | hid
  · exact lpT166902730363t0000
  rcases hid with rfl | hid
  · exact lpT103746272220t0000
  rcases hid with rfl | hid
  · exact lpT160402791159t0000
  rcases hid with rfl | hid
  · exact lpT11687422430t0000
  rcases hid with rfl | hid
  · exact lpT136538529590t0000
  rcases hid with rfl | hid
  · exact lpT131559388320t0000
  rcases hid with rfl | hid
  · exact lpT85510684732t0000
  rcases hid with rfl | hid
  · exact lpT18680495585t0000
  rcases hid with rfl | hid
  · exact lpT119398543130t0000
  rcases hid with rfl | hid
  · exact lpT91841948048t0000
  rcases hid with rfl | hid
  · exact lpT89800046903t0000
  rcases hid with rfl | hid
  · exact lpT42645377725t0000
  rcases hid with rfl | hid
  · exact lpT177842444466t0000
  rcases hid with rfl | hid
  · exact lpT40905150330t0000
  rcases hid with rfl | hid
  · exact lpT218499646725t0000
  rcases hid with rfl | hid
  · exact lpT44051484354t0000
  rcases hid with rfl | hid
  · exact lpT231897602304t0000
  rcases hid with rfl | hid
  · exact lpT160894626724t0000
  rcases hid with rfl | hid
  · exact lpT96930432462t0000
  rcases hid with rfl | hid
  · exact lpT153957148318t0000
  rcases hid with rfl | hid
  · exact lpT76830379688t0000
  rcases hid with rfl | hid
  · exact lpT238314714883t0000
  rcases hid with rfl | hid
  · exact lpT4720916773t0000
  rcases hid with rfl | hid
  · exact lpT120178670509t0000
  rcases hid with rfl | hid
  · exact lpT5714659007t0000
  rcases hid with rfl | hid
  · exact lpT81641764823t0000
  rcases hid with rfl | hid
  · exact lpT79028582888t0000
  rcases hid with rfl | hid
  · exact lpT77346268780t0000
  rcases hid with rfl | hid
  · exact lpT188283948831t0000
  rcases hid with rfl | hid
  · exact lpT81954298974t0000
  rcases hid with rfl | hid
  · exact lpT197811725710t0000
  rcases hid with rfl | hid
  · exact lpT124331096465t0000
  rcases hid with rfl | hid
  · exact lpT180042911430t0000
  rcases hid with rfl | hid
  · exact lpT217952122175t0000
  rcases hid with rfl | hid
  · exact lpT201884040052t0000
  rcases hid with rfl | hid
  · exact lpT243240968941t0000
  rcases hid with rfl | hid
  · exact lpT41988396432t0000
  rcases hid with rfl | hid
  · exact lpT117228993152t0000
  rcases hid with rfl | hid
  · exact lpT197462144826t0000
  rcases hid with rfl | hid
  · exact lpT90226133366t0000
  rcases hid with rfl | hid
  · exact lpT156078142008t0000
  rcases hid with rfl | hid
  · exact lpT13466215932t0000
  rcases hid with rfl | hid
  · exact lpT43955317256t0000
  rcases hid with rfl | hid
  · exact lpT163172582872t0000
  rcases hid with rfl | hid
  · exact lpT57765774639t0000
  rcases hid with rfl | hid
  · exact lpT95075705989t0000
  rcases hid with rfl | hid
  · exact lpT200464861844t0000
  rcases hid with rfl | hid
  · exact lpT171747218404t0000
  rcases hid with rfl | hid
  · exact lpT129328994339t0000
  rcases hid with rfl | hid
  · exact lpT120311974603t0000
  rcases hid with rfl | hid
  · exact lpT111238875477t0000
  rcases hid with rfl | hid
  · exact lpT195227493249t0000
  rcases hid with rfl | hid
  · exact lpT182251321866t0000
  rcases hid with rfl | hid
  · exact lpT52797859147t0000
  rcases hid with rfl | hid
  · exact lpT81855410172t0000
  rcases hid with rfl | hid
  · exact lpT144887941276t0000
  rcases hid with rfl | hid
  · exact lpT148615415122t0000
  rcases hid with rfl | hid
  · exact lpT84013008821t0000
  rcases hid with rfl | hid
  · exact lpT44152659093t0000
  rcases hid with rfl | hid
  · exact lpT204947756708t0000
  rcases hid with rfl | hid
  · exact lpT147386123061t0000
  rcases hid with rfl | hid
  · exact lpT186137593470t0000
  rcases hid with rfl | hid
  · exact lpT58739852064t0000
  rcases hid with rfl | hid
  · exact lpT42401475955t0000
  rcases hid with rfl | hid
  · exact lpT237394112286t0000
  rcases hid with rfl | hid
  · exact lpT83938783190t0000
  rcases hid with rfl | hid
  · exact lpT7090095295t0000
  rcases hid with rfl | hid
  · exact lpT75108794974t0000
  rcases hid with rfl | hid
  · exact lpT54233195564t0000
  rcases hid with rfl | hid
  · exact lpT213500730186t0000
  rcases hid with rfl | hid
  · exact lpT22745926921t0000
  rcases hid with rfl | hid
  · exact lpT159216165348t0000
  rcases hid with rfl | hid
  · exact lpT131955891462t0000
  rcases hid with rfl | hid
  · exact lpT33312461815t0000
  rcases hid with rfl | hid
  · exact lpT108970299150t0000
  rcases hid with rfl | hid
  · exact lpT57397777563t0000
  rcases hid with rfl | hid
  · exact lpT22477625702t0000
  rcases hid with rfl | hnil
  · exact lpT136363781738t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot56 : AllLpTerminalCertified lpRootIds56 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot56Pinned

end Kepler.Text.LP
