/-
  Kepler/Text/LP/LPLeafRoot03 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T196411068160t0000
import Kepler.LP.M05.T123954149437t0000
import Kepler.LP.M05.T15950966645t0000
import Kepler.LP.M05.T101360394776t0000
import Kepler.LP.M05.T75127208532t0000
import Kepler.LP.M05.T86627272414t0000
import Kepler.LP.M05.T46551476582t0000
import Kepler.LP.M05.T55896504335t0000
import Kepler.LP.M05.T100056720306t0000
import Kepler.LP.M05.T113832267049t0000
import Kepler.LP.M05.T40615100190t0000
import Kepler.LP.M05.T192625249390t0000
import Kepler.LP.M05.T180849906794t0000
import Kepler.LP.M05.T92784905865t0000
import Kepler.LP.M05.T154130295279t0000
import Kepler.LP.M05.T127591867358t0000
import Kepler.LP.M05.T249384941274t0000
import Kepler.LP.M05.T82227999596t0000
import Kepler.LP.M05.T224511102612t0000
import Kepler.LP.M05.T50734237156t0000
import Kepler.LP.M05.T168537220073t0000
import Kepler.LP.M05.T132563227136t0000
import Kepler.LP.M05.T103368826840t0000
import Kepler.LP.M05.T200338462068t0000
import Kepler.LP.M05.T47942912178t0000
import Kepler.LP.M05.T19764049881t0000
import Kepler.LP.M05.T20356780238t0000
import Kepler.LP.M05.T78438010790t0000
import Kepler.LP.M05.T104766508427t0000
import Kepler.LP.M05.T146720766686t0000
import Kepler.LP.M05.T143172855542t0000
import Kepler.LP.M05.T174642091881t0000
import Kepler.LP.M05.T155720303463t0000
import Kepler.LP.M05.T48522515762t0000
import Kepler.LP.M05.T179804900455t0000
import Kepler.LP.M05.T44702694445t0000
import Kepler.LP.M05.T122741248508t0000
import Kepler.LP.M05.T198129759490t0000
import Kepler.LP.M05.T59148923324t0000
import Kepler.LP.M05.T215560746320t0000
import Kepler.LP.M05.T66361061008t0000
import Kepler.LP.M05.T193854712403t0000
import Kepler.LP.M05.T226841345612t0000
import Kepler.LP.M05.T2766383037t0000
import Kepler.LP.M05.T161533647038t0000
import Kepler.LP.M05.T174966033909t0000
import Kepler.LP.M05.T145655423940t0000
import Kepler.LP.M05.T142524144031t0000
import Kepler.LP.M05.T129572627574t0000
import Kepler.LP.M05.T154819499538t0000
import Kepler.LP.M05.T10718607602t0000
import Kepler.LP.M05.T240878002400t0000
import Kepler.LP.M05.T183022091855t0000
import Kepler.LP.M05.T193918821210t0000
import Kepler.LP.M05.T72162776352t0000
import Kepler.LP.M05.T58822108876t0000
import Kepler.LP.M05.T71550359570t0000
import Kepler.LP.M05.T239605366586t0000
import Kepler.LP.M05.T225570469989t0000
import Kepler.LP.M05.T238745453336t0000
import Kepler.LP.M05.T209951535292t0000
import Kepler.LP.M05.T139216364415t0000
import Kepler.LP.M05.T193272175854t0000
import Kepler.LP.M05.T4814303831t0000
import Kepler.LP.M05.T213122977723t0000
import Kepler.LP.M05.T236683922493t0000
import Kepler.LP.M05.T19141390278t0000
import Kepler.LP.M05.T46874534702t0000
import Kepler.LP.M05.T87220426875t0000
import Kepler.LP.M05.T105656644538t0000
import Kepler.LP.M05.T240680200458t0000
import Kepler.LP.M05.T156116652342t0000
import Kepler.LP.M05.T87690903078t0000
import Kepler.LP.M05.T16490310801t0000
import Kepler.LP.M05.T161264151802t0000
import Kepler.LP.M05.T62852093427t0000
import Kepler.LP.M05.T70493997363t0000
import Kepler.LP.M05.T145508101267t0000
import Kepler.LP.M05.T65519592859t0000
import Kepler.LP.M05.T26301946136t0000
import Kepler.LP.M05.T87281119227t0000
import Kepler.LP.M05.T123814490735t0000
import Kepler.LP.M05.T243108518168t0000
import Kepler.LP.M05.T117299961216t0000
import Kepler.LP.M05.T174405442311t0000
import Kepler.LP.M05.T167026639182t0000
import Kepler.LP.M05.T139863776494t0000
import Kepler.LP.M05.T188142756794t0000
import Kepler.LP.M05.T111864968608t0000
import Kepler.LP.M05.T7990192328t0000
import Kepler.LP.M05.T7613052114t0000
import Kepler.LP.M05.T52177292595t0000
import Kepler.LP.M05.T37473722162t0000
import Kepler.LP.M05.T104635113319t0000
import Kepler.LP.M05.T182146647189t0000
import Kepler.LP.M05.T174823504422t0000
import Kepler.LP.M05.T110055883461t0000
import Kepler.LP.M05.T207032670067t0000
import Kepler.LP.M05.T10357579972t0000
import Kepler.LP.M05.T70927482919t0000
import Kepler.LP.M05.T116315629577t0000
import Kepler.LP.M05.T142961289591t0000
import Kepler.LP.M05.T208240987573t0000
import Kepler.LP.M05.T74783079532t0000
import Kepler.LP.M05.T183391857400t0000
import Kepler.LP.M05.T215409294429t0000
import Kepler.LP.M05.T215356797887t0000
import Kepler.LP.M05.T230832241243t0000
import Kepler.LP.M05.T200697116294t0000
import Kepler.LP.M05.T93613901750t0000
import Kepler.LP.M05.T117725066566t0000
import Kepler.LP.M05.T89799048046t0000
import Kepler.LP.M05.T48458140849t0000
import Kepler.LP.M05.T118064634009t0000
import Kepler.LP.M05.T56097557637t0000
import Kepler.LP.M05.T157917671640t0000
import Kepler.LP.M05.T169566759115t0000
import Kepler.LP.M05.T25668938960t0000
import Kepler.LP.M05.T183062243232t0000
import Kepler.LP.M05.T236222905358t0000
import Kepler.LP.M05.T103941854697t0000
import Kepler.LP.M05.T150331165888t0000
import Kepler.LP.M05.T98447970133t0000
import Kepler.LP.M05.T154358761726t0000
import Kepler.LP.M05.T76364175611t0000
import Kepler.LP.M05.T146171270036t0000
import Kepler.LP.M05.T11264400667t0000
import Kepler.LP.M05.T52472884785t0000
import Kepler.LP.M05.T154318367043t0000
import Kepler.LP.M05.T142817606845t0000
import Kepler.LP.M05.T210651057033t0000
import Kepler.LP.M05.T92112735777t0000
import Kepler.LP.M05.T204488290379t0000
import Kepler.LP.M05.T107212521923t0000
import Kepler.LP.M05.T10808510426t0000
import Kepler.LP.M05.T61820654268t0000
import Kepler.LP.M05.T165238168542t0000
import Kepler.LP.M05.T184731501812t0000
import Kepler.LP.M05.T54331884218t0000
import Kepler.LP.M05.T41363092169t0000
import Kepler.LP.M05.T138786534440t0000
import Kepler.LP.M05.T196049399557t0000
import Kepler.LP.M05.T42891795946t0000
import Kepler.LP.M05.T73000540703t0000
import Kepler.LP.M05.T6719632361t0000
import Kepler.LP.M05.T59082699380t0000
import Kepler.LP.M05.T180999740795t0000
import Kepler.LP.M05.T188625258812t0000
import Kepler.LP.M05.T172134572726t0000
import Kepler.LP.M05.T104986089309t0000
import Kepler.LP.M05.T190141779870t0000
import Kepler.LP.M05.T9693128832t0000
import Kepler.LP.M05.T229869104818t0000
import Kepler.LP.M05.T43143554406t0000
import Kepler.LP.M05.T85410202705t0000
import Kepler.LP.M05.T236194323690t0000
import Kepler.LP.M05.T186135835997t0000
import Kepler.LP.M05.T187725213756t0000
import Kepler.LP.M05.T79804216736t0000
import Kepler.LP.M05.T191210303527t0000
import Kepler.LP.M05.T183465381629t0000
import Kepler.LP.M05.T154149969387t0000
import Kepler.LP.M05.T7508969593t0000
import Kepler.LP.M05.T56104516980t0000
import Kepler.LP.M05.T164466538192t0000
import Kepler.LP.M05.T94453496257t0000
import Kepler.LP.M05.T126477277445t0000
import Kepler.LP.M05.T41667686865t0000
import Kepler.LP.M05.T109641018125t0000
import Kepler.LP.M05.T250364333460t0000
import Kepler.LP.M05.T143007207815t0000
import Kepler.LP.M05.T9265638565t0000
import Kepler.LP.M05.T113321801941t0000
import Kepler.LP.M05.T23168229843t0000
import Kepler.LP.M05.T168121763647t0000
import Kepler.LP.M05.T187110270550t0000
import Kepler.LP.M05.T138899821567t0000
import Kepler.LP.M05.T202900387695t0000
import Kepler.LP.M05.T48948868310t0000
import Kepler.LP.M05.T206379719373t0000
import Kepler.LP.M05.T28209254246t0000
import Kepler.LP.M05.T189385388085t0000
import Kepler.LP.M05.T44731207538t0000
import Kepler.LP.M05.T20447773559t0000
import Kepler.LP.M05.T174803976149t0000
import Kepler.LP.M05.T190271446927t0000
import Kepler.LP.M05.T44127777698t0000
import Kepler.LP.M05.T78990408893t0000
import Kepler.LP.M05.T85383604470t0000
import Kepler.LP.M05.T196477491308t0000
import Kepler.LP.M05.T217777020498t0000
import Kepler.LP.M05.T236860831942t0000
import Kepler.LP.M05.T179591422068t0000
import Kepler.LP.M05.T117004796014t0000
import Kepler.LP.M05.T160744524798t0000
import Kepler.LP.M05.T35823726101t0000
import Kepler.LP.M05.T142793184012t0000
import Kepler.LP.M05.T141089549855t0000
import Kepler.LP.M05.T222532653075t0000
import Kepler.LP.M05.T244131968422t0000
import Kepler.LP.M05.T133796006864t0000
import Kepler.LP.M05.T35751198667t0000
import Kepler.LP.M05.T99903158400t0000
import Kepler.LP.M05.T154888514074t0000
import Kepler.LP.M05.T73089486088t0000
import Kepler.LP.M05.T17684448090t0000
import Kepler.LP.M05.T2296533682t0000
import Kepler.LP.M05.T228563060691t0000
import Kepler.LP.M05.T237413952832t0000
import Kepler.LP.M05.T730691043t0000
import Kepler.LP.M05.T226251807965t0000
import Kepler.LP.M05.T62105683801t0000
import Kepler.LP.M05.T31717668129t0000
import Kepler.LP.M05.T100310061750t0000
import Kepler.LP.M05.T57773828288t0000
import Kepler.LP.M05.T99869838879t0000
import Kepler.LP.M05.T118388061000t0000
import Kepler.LP.M05.T160219691573t0000
import Kepler.LP.M05.T34742498145t0000
import Kepler.LP.M05.T18997566649t0000
import Kepler.LP.M05.T228138338402t0000
import Kepler.LP.M05.T106410367427t0000
import Kepler.LP.M05.T59170293018t0000
import Kepler.LP.M05.T53012616686t0000
import Kepler.LP.M05.T157325129079t0000
import Kepler.LP.M05.T51100667423t0000
import Kepler.LP.M05.T216855924793t0000
import Kepler.LP.M05.T30995481305t0000
import Kepler.LP.M05.T45780700177t0000
import Kepler.LP.M05.T216873556685t0000
import Kepler.LP.M05.T143598287215t0000
import Kepler.LP.M05.T204000254578t0000
import Kepler.LP.M05.T2547696654t0000
import Kepler.LP.M05.T83081568491t0000
import Kepler.LP.M05.T19974765462t0000
import Kepler.LP.M05.T150973063637t0000
import Kepler.LP.M05.T237816053030t0000
import Kepler.LP.M05.T123732838585t0000
import Kepler.LP.M05.T187122408694t0000
import Kepler.LP.M05.T137360852613t0000
import Kepler.LP.M05.T96158125038t0000
import Kepler.LP.M05.T140565321596t0000
import Kepler.LP.M05.T22572684674t0000
import Kepler.LP.M05.T112760912518t0000
import Kepler.LP.M05.T99576378697t0000
import Kepler.LP.M05.T115299065496t0000
import Kepler.LP.M05.T75145813643t0000
import Kepler.LP.M05.T120210685414t0000
import Kepler.LP.M05.T223658248514t0000
import Kepler.LP.M05.T222520514666t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `196411068160_t0000`（easy_10#386）
M-05 pin: payload module `Kepler.LP.M05.T196411068160t0000` (packed .dat bound certificate). -/
theorem lpT196411068160t0000 : LpTerminalCertifiedPinned "196411068160_t0000" :=
  ⟨Kepler.LP.M05.T196411068160t0000.pin⟩

/-- `123954149437_t0000`（easy_10#387）
M-05 pin: payload module `Kepler.LP.M05.T123954149437t0000` (packed .dat bound certificate). -/
theorem lpT123954149437t0000 : LpTerminalCertifiedPinned "123954149437_t0000" :=
  ⟨Kepler.LP.M05.T123954149437t0000.pin⟩

/-- `15950966645_t0000`（easy_10#388）
M-05 pin: payload module `Kepler.LP.M05.T15950966645t0000` (packed .dat bound certificate). -/
theorem lpT15950966645t0000 : LpTerminalCertifiedPinned "15950966645_t0000" :=
  ⟨Kepler.LP.M05.T15950966645t0000.pin⟩

/-- `101360394776_t0000`（easy_10#389）
M-05 pin: payload module `Kepler.LP.M05.T101360394776t0000` (packed .dat bound certificate). -/
theorem lpT101360394776t0000 : LpTerminalCertifiedPinned "101360394776_t0000" :=
  ⟨Kepler.LP.M05.T101360394776t0000.pin⟩

/-- `75127208532_t0000`（easy_10#390）
M-05 pin: payload module `Kepler.LP.M05.T75127208532t0000` (packed .dat bound certificate). -/
theorem lpT75127208532t0000 : LpTerminalCertifiedPinned "75127208532_t0000" :=
  ⟨Kepler.LP.M05.T75127208532t0000.pin⟩

/-- `86627272414_t0000`（easy_10#391）
M-05 pin: payload module `Kepler.LP.M05.T86627272414t0000` (packed .dat bound certificate). -/
theorem lpT86627272414t0000 : LpTerminalCertifiedPinned "86627272414_t0000" :=
  ⟨Kepler.LP.M05.T86627272414t0000.pin⟩

/-- `46551476582_t0000`（easy_10#392）
M-05 pin: payload module `Kepler.LP.M05.T46551476582t0000` (packed .dat bound certificate). -/
theorem lpT46551476582t0000 : LpTerminalCertifiedPinned "46551476582_t0000" :=
  ⟨Kepler.LP.M05.T46551476582t0000.pin⟩

/-- `55896504335_t0000`（easy_10#393）
M-05 pin: payload module `Kepler.LP.M05.T55896504335t0000` (packed .dat bound certificate). -/
theorem lpT55896504335t0000 : LpTerminalCertifiedPinned "55896504335_t0000" :=
  ⟨Kepler.LP.M05.T55896504335t0000.pin⟩

/-- `100056720306_t0000`（easy_10#394）
M-05 pin: payload module `Kepler.LP.M05.T100056720306t0000` (packed .dat bound certificate). -/
theorem lpT100056720306t0000 : LpTerminalCertifiedPinned "100056720306_t0000" :=
  ⟨Kepler.LP.M05.T100056720306t0000.pin⟩

/-- `113832267049_t0000`（easy_10#395）
M-05 pin: payload module `Kepler.LP.M05.T113832267049t0000` (packed .dat bound certificate). -/
theorem lpT113832267049t0000 : LpTerminalCertifiedPinned "113832267049_t0000" :=
  ⟨Kepler.LP.M05.T113832267049t0000.pin⟩

/-- `40615100190_t0000`（easy_10#396）
M-05 pin: payload module `Kepler.LP.M05.T40615100190t0000` (packed .dat bound certificate). -/
theorem lpT40615100190t0000 : LpTerminalCertifiedPinned "40615100190_t0000" :=
  ⟨Kepler.LP.M05.T40615100190t0000.pin⟩

/-- `192625249390_t0000`（easy_10#397）
M-05 pin: payload module `Kepler.LP.M05.T192625249390t0000` (packed .dat bound certificate). -/
theorem lpT192625249390t0000 : LpTerminalCertifiedPinned "192625249390_t0000" :=
  ⟨Kepler.LP.M05.T192625249390t0000.pin⟩

/-- `180849906794_t0000`（easy_10#398）
M-05 pin: payload module `Kepler.LP.M05.T180849906794t0000` (packed .dat bound certificate). -/
theorem lpT180849906794t0000 : LpTerminalCertifiedPinned "180849906794_t0000" :=
  ⟨Kepler.LP.M05.T180849906794t0000.pin⟩

/-- `92784905865_t0000`（easy_10#399）
M-05 pin: payload module `Kepler.LP.M05.T92784905865t0000` (packed .dat bound certificate). -/
theorem lpT92784905865t0000 : LpTerminalCertifiedPinned "92784905865_t0000" :=
  ⟨Kepler.LP.M05.T92784905865t0000.pin⟩

/-- `154130295279_t0000`（easy_10#400）
M-05 pin: payload module `Kepler.LP.M05.T154130295279t0000` (packed .dat bound certificate). -/
theorem lpT154130295279t0000 : LpTerminalCertifiedPinned "154130295279_t0000" :=
  ⟨Kepler.LP.M05.T154130295279t0000.pin⟩

/-- `127591867358_t0000`（easy_10#401）
M-05 pin: payload module `Kepler.LP.M05.T127591867358t0000` (packed .dat bound certificate). -/
theorem lpT127591867358t0000 : LpTerminalCertifiedPinned "127591867358_t0000" :=
  ⟨Kepler.LP.M05.T127591867358t0000.pin⟩

/-- `249384941274_t0000`（easy_10#403）
M-05 pin: payload module `Kepler.LP.M05.T249384941274t0000` (packed .dat bound certificate). -/
theorem lpT249384941274t0000 : LpTerminalCertifiedPinned "249384941274_t0000" :=
  ⟨Kepler.LP.M05.T249384941274t0000.pin⟩

/-- `82227999596_t0000`（easy_10#404）
M-05 pin: payload module `Kepler.LP.M05.T82227999596t0000` (packed .dat bound certificate). -/
theorem lpT82227999596t0000 : LpTerminalCertifiedPinned "82227999596_t0000" :=
  ⟨Kepler.LP.M05.T82227999596t0000.pin⟩

/-- `224511102612_t0000`（easy_10#405）
M-05 pin: payload module `Kepler.LP.M05.T224511102612t0000` (packed .dat bound certificate). -/
theorem lpT224511102612t0000 : LpTerminalCertifiedPinned "224511102612_t0000" :=
  ⟨Kepler.LP.M05.T224511102612t0000.pin⟩

/-- `50734237156_t0000`（easy_10#406）
M-05 pin: payload module `Kepler.LP.M05.T50734237156t0000` (packed .dat bound certificate). -/
theorem lpT50734237156t0000 : LpTerminalCertifiedPinned "50734237156_t0000" :=
  ⟨Kepler.LP.M05.T50734237156t0000.pin⟩

/-- `168537220073_t0000`（easy_10#407）
M-05 pin: payload module `Kepler.LP.M05.T168537220073t0000` (packed .dat bound certificate). -/
theorem lpT168537220073t0000 : LpTerminalCertifiedPinned "168537220073_t0000" :=
  ⟨Kepler.LP.M05.T168537220073t0000.pin⟩

/-- `132563227136_t0000`（easy_10#408）
M-05 pin: payload module `Kepler.LP.M05.T132563227136t0000` (packed .dat bound certificate). -/
theorem lpT132563227136t0000 : LpTerminalCertifiedPinned "132563227136_t0000" :=
  ⟨Kepler.LP.M05.T132563227136t0000.pin⟩

/-- `103368826840_t0000`（easy_10#409）
M-05 pin: payload module `Kepler.LP.M05.T103368826840t0000` (packed .dat bound certificate). -/
theorem lpT103368826840t0000 : LpTerminalCertifiedPinned "103368826840_t0000" :=
  ⟨Kepler.LP.M05.T103368826840t0000.pin⟩

/-- `200338462068_t0000`（easy_10#410）
M-05 pin: payload module `Kepler.LP.M05.T200338462068t0000` (packed .dat bound certificate). -/
theorem lpT200338462068t0000 : LpTerminalCertifiedPinned "200338462068_t0000" :=
  ⟨Kepler.LP.M05.T200338462068t0000.pin⟩

/-- `47942912178_t0000`（easy_10#411）
M-05 pin: payload module `Kepler.LP.M05.T47942912178t0000` (packed .dat bound certificate). -/
theorem lpT47942912178t0000 : LpTerminalCertifiedPinned "47942912178_t0000" :=
  ⟨Kepler.LP.M05.T47942912178t0000.pin⟩

/-- `19764049881_t0000`（easy_10#412）
M-05 pin: payload module `Kepler.LP.M05.T19764049881t0000` (packed .dat bound certificate). -/
theorem lpT19764049881t0000 : LpTerminalCertifiedPinned "19764049881_t0000" :=
  ⟨Kepler.LP.M05.T19764049881t0000.pin⟩

/-- `20356780238_t0000`（easy_10#413）
M-05 pin: payload module `Kepler.LP.M05.T20356780238t0000` (packed .dat bound certificate). -/
theorem lpT20356780238t0000 : LpTerminalCertifiedPinned "20356780238_t0000" :=
  ⟨Kepler.LP.M05.T20356780238t0000.pin⟩

/-- `78438010790_t0000`（easy_10#414）
M-05 pin: payload module `Kepler.LP.M05.T78438010790t0000` (packed .dat bound certificate). -/
theorem lpT78438010790t0000 : LpTerminalCertifiedPinned "78438010790_t0000" :=
  ⟨Kepler.LP.M05.T78438010790t0000.pin⟩

/-- `104766508427_t0000`（easy_10#415）
M-05 pin: payload module `Kepler.LP.M05.T104766508427t0000` (packed .dat bound certificate). -/
theorem lpT104766508427t0000 : LpTerminalCertifiedPinned "104766508427_t0000" :=
  ⟨Kepler.LP.M05.T104766508427t0000.pin⟩

/-- `146720766686_t0000`（easy_10#416）
M-05 pin: payload module `Kepler.LP.M05.T146720766686t0000` (packed .dat bound certificate). -/
theorem lpT146720766686t0000 : LpTerminalCertifiedPinned "146720766686_t0000" :=
  ⟨Kepler.LP.M05.T146720766686t0000.pin⟩

/-- `143172855542_t0000`（easy_10#417）
M-05 pin: payload module `Kepler.LP.M05.T143172855542t0000` (packed .dat bound certificate). -/
theorem lpT143172855542t0000 : LpTerminalCertifiedPinned "143172855542_t0000" :=
  ⟨Kepler.LP.M05.T143172855542t0000.pin⟩

/-- `174642091881_t0000`（easy_10#418）
M-05 pin: payload module `Kepler.LP.M05.T174642091881t0000` (packed .dat bound certificate). -/
theorem lpT174642091881t0000 : LpTerminalCertifiedPinned "174642091881_t0000" :=
  ⟨Kepler.LP.M05.T174642091881t0000.pin⟩

/-- `155720303463_t0000`（easy_10#419）
M-05 pin: payload module `Kepler.LP.M05.T155720303463t0000` (packed .dat bound certificate). -/
theorem lpT155720303463t0000 : LpTerminalCertifiedPinned "155720303463_t0000" :=
  ⟨Kepler.LP.M05.T155720303463t0000.pin⟩

/-- `48522515762_t0000`（easy_10#420）
M-05 pin: payload module `Kepler.LP.M05.T48522515762t0000` (packed .dat bound certificate). -/
theorem lpT48522515762t0000 : LpTerminalCertifiedPinned "48522515762_t0000" :=
  ⟨Kepler.LP.M05.T48522515762t0000.pin⟩

/-- `179804900455_t0000`（easy_10#421）
M-05 pin: payload module `Kepler.LP.M05.T179804900455t0000` (packed .dat bound certificate). -/
theorem lpT179804900455t0000 : LpTerminalCertifiedPinned "179804900455_t0000" :=
  ⟨Kepler.LP.M05.T179804900455t0000.pin⟩

/-- `44702694445_t0000`（easy_10#422）
M-05 pin: payload module `Kepler.LP.M05.T44702694445t0000` (packed .dat bound certificate). -/
theorem lpT44702694445t0000 : LpTerminalCertifiedPinned "44702694445_t0000" :=
  ⟨Kepler.LP.M05.T44702694445t0000.pin⟩

/-- `122741248508_t0000`（easy_10#423）
M-05 pin: payload module `Kepler.LP.M05.T122741248508t0000` (packed .dat bound certificate). -/
theorem lpT122741248508t0000 : LpTerminalCertifiedPinned "122741248508_t0000" :=
  ⟨Kepler.LP.M05.T122741248508t0000.pin⟩

/-- `198129759490_t0000`（easy_10#424）
M-05 pin: payload module `Kepler.LP.M05.T198129759490t0000` (packed .dat bound certificate). -/
theorem lpT198129759490t0000 : LpTerminalCertifiedPinned "198129759490_t0000" :=
  ⟨Kepler.LP.M05.T198129759490t0000.pin⟩

/-- `59148923324_t0000`（easy_10#425）
M-05 pin: payload module `Kepler.LP.M05.T59148923324t0000` (packed .dat bound certificate). -/
theorem lpT59148923324t0000 : LpTerminalCertifiedPinned "59148923324_t0000" :=
  ⟨Kepler.LP.M05.T59148923324t0000.pin⟩

/-- `215560746320_t0000`（easy_10#426）
M-05 pin: payload module `Kepler.LP.M05.T215560746320t0000` (packed .dat bound certificate). -/
theorem lpT215560746320t0000 : LpTerminalCertifiedPinned "215560746320_t0000" :=
  ⟨Kepler.LP.M05.T215560746320t0000.pin⟩

/-- `66361061008_t0000`（easy_10#427）
M-05 pin: payload module `Kepler.LP.M05.T66361061008t0000` (packed .dat bound certificate). -/
theorem lpT66361061008t0000 : LpTerminalCertifiedPinned "66361061008_t0000" :=
  ⟨Kepler.LP.M05.T66361061008t0000.pin⟩

/-- `193854712403_t0000`（easy_10#428）
M-05 pin: payload module `Kepler.LP.M05.T193854712403t0000` (packed .dat bound certificate). -/
theorem lpT193854712403t0000 : LpTerminalCertifiedPinned "193854712403_t0000" :=
  ⟨Kepler.LP.M05.T193854712403t0000.pin⟩

/-- `226841345612_t0000`（easy_10#429）
M-05 pin: payload module `Kepler.LP.M05.T226841345612t0000` (packed .dat bound certificate). -/
theorem lpT226841345612t0000 : LpTerminalCertifiedPinned "226841345612_t0000" :=
  ⟨Kepler.LP.M05.T226841345612t0000.pin⟩

/-- `2766383037_t0000`（easy_10#430）
M-05 pin: payload module `Kepler.LP.M05.T2766383037t0000` (packed .dat bound certificate). -/
theorem lpT2766383037t0000 : LpTerminalCertifiedPinned "2766383037_t0000" :=
  ⟨Kepler.LP.M05.T2766383037t0000.pin⟩

/-- `161533647038_t0000`（easy_10#431）
M-05 pin: payload module `Kepler.LP.M05.T161533647038t0000` (packed .dat bound certificate). -/
theorem lpT161533647038t0000 : LpTerminalCertifiedPinned "161533647038_t0000" :=
  ⟨Kepler.LP.M05.T161533647038t0000.pin⟩

/-- `174966033909_t0000`（easy_10#432）
M-05 pin: payload module `Kepler.LP.M05.T174966033909t0000` (packed .dat bound certificate). -/
theorem lpT174966033909t0000 : LpTerminalCertifiedPinned "174966033909_t0000" :=
  ⟨Kepler.LP.M05.T174966033909t0000.pin⟩

/-- `145655423940_t0000`（easy_10#433）
M-05 pin: payload module `Kepler.LP.M05.T145655423940t0000` (packed .dat bound certificate). -/
theorem lpT145655423940t0000 : LpTerminalCertifiedPinned "145655423940_t0000" :=
  ⟨Kepler.LP.M05.T145655423940t0000.pin⟩

/-- `142524144031_t0000`（easy_10#434）
M-05 pin: payload module `Kepler.LP.M05.T142524144031t0000` (packed .dat bound certificate). -/
theorem lpT142524144031t0000 : LpTerminalCertifiedPinned "142524144031_t0000" :=
  ⟨Kepler.LP.M05.T142524144031t0000.pin⟩

/-- `129572627574_t0000`（easy_10#435）
M-05 pin: payload module `Kepler.LP.M05.T129572627574t0000` (packed .dat bound certificate). -/
theorem lpT129572627574t0000 : LpTerminalCertifiedPinned "129572627574_t0000" :=
  ⟨Kepler.LP.M05.T129572627574t0000.pin⟩

/-- `154819499538_t0000`（easy_10#436）
M-05 pin: payload module `Kepler.LP.M05.T154819499538t0000` (packed .dat bound certificate). -/
theorem lpT154819499538t0000 : LpTerminalCertifiedPinned "154819499538_t0000" :=
  ⟨Kepler.LP.M05.T154819499538t0000.pin⟩

/-- `10718607602_t0000`（easy_10#437）
M-05 pin: payload module `Kepler.LP.M05.T10718607602t0000` (packed .dat bound certificate). -/
theorem lpT10718607602t0000 : LpTerminalCertifiedPinned "10718607602_t0000" :=
  ⟨Kepler.LP.M05.T10718607602t0000.pin⟩

/-- `240878002400_t0000`（easy_10#438）
M-05 pin: payload module `Kepler.LP.M05.T240878002400t0000` (packed .dat bound certificate). -/
theorem lpT240878002400t0000 : LpTerminalCertifiedPinned "240878002400_t0000" :=
  ⟨Kepler.LP.M05.T240878002400t0000.pin⟩

/-- `183022091855_t0000`（easy_10#439）
M-05 pin: payload module `Kepler.LP.M05.T183022091855t0000` (packed .dat bound certificate). -/
theorem lpT183022091855t0000 : LpTerminalCertifiedPinned "183022091855_t0000" :=
  ⟨Kepler.LP.M05.T183022091855t0000.pin⟩

/-- `193918821210_t0000`（easy_10#440）
M-05 pin: payload module `Kepler.LP.M05.T193918821210t0000` (packed .dat bound certificate). -/
theorem lpT193918821210t0000 : LpTerminalCertifiedPinned "193918821210_t0000" :=
  ⟨Kepler.LP.M05.T193918821210t0000.pin⟩

/-- `72162776352_t0000`（easy_10#441）
M-05 pin: payload module `Kepler.LP.M05.T72162776352t0000` (packed .dat bound certificate). -/
theorem lpT72162776352t0000 : LpTerminalCertifiedPinned "72162776352_t0000" :=
  ⟨Kepler.LP.M05.T72162776352t0000.pin⟩

/-- `58822108876_t0000`（easy_10#442）
M-05 pin: payload module `Kepler.LP.M05.T58822108876t0000` (packed .dat bound certificate). -/
theorem lpT58822108876t0000 : LpTerminalCertifiedPinned "58822108876_t0000" :=
  ⟨Kepler.LP.M05.T58822108876t0000.pin⟩

/-- `71550359570_t0000`（easy_10#443）
M-05 pin: payload module `Kepler.LP.M05.T71550359570t0000` (packed .dat bound certificate). -/
theorem lpT71550359570t0000 : LpTerminalCertifiedPinned "71550359570_t0000" :=
  ⟨Kepler.LP.M05.T71550359570t0000.pin⟩

/-- `239605366586_t0000`（easy_10#444）
M-05 pin: payload module `Kepler.LP.M05.T239605366586t0000` (packed .dat bound certificate). -/
theorem lpT239605366586t0000 : LpTerminalCertifiedPinned "239605366586_t0000" :=
  ⟨Kepler.LP.M05.T239605366586t0000.pin⟩

/-- `225570469989_t0000`（easy_10#445）
M-05 pin: payload module `Kepler.LP.M05.T225570469989t0000` (packed .dat bound certificate). -/
theorem lpT225570469989t0000 : LpTerminalCertifiedPinned "225570469989_t0000" :=
  ⟨Kepler.LP.M05.T225570469989t0000.pin⟩

/-- `238745453336_t0000`（easy_10#446）
M-05 pin: payload module `Kepler.LP.M05.T238745453336t0000` (packed .dat bound certificate). -/
theorem lpT238745453336t0000 : LpTerminalCertifiedPinned "238745453336_t0000" :=
  ⟨Kepler.LP.M05.T238745453336t0000.pin⟩

/-- `209951535292_t0000`（easy_10#447）
M-05 pin: payload module `Kepler.LP.M05.T209951535292t0000` (packed .dat bound certificate). -/
theorem lpT209951535292t0000 : LpTerminalCertifiedPinned "209951535292_t0000" :=
  ⟨Kepler.LP.M05.T209951535292t0000.pin⟩

/-- `139216364415_t0000`（easy_10#448）
M-05 pin: payload module `Kepler.LP.M05.T139216364415t0000` (packed .dat bound certificate). -/
theorem lpT139216364415t0000 : LpTerminalCertifiedPinned "139216364415_t0000" :=
  ⟨Kepler.LP.M05.T139216364415t0000.pin⟩

/-- `193272175854_t0000`（easy_10#449）
M-05 pin: payload module `Kepler.LP.M05.T193272175854t0000` (packed .dat bound certificate). -/
theorem lpT193272175854t0000 : LpTerminalCertifiedPinned "193272175854_t0000" :=
  ⟨Kepler.LP.M05.T193272175854t0000.pin⟩

/-- `4814303831_t0000`（easy_10#450）
M-05 pin: payload module `Kepler.LP.M05.T4814303831t0000` (packed .dat bound certificate). -/
theorem lpT4814303831t0000 : LpTerminalCertifiedPinned "4814303831_t0000" :=
  ⟨Kepler.LP.M05.T4814303831t0000.pin⟩

/-- `213122977723_t0000`（easy_10#452）
M-05 pin: payload module `Kepler.LP.M05.T213122977723t0000` (packed .dat bound certificate). -/
theorem lpT213122977723t0000 : LpTerminalCertifiedPinned "213122977723_t0000" :=
  ⟨Kepler.LP.M05.T213122977723t0000.pin⟩

/-- `236683922493_t0000`（easy_10#453）
M-05 pin: payload module `Kepler.LP.M05.T236683922493t0000` (packed .dat bound certificate). -/
theorem lpT236683922493t0000 : LpTerminalCertifiedPinned "236683922493_t0000" :=
  ⟨Kepler.LP.M05.T236683922493t0000.pin⟩

/-- `19141390278_t0000`（easy_10#454）
M-05 pin: payload module `Kepler.LP.M05.T19141390278t0000` (packed .dat bound certificate). -/
theorem lpT19141390278t0000 : LpTerminalCertifiedPinned "19141390278_t0000" :=
  ⟨Kepler.LP.M05.T19141390278t0000.pin⟩

/-- `46874534702_t0000`（easy_10#455）
M-05 pin: payload module `Kepler.LP.M05.T46874534702t0000` (packed .dat bound certificate). -/
theorem lpT46874534702t0000 : LpTerminalCertifiedPinned "46874534702_t0000" :=
  ⟨Kepler.LP.M05.T46874534702t0000.pin⟩

/-- `87220426875_t0000`（easy_10#456）
M-05 pin: payload module `Kepler.LP.M05.T87220426875t0000` (packed .dat bound certificate). -/
theorem lpT87220426875t0000 : LpTerminalCertifiedPinned "87220426875_t0000" :=
  ⟨Kepler.LP.M05.T87220426875t0000.pin⟩

/-- `105656644538_t0000`（easy_10#457）
M-05 pin: payload module `Kepler.LP.M05.T105656644538t0000` (packed .dat bound certificate). -/
theorem lpT105656644538t0000 : LpTerminalCertifiedPinned "105656644538_t0000" :=
  ⟨Kepler.LP.M05.T105656644538t0000.pin⟩

/-- `240680200458_t0000`（easy_10#458）
M-05 pin: payload module `Kepler.LP.M05.T240680200458t0000` (packed .dat bound certificate). -/
theorem lpT240680200458t0000 : LpTerminalCertifiedPinned "240680200458_t0000" :=
  ⟨Kepler.LP.M05.T240680200458t0000.pin⟩

/-- `156116652342_t0000`（easy_10#459）
M-05 pin: payload module `Kepler.LP.M05.T156116652342t0000` (packed .dat bound certificate). -/
theorem lpT156116652342t0000 : LpTerminalCertifiedPinned "156116652342_t0000" :=
  ⟨Kepler.LP.M05.T156116652342t0000.pin⟩

/-- `87690903078_t0000`（easy_10#460）
M-05 pin: payload module `Kepler.LP.M05.T87690903078t0000` (packed .dat bound certificate). -/
theorem lpT87690903078t0000 : LpTerminalCertifiedPinned "87690903078_t0000" :=
  ⟨Kepler.LP.M05.T87690903078t0000.pin⟩

/-- `16490310801_t0000`（easy_10#461）
M-05 pin: payload module `Kepler.LP.M05.T16490310801t0000` (packed .dat bound certificate). -/
theorem lpT16490310801t0000 : LpTerminalCertifiedPinned "16490310801_t0000" :=
  ⟨Kepler.LP.M05.T16490310801t0000.pin⟩

/-- `161264151802_t0000`（easy_10#462）
M-05 pin: payload module `Kepler.LP.M05.T161264151802t0000` (packed .dat bound certificate). -/
theorem lpT161264151802t0000 : LpTerminalCertifiedPinned "161264151802_t0000" :=
  ⟨Kepler.LP.M05.T161264151802t0000.pin⟩

/-- `62852093427_t0000`（easy_10#463）
M-05 pin: payload module `Kepler.LP.M05.T62852093427t0000` (packed .dat bound certificate). -/
theorem lpT62852093427t0000 : LpTerminalCertifiedPinned "62852093427_t0000" :=
  ⟨Kepler.LP.M05.T62852093427t0000.pin⟩

/-- `70493997363_t0000`（easy_10#464）
M-05 pin: payload module `Kepler.LP.M05.T70493997363t0000` (packed .dat bound certificate). -/
theorem lpT70493997363t0000 : LpTerminalCertifiedPinned "70493997363_t0000" :=
  ⟨Kepler.LP.M05.T70493997363t0000.pin⟩

/-- `145508101267_t0000`（easy_10#465）
M-05 pin: payload module `Kepler.LP.M05.T145508101267t0000` (packed .dat bound certificate). -/
theorem lpT145508101267t0000 : LpTerminalCertifiedPinned "145508101267_t0000" :=
  ⟨Kepler.LP.M05.T145508101267t0000.pin⟩

/-- `65519592859_t0000`（easy_10#466）
M-05 pin: payload module `Kepler.LP.M05.T65519592859t0000` (packed .dat bound certificate). -/
theorem lpT65519592859t0000 : LpTerminalCertifiedPinned "65519592859_t0000" :=
  ⟨Kepler.LP.M05.T65519592859t0000.pin⟩

/-- `26301946136_t0000`（easy_10#467）
M-05 pin: payload module `Kepler.LP.M05.T26301946136t0000` (packed .dat bound certificate). -/
theorem lpT26301946136t0000 : LpTerminalCertifiedPinned "26301946136_t0000" :=
  ⟨Kepler.LP.M05.T26301946136t0000.pin⟩

/-- `87281119227_t0000`（easy_10#468）
M-05 pin: payload module `Kepler.LP.M05.T87281119227t0000` (packed .dat bound certificate). -/
theorem lpT87281119227t0000 : LpTerminalCertifiedPinned "87281119227_t0000" :=
  ⟨Kepler.LP.M05.T87281119227t0000.pin⟩

/-- `123814490735_t0000`（easy_10#469）
M-05 pin: payload module `Kepler.LP.M05.T123814490735t0000` (packed .dat bound certificate). -/
theorem lpT123814490735t0000 : LpTerminalCertifiedPinned "123814490735_t0000" :=
  ⟨Kepler.LP.M05.T123814490735t0000.pin⟩

/-- `243108518168_t0000`（easy_10#470）
M-05 pin: payload module `Kepler.LP.M05.T243108518168t0000` (packed .dat bound certificate). -/
theorem lpT243108518168t0000 : LpTerminalCertifiedPinned "243108518168_t0000" :=
  ⟨Kepler.LP.M05.T243108518168t0000.pin⟩

/-- `117299961216_t0000`（easy_10#471）
M-05 pin: payload module `Kepler.LP.M05.T117299961216t0000` (packed .dat bound certificate). -/
theorem lpT117299961216t0000 : LpTerminalCertifiedPinned "117299961216_t0000" :=
  ⟨Kepler.LP.M05.T117299961216t0000.pin⟩

/-- `174405442311_t0000`（easy_10#472）
M-05 pin: payload module `Kepler.LP.M05.T174405442311t0000` (packed .dat bound certificate). -/
theorem lpT174405442311t0000 : LpTerminalCertifiedPinned "174405442311_t0000" :=
  ⟨Kepler.LP.M05.T174405442311t0000.pin⟩

/-- `167026639182_t0000`（easy_10#473）
M-05 pin: payload module `Kepler.LP.M05.T167026639182t0000` (packed .dat bound certificate). -/
theorem lpT167026639182t0000 : LpTerminalCertifiedPinned "167026639182_t0000" :=
  ⟨Kepler.LP.M05.T167026639182t0000.pin⟩

/-- `139863776494_t0000`（easy_10#474）
M-05 pin: payload module `Kepler.LP.M05.T139863776494t0000` (packed .dat bound certificate). -/
theorem lpT139863776494t0000 : LpTerminalCertifiedPinned "139863776494_t0000" :=
  ⟨Kepler.LP.M05.T139863776494t0000.pin⟩

/-- `188142756794_t0000`（easy_10#475）
M-05 pin: payload module `Kepler.LP.M05.T188142756794t0000` (packed .dat bound certificate). -/
theorem lpT188142756794t0000 : LpTerminalCertifiedPinned "188142756794_t0000" :=
  ⟨Kepler.LP.M05.T188142756794t0000.pin⟩

/-- `111864968608_t0000`（easy_10#476）
M-05 pin: payload module `Kepler.LP.M05.T111864968608t0000` (packed .dat bound certificate). -/
theorem lpT111864968608t0000 : LpTerminalCertifiedPinned "111864968608_t0000" :=
  ⟨Kepler.LP.M05.T111864968608t0000.pin⟩

/-- `7990192328_t0000`（easy_10#477）
M-05 pin: payload module `Kepler.LP.M05.T7990192328t0000` (packed .dat bound certificate). -/
theorem lpT7990192328t0000 : LpTerminalCertifiedPinned "7990192328_t0000" :=
  ⟨Kepler.LP.M05.T7990192328t0000.pin⟩

/-- `7613052114_t0000`（easy_10#478）
M-05 pin: payload module `Kepler.LP.M05.T7613052114t0000` (packed .dat bound certificate). -/
theorem lpT7613052114t0000 : LpTerminalCertifiedPinned "7613052114_t0000" :=
  ⟨Kepler.LP.M05.T7613052114t0000.pin⟩

/-- `52177292595_t0000`（easy_10#479）
M-05 pin: payload module `Kepler.LP.M05.T52177292595t0000` (packed .dat bound certificate). -/
theorem lpT52177292595t0000 : LpTerminalCertifiedPinned "52177292595_t0000" :=
  ⟨Kepler.LP.M05.T52177292595t0000.pin⟩

/-- `37473722162_t0000`（easy_10#480）
M-05 pin: payload module `Kepler.LP.M05.T37473722162t0000` (packed .dat bound certificate). -/
theorem lpT37473722162t0000 : LpTerminalCertifiedPinned "37473722162_t0000" :=
  ⟨Kepler.LP.M05.T37473722162t0000.pin⟩

/-- `104635113319_t0000`（easy_10#481）
M-05 pin: payload module `Kepler.LP.M05.T104635113319t0000` (packed .dat bound certificate). -/
theorem lpT104635113319t0000 : LpTerminalCertifiedPinned "104635113319_t0000" :=
  ⟨Kepler.LP.M05.T104635113319t0000.pin⟩

/-- `182146647189_t0000`（easy_10#482）
M-05 pin: payload module `Kepler.LP.M05.T182146647189t0000` (packed .dat bound certificate). -/
theorem lpT182146647189t0000 : LpTerminalCertifiedPinned "182146647189_t0000" :=
  ⟨Kepler.LP.M05.T182146647189t0000.pin⟩

/-- `174823504422_t0000`（easy_10#483）
M-05 pin: payload module `Kepler.LP.M05.T174823504422t0000` (packed .dat bound certificate). -/
theorem lpT174823504422t0000 : LpTerminalCertifiedPinned "174823504422_t0000" :=
  ⟨Kepler.LP.M05.T174823504422t0000.pin⟩

/-- `110055883461_t0000`（easy_10#484）
M-05 pin: payload module `Kepler.LP.M05.T110055883461t0000` (packed .dat bound certificate). -/
theorem lpT110055883461t0000 : LpTerminalCertifiedPinned "110055883461_t0000" :=
  ⟨Kepler.LP.M05.T110055883461t0000.pin⟩

/-- `207032670067_t0000`（easy_10#485）
M-05 pin: payload module `Kepler.LP.M05.T207032670067t0000` (packed .dat bound certificate). -/
theorem lpT207032670067t0000 : LpTerminalCertifiedPinned "207032670067_t0000" :=
  ⟨Kepler.LP.M05.T207032670067t0000.pin⟩

/-- `10357579972_t0000`（easy_10#486）
M-05 pin: payload module `Kepler.LP.M05.T10357579972t0000` (packed .dat bound certificate). -/
theorem lpT10357579972t0000 : LpTerminalCertifiedPinned "10357579972_t0000" :=
  ⟨Kepler.LP.M05.T10357579972t0000.pin⟩

/-- `70927482919_t0000`（easy_10#487）
M-05 pin: payload module `Kepler.LP.M05.T70927482919t0000` (packed .dat bound certificate). -/
theorem lpT70927482919t0000 : LpTerminalCertifiedPinned "70927482919_t0000" :=
  ⟨Kepler.LP.M05.T70927482919t0000.pin⟩

/-- `116315629577_t0000`（easy_10#488）
M-05 pin: payload module `Kepler.LP.M05.T116315629577t0000` (packed .dat bound certificate). -/
theorem lpT116315629577t0000 : LpTerminalCertifiedPinned "116315629577_t0000" :=
  ⟨Kepler.LP.M05.T116315629577t0000.pin⟩

/-- `142961289591_t0000`（easy_10#489）
M-05 pin: payload module `Kepler.LP.M05.T142961289591t0000` (packed .dat bound certificate). -/
theorem lpT142961289591t0000 : LpTerminalCertifiedPinned "142961289591_t0000" :=
  ⟨Kepler.LP.M05.T142961289591t0000.pin⟩

/-- `208240987573_t0000`（easy_10#490）
M-05 pin: payload module `Kepler.LP.M05.T208240987573t0000` (packed .dat bound certificate). -/
theorem lpT208240987573t0000 : LpTerminalCertifiedPinned "208240987573_t0000" :=
  ⟨Kepler.LP.M05.T208240987573t0000.pin⟩

/-- `74783079532_t0000`（easy_10#491）
M-05 pin: payload module `Kepler.LP.M05.T74783079532t0000` (packed .dat bound certificate). -/
theorem lpT74783079532t0000 : LpTerminalCertifiedPinned "74783079532_t0000" :=
  ⟨Kepler.LP.M05.T74783079532t0000.pin⟩

/-- `183391857400_t0000`（easy_10#492）
M-05 pin: payload module `Kepler.LP.M05.T183391857400t0000` (packed .dat bound certificate). -/
theorem lpT183391857400t0000 : LpTerminalCertifiedPinned "183391857400_t0000" :=
  ⟨Kepler.LP.M05.T183391857400t0000.pin⟩

/-- `215409294429_t0000`（easy_10#493）
M-05 pin: payload module `Kepler.LP.M05.T215409294429t0000` (packed .dat bound certificate). -/
theorem lpT215409294429t0000 : LpTerminalCertifiedPinned "215409294429_t0000" :=
  ⟨Kepler.LP.M05.T215409294429t0000.pin⟩

/-- `215356797887_t0000`（easy_10#494）
M-05 pin: payload module `Kepler.LP.M05.T215356797887t0000` (packed .dat bound certificate). -/
theorem lpT215356797887t0000 : LpTerminalCertifiedPinned "215356797887_t0000" :=
  ⟨Kepler.LP.M05.T215356797887t0000.pin⟩

/-- `230832241243_t0000`（easy_10#495）
M-05 pin: payload module `Kepler.LP.M05.T230832241243t0000` (packed .dat bound certificate). -/
theorem lpT230832241243t0000 : LpTerminalCertifiedPinned "230832241243_t0000" :=
  ⟨Kepler.LP.M05.T230832241243t0000.pin⟩

/-- `200697116294_t0000`（easy_10#496）
M-05 pin: payload module `Kepler.LP.M05.T200697116294t0000` (packed .dat bound certificate). -/
theorem lpT200697116294t0000 : LpTerminalCertifiedPinned "200697116294_t0000" :=
  ⟨Kepler.LP.M05.T200697116294t0000.pin⟩

/-- `93613901750_t0000`（easy_10#497）
M-05 pin: payload module `Kepler.LP.M05.T93613901750t0000` (packed .dat bound certificate). -/
theorem lpT93613901750t0000 : LpTerminalCertifiedPinned "93613901750_t0000" :=
  ⟨Kepler.LP.M05.T93613901750t0000.pin⟩

/-- `117725066566_t0000`（easy_10#498）
M-05 pin: payload module `Kepler.LP.M05.T117725066566t0000` (packed .dat bound certificate). -/
theorem lpT117725066566t0000 : LpTerminalCertifiedPinned "117725066566_t0000" :=
  ⟨Kepler.LP.M05.T117725066566t0000.pin⟩

/-- `89799048046_t0000`（easy_10#499）
M-05 pin: payload module `Kepler.LP.M05.T89799048046t0000` (packed .dat bound certificate). -/
theorem lpT89799048046t0000 : LpTerminalCertifiedPinned "89799048046_t0000" :=
  ⟨Kepler.LP.M05.T89799048046t0000.pin⟩

/-- `48458140849_t0000`（easy_10#500）
M-05 pin: payload module `Kepler.LP.M05.T48458140849t0000` (packed .dat bound certificate). -/
theorem lpT48458140849t0000 : LpTerminalCertifiedPinned "48458140849_t0000" :=
  ⟨Kepler.LP.M05.T48458140849t0000.pin⟩

/-- `118064634009_t0000`（easy_10#501）
M-05 pin: payload module `Kepler.LP.M05.T118064634009t0000` (packed .dat bound certificate). -/
theorem lpT118064634009t0000 : LpTerminalCertifiedPinned "118064634009_t0000" :=
  ⟨Kepler.LP.M05.T118064634009t0000.pin⟩

/-- `56097557637_t0000`（easy_10#502）
M-05 pin: payload module `Kepler.LP.M05.T56097557637t0000` (packed .dat bound certificate). -/
theorem lpT56097557637t0000 : LpTerminalCertifiedPinned "56097557637_t0000" :=
  ⟨Kepler.LP.M05.T56097557637t0000.pin⟩

/-- `157917671640_t0000`（easy_10#503）
M-05 pin: payload module `Kepler.LP.M05.T157917671640t0000` (packed .dat bound certificate). -/
theorem lpT157917671640t0000 : LpTerminalCertifiedPinned "157917671640_t0000" :=
  ⟨Kepler.LP.M05.T157917671640t0000.pin⟩

/-- `169566759115_t0000`（easy_10#504）
M-05 pin: payload module `Kepler.LP.M05.T169566759115t0000` (packed .dat bound certificate). -/
theorem lpT169566759115t0000 : LpTerminalCertifiedPinned "169566759115_t0000" :=
  ⟨Kepler.LP.M05.T169566759115t0000.pin⟩

/-- `25668938960_t0000`（easy_10#505）
M-05 pin: payload module `Kepler.LP.M05.T25668938960t0000` (packed .dat bound certificate). -/
theorem lpT25668938960t0000 : LpTerminalCertifiedPinned "25668938960_t0000" :=
  ⟨Kepler.LP.M05.T25668938960t0000.pin⟩

/-- `183062243232_t0000`（easy_10#506）
M-05 pin: payload module `Kepler.LP.M05.T183062243232t0000` (packed .dat bound certificate). -/
theorem lpT183062243232t0000 : LpTerminalCertifiedPinned "183062243232_t0000" :=
  ⟨Kepler.LP.M05.T183062243232t0000.pin⟩

/-- `236222905358_t0000`（easy_10#507）
M-05 pin: payload module `Kepler.LP.M05.T236222905358t0000` (packed .dat bound certificate). -/
theorem lpT236222905358t0000 : LpTerminalCertifiedPinned "236222905358_t0000" :=
  ⟨Kepler.LP.M05.T236222905358t0000.pin⟩

/-- `103941854697_t0000`（easy_10#508）
M-05 pin: payload module `Kepler.LP.M05.T103941854697t0000` (packed .dat bound certificate). -/
theorem lpT103941854697t0000 : LpTerminalCertifiedPinned "103941854697_t0000" :=
  ⟨Kepler.LP.M05.T103941854697t0000.pin⟩

/-- `150331165888_t0000`（easy_10#509）
M-05 pin: payload module `Kepler.LP.M05.T150331165888t0000` (packed .dat bound certificate). -/
theorem lpT150331165888t0000 : LpTerminalCertifiedPinned "150331165888_t0000" :=
  ⟨Kepler.LP.M05.T150331165888t0000.pin⟩

/-- `98447970133_t0000`（easy_10#510）
M-05 pin: payload module `Kepler.LP.M05.T98447970133t0000` (packed .dat bound certificate). -/
theorem lpT98447970133t0000 : LpTerminalCertifiedPinned "98447970133_t0000" :=
  ⟨Kepler.LP.M05.T98447970133t0000.pin⟩

/-- `154358761726_t0000`（easy_10#511）
M-05 pin: payload module `Kepler.LP.M05.T154358761726t0000` (packed .dat bound certificate). -/
theorem lpT154358761726t0000 : LpTerminalCertifiedPinned "154358761726_t0000" :=
  ⟨Kepler.LP.M05.T154358761726t0000.pin⟩

/-- `76364175611_t0000`（easy_10#512）
M-05 pin: payload module `Kepler.LP.M05.T76364175611t0000` (packed .dat bound certificate). -/
theorem lpT76364175611t0000 : LpTerminalCertifiedPinned "76364175611_t0000" :=
  ⟨Kepler.LP.M05.T76364175611t0000.pin⟩

/-- `146171270036_t0000`（easy_10#513）
M-05 pin: payload module `Kepler.LP.M05.T146171270036t0000` (packed .dat bound certificate). -/
theorem lpT146171270036t0000 : LpTerminalCertifiedPinned "146171270036_t0000" :=
  ⟨Kepler.LP.M05.T146171270036t0000.pin⟩

/-- `11264400667_t0000`（easy_10#514）
M-05 pin: payload module `Kepler.LP.M05.T11264400667t0000` (packed .dat bound certificate). -/
theorem lpT11264400667t0000 : LpTerminalCertifiedPinned "11264400667_t0000" :=
  ⟨Kepler.LP.M05.T11264400667t0000.pin⟩

/-- `52472884785_t0000`（easy_10#515）
M-05 pin: payload module `Kepler.LP.M05.T52472884785t0000` (packed .dat bound certificate). -/
theorem lpT52472884785t0000 : LpTerminalCertifiedPinned "52472884785_t0000" :=
  ⟨Kepler.LP.M05.T52472884785t0000.pin⟩

/-- `154318367043_t0000`（easy_10#516）
M-05 pin: payload module `Kepler.LP.M05.T154318367043t0000` (packed .dat bound certificate). -/
theorem lpT154318367043t0000 : LpTerminalCertifiedPinned "154318367043_t0000" :=
  ⟨Kepler.LP.M05.T154318367043t0000.pin⟩

/-- `142817606845_t0000`（easy_10#517）
M-05 pin: payload module `Kepler.LP.M05.T142817606845t0000` (packed .dat bound certificate). -/
theorem lpT142817606845t0000 : LpTerminalCertifiedPinned "142817606845_t0000" :=
  ⟨Kepler.LP.M05.T142817606845t0000.pin⟩

/-- `210651057033_t0000`（easy_10#518）
M-05 pin: payload module `Kepler.LP.M05.T210651057033t0000` (packed .dat bound certificate). -/
theorem lpT210651057033t0000 : LpTerminalCertifiedPinned "210651057033_t0000" :=
  ⟨Kepler.LP.M05.T210651057033t0000.pin⟩

/-- `92112735777_t0000`（easy_10#519）
M-05 pin: payload module `Kepler.LP.M05.T92112735777t0000` (packed .dat bound certificate). -/
theorem lpT92112735777t0000 : LpTerminalCertifiedPinned "92112735777_t0000" :=
  ⟨Kepler.LP.M05.T92112735777t0000.pin⟩

/-- `204488290379_t0000`（easy_10#520）
M-05 pin: payload module `Kepler.LP.M05.T204488290379t0000` (packed .dat bound certificate). -/
theorem lpT204488290379t0000 : LpTerminalCertifiedPinned "204488290379_t0000" :=
  ⟨Kepler.LP.M05.T204488290379t0000.pin⟩

/-- `107212521923_t0000`（easy_10#521）
M-05 pin: payload module `Kepler.LP.M05.T107212521923t0000` (packed .dat bound certificate). -/
theorem lpT107212521923t0000 : LpTerminalCertifiedPinned "107212521923_t0000" :=
  ⟨Kepler.LP.M05.T107212521923t0000.pin⟩

/-- `10808510426_t0000`（easy_10#522）
M-05 pin: payload module `Kepler.LP.M05.T10808510426t0000` (packed .dat bound certificate). -/
theorem lpT10808510426t0000 : LpTerminalCertifiedPinned "10808510426_t0000" :=
  ⟨Kepler.LP.M05.T10808510426t0000.pin⟩

/-- `61820654268_t0000`（easy_10#523）
M-05 pin: payload module `Kepler.LP.M05.T61820654268t0000` (packed .dat bound certificate). -/
theorem lpT61820654268t0000 : LpTerminalCertifiedPinned "61820654268_t0000" :=
  ⟨Kepler.LP.M05.T61820654268t0000.pin⟩

/-- `165238168542_t0000`（easy_10#524）
M-05 pin: payload module `Kepler.LP.M05.T165238168542t0000` (packed .dat bound certificate). -/
theorem lpT165238168542t0000 : LpTerminalCertifiedPinned "165238168542_t0000" :=
  ⟨Kepler.LP.M05.T165238168542t0000.pin⟩

/-- `184731501812_t0000`（easy_10#525）
M-05 pin: payload module `Kepler.LP.M05.T184731501812t0000` (packed .dat bound certificate). -/
theorem lpT184731501812t0000 : LpTerminalCertifiedPinned "184731501812_t0000" :=
  ⟨Kepler.LP.M05.T184731501812t0000.pin⟩

/-- `54331884218_t0000`（easy_10#526）
M-05 pin: payload module `Kepler.LP.M05.T54331884218t0000` (packed .dat bound certificate). -/
theorem lpT54331884218t0000 : LpTerminalCertifiedPinned "54331884218_t0000" :=
  ⟨Kepler.LP.M05.T54331884218t0000.pin⟩

/-- `41363092169_t0000`（easy_10#527）
M-05 pin: payload module `Kepler.LP.M05.T41363092169t0000` (packed .dat bound certificate). -/
theorem lpT41363092169t0000 : LpTerminalCertifiedPinned "41363092169_t0000" :=
  ⟨Kepler.LP.M05.T41363092169t0000.pin⟩

/-- `138786534440_t0000`（easy_10#528）
M-05 pin: payload module `Kepler.LP.M05.T138786534440t0000` (packed .dat bound certificate). -/
theorem lpT138786534440t0000 : LpTerminalCertifiedPinned "138786534440_t0000" :=
  ⟨Kepler.LP.M05.T138786534440t0000.pin⟩

/-- `196049399557_t0000`（easy_10#529）
M-05 pin: payload module `Kepler.LP.M05.T196049399557t0000` (packed .dat bound certificate). -/
theorem lpT196049399557t0000 : LpTerminalCertifiedPinned "196049399557_t0000" :=
  ⟨Kepler.LP.M05.T196049399557t0000.pin⟩

/-- `42891795946_t0000`（easy_10#530）
M-05 pin: payload module `Kepler.LP.M05.T42891795946t0000` (packed .dat bound certificate). -/
theorem lpT42891795946t0000 : LpTerminalCertifiedPinned "42891795946_t0000" :=
  ⟨Kepler.LP.M05.T42891795946t0000.pin⟩

/-- `73000540703_t0000`（easy_10#531）
M-05 pin: payload module `Kepler.LP.M05.T73000540703t0000` (packed .dat bound certificate). -/
theorem lpT73000540703t0000 : LpTerminalCertifiedPinned "73000540703_t0000" :=
  ⟨Kepler.LP.M05.T73000540703t0000.pin⟩

/-- `6719632361_t0000`（easy_10#532）
M-05 pin: payload module `Kepler.LP.M05.T6719632361t0000` (packed .dat bound certificate). -/
theorem lpT6719632361t0000 : LpTerminalCertifiedPinned "6719632361_t0000" :=
  ⟨Kepler.LP.M05.T6719632361t0000.pin⟩

/-- `59082699380_t0000`（easy_10#533）
M-05 pin: payload module `Kepler.LP.M05.T59082699380t0000` (packed .dat bound certificate). -/
theorem lpT59082699380t0000 : LpTerminalCertifiedPinned "59082699380_t0000" :=
  ⟨Kepler.LP.M05.T59082699380t0000.pin⟩

/-- `180999740795_t0000`（easy_10#534）
M-05 pin: payload module `Kepler.LP.M05.T180999740795t0000` (packed .dat bound certificate). -/
theorem lpT180999740795t0000 : LpTerminalCertifiedPinned "180999740795_t0000" :=
  ⟨Kepler.LP.M05.T180999740795t0000.pin⟩

/-- `188625258812_t0000`（easy_10#535）
M-05 pin: payload module `Kepler.LP.M05.T188625258812t0000` (packed .dat bound certificate). -/
theorem lpT188625258812t0000 : LpTerminalCertifiedPinned "188625258812_t0000" :=
  ⟨Kepler.LP.M05.T188625258812t0000.pin⟩

/-- `172134572726_t0000`（easy_10#536）
M-05 pin: payload module `Kepler.LP.M05.T172134572726t0000` (packed .dat bound certificate). -/
theorem lpT172134572726t0000 : LpTerminalCertifiedPinned "172134572726_t0000" :=
  ⟨Kepler.LP.M05.T172134572726t0000.pin⟩

/-- `104986089309_t0000`（easy_10#537）
M-05 pin: payload module `Kepler.LP.M05.T104986089309t0000` (packed .dat bound certificate). -/
theorem lpT104986089309t0000 : LpTerminalCertifiedPinned "104986089309_t0000" :=
  ⟨Kepler.LP.M05.T104986089309t0000.pin⟩

/-- `190141779870_t0000`（easy_10#538）
M-05 pin: payload module `Kepler.LP.M05.T190141779870t0000` (packed .dat bound certificate). -/
theorem lpT190141779870t0000 : LpTerminalCertifiedPinned "190141779870_t0000" :=
  ⟨Kepler.LP.M05.T190141779870t0000.pin⟩

/-- `9693128832_t0000`（easy_10#540）
M-05 pin: payload module `Kepler.LP.M05.T9693128832t0000` (packed .dat bound certificate). -/
theorem lpT9693128832t0000 : LpTerminalCertifiedPinned "9693128832_t0000" :=
  ⟨Kepler.LP.M05.T9693128832t0000.pin⟩

/-- `229869104818_t0000`（easy_10#541）
M-05 pin: payload module `Kepler.LP.M05.T229869104818t0000` (packed .dat bound certificate). -/
theorem lpT229869104818t0000 : LpTerminalCertifiedPinned "229869104818_t0000" :=
  ⟨Kepler.LP.M05.T229869104818t0000.pin⟩

/-- `43143554406_t0000`（easy_10#542）
M-05 pin: payload module `Kepler.LP.M05.T43143554406t0000` (packed .dat bound certificate). -/
theorem lpT43143554406t0000 : LpTerminalCertifiedPinned "43143554406_t0000" :=
  ⟨Kepler.LP.M05.T43143554406t0000.pin⟩

/-- `85410202705_t0000`（easy_10#543）
M-05 pin: payload module `Kepler.LP.M05.T85410202705t0000` (packed .dat bound certificate). -/
theorem lpT85410202705t0000 : LpTerminalCertifiedPinned "85410202705_t0000" :=
  ⟨Kepler.LP.M05.T85410202705t0000.pin⟩

/-- `236194323690_t0000`（easy_10#544）
M-05 pin: payload module `Kepler.LP.M05.T236194323690t0000` (packed .dat bound certificate). -/
theorem lpT236194323690t0000 : LpTerminalCertifiedPinned "236194323690_t0000" :=
  ⟨Kepler.LP.M05.T236194323690t0000.pin⟩

/-- `186135835997_t0000`（easy_10#545）
M-05 pin: payload module `Kepler.LP.M05.T186135835997t0000` (packed .dat bound certificate). -/
theorem lpT186135835997t0000 : LpTerminalCertifiedPinned "186135835997_t0000" :=
  ⟨Kepler.LP.M05.T186135835997t0000.pin⟩

/-- `187725213756_t0000`（easy_10#546）
M-05 pin: payload module `Kepler.LP.M05.T187725213756t0000` (packed .dat bound certificate). -/
theorem lpT187725213756t0000 : LpTerminalCertifiedPinned "187725213756_t0000" :=
  ⟨Kepler.LP.M05.T187725213756t0000.pin⟩

/-- `79804216736_t0000`（easy_10#547）
M-05 pin: payload module `Kepler.LP.M05.T79804216736t0000` (packed .dat bound certificate). -/
theorem lpT79804216736t0000 : LpTerminalCertifiedPinned "79804216736_t0000" :=
  ⟨Kepler.LP.M05.T79804216736t0000.pin⟩

/-- `191210303527_t0000`（easy_10#548）
M-05 pin: payload module `Kepler.LP.M05.T191210303527t0000` (packed .dat bound certificate). -/
theorem lpT191210303527t0000 : LpTerminalCertifiedPinned "191210303527_t0000" :=
  ⟨Kepler.LP.M05.T191210303527t0000.pin⟩

/-- `183465381629_t0000`（easy_10#549）
M-05 pin: payload module `Kepler.LP.M05.T183465381629t0000` (packed .dat bound certificate). -/
theorem lpT183465381629t0000 : LpTerminalCertifiedPinned "183465381629_t0000" :=
  ⟨Kepler.LP.M05.T183465381629t0000.pin⟩

/-- `154149969387_t0000`（easy_10#550）
M-05 pin: payload module `Kepler.LP.M05.T154149969387t0000` (packed .dat bound certificate). -/
theorem lpT154149969387t0000 : LpTerminalCertifiedPinned "154149969387_t0000" :=
  ⟨Kepler.LP.M05.T154149969387t0000.pin⟩

/-- `7508969593_t0000`（easy_10#551）
M-05 pin: payload module `Kepler.LP.M05.T7508969593t0000` (packed .dat bound certificate). -/
theorem lpT7508969593t0000 : LpTerminalCertifiedPinned "7508969593_t0000" :=
  ⟨Kepler.LP.M05.T7508969593t0000.pin⟩

/-- `56104516980_t0000`（easy_10#552）
M-05 pin: payload module `Kepler.LP.M05.T56104516980t0000` (packed .dat bound certificate). -/
theorem lpT56104516980t0000 : LpTerminalCertifiedPinned "56104516980_t0000" :=
  ⟨Kepler.LP.M05.T56104516980t0000.pin⟩

/-- `164466538192_t0000`（easy_10#553）
M-05 pin: payload module `Kepler.LP.M05.T164466538192t0000` (packed .dat bound certificate). -/
theorem lpT164466538192t0000 : LpTerminalCertifiedPinned "164466538192_t0000" :=
  ⟨Kepler.LP.M05.T164466538192t0000.pin⟩

/-- `94453496257_t0000`（easy_10#554）
M-05 pin: payload module `Kepler.LP.M05.T94453496257t0000` (packed .dat bound certificate). -/
theorem lpT94453496257t0000 : LpTerminalCertifiedPinned "94453496257_t0000" :=
  ⟨Kepler.LP.M05.T94453496257t0000.pin⟩

/-- `126477277445_t0000`（easy_10#555）
M-05 pin: payload module `Kepler.LP.M05.T126477277445t0000` (packed .dat bound certificate). -/
theorem lpT126477277445t0000 : LpTerminalCertifiedPinned "126477277445_t0000" :=
  ⟨Kepler.LP.M05.T126477277445t0000.pin⟩

/-- `41667686865_t0000`（easy_10#556）
M-05 pin: payload module `Kepler.LP.M05.T41667686865t0000` (packed .dat bound certificate). -/
theorem lpT41667686865t0000 : LpTerminalCertifiedPinned "41667686865_t0000" :=
  ⟨Kepler.LP.M05.T41667686865t0000.pin⟩

/-- `109641018125_t0000`（easy_10#557）
M-05 pin: payload module `Kepler.LP.M05.T109641018125t0000` (packed .dat bound certificate). -/
theorem lpT109641018125t0000 : LpTerminalCertifiedPinned "109641018125_t0000" :=
  ⟨Kepler.LP.M05.T109641018125t0000.pin⟩

/-- `250364333460_t0000`（easy_10#558）
M-05 pin: payload module `Kepler.LP.M05.T250364333460t0000` (packed .dat bound certificate). -/
theorem lpT250364333460t0000 : LpTerminalCertifiedPinned "250364333460_t0000" :=
  ⟨Kepler.LP.M05.T250364333460t0000.pin⟩

/-- `143007207815_t0000`（easy_10#559）
M-05 pin: payload module `Kepler.LP.M05.T143007207815t0000` (packed .dat bound certificate). -/
theorem lpT143007207815t0000 : LpTerminalCertifiedPinned "143007207815_t0000" :=
  ⟨Kepler.LP.M05.T143007207815t0000.pin⟩

/-- `9265638565_t0000`（easy_10#560）
M-05 pin: payload module `Kepler.LP.M05.T9265638565t0000` (packed .dat bound certificate). -/
theorem lpT9265638565t0000 : LpTerminalCertifiedPinned "9265638565_t0000" :=
  ⟨Kepler.LP.M05.T9265638565t0000.pin⟩

/-- `113321801941_t0000`（easy_10#561）
M-05 pin: payload module `Kepler.LP.M05.T113321801941t0000` (packed .dat bound certificate). -/
theorem lpT113321801941t0000 : LpTerminalCertifiedPinned "113321801941_t0000" :=
  ⟨Kepler.LP.M05.T113321801941t0000.pin⟩

/-- `23168229843_t0000`（easy_10#562）
M-05 pin: payload module `Kepler.LP.M05.T23168229843t0000` (packed .dat bound certificate). -/
theorem lpT23168229843t0000 : LpTerminalCertifiedPinned "23168229843_t0000" :=
  ⟨Kepler.LP.M05.T23168229843t0000.pin⟩

/-- `168121763647_t0000`（easy_10#563）
M-05 pin: payload module `Kepler.LP.M05.T168121763647t0000` (packed .dat bound certificate). -/
theorem lpT168121763647t0000 : LpTerminalCertifiedPinned "168121763647_t0000" :=
  ⟨Kepler.LP.M05.T168121763647t0000.pin⟩

/-- `187110270550_t0000`（easy_10#564）
M-05 pin: payload module `Kepler.LP.M05.T187110270550t0000` (packed .dat bound certificate). -/
theorem lpT187110270550t0000 : LpTerminalCertifiedPinned "187110270550_t0000" :=
  ⟨Kepler.LP.M05.T187110270550t0000.pin⟩

/-- `138899821567_t0000`（easy_10#565）
M-05 pin: payload module `Kepler.LP.M05.T138899821567t0000` (packed .dat bound certificate). -/
theorem lpT138899821567t0000 : LpTerminalCertifiedPinned "138899821567_t0000" :=
  ⟨Kepler.LP.M05.T138899821567t0000.pin⟩

/-- `202900387695_t0000`（easy_10#566）
M-05 pin: payload module `Kepler.LP.M05.T202900387695t0000` (packed .dat bound certificate). -/
theorem lpT202900387695t0000 : LpTerminalCertifiedPinned "202900387695_t0000" :=
  ⟨Kepler.LP.M05.T202900387695t0000.pin⟩

/-- `48948868310_t0000`（easy_10#567）
M-05 pin: payload module `Kepler.LP.M05.T48948868310t0000` (packed .dat bound certificate). -/
theorem lpT48948868310t0000 : LpTerminalCertifiedPinned "48948868310_t0000" :=
  ⟨Kepler.LP.M05.T48948868310t0000.pin⟩

/-- `206379719373_t0000`（easy_10#568）
M-05 pin: payload module `Kepler.LP.M05.T206379719373t0000` (packed .dat bound certificate). -/
theorem lpT206379719373t0000 : LpTerminalCertifiedPinned "206379719373_t0000" :=
  ⟨Kepler.LP.M05.T206379719373t0000.pin⟩

/-- `28209254246_t0000`（easy_10#569）
M-05 pin: payload module `Kepler.LP.M05.T28209254246t0000` (packed .dat bound certificate). -/
theorem lpT28209254246t0000 : LpTerminalCertifiedPinned "28209254246_t0000" :=
  ⟨Kepler.LP.M05.T28209254246t0000.pin⟩

/-- `189385388085_t0000`（easy_10#570）
M-05 pin: payload module `Kepler.LP.M05.T189385388085t0000` (packed .dat bound certificate). -/
theorem lpT189385388085t0000 : LpTerminalCertifiedPinned "189385388085_t0000" :=
  ⟨Kepler.LP.M05.T189385388085t0000.pin⟩

/-- `44731207538_t0000`（easy_10#571）
M-05 pin: payload module `Kepler.LP.M05.T44731207538t0000` (packed .dat bound certificate). -/
theorem lpT44731207538t0000 : LpTerminalCertifiedPinned "44731207538_t0000" :=
  ⟨Kepler.LP.M05.T44731207538t0000.pin⟩

/-- `20447773559_t0000`（easy_10#572）
M-05 pin: payload module `Kepler.LP.M05.T20447773559t0000` (packed .dat bound certificate). -/
theorem lpT20447773559t0000 : LpTerminalCertifiedPinned "20447773559_t0000" :=
  ⟨Kepler.LP.M05.T20447773559t0000.pin⟩

/-- `174803976149_t0000`（easy_10#573）
M-05 pin: payload module `Kepler.LP.M05.T174803976149t0000` (packed .dat bound certificate). -/
theorem lpT174803976149t0000 : LpTerminalCertifiedPinned "174803976149_t0000" :=
  ⟨Kepler.LP.M05.T174803976149t0000.pin⟩

/-- `190271446927_t0000`（easy_10#574）
M-05 pin: payload module `Kepler.LP.M05.T190271446927t0000` (packed .dat bound certificate). -/
theorem lpT190271446927t0000 : LpTerminalCertifiedPinned "190271446927_t0000" :=
  ⟨Kepler.LP.M05.T190271446927t0000.pin⟩

/-- `44127777698_t0000`（easy_10#575）
M-05 pin: payload module `Kepler.LP.M05.T44127777698t0000` (packed .dat bound certificate). -/
theorem lpT44127777698t0000 : LpTerminalCertifiedPinned "44127777698_t0000" :=
  ⟨Kepler.LP.M05.T44127777698t0000.pin⟩

/-- `78990408893_t0000`（easy_10#576）
M-05 pin: payload module `Kepler.LP.M05.T78990408893t0000` (packed .dat bound certificate). -/
theorem lpT78990408893t0000 : LpTerminalCertifiedPinned "78990408893_t0000" :=
  ⟨Kepler.LP.M05.T78990408893t0000.pin⟩

/-- `85383604470_t0000`（easy_10#577）
M-05 pin: payload module `Kepler.LP.M05.T85383604470t0000` (packed .dat bound certificate). -/
theorem lpT85383604470t0000 : LpTerminalCertifiedPinned "85383604470_t0000" :=
  ⟨Kepler.LP.M05.T85383604470t0000.pin⟩

/-- `196477491308_t0000`（easy_10#578）
M-05 pin: payload module `Kepler.LP.M05.T196477491308t0000` (packed .dat bound certificate). -/
theorem lpT196477491308t0000 : LpTerminalCertifiedPinned "196477491308_t0000" :=
  ⟨Kepler.LP.M05.T196477491308t0000.pin⟩

/-- `217777020498_t0000`（easy_10#579）
M-05 pin: payload module `Kepler.LP.M05.T217777020498t0000` (packed .dat bound certificate). -/
theorem lpT217777020498t0000 : LpTerminalCertifiedPinned "217777020498_t0000" :=
  ⟨Kepler.LP.M05.T217777020498t0000.pin⟩

/-- `236860831942_t0000`（easy_10#580）
M-05 pin: payload module `Kepler.LP.M05.T236860831942t0000` (packed .dat bound certificate). -/
theorem lpT236860831942t0000 : LpTerminalCertifiedPinned "236860831942_t0000" :=
  ⟨Kepler.LP.M05.T236860831942t0000.pin⟩

/-- `179591422068_t0000`（easy_10#581）
M-05 pin: payload module `Kepler.LP.M05.T179591422068t0000` (packed .dat bound certificate). -/
theorem lpT179591422068t0000 : LpTerminalCertifiedPinned "179591422068_t0000" :=
  ⟨Kepler.LP.M05.T179591422068t0000.pin⟩

/-- `117004796014_t0000`（easy_10#582）
M-05 pin: payload module `Kepler.LP.M05.T117004796014t0000` (packed .dat bound certificate). -/
theorem lpT117004796014t0000 : LpTerminalCertifiedPinned "117004796014_t0000" :=
  ⟨Kepler.LP.M05.T117004796014t0000.pin⟩

/-- `160744524798_t0000`（easy_10#583）
M-05 pin: payload module `Kepler.LP.M05.T160744524798t0000` (packed .dat bound certificate). -/
theorem lpT160744524798t0000 : LpTerminalCertifiedPinned "160744524798_t0000" :=
  ⟨Kepler.LP.M05.T160744524798t0000.pin⟩

/-- `35823726101_t0000`（easy_10#584）
M-05 pin: payload module `Kepler.LP.M05.T35823726101t0000` (packed .dat bound certificate). -/
theorem lpT35823726101t0000 : LpTerminalCertifiedPinned "35823726101_t0000" :=
  ⟨Kepler.LP.M05.T35823726101t0000.pin⟩

/-- `142793184012_t0000`（easy_10#585）
M-05 pin: payload module `Kepler.LP.M05.T142793184012t0000` (packed .dat bound certificate). -/
theorem lpT142793184012t0000 : LpTerminalCertifiedPinned "142793184012_t0000" :=
  ⟨Kepler.LP.M05.T142793184012t0000.pin⟩

/-- `141089549855_t0000`（easy_10#586）
M-05 pin: payload module `Kepler.LP.M05.T141089549855t0000` (packed .dat bound certificate). -/
theorem lpT141089549855t0000 : LpTerminalCertifiedPinned "141089549855_t0000" :=
  ⟨Kepler.LP.M05.T141089549855t0000.pin⟩

/-- `222532653075_t0000`（easy_10#587）
M-05 pin: payload module `Kepler.LP.M05.T222532653075t0000` (packed .dat bound certificate). -/
theorem lpT222532653075t0000 : LpTerminalCertifiedPinned "222532653075_t0000" :=
  ⟨Kepler.LP.M05.T222532653075t0000.pin⟩

/-- `244131968422_t0000`（easy_10#588）
M-05 pin: payload module `Kepler.LP.M05.T244131968422t0000` (packed .dat bound certificate). -/
theorem lpT244131968422t0000 : LpTerminalCertifiedPinned "244131968422_t0000" :=
  ⟨Kepler.LP.M05.T244131968422t0000.pin⟩

/-- `133796006864_t0000`（easy_10#589）
M-05 pin: payload module `Kepler.LP.M05.T133796006864t0000` (packed .dat bound certificate). -/
theorem lpT133796006864t0000 : LpTerminalCertifiedPinned "133796006864_t0000" :=
  ⟨Kepler.LP.M05.T133796006864t0000.pin⟩

/-- `35751198667_t0000`（easy_10#590）
M-05 pin: payload module `Kepler.LP.M05.T35751198667t0000` (packed .dat bound certificate). -/
theorem lpT35751198667t0000 : LpTerminalCertifiedPinned "35751198667_t0000" :=
  ⟨Kepler.LP.M05.T35751198667t0000.pin⟩

/-- `99903158400_t0000`（easy_10#591）
M-05 pin: payload module `Kepler.LP.M05.T99903158400t0000` (packed .dat bound certificate). -/
theorem lpT99903158400t0000 : LpTerminalCertifiedPinned "99903158400_t0000" :=
  ⟨Kepler.LP.M05.T99903158400t0000.pin⟩

/-- `154888514074_t0000`（easy_10#592）
M-05 pin: payload module `Kepler.LP.M05.T154888514074t0000` (packed .dat bound certificate). -/
theorem lpT154888514074t0000 : LpTerminalCertifiedPinned "154888514074_t0000" :=
  ⟨Kepler.LP.M05.T154888514074t0000.pin⟩

/-- `73089486088_t0000`（easy_10#593）
M-05 pin: payload module `Kepler.LP.M05.T73089486088t0000` (packed .dat bound certificate). -/
theorem lpT73089486088t0000 : LpTerminalCertifiedPinned "73089486088_t0000" :=
  ⟨Kepler.LP.M05.T73089486088t0000.pin⟩

/-- `17684448090_t0000`（easy_10#594）
M-05 pin: payload module `Kepler.LP.M05.T17684448090t0000` (packed .dat bound certificate). -/
theorem lpT17684448090t0000 : LpTerminalCertifiedPinned "17684448090_t0000" :=
  ⟨Kepler.LP.M05.T17684448090t0000.pin⟩

/-- `2296533682_t0000`（easy_10#595）
M-05 pin: payload module `Kepler.LP.M05.T2296533682t0000` (packed .dat bound certificate). -/
theorem lpT2296533682t0000 : LpTerminalCertifiedPinned "2296533682_t0000" :=
  ⟨Kepler.LP.M05.T2296533682t0000.pin⟩

/-- `228563060691_t0000`（easy_10#596）
M-05 pin: payload module `Kepler.LP.M05.T228563060691t0000` (packed .dat bound certificate). -/
theorem lpT228563060691t0000 : LpTerminalCertifiedPinned "228563060691_t0000" :=
  ⟨Kepler.LP.M05.T228563060691t0000.pin⟩

/-- `237413952832_t0000`（easy_10#597）
M-05 pin: payload module `Kepler.LP.M05.T237413952832t0000` (packed .dat bound certificate). -/
theorem lpT237413952832t0000 : LpTerminalCertifiedPinned "237413952832_t0000" :=
  ⟨Kepler.LP.M05.T237413952832t0000.pin⟩

/-- `730691043_t0000`（easy_10#598）
M-05 pin: payload module `Kepler.LP.M05.T730691043t0000` (packed .dat bound certificate). -/
theorem lpT730691043t0000 : LpTerminalCertifiedPinned "730691043_t0000" :=
  ⟨Kepler.LP.M05.T730691043t0000.pin⟩

/-- `226251807965_t0000`（easy_10#599）
M-05 pin: payload module `Kepler.LP.M05.T226251807965t0000` (packed .dat bound certificate). -/
theorem lpT226251807965t0000 : LpTerminalCertifiedPinned "226251807965_t0000" :=
  ⟨Kepler.LP.M05.T226251807965t0000.pin⟩

/-- `62105683801_t0000`（easy_10#600）
M-05 pin: payload module `Kepler.LP.M05.T62105683801t0000` (packed .dat bound certificate). -/
theorem lpT62105683801t0000 : LpTerminalCertifiedPinned "62105683801_t0000" :=
  ⟨Kepler.LP.M05.T62105683801t0000.pin⟩

/-- `31717668129_t0000`（easy_10#601）
M-05 pin: payload module `Kepler.LP.M05.T31717668129t0000` (packed .dat bound certificate). -/
theorem lpT31717668129t0000 : LpTerminalCertifiedPinned "31717668129_t0000" :=
  ⟨Kepler.LP.M05.T31717668129t0000.pin⟩

/-- `100310061750_t0000`（easy_10#602）
M-05 pin: payload module `Kepler.LP.M05.T100310061750t0000` (packed .dat bound certificate). -/
theorem lpT100310061750t0000 : LpTerminalCertifiedPinned "100310061750_t0000" :=
  ⟨Kepler.LP.M05.T100310061750t0000.pin⟩

/-- `57773828288_t0000`（easy_10#603）
M-05 pin: payload module `Kepler.LP.M05.T57773828288t0000` (packed .dat bound certificate). -/
theorem lpT57773828288t0000 : LpTerminalCertifiedPinned "57773828288_t0000" :=
  ⟨Kepler.LP.M05.T57773828288t0000.pin⟩

/-- `99869838879_t0000`（easy_10#604）
M-05 pin: payload module `Kepler.LP.M05.T99869838879t0000` (packed .dat bound certificate). -/
theorem lpT99869838879t0000 : LpTerminalCertifiedPinned "99869838879_t0000" :=
  ⟨Kepler.LP.M05.T99869838879t0000.pin⟩

/-- `118388061000_t0000`（easy_10#605）
M-05 pin: payload module `Kepler.LP.M05.T118388061000t0000` (packed .dat bound certificate). -/
theorem lpT118388061000t0000 : LpTerminalCertifiedPinned "118388061000_t0000" :=
  ⟨Kepler.LP.M05.T118388061000t0000.pin⟩

/-- `160219691573_t0000`（easy_10#606）
M-05 pin: payload module `Kepler.LP.M05.T160219691573t0000` (packed .dat bound certificate). -/
theorem lpT160219691573t0000 : LpTerminalCertifiedPinned "160219691573_t0000" :=
  ⟨Kepler.LP.M05.T160219691573t0000.pin⟩

/-- `34742498145_t0000`（easy_10#608）
M-05 pin: payload module `Kepler.LP.M05.T34742498145t0000` (packed .dat bound certificate). -/
theorem lpT34742498145t0000 : LpTerminalCertifiedPinned "34742498145_t0000" :=
  ⟨Kepler.LP.M05.T34742498145t0000.pin⟩

/-- `18997566649_t0000`（easy_10#609）
M-05 pin: payload module `Kepler.LP.M05.T18997566649t0000` (packed .dat bound certificate). -/
theorem lpT18997566649t0000 : LpTerminalCertifiedPinned "18997566649_t0000" :=
  ⟨Kepler.LP.M05.T18997566649t0000.pin⟩

/-- `228138338402_t0000`（easy_10#610）
M-05 pin: payload module `Kepler.LP.M05.T228138338402t0000` (packed .dat bound certificate). -/
theorem lpT228138338402t0000 : LpTerminalCertifiedPinned "228138338402_t0000" :=
  ⟨Kepler.LP.M05.T228138338402t0000.pin⟩

/-- `106410367427_t0000`（easy_10#611）
M-05 pin: payload module `Kepler.LP.M05.T106410367427t0000` (packed .dat bound certificate). -/
theorem lpT106410367427t0000 : LpTerminalCertifiedPinned "106410367427_t0000" :=
  ⟨Kepler.LP.M05.T106410367427t0000.pin⟩

/-- `59170293018_t0000`（easy_10#612）
M-05 pin: payload module `Kepler.LP.M05.T59170293018t0000` (packed .dat bound certificate). -/
theorem lpT59170293018t0000 : LpTerminalCertifiedPinned "59170293018_t0000" :=
  ⟨Kepler.LP.M05.T59170293018t0000.pin⟩

/-- `53012616686_t0000`（easy_10#613）
M-05 pin: payload module `Kepler.LP.M05.T53012616686t0000` (packed .dat bound certificate). -/
theorem lpT53012616686t0000 : LpTerminalCertifiedPinned "53012616686_t0000" :=
  ⟨Kepler.LP.M05.T53012616686t0000.pin⟩

/-- `157325129079_t0000`（easy_10#614）
M-05 pin: payload module `Kepler.LP.M05.T157325129079t0000` (packed .dat bound certificate). -/
theorem lpT157325129079t0000 : LpTerminalCertifiedPinned "157325129079_t0000" :=
  ⟨Kepler.LP.M05.T157325129079t0000.pin⟩

/-- `51100667423_t0000`（easy_10#615）
M-05 pin: payload module `Kepler.LP.M05.T51100667423t0000` (packed .dat bound certificate). -/
theorem lpT51100667423t0000 : LpTerminalCertifiedPinned "51100667423_t0000" :=
  ⟨Kepler.LP.M05.T51100667423t0000.pin⟩

/-- `216855924793_t0000`（easy_10#617）
M-05 pin: payload module `Kepler.LP.M05.T216855924793t0000` (packed .dat bound certificate). -/
theorem lpT216855924793t0000 : LpTerminalCertifiedPinned "216855924793_t0000" :=
  ⟨Kepler.LP.M05.T216855924793t0000.pin⟩

/-- `30995481305_t0000`（easy_10#618）
M-05 pin: payload module `Kepler.LP.M05.T30995481305t0000` (packed .dat bound certificate). -/
theorem lpT30995481305t0000 : LpTerminalCertifiedPinned "30995481305_t0000" :=
  ⟨Kepler.LP.M05.T30995481305t0000.pin⟩

/-- `45780700177_t0000`（easy_10#619）
M-05 pin: payload module `Kepler.LP.M05.T45780700177t0000` (packed .dat bound certificate). -/
theorem lpT45780700177t0000 : LpTerminalCertifiedPinned "45780700177_t0000" :=
  ⟨Kepler.LP.M05.T45780700177t0000.pin⟩

/-- `216873556685_t0000`（easy_10#620）
M-05 pin: payload module `Kepler.LP.M05.T216873556685t0000` (packed .dat bound certificate). -/
theorem lpT216873556685t0000 : LpTerminalCertifiedPinned "216873556685_t0000" :=
  ⟨Kepler.LP.M05.T216873556685t0000.pin⟩

/-- `143598287215_t0000`（easy_10#621）
M-05 pin: payload module `Kepler.LP.M05.T143598287215t0000` (packed .dat bound certificate). -/
theorem lpT143598287215t0000 : LpTerminalCertifiedPinned "143598287215_t0000" :=
  ⟨Kepler.LP.M05.T143598287215t0000.pin⟩

/-- `204000254578_t0000`（easy_10#622）
M-05 pin: payload module `Kepler.LP.M05.T204000254578t0000` (packed .dat bound certificate). -/
theorem lpT204000254578t0000 : LpTerminalCertifiedPinned "204000254578_t0000" :=
  ⟨Kepler.LP.M05.T204000254578t0000.pin⟩

/-- `2547696654_t0000`（easy_10#623）
M-05 pin: payload module `Kepler.LP.M05.T2547696654t0000` (packed .dat bound certificate). -/
theorem lpT2547696654t0000 : LpTerminalCertifiedPinned "2547696654_t0000" :=
  ⟨Kepler.LP.M05.T2547696654t0000.pin⟩

/-- `83081568491_t0000`（easy_10#624）
M-05 pin: payload module `Kepler.LP.M05.T83081568491t0000` (packed .dat bound certificate). -/
theorem lpT83081568491t0000 : LpTerminalCertifiedPinned "83081568491_t0000" :=
  ⟨Kepler.LP.M05.T83081568491t0000.pin⟩

/-- `19974765462_t0000`（easy_10#625）
M-05 pin: payload module `Kepler.LP.M05.T19974765462t0000` (packed .dat bound certificate). -/
theorem lpT19974765462t0000 : LpTerminalCertifiedPinned "19974765462_t0000" :=
  ⟨Kepler.LP.M05.T19974765462t0000.pin⟩

/-- `150973063637_t0000`（easy_10#626）
M-05 pin: payload module `Kepler.LP.M05.T150973063637t0000` (packed .dat bound certificate). -/
theorem lpT150973063637t0000 : LpTerminalCertifiedPinned "150973063637_t0000" :=
  ⟨Kepler.LP.M05.T150973063637t0000.pin⟩

/-- `237816053030_t0000`（easy_10#627）
M-05 pin: payload module `Kepler.LP.M05.T237816053030t0000` (packed .dat bound certificate). -/
theorem lpT237816053030t0000 : LpTerminalCertifiedPinned "237816053030_t0000" :=
  ⟨Kepler.LP.M05.T237816053030t0000.pin⟩

/-- `123732838585_t0000`（easy_10#628）
M-05 pin: payload module `Kepler.LP.M05.T123732838585t0000` (packed .dat bound certificate). -/
theorem lpT123732838585t0000 : LpTerminalCertifiedPinned "123732838585_t0000" :=
  ⟨Kepler.LP.M05.T123732838585t0000.pin⟩

/-- `187122408694_t0000`（easy_10#629）
M-05 pin: payload module `Kepler.LP.M05.T187122408694t0000` (packed .dat bound certificate). -/
theorem lpT187122408694t0000 : LpTerminalCertifiedPinned "187122408694_t0000" :=
  ⟨Kepler.LP.M05.T187122408694t0000.pin⟩

/-- `137360852613_t0000`（easy_10#630）
M-05 pin: payload module `Kepler.LP.M05.T137360852613t0000` (packed .dat bound certificate). -/
theorem lpT137360852613t0000 : LpTerminalCertifiedPinned "137360852613_t0000" :=
  ⟨Kepler.LP.M05.T137360852613t0000.pin⟩

/-- `96158125038_t0000`（easy_10#631）
M-05 pin: payload module `Kepler.LP.M05.T96158125038t0000` (packed .dat bound certificate). -/
theorem lpT96158125038t0000 : LpTerminalCertifiedPinned "96158125038_t0000" :=
  ⟨Kepler.LP.M05.T96158125038t0000.pin⟩

/-- `140565321596_t0000`（easy_10#632）
M-05 pin: payload module `Kepler.LP.M05.T140565321596t0000` (packed .dat bound certificate). -/
theorem lpT140565321596t0000 : LpTerminalCertifiedPinned "140565321596_t0000" :=
  ⟨Kepler.LP.M05.T140565321596t0000.pin⟩

/-- `22572684674_t0000`（easy_10#633）
M-05 pin: payload module `Kepler.LP.M05.T22572684674t0000` (packed .dat bound certificate). -/
theorem lpT22572684674t0000 : LpTerminalCertifiedPinned "22572684674_t0000" :=
  ⟨Kepler.LP.M05.T22572684674t0000.pin⟩

/-- `112760912518_t0000`（easy_10#634）
M-05 pin: payload module `Kepler.LP.M05.T112760912518t0000` (packed .dat bound certificate). -/
theorem lpT112760912518t0000 : LpTerminalCertifiedPinned "112760912518_t0000" :=
  ⟨Kepler.LP.M05.T112760912518t0000.pin⟩

/-- `99576378697_t0000`（easy_10#635）
M-05 pin: payload module `Kepler.LP.M05.T99576378697t0000` (packed .dat bound certificate). -/
theorem lpT99576378697t0000 : LpTerminalCertifiedPinned "99576378697_t0000" :=
  ⟨Kepler.LP.M05.T99576378697t0000.pin⟩

/-- `115299065496_t0000`（easy_10#636）
M-05 pin: payload module `Kepler.LP.M05.T115299065496t0000` (packed .dat bound certificate). -/
theorem lpT115299065496t0000 : LpTerminalCertifiedPinned "115299065496_t0000" :=
  ⟨Kepler.LP.M05.T115299065496t0000.pin⟩

/-- `75145813643_t0000`（easy_10#637）
M-05 pin: payload module `Kepler.LP.M05.T75145813643t0000` (packed .dat bound certificate). -/
theorem lpT75145813643t0000 : LpTerminalCertifiedPinned "75145813643_t0000" :=
  ⟨Kepler.LP.M05.T75145813643t0000.pin⟩

/-- `120210685414_t0000`（easy_10#638）
M-05 pin: payload module `Kepler.LP.M05.T120210685414t0000` (packed .dat bound certificate). -/
theorem lpT120210685414t0000 : LpTerminalCertifiedPinned "120210685414_t0000" :=
  ⟨Kepler.LP.M05.T120210685414t0000.pin⟩

/-- `223658248514_t0000`（easy_10#639）
M-05 pin: payload module `Kepler.LP.M05.T223658248514t0000` (packed .dat bound certificate). -/
theorem lpT223658248514t0000 : LpTerminalCertifiedPinned "223658248514_t0000" :=
  ⟨Kepler.LP.M05.T223658248514t0000.pin⟩

/-- `222520514666_t0000`（easy_10#640）
M-05 pin: payload module `Kepler.LP.M05.T222520514666t0000` (packed .dat bound certificate). -/
theorem lpT222520514666t0000 : LpTerminalCertifiedPinned "222520514666_t0000" :=
  ⟨Kepler.LP.M05.T222520514666t0000.pin⟩

theorem lpAllRoot03Pinned : AllLpTerminalCertifiedPinned lpRootIds03 := by
  intro id hid
  simp only [lpRootIds03, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT196411068160t0000
  rcases hid with rfl | hid
  · exact lpT123954149437t0000
  rcases hid with rfl | hid
  · exact lpT15950966645t0000
  rcases hid with rfl | hid
  · exact lpT101360394776t0000
  rcases hid with rfl | hid
  · exact lpT75127208532t0000
  rcases hid with rfl | hid
  · exact lpT86627272414t0000
  rcases hid with rfl | hid
  · exact lpT46551476582t0000
  rcases hid with rfl | hid
  · exact lpT55896504335t0000
  rcases hid with rfl | hid
  · exact lpT100056720306t0000
  rcases hid with rfl | hid
  · exact lpT113832267049t0000
  rcases hid with rfl | hid
  · exact lpT40615100190t0000
  rcases hid with rfl | hid
  · exact lpT192625249390t0000
  rcases hid with rfl | hid
  · exact lpT180849906794t0000
  rcases hid with rfl | hid
  · exact lpT92784905865t0000
  rcases hid with rfl | hid
  · exact lpT154130295279t0000
  rcases hid with rfl | hid
  · exact lpT127591867358t0000
  rcases hid with rfl | hid
  · exact lpT249384941274t0000
  rcases hid with rfl | hid
  · exact lpT82227999596t0000
  rcases hid with rfl | hid
  · exact lpT224511102612t0000
  rcases hid with rfl | hid
  · exact lpT50734237156t0000
  rcases hid with rfl | hid
  · exact lpT168537220073t0000
  rcases hid with rfl | hid
  · exact lpT132563227136t0000
  rcases hid with rfl | hid
  · exact lpT103368826840t0000
  rcases hid with rfl | hid
  · exact lpT200338462068t0000
  rcases hid with rfl | hid
  · exact lpT47942912178t0000
  rcases hid with rfl | hid
  · exact lpT19764049881t0000
  rcases hid with rfl | hid
  · exact lpT20356780238t0000
  rcases hid with rfl | hid
  · exact lpT78438010790t0000
  rcases hid with rfl | hid
  · exact lpT104766508427t0000
  rcases hid with rfl | hid
  · exact lpT146720766686t0000
  rcases hid with rfl | hid
  · exact lpT143172855542t0000
  rcases hid with rfl | hid
  · exact lpT174642091881t0000
  rcases hid with rfl | hid
  · exact lpT155720303463t0000
  rcases hid with rfl | hid
  · exact lpT48522515762t0000
  rcases hid with rfl | hid
  · exact lpT179804900455t0000
  rcases hid with rfl | hid
  · exact lpT44702694445t0000
  rcases hid with rfl | hid
  · exact lpT122741248508t0000
  rcases hid with rfl | hid
  · exact lpT198129759490t0000
  rcases hid with rfl | hid
  · exact lpT59148923324t0000
  rcases hid with rfl | hid
  · exact lpT215560746320t0000
  rcases hid with rfl | hid
  · exact lpT66361061008t0000
  rcases hid with rfl | hid
  · exact lpT193854712403t0000
  rcases hid with rfl | hid
  · exact lpT226841345612t0000
  rcases hid with rfl | hid
  · exact lpT2766383037t0000
  rcases hid with rfl | hid
  · exact lpT161533647038t0000
  rcases hid with rfl | hid
  · exact lpT174966033909t0000
  rcases hid with rfl | hid
  · exact lpT145655423940t0000
  rcases hid with rfl | hid
  · exact lpT142524144031t0000
  rcases hid with rfl | hid
  · exact lpT129572627574t0000
  rcases hid with rfl | hid
  · exact lpT154819499538t0000
  rcases hid with rfl | hid
  · exact lpT10718607602t0000
  rcases hid with rfl | hid
  · exact lpT240878002400t0000
  rcases hid with rfl | hid
  · exact lpT183022091855t0000
  rcases hid with rfl | hid
  · exact lpT193918821210t0000
  rcases hid with rfl | hid
  · exact lpT72162776352t0000
  rcases hid with rfl | hid
  · exact lpT58822108876t0000
  rcases hid with rfl | hid
  · exact lpT71550359570t0000
  rcases hid with rfl | hid
  · exact lpT239605366586t0000
  rcases hid with rfl | hid
  · exact lpT225570469989t0000
  rcases hid with rfl | hid
  · exact lpT238745453336t0000
  rcases hid with rfl | hid
  · exact lpT209951535292t0000
  rcases hid with rfl | hid
  · exact lpT139216364415t0000
  rcases hid with rfl | hid
  · exact lpT193272175854t0000
  rcases hid with rfl | hid
  · exact lpT4814303831t0000
  rcases hid with rfl | hid
  · exact lpT213122977723t0000
  rcases hid with rfl | hid
  · exact lpT236683922493t0000
  rcases hid with rfl | hid
  · exact lpT19141390278t0000
  rcases hid with rfl | hid
  · exact lpT46874534702t0000
  rcases hid with rfl | hid
  · exact lpT87220426875t0000
  rcases hid with rfl | hid
  · exact lpT105656644538t0000
  rcases hid with rfl | hid
  · exact lpT240680200458t0000
  rcases hid with rfl | hid
  · exact lpT156116652342t0000
  rcases hid with rfl | hid
  · exact lpT87690903078t0000
  rcases hid with rfl | hid
  · exact lpT16490310801t0000
  rcases hid with rfl | hid
  · exact lpT161264151802t0000
  rcases hid with rfl | hid
  · exact lpT62852093427t0000
  rcases hid with rfl | hid
  · exact lpT70493997363t0000
  rcases hid with rfl | hid
  · exact lpT145508101267t0000
  rcases hid with rfl | hid
  · exact lpT65519592859t0000
  rcases hid with rfl | hid
  · exact lpT26301946136t0000
  rcases hid with rfl | hid
  · exact lpT87281119227t0000
  rcases hid with rfl | hid
  · exact lpT123814490735t0000
  rcases hid with rfl | hid
  · exact lpT243108518168t0000
  rcases hid with rfl | hid
  · exact lpT117299961216t0000
  rcases hid with rfl | hid
  · exact lpT174405442311t0000
  rcases hid with rfl | hid
  · exact lpT167026639182t0000
  rcases hid with rfl | hid
  · exact lpT139863776494t0000
  rcases hid with rfl | hid
  · exact lpT188142756794t0000
  rcases hid with rfl | hid
  · exact lpT111864968608t0000
  rcases hid with rfl | hid
  · exact lpT7990192328t0000
  rcases hid with rfl | hid
  · exact lpT7613052114t0000
  rcases hid with rfl | hid
  · exact lpT52177292595t0000
  rcases hid with rfl | hid
  · exact lpT37473722162t0000
  rcases hid with rfl | hid
  · exact lpT104635113319t0000
  rcases hid with rfl | hid
  · exact lpT182146647189t0000
  rcases hid with rfl | hid
  · exact lpT174823504422t0000
  rcases hid with rfl | hid
  · exact lpT110055883461t0000
  rcases hid with rfl | hid
  · exact lpT207032670067t0000
  rcases hid with rfl | hid
  · exact lpT10357579972t0000
  rcases hid with rfl | hid
  · exact lpT70927482919t0000
  rcases hid with rfl | hid
  · exact lpT116315629577t0000
  rcases hid with rfl | hid
  · exact lpT142961289591t0000
  rcases hid with rfl | hid
  · exact lpT208240987573t0000
  rcases hid with rfl | hid
  · exact lpT74783079532t0000
  rcases hid with rfl | hid
  · exact lpT183391857400t0000
  rcases hid with rfl | hid
  · exact lpT215409294429t0000
  rcases hid with rfl | hid
  · exact lpT215356797887t0000
  rcases hid with rfl | hid
  · exact lpT230832241243t0000
  rcases hid with rfl | hid
  · exact lpT200697116294t0000
  rcases hid with rfl | hid
  · exact lpT93613901750t0000
  rcases hid with rfl | hid
  · exact lpT117725066566t0000
  rcases hid with rfl | hid
  · exact lpT89799048046t0000
  rcases hid with rfl | hid
  · exact lpT48458140849t0000
  rcases hid with rfl | hid
  · exact lpT118064634009t0000
  rcases hid with rfl | hid
  · exact lpT56097557637t0000
  rcases hid with rfl | hid
  · exact lpT157917671640t0000
  rcases hid with rfl | hid
  · exact lpT169566759115t0000
  rcases hid with rfl | hid
  · exact lpT25668938960t0000
  rcases hid with rfl | hid
  · exact lpT183062243232t0000
  rcases hid with rfl | hid
  · exact lpT236222905358t0000
  rcases hid with rfl | hid
  · exact lpT103941854697t0000
  rcases hid with rfl | hid
  · exact lpT150331165888t0000
  rcases hid with rfl | hid
  · exact lpT98447970133t0000
  rcases hid with rfl | hid
  · exact lpT154358761726t0000
  rcases hid with rfl | hid
  · exact lpT76364175611t0000
  rcases hid with rfl | hid
  · exact lpT146171270036t0000
  rcases hid with rfl | hid
  · exact lpT11264400667t0000
  rcases hid with rfl | hid
  · exact lpT52472884785t0000
  rcases hid with rfl | hid
  · exact lpT154318367043t0000
  rcases hid with rfl | hid
  · exact lpT142817606845t0000
  rcases hid with rfl | hid
  · exact lpT210651057033t0000
  rcases hid with rfl | hid
  · exact lpT92112735777t0000
  rcases hid with rfl | hid
  · exact lpT204488290379t0000
  rcases hid with rfl | hid
  · exact lpT107212521923t0000
  rcases hid with rfl | hid
  · exact lpT10808510426t0000
  rcases hid with rfl | hid
  · exact lpT61820654268t0000
  rcases hid with rfl | hid
  · exact lpT165238168542t0000
  rcases hid with rfl | hid
  · exact lpT184731501812t0000
  rcases hid with rfl | hid
  · exact lpT54331884218t0000
  rcases hid with rfl | hid
  · exact lpT41363092169t0000
  rcases hid with rfl | hid
  · exact lpT138786534440t0000
  rcases hid with rfl | hid
  · exact lpT196049399557t0000
  rcases hid with rfl | hid
  · exact lpT42891795946t0000
  rcases hid with rfl | hid
  · exact lpT73000540703t0000
  rcases hid with rfl | hid
  · exact lpT6719632361t0000
  rcases hid with rfl | hid
  · exact lpT59082699380t0000
  rcases hid with rfl | hid
  · exact lpT180999740795t0000
  rcases hid with rfl | hid
  · exact lpT188625258812t0000
  rcases hid with rfl | hid
  · exact lpT172134572726t0000
  rcases hid with rfl | hid
  · exact lpT104986089309t0000
  rcases hid with rfl | hid
  · exact lpT190141779870t0000
  rcases hid with rfl | hid
  · exact lpT9693128832t0000
  rcases hid with rfl | hid
  · exact lpT229869104818t0000
  rcases hid with rfl | hid
  · exact lpT43143554406t0000
  rcases hid with rfl | hid
  · exact lpT85410202705t0000
  rcases hid with rfl | hid
  · exact lpT236194323690t0000
  rcases hid with rfl | hid
  · exact lpT186135835997t0000
  rcases hid with rfl | hid
  · exact lpT187725213756t0000
  rcases hid with rfl | hid
  · exact lpT79804216736t0000
  rcases hid with rfl | hid
  · exact lpT191210303527t0000
  rcases hid with rfl | hid
  · exact lpT183465381629t0000
  rcases hid with rfl | hid
  · exact lpT154149969387t0000
  rcases hid with rfl | hid
  · exact lpT7508969593t0000
  rcases hid with rfl | hid
  · exact lpT56104516980t0000
  rcases hid with rfl | hid
  · exact lpT164466538192t0000
  rcases hid with rfl | hid
  · exact lpT94453496257t0000
  rcases hid with rfl | hid
  · exact lpT126477277445t0000
  rcases hid with rfl | hid
  · exact lpT41667686865t0000
  rcases hid with rfl | hid
  · exact lpT109641018125t0000
  rcases hid with rfl | hid
  · exact lpT250364333460t0000
  rcases hid with rfl | hid
  · exact lpT143007207815t0000
  rcases hid with rfl | hid
  · exact lpT9265638565t0000
  rcases hid with rfl | hid
  · exact lpT113321801941t0000
  rcases hid with rfl | hid
  · exact lpT23168229843t0000
  rcases hid with rfl | hid
  · exact lpT168121763647t0000
  rcases hid with rfl | hid
  · exact lpT187110270550t0000
  rcases hid with rfl | hid
  · exact lpT138899821567t0000
  rcases hid with rfl | hid
  · exact lpT202900387695t0000
  rcases hid with rfl | hid
  · exact lpT48948868310t0000
  rcases hid with rfl | hid
  · exact lpT206379719373t0000
  rcases hid with rfl | hid
  · exact lpT28209254246t0000
  rcases hid with rfl | hid
  · exact lpT189385388085t0000
  rcases hid with rfl | hid
  · exact lpT44731207538t0000
  rcases hid with rfl | hid
  · exact lpT20447773559t0000
  rcases hid with rfl | hid
  · exact lpT174803976149t0000
  rcases hid with rfl | hid
  · exact lpT190271446927t0000
  rcases hid with rfl | hid
  · exact lpT44127777698t0000
  rcases hid with rfl | hid
  · exact lpT78990408893t0000
  rcases hid with rfl | hid
  · exact lpT85383604470t0000
  rcases hid with rfl | hid
  · exact lpT196477491308t0000
  rcases hid with rfl | hid
  · exact lpT217777020498t0000
  rcases hid with rfl | hid
  · exact lpT236860831942t0000
  rcases hid with rfl | hid
  · exact lpT179591422068t0000
  rcases hid with rfl | hid
  · exact lpT117004796014t0000
  rcases hid with rfl | hid
  · exact lpT160744524798t0000
  rcases hid with rfl | hid
  · exact lpT35823726101t0000
  rcases hid with rfl | hid
  · exact lpT142793184012t0000
  rcases hid with rfl | hid
  · exact lpT141089549855t0000
  rcases hid with rfl | hid
  · exact lpT222532653075t0000
  rcases hid with rfl | hid
  · exact lpT244131968422t0000
  rcases hid with rfl | hid
  · exact lpT133796006864t0000
  rcases hid with rfl | hid
  · exact lpT35751198667t0000
  rcases hid with rfl | hid
  · exact lpT99903158400t0000
  rcases hid with rfl | hid
  · exact lpT154888514074t0000
  rcases hid with rfl | hid
  · exact lpT73089486088t0000
  rcases hid with rfl | hid
  · exact lpT17684448090t0000
  rcases hid with rfl | hid
  · exact lpT2296533682t0000
  rcases hid with rfl | hid
  · exact lpT228563060691t0000
  rcases hid with rfl | hid
  · exact lpT237413952832t0000
  rcases hid with rfl | hid
  · exact lpT730691043t0000
  rcases hid with rfl | hid
  · exact lpT226251807965t0000
  rcases hid with rfl | hid
  · exact lpT62105683801t0000
  rcases hid with rfl | hid
  · exact lpT31717668129t0000
  rcases hid with rfl | hid
  · exact lpT100310061750t0000
  rcases hid with rfl | hid
  · exact lpT57773828288t0000
  rcases hid with rfl | hid
  · exact lpT99869838879t0000
  rcases hid with rfl | hid
  · exact lpT118388061000t0000
  rcases hid with rfl | hid
  · exact lpT160219691573t0000
  rcases hid with rfl | hid
  · exact lpT34742498145t0000
  rcases hid with rfl | hid
  · exact lpT18997566649t0000
  rcases hid with rfl | hid
  · exact lpT228138338402t0000
  rcases hid with rfl | hid
  · exact lpT106410367427t0000
  rcases hid with rfl | hid
  · exact lpT59170293018t0000
  rcases hid with rfl | hid
  · exact lpT53012616686t0000
  rcases hid with rfl | hid
  · exact lpT157325129079t0000
  rcases hid with rfl | hid
  · exact lpT51100667423t0000
  rcases hid with rfl | hid
  · exact lpT216855924793t0000
  rcases hid with rfl | hid
  · exact lpT30995481305t0000
  rcases hid with rfl | hid
  · exact lpT45780700177t0000
  rcases hid with rfl | hid
  · exact lpT216873556685t0000
  rcases hid with rfl | hid
  · exact lpT143598287215t0000
  rcases hid with rfl | hid
  · exact lpT204000254578t0000
  rcases hid with rfl | hid
  · exact lpT2547696654t0000
  rcases hid with rfl | hid
  · exact lpT83081568491t0000
  rcases hid with rfl | hid
  · exact lpT19974765462t0000
  rcases hid with rfl | hid
  · exact lpT150973063637t0000
  rcases hid with rfl | hid
  · exact lpT237816053030t0000
  rcases hid with rfl | hid
  · exact lpT123732838585t0000
  rcases hid with rfl | hid
  · exact lpT187122408694t0000
  rcases hid with rfl | hid
  · exact lpT137360852613t0000
  rcases hid with rfl | hid
  · exact lpT96158125038t0000
  rcases hid with rfl | hid
  · exact lpT140565321596t0000
  rcases hid with rfl | hid
  · exact lpT22572684674t0000
  rcases hid with rfl | hid
  · exact lpT112760912518t0000
  rcases hid with rfl | hid
  · exact lpT99576378697t0000
  rcases hid with rfl | hid
  · exact lpT115299065496t0000
  rcases hid with rfl | hid
  · exact lpT75145813643t0000
  rcases hid with rfl | hid
  · exact lpT120210685414t0000
  rcases hid with rfl | hid
  · exact lpT223658248514t0000
  rcases hid with rfl | hnil
  · exact lpT222520514666t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot03 : AllLpTerminalCertified lpRootIds03 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot03Pinned

end Kepler.Text.LP
