/-
  Kepler/Text/LP/LPLeafRoot58 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T113191436379t0000
import Kepler.LP.M05.T199314635139t0000
import Kepler.LP.M05.T121491088006t0000
import Kepler.LP.M05.T178633602712t0000
import Kepler.LP.M05.T70423869426t0000
import Kepler.LP.M05.T93133914492t0000
import Kepler.LP.M05.T208027463135t0000
import Kepler.LP.M05.T209493009540t0000
import Kepler.LP.M05.T10823063309t0000
import Kepler.LP.M05.T137262459479t0000
import Kepler.LP.M05.T246563146551t0000
import Kepler.LP.M05.T234923635320t0000
import Kepler.LP.M05.T190257668459t0000
import Kepler.LP.M05.T99452501088t0000
import Kepler.LP.M05.T162703508203t0000
import Kepler.LP.M05.T79836255944t0000
import Kepler.LP.M05.T42546151874t0000
import Kepler.LP.M05.T60231519703t0000
import Kepler.LP.M05.T44699762902t0000
import Kepler.LP.M05.T23149661539t0000
import Kepler.LP.M05.T203040359939t0000
import Kepler.LP.M05.T162474321611t0000
import Kepler.LP.M05.T90583543825t0000
import Kepler.LP.M05.T238476566159t0000
import Kepler.LP.M05.T78992999096t0000
import Kepler.LP.M05.T207663458723t0000
import Kepler.LP.M05.T174002825503t0000
import Kepler.LP.M05.T49957603275t0000
import Kepler.LP.M05.T232337821732t0000
import Kepler.LP.M05.T107217264005t0000
import Kepler.LP.M05.T240667998909t0000
import Kepler.LP.M05.T142117057999t0000
import Kepler.LP.M05.T243212337719t0000
import Kepler.LP.M05.T194785485034t0000
import Kepler.LP.M05.T206537406552t0000
import Kepler.LP.M05.T230203513540t0000
import Kepler.LP.M05.T126411578077t0000
import Kepler.LP.M05.T173167232496t0000
import Kepler.LP.M05.T9896328104t0000
import Kepler.LP.M05.T170325498621t0000
import Kepler.LP.M05.T28917957901t0000
import Kepler.LP.M05.T186704343558t0000
import Kepler.LP.M05.T250107328511t0000
import Kepler.LP.M05.T162175094219t0000
import Kepler.LP.M05.T197989974641t0000
import Kepler.LP.M05.T38781636612t0000
import Kepler.LP.M05.T34725191009t0000
import Kepler.LP.M05.T80749869783t0000
import Kepler.LP.M05.T117793436946t0000
import Kepler.LP.M05.T58991699260t0000
import Kepler.LP.M05.T12801317226t0000
import Kepler.LP.M05.T225452996764t0000
import Kepler.LP.M05.T206756661717t0000
import Kepler.LP.M05.T44922184159t0000
import Kepler.LP.M05.T53158635253t0000
import Kepler.LP.M05.T132468096942t0000
import Kepler.LP.M05.T170036035661t0000
import Kepler.LP.M05.T76993948975t0000
import Kepler.LP.M05.T120790385551t0000
import Kepler.LP.M05.T230688039569t0000
import Kepler.LP.M05.T102396199447t0000
import Kepler.LP.M05.T110554876172t0000
import Kepler.LP.M05.T241875449881t0000
import Kepler.LP.M05.T158546014601t0000
import Kepler.LP.M05.T82243427478t0000
import Kepler.LP.M05.T236114926067t0000
import Kepler.LP.M05.T193810512952t0000
import Kepler.LP.M05.T28642565377t0000
import Kepler.LP.M05.T130418531726t0000
import Kepler.LP.M05.T91193599125t0000
import Kepler.LP.M05.T189086739662t0000
import Kepler.LP.M05.T236174297449t0000
import Kepler.LP.M05.T215521752191t0000
import Kepler.LP.M05.T16330448683t0000
import Kepler.LP.M05.T120844175365t0000
import Kepler.LP.M05.T145942074980t0000
import Kepler.LP.M05.T24487323467t0000
import Kepler.LP.M05.T91041310800t0000
import Kepler.LP.M05.T2351009385t0000
import Kepler.LP.M05.T239858623909t0000
import Kepler.LP.M05.T113678005702t0000
import Kepler.LP.M05.T79080059909t0000
import Kepler.LP.M05.T134682281220t0000
import Kepler.LP.M05.T164895350607t0000
import Kepler.LP.M05.T32597786260t0000
import Kepler.LP.M05.T70381133867t0000
import Kepler.LP.M05.T250877996311t0000
import Kepler.LP.M05.T88603782344t0000
import Kepler.LP.M05.T44253548111t0000
import Kepler.LP.M05.T4620949823t0000
import Kepler.LP.M05.T129173519924t0000
import Kepler.LP.M05.T124178577269t0000
import Kepler.LP.M05.T134224092158t0000
import Kepler.LP.M05.T213205482917t0000
import Kepler.LP.M05.T215379996262t0000
import Kepler.LP.M05.T9298064833t0000
import Kepler.LP.M05.T120420173733t0000
import Kepler.LP.M05.T201032765393t0000
import Kepler.LP.M05.T241606695513t0000
import Kepler.LP.M05.T79962474876t0000
import Kepler.LP.M05.T204382658395t0000
import Kepler.LP.M05.T221237556730t0000
import Kepler.LP.M05.T211869832242t0000
import Kepler.LP.M05.T28547450495t0000
import Kepler.LP.M05.T188775765165t0000
import Kepler.LP.M05.T4793640517t0000
import Kepler.LP.M05.T65504892826t0000
import Kepler.LP.M05.T121906050723t0000
import Kepler.LP.M05.T142396875503t0000
import Kepler.LP.M05.T193053859383t0000
import Kepler.LP.M05.T142417123978t0000
import Kepler.LP.M05.T60632443863t0000
import Kepler.LP.M05.T215319211040t0000
import Kepler.LP.M05.T234722718761t0000
import Kepler.LP.M05.T99289470112t0000
import Kepler.LP.M05.T84805708571t0000
import Kepler.LP.M05.T203837806967t0000
import Kepler.LP.M05.T89650167933t0000
import Kepler.LP.M05.T101795798177t0000
import Kepler.LP.M05.T19839643721t0000
import Kepler.LP.M05.T235264802116t0000
import Kepler.LP.M05.T190339062706t0000
import Kepler.LP.M05.T79429498215t0000
import Kepler.LP.M05.T68340769295t0000
import Kepler.LP.M05.T26662670422t0000
import Kepler.LP.M05.T236763999918t0000
import Kepler.LP.M05.T24105305972t0000
import Kepler.LP.M05.T120186590642t0000
import Kepler.LP.M05.T118595264742t0000
import Kepler.LP.M05.T64794926306t0000
import Kepler.LP.M05.T245830579704t0000
import Kepler.LP.M05.T78463609045t0000
import Kepler.LP.M05.T159026301316t0000
import Kepler.LP.M05.T71177506149t0000
import Kepler.LP.M05.T247062525045t0000
import Kepler.LP.M05.T192061491235t0000
import Kepler.LP.M05.T49426005369t0000
import Kepler.LP.M05.T199977901787t0000
import Kepler.LP.M05.T78735255137t0000
import Kepler.LP.M05.T185996612049t0000
import Kepler.LP.M05.T43313181566t0000
import Kepler.LP.M05.T134520493711t0000
import Kepler.LP.M05.T191883407217t0000
import Kepler.LP.M05.T74666986761t0000
import Kepler.LP.M05.T149585833306t0000
import Kepler.LP.M05.T9982539946t0000
import Kepler.LP.M05.T174662300576t0000
import Kepler.LP.M05.T234155329307t0000
import Kepler.LP.M05.T13229163664t0000
import Kepler.LP.M05.T247120035918t0000
import Kepler.LP.M05.T114030130979t0000
import Kepler.LP.M05.T42551142939t0000
import Kepler.LP.M05.T125197417178t0000
import Kepler.LP.M05.T27594530273t0000
import Kepler.LP.M05.T12420907532t0000
import Kepler.LP.M05.T172473504066t0000
import Kepler.LP.M05.T54085858068t0000
import Kepler.LP.M05.T230736996071t0000
import Kepler.LP.M05.T195016732205t0000
import Kepler.LP.M05.T131590399045t0000
import Kepler.LP.M05.T233568880198t0000
import Kepler.LP.M05.T748415639t0000
import Kepler.LP.M05.T110640534744t0000
import Kepler.LP.M05.T218227223126t0000
import Kepler.LP.M05.T248944400548t0000
import Kepler.LP.M05.T71125391909t0000
import Kepler.LP.M05.T62299922760t0000
import Kepler.LP.M05.T100502922634t0000
import Kepler.LP.M05.T137161330850t0000
import Kepler.LP.M05.T241169139577t0000
import Kepler.LP.M05.T202022108320t0000
import Kepler.LP.M05.T226626950452t0000
import Kepler.LP.M05.T37468479120t0000
import Kepler.LP.M05.T153353314098t0000
import Kepler.LP.M05.T231567202550t0000
import Kepler.LP.M05.T219322828143t0000
import Kepler.LP.M05.T24547015300t0000
import Kepler.LP.M05.T205117733109t0000
import Kepler.LP.M05.T203448361919t0000
import Kepler.LP.M05.T78960149277t0000
import Kepler.LP.M05.T185588829169t0000
import Kepler.LP.M05.T173370390484t0000
import Kepler.LP.M05.T38380413155t0000
import Kepler.LP.M05.T16936111963t0000
import Kepler.LP.M05.T148346947919t0000
import Kepler.LP.M05.T234169436583t0000
import Kepler.LP.M05.T36575326295t0000
import Kepler.LP.M05.T230034825897t0000
import Kepler.LP.M05.T105853478555t0000
import Kepler.LP.M05.T197073363286t0000
import Kepler.LP.M05.T236676351237t0000
import Kepler.LP.M05.T130845235998t0000
import Kepler.LP.M05.T191308461669t0000
import Kepler.LP.M05.T45779163178t0000
import Kepler.LP.M05.T158072539949t0000
import Kepler.LP.M05.T44093974855t0000
import Kepler.LP.M05.T115342486786t0000
import Kepler.LP.M05.T15979187464t0000
import Kepler.LP.M05.T103006721781t0000
import Kepler.LP.M05.T164649362192t0000
import Kepler.LP.M05.T16470443763t0000
import Kepler.LP.M05.T67490009912t0000
import Kepler.LP.M05.T57602522951t0000
import Kepler.LP.M05.T186661460283t0000
import Kepler.LP.M05.T61425275254t0000
import Kepler.LP.M05.T121873712640t0000
import Kepler.LP.M05.T188585846502t0000
import Kepler.LP.M05.T131403455945t0000
import Kepler.LP.M05.T104409465852t0000
import Kepler.LP.M05.T250740674950t0000
import Kepler.LP.M05.T166388993312t0000
import Kepler.LP.M05.T181888900461t0000
import Kepler.LP.M05.T98251082162t0000
import Kepler.LP.M05.T149727643987t0000
import Kepler.LP.M05.T100122766843t0000
import Kepler.LP.M05.T183389543042t0000
import Kepler.LP.M05.T174114241893t0000
import Kepler.LP.M05.T68451136790t0000
import Kepler.LP.M05.T40051589297t0000
import Kepler.LP.M05.T195652066193t0000
import Kepler.LP.M05.T144663789010t0000
import Kepler.LP.M05.T108103897045t0000
import Kepler.LP.M05.T158989240379t0000
import Kepler.LP.M05.T15764978690t0000
import Kepler.LP.M05.T138672793094t0000
import Kepler.LP.M05.T123566874243t0000
import Kepler.LP.M05.T50041918770t0000
import Kepler.LP.M05.T180325916271t0000
import Kepler.LP.M05.T156441499145t0000
import Kepler.LP.M05.T246458155924t0000
import Kepler.LP.M05.T39956377005t0000
import Kepler.LP.M05.T17619663905t0000
import Kepler.LP.M05.T115597495557t0000
import Kepler.LP.M05.T16832568698t0000
import Kepler.LP.M05.T170500890609t0000
import Kepler.LP.M05.T115700830274t0000
import Kepler.LP.M05.T103745199808t0000
import Kepler.LP.M05.T105897801003t0000
import Kepler.LP.M05.T97678986391t0000
import Kepler.LP.M05.T124014803311t0000
import Kepler.LP.M05.T141324866813t0000
import Kepler.LP.M05.T27906924154t0000
import Kepler.LP.M05.T66970945276t0000
import Kepler.LP.M05.T60483061279t0000
import Kepler.LP.M05.T245854214525t0000
import Kepler.LP.M05.T80206804831t0000
import Kepler.LP.M05.T204704619076t0000
import Kepler.LP.M05.T158439784803t0000
import Kepler.LP.M05.T96553424836t0000
import Kepler.LP.M05.T67200821613t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `113191436379_t0000`（easy_4#465）
M-05 pin: payload module `Kepler.LP.M05.T113191436379t0000` (packed .dat bound certificate). -/
theorem lpT113191436379t0000 : LpTerminalCertifiedPinned "113191436379_t0000" :=
  ⟨Kepler.LP.M05.T113191436379t0000.pin⟩

/-- `199314635139_t0000`（easy_4#466）
M-05 pin: payload module `Kepler.LP.M05.T199314635139t0000` (packed .dat bound certificate). -/
theorem lpT199314635139t0000 : LpTerminalCertifiedPinned "199314635139_t0000" :=
  ⟨Kepler.LP.M05.T199314635139t0000.pin⟩

/-- `121491088006_t0000`（easy_4#467）
M-05 pin: payload module `Kepler.LP.M05.T121491088006t0000` (packed .dat bound certificate). -/
theorem lpT121491088006t0000 : LpTerminalCertifiedPinned "121491088006_t0000" :=
  ⟨Kepler.LP.M05.T121491088006t0000.pin⟩

/-- `178633602712_t0000`（easy_4#468）
M-05 pin: payload module `Kepler.LP.M05.T178633602712t0000` (packed .dat bound certificate). -/
theorem lpT178633602712t0000 : LpTerminalCertifiedPinned "178633602712_t0000" :=
  ⟨Kepler.LP.M05.T178633602712t0000.pin⟩

/-- `70423869426_t0000`（easy_4#469）
M-05 pin: payload module `Kepler.LP.M05.T70423869426t0000` (packed .dat bound certificate). -/
theorem lpT70423869426t0000 : LpTerminalCertifiedPinned "70423869426_t0000" :=
  ⟨Kepler.LP.M05.T70423869426t0000.pin⟩

/-- `93133914492_t0000`（easy_4#470）
M-05 pin: payload module `Kepler.LP.M05.T93133914492t0000` (packed .dat bound certificate). -/
theorem lpT93133914492t0000 : LpTerminalCertifiedPinned "93133914492_t0000" :=
  ⟨Kepler.LP.M05.T93133914492t0000.pin⟩

/-- `208027463135_t0000`（easy_4#471）
M-05 pin: payload module `Kepler.LP.M05.T208027463135t0000` (packed .dat bound certificate). -/
theorem lpT208027463135t0000 : LpTerminalCertifiedPinned "208027463135_t0000" :=
  ⟨Kepler.LP.M05.T208027463135t0000.pin⟩

/-- `209493009540_t0000`（easy_4#472）
M-05 pin: payload module `Kepler.LP.M05.T209493009540t0000` (packed .dat bound certificate). -/
theorem lpT209493009540t0000 : LpTerminalCertifiedPinned "209493009540_t0000" :=
  ⟨Kepler.LP.M05.T209493009540t0000.pin⟩

/-- `10823063309_t0000`（easy_4#473）
M-05 pin: payload module `Kepler.LP.M05.T10823063309t0000` (packed .dat bound certificate). -/
theorem lpT10823063309t0000 : LpTerminalCertifiedPinned "10823063309_t0000" :=
  ⟨Kepler.LP.M05.T10823063309t0000.pin⟩

/-- `137262459479_t0000`（easy_4#474）
M-05 pin: payload module `Kepler.LP.M05.T137262459479t0000` (packed .dat bound certificate). -/
theorem lpT137262459479t0000 : LpTerminalCertifiedPinned "137262459479_t0000" :=
  ⟨Kepler.LP.M05.T137262459479t0000.pin⟩

/-- `246563146551_t0000`（easy_4#475）
M-05 pin: payload module `Kepler.LP.M05.T246563146551t0000` (packed .dat bound certificate). -/
theorem lpT246563146551t0000 : LpTerminalCertifiedPinned "246563146551_t0000" :=
  ⟨Kepler.LP.M05.T246563146551t0000.pin⟩

/-- `234923635320_t0000`（easy_4#476）
M-05 pin: payload module `Kepler.LP.M05.T234923635320t0000` (packed .dat bound certificate). -/
theorem lpT234923635320t0000 : LpTerminalCertifiedPinned "234923635320_t0000" :=
  ⟨Kepler.LP.M05.T234923635320t0000.pin⟩

/-- `190257668459_t0000`（easy_4#477）
M-05 pin: payload module `Kepler.LP.M05.T190257668459t0000` (packed .dat bound certificate). -/
theorem lpT190257668459t0000 : LpTerminalCertifiedPinned "190257668459_t0000" :=
  ⟨Kepler.LP.M05.T190257668459t0000.pin⟩

/-- `99452501088_t0000`（easy_4#478）
M-05 pin: payload module `Kepler.LP.M05.T99452501088t0000` (packed .dat bound certificate). -/
theorem lpT99452501088t0000 : LpTerminalCertifiedPinned "99452501088_t0000" :=
  ⟨Kepler.LP.M05.T99452501088t0000.pin⟩

/-- `162703508203_t0000`（easy_4#479）
M-05 pin: payload module `Kepler.LP.M05.T162703508203t0000` (packed .dat bound certificate). -/
theorem lpT162703508203t0000 : LpTerminalCertifiedPinned "162703508203_t0000" :=
  ⟨Kepler.LP.M05.T162703508203t0000.pin⟩

/-- `79836255944_t0000`（easy_4#480）
M-05 pin: payload module `Kepler.LP.M05.T79836255944t0000` (packed .dat bound certificate). -/
theorem lpT79836255944t0000 : LpTerminalCertifiedPinned "79836255944_t0000" :=
  ⟨Kepler.LP.M05.T79836255944t0000.pin⟩

/-- `42546151874_t0000`（easy_4#481）
M-05 pin: payload module `Kepler.LP.M05.T42546151874t0000` (packed .dat bound certificate). -/
theorem lpT42546151874t0000 : LpTerminalCertifiedPinned "42546151874_t0000" :=
  ⟨Kepler.LP.M05.T42546151874t0000.pin⟩

/-- `60231519703_t0000`（easy_4#482）
M-05 pin: payload module `Kepler.LP.M05.T60231519703t0000` (packed .dat bound certificate). -/
theorem lpT60231519703t0000 : LpTerminalCertifiedPinned "60231519703_t0000" :=
  ⟨Kepler.LP.M05.T60231519703t0000.pin⟩

/-- `44699762902_t0000`（easy_4#483）
M-05 pin: payload module `Kepler.LP.M05.T44699762902t0000` (packed .dat bound certificate). -/
theorem lpT44699762902t0000 : LpTerminalCertifiedPinned "44699762902_t0000" :=
  ⟨Kepler.LP.M05.T44699762902t0000.pin⟩

/-- `23149661539_t0000`（easy_4#484）
M-05 pin: payload module `Kepler.LP.M05.T23149661539t0000` (packed .dat bound certificate). -/
theorem lpT23149661539t0000 : LpTerminalCertifiedPinned "23149661539_t0000" :=
  ⟨Kepler.LP.M05.T23149661539t0000.pin⟩

/-- `203040359939_t0000`（easy_4#485）
M-05 pin: payload module `Kepler.LP.M05.T203040359939t0000` (packed .dat bound certificate). -/
theorem lpT203040359939t0000 : LpTerminalCertifiedPinned "203040359939_t0000" :=
  ⟨Kepler.LP.M05.T203040359939t0000.pin⟩

/-- `162474321611_t0000`（easy_4#486）
M-05 pin: payload module `Kepler.LP.M05.T162474321611t0000` (packed .dat bound certificate). -/
theorem lpT162474321611t0000 : LpTerminalCertifiedPinned "162474321611_t0000" :=
  ⟨Kepler.LP.M05.T162474321611t0000.pin⟩

/-- `90583543825_t0000`（easy_4#487）
M-05 pin: payload module `Kepler.LP.M05.T90583543825t0000` (packed .dat bound certificate). -/
theorem lpT90583543825t0000 : LpTerminalCertifiedPinned "90583543825_t0000" :=
  ⟨Kepler.LP.M05.T90583543825t0000.pin⟩

/-- `238476566159_t0000`（easy_4#488）
M-05 pin: payload module `Kepler.LP.M05.T238476566159t0000` (packed .dat bound certificate). -/
theorem lpT238476566159t0000 : LpTerminalCertifiedPinned "238476566159_t0000" :=
  ⟨Kepler.LP.M05.T238476566159t0000.pin⟩

/-- `78992999096_t0000`（easy_4#489）
M-05 pin: payload module `Kepler.LP.M05.T78992999096t0000` (packed .dat bound certificate). -/
theorem lpT78992999096t0000 : LpTerminalCertifiedPinned "78992999096_t0000" :=
  ⟨Kepler.LP.M05.T78992999096t0000.pin⟩

/-- `207663458723_t0000`（easy_4#490）
M-05 pin: payload module `Kepler.LP.M05.T207663458723t0000` (packed .dat bound certificate). -/
theorem lpT207663458723t0000 : LpTerminalCertifiedPinned "207663458723_t0000" :=
  ⟨Kepler.LP.M05.T207663458723t0000.pin⟩

/-- `174002825503_t0000`（easy_4#491）
M-05 pin: payload module `Kepler.LP.M05.T174002825503t0000` (packed .dat bound certificate). -/
theorem lpT174002825503t0000 : LpTerminalCertifiedPinned "174002825503_t0000" :=
  ⟨Kepler.LP.M05.T174002825503t0000.pin⟩

/-- `49957603275_t0000`（easy_4#492）
M-05 pin: payload module `Kepler.LP.M05.T49957603275t0000` (packed .dat bound certificate). -/
theorem lpT49957603275t0000 : LpTerminalCertifiedPinned "49957603275_t0000" :=
  ⟨Kepler.LP.M05.T49957603275t0000.pin⟩

/-- `232337821732_t0000`（easy_4#493）
M-05 pin: payload module `Kepler.LP.M05.T232337821732t0000` (packed .dat bound certificate). -/
theorem lpT232337821732t0000 : LpTerminalCertifiedPinned "232337821732_t0000" :=
  ⟨Kepler.LP.M05.T232337821732t0000.pin⟩

/-- `107217264005_t0000`（easy_4#494）
M-05 pin: payload module `Kepler.LP.M05.T107217264005t0000` (packed .dat bound certificate). -/
theorem lpT107217264005t0000 : LpTerminalCertifiedPinned "107217264005_t0000" :=
  ⟨Kepler.LP.M05.T107217264005t0000.pin⟩

/-- `240667998909_t0000`（easy_4#495）
M-05 pin: payload module `Kepler.LP.M05.T240667998909t0000` (packed .dat bound certificate). -/
theorem lpT240667998909t0000 : LpTerminalCertifiedPinned "240667998909_t0000" :=
  ⟨Kepler.LP.M05.T240667998909t0000.pin⟩

/-- `142117057999_t0000`（easy_4#496）
M-05 pin: payload module `Kepler.LP.M05.T142117057999t0000` (packed .dat bound certificate). -/
theorem lpT142117057999t0000 : LpTerminalCertifiedPinned "142117057999_t0000" :=
  ⟨Kepler.LP.M05.T142117057999t0000.pin⟩

/-- `243212337719_t0000`（easy_4#497）
M-05 pin: payload module `Kepler.LP.M05.T243212337719t0000` (packed .dat bound certificate). -/
theorem lpT243212337719t0000 : LpTerminalCertifiedPinned "243212337719_t0000" :=
  ⟨Kepler.LP.M05.T243212337719t0000.pin⟩

/-- `194785485034_t0000`（easy_4#498）
M-05 pin: payload module `Kepler.LP.M05.T194785485034t0000` (packed .dat bound certificate). -/
theorem lpT194785485034t0000 : LpTerminalCertifiedPinned "194785485034_t0000" :=
  ⟨Kepler.LP.M05.T194785485034t0000.pin⟩

/-- `206537406552_t0000`（easy_4#499）
M-05 pin: payload module `Kepler.LP.M05.T206537406552t0000` (packed .dat bound certificate). -/
theorem lpT206537406552t0000 : LpTerminalCertifiedPinned "206537406552_t0000" :=
  ⟨Kepler.LP.M05.T206537406552t0000.pin⟩

/-- `230203513540_t0000`（easy_4#500）
M-05 pin: payload module `Kepler.LP.M05.T230203513540t0000` (packed .dat bound certificate). -/
theorem lpT230203513540t0000 : LpTerminalCertifiedPinned "230203513540_t0000" :=
  ⟨Kepler.LP.M05.T230203513540t0000.pin⟩

/-- `126411578077_t0000`（easy_4#501）
M-05 pin: payload module `Kepler.LP.M05.T126411578077t0000` (packed .dat bound certificate). -/
theorem lpT126411578077t0000 : LpTerminalCertifiedPinned "126411578077_t0000" :=
  ⟨Kepler.LP.M05.T126411578077t0000.pin⟩

/-- `173167232496_t0000`（easy_4#502）
M-05 pin: payload module `Kepler.LP.M05.T173167232496t0000` (packed .dat bound certificate). -/
theorem lpT173167232496t0000 : LpTerminalCertifiedPinned "173167232496_t0000" :=
  ⟨Kepler.LP.M05.T173167232496t0000.pin⟩

/-- `9896328104_t0000`（easy_4#503）
M-05 pin: payload module `Kepler.LP.M05.T9896328104t0000` (packed .dat bound certificate). -/
theorem lpT9896328104t0000 : LpTerminalCertifiedPinned "9896328104_t0000" :=
  ⟨Kepler.LP.M05.T9896328104t0000.pin⟩

/-- `170325498621_t0000`（easy_4#504）
M-05 pin: payload module `Kepler.LP.M05.T170325498621t0000` (packed .dat bound certificate). -/
theorem lpT170325498621t0000 : LpTerminalCertifiedPinned "170325498621_t0000" :=
  ⟨Kepler.LP.M05.T170325498621t0000.pin⟩

/-- `28917957901_t0000`（easy_4#505）
M-05 pin: payload module `Kepler.LP.M05.T28917957901t0000` (packed .dat bound certificate). -/
theorem lpT28917957901t0000 : LpTerminalCertifiedPinned "28917957901_t0000" :=
  ⟨Kepler.LP.M05.T28917957901t0000.pin⟩

/-- `186704343558_t0000`（easy_4#506）
M-05 pin: payload module `Kepler.LP.M05.T186704343558t0000` (packed .dat bound certificate). -/
theorem lpT186704343558t0000 : LpTerminalCertifiedPinned "186704343558_t0000" :=
  ⟨Kepler.LP.M05.T186704343558t0000.pin⟩

/-- `250107328511_t0000`（easy_4#507）
M-05 pin: payload module `Kepler.LP.M05.T250107328511t0000` (packed .dat bound certificate). -/
theorem lpT250107328511t0000 : LpTerminalCertifiedPinned "250107328511_t0000" :=
  ⟨Kepler.LP.M05.T250107328511t0000.pin⟩

/-- `162175094219_t0000`（easy_4#508）
M-05 pin: payload module `Kepler.LP.M05.T162175094219t0000` (packed .dat bound certificate). -/
theorem lpT162175094219t0000 : LpTerminalCertifiedPinned "162175094219_t0000" :=
  ⟨Kepler.LP.M05.T162175094219t0000.pin⟩

/-- `197989974641_t0000`（easy_4#509）
M-05 pin: payload module `Kepler.LP.M05.T197989974641t0000` (packed .dat bound certificate). -/
theorem lpT197989974641t0000 : LpTerminalCertifiedPinned "197989974641_t0000" :=
  ⟨Kepler.LP.M05.T197989974641t0000.pin⟩

/-- `38781636612_t0000`（easy_4#510）
M-05 pin: payload module `Kepler.LP.M05.T38781636612t0000` (packed .dat bound certificate). -/
theorem lpT38781636612t0000 : LpTerminalCertifiedPinned "38781636612_t0000" :=
  ⟨Kepler.LP.M05.T38781636612t0000.pin⟩

/-- `34725191009_t0000`（easy_4#511）
M-05 pin: payload module `Kepler.LP.M05.T34725191009t0000` (packed .dat bound certificate). -/
theorem lpT34725191009t0000 : LpTerminalCertifiedPinned "34725191009_t0000" :=
  ⟨Kepler.LP.M05.T34725191009t0000.pin⟩

/-- `80749869783_t0000`（easy_4#512）
M-05 pin: payload module `Kepler.LP.M05.T80749869783t0000` (packed .dat bound certificate). -/
theorem lpT80749869783t0000 : LpTerminalCertifiedPinned "80749869783_t0000" :=
  ⟨Kepler.LP.M05.T80749869783t0000.pin⟩

/-- `117793436946_t0000`（easy_4#513）
M-05 pin: payload module `Kepler.LP.M05.T117793436946t0000` (packed .dat bound certificate). -/
theorem lpT117793436946t0000 : LpTerminalCertifiedPinned "117793436946_t0000" :=
  ⟨Kepler.LP.M05.T117793436946t0000.pin⟩

/-- `58991699260_t0000`（easy_4#514）
M-05 pin: payload module `Kepler.LP.M05.T58991699260t0000` (packed .dat bound certificate). -/
theorem lpT58991699260t0000 : LpTerminalCertifiedPinned "58991699260_t0000" :=
  ⟨Kepler.LP.M05.T58991699260t0000.pin⟩

/-- `12801317226_t0000`（easy_4#515）
M-05 pin: payload module `Kepler.LP.M05.T12801317226t0000` (packed .dat bound certificate). -/
theorem lpT12801317226t0000 : LpTerminalCertifiedPinned "12801317226_t0000" :=
  ⟨Kepler.LP.M05.T12801317226t0000.pin⟩

/-- `225452996764_t0000`（easy_4#516）
M-05 pin: payload module `Kepler.LP.M05.T225452996764t0000` (packed .dat bound certificate). -/
theorem lpT225452996764t0000 : LpTerminalCertifiedPinned "225452996764_t0000" :=
  ⟨Kepler.LP.M05.T225452996764t0000.pin⟩

/-- `206756661717_t0000`（easy_4#517）
M-05 pin: payload module `Kepler.LP.M05.T206756661717t0000` (packed .dat bound certificate). -/
theorem lpT206756661717t0000 : LpTerminalCertifiedPinned "206756661717_t0000" :=
  ⟨Kepler.LP.M05.T206756661717t0000.pin⟩

/-- `44922184159_t0000`（easy_4#518）
M-05 pin: payload module `Kepler.LP.M05.T44922184159t0000` (packed .dat bound certificate). -/
theorem lpT44922184159t0000 : LpTerminalCertifiedPinned "44922184159_t0000" :=
  ⟨Kepler.LP.M05.T44922184159t0000.pin⟩

/-- `53158635253_t0000`（easy_4#519）
M-05 pin: payload module `Kepler.LP.M05.T53158635253t0000` (packed .dat bound certificate). -/
theorem lpT53158635253t0000 : LpTerminalCertifiedPinned "53158635253_t0000" :=
  ⟨Kepler.LP.M05.T53158635253t0000.pin⟩

/-- `132468096942_t0000`（easy_4#520）
M-05 pin: payload module `Kepler.LP.M05.T132468096942t0000` (packed .dat bound certificate). -/
theorem lpT132468096942t0000 : LpTerminalCertifiedPinned "132468096942_t0000" :=
  ⟨Kepler.LP.M05.T132468096942t0000.pin⟩

/-- `170036035661_t0000`（easy_4#521）
M-05 pin: payload module `Kepler.LP.M05.T170036035661t0000` (packed .dat bound certificate). -/
theorem lpT170036035661t0000 : LpTerminalCertifiedPinned "170036035661_t0000" :=
  ⟨Kepler.LP.M05.T170036035661t0000.pin⟩

/-- `76993948975_t0000`（easy_4#522）
M-05 pin: payload module `Kepler.LP.M05.T76993948975t0000` (packed .dat bound certificate). -/
theorem lpT76993948975t0000 : LpTerminalCertifiedPinned "76993948975_t0000" :=
  ⟨Kepler.LP.M05.T76993948975t0000.pin⟩

/-- `120790385551_t0000`（easy_4#523）
M-05 pin: payload module `Kepler.LP.M05.T120790385551t0000` (packed .dat bound certificate). -/
theorem lpT120790385551t0000 : LpTerminalCertifiedPinned "120790385551_t0000" :=
  ⟨Kepler.LP.M05.T120790385551t0000.pin⟩

/-- `230688039569_t0000`（easy_4#524）
M-05 pin: payload module `Kepler.LP.M05.T230688039569t0000` (packed .dat bound certificate). -/
theorem lpT230688039569t0000 : LpTerminalCertifiedPinned "230688039569_t0000" :=
  ⟨Kepler.LP.M05.T230688039569t0000.pin⟩

/-- `102396199447_t0000`（easy_4#525）
M-05 pin: payload module `Kepler.LP.M05.T102396199447t0000` (packed .dat bound certificate). -/
theorem lpT102396199447t0000 : LpTerminalCertifiedPinned "102396199447_t0000" :=
  ⟨Kepler.LP.M05.T102396199447t0000.pin⟩

/-- `110554876172_t0000`（easy_4#526）
M-05 pin: payload module `Kepler.LP.M05.T110554876172t0000` (packed .dat bound certificate). -/
theorem lpT110554876172t0000 : LpTerminalCertifiedPinned "110554876172_t0000" :=
  ⟨Kepler.LP.M05.T110554876172t0000.pin⟩

/-- `241875449881_t0000`（easy_4#527）
M-05 pin: payload module `Kepler.LP.M05.T241875449881t0000` (packed .dat bound certificate). -/
theorem lpT241875449881t0000 : LpTerminalCertifiedPinned "241875449881_t0000" :=
  ⟨Kepler.LP.M05.T241875449881t0000.pin⟩

/-- `158546014601_t0000`（easy_4#528）
M-05 pin: payload module `Kepler.LP.M05.T158546014601t0000` (packed .dat bound certificate). -/
theorem lpT158546014601t0000 : LpTerminalCertifiedPinned "158546014601_t0000" :=
  ⟨Kepler.LP.M05.T158546014601t0000.pin⟩

/-- `82243427478_t0000`（easy_4#529）
M-05 pin: payload module `Kepler.LP.M05.T82243427478t0000` (packed .dat bound certificate). -/
theorem lpT82243427478t0000 : LpTerminalCertifiedPinned "82243427478_t0000" :=
  ⟨Kepler.LP.M05.T82243427478t0000.pin⟩

/-- `236114926067_t0000`（easy_4#530）
M-05 pin: payload module `Kepler.LP.M05.T236114926067t0000` (packed .dat bound certificate). -/
theorem lpT236114926067t0000 : LpTerminalCertifiedPinned "236114926067_t0000" :=
  ⟨Kepler.LP.M05.T236114926067t0000.pin⟩

/-- `193810512952_t0000`（easy_4#531）
M-05 pin: payload module `Kepler.LP.M05.T193810512952t0000` (packed .dat bound certificate). -/
theorem lpT193810512952t0000 : LpTerminalCertifiedPinned "193810512952_t0000" :=
  ⟨Kepler.LP.M05.T193810512952t0000.pin⟩

/-- `28642565377_t0000`（easy_4#532）
M-05 pin: payload module `Kepler.LP.M05.T28642565377t0000` (packed .dat bound certificate). -/
theorem lpT28642565377t0000 : LpTerminalCertifiedPinned "28642565377_t0000" :=
  ⟨Kepler.LP.M05.T28642565377t0000.pin⟩

/-- `130418531726_t0000`（easy_4#533）
M-05 pin: payload module `Kepler.LP.M05.T130418531726t0000` (packed .dat bound certificate). -/
theorem lpT130418531726t0000 : LpTerminalCertifiedPinned "130418531726_t0000" :=
  ⟨Kepler.LP.M05.T130418531726t0000.pin⟩

/-- `91193599125_t0000`（easy_4#534）
M-05 pin: payload module `Kepler.LP.M05.T91193599125t0000` (packed .dat bound certificate). -/
theorem lpT91193599125t0000 : LpTerminalCertifiedPinned "91193599125_t0000" :=
  ⟨Kepler.LP.M05.T91193599125t0000.pin⟩

/-- `189086739662_t0000`（easy_4#535）
M-05 pin: payload module `Kepler.LP.M05.T189086739662t0000` (packed .dat bound certificate). -/
theorem lpT189086739662t0000 : LpTerminalCertifiedPinned "189086739662_t0000" :=
  ⟨Kepler.LP.M05.T189086739662t0000.pin⟩

/-- `236174297449_t0000`（easy_4#536）
M-05 pin: payload module `Kepler.LP.M05.T236174297449t0000` (packed .dat bound certificate). -/
theorem lpT236174297449t0000 : LpTerminalCertifiedPinned "236174297449_t0000" :=
  ⟨Kepler.LP.M05.T236174297449t0000.pin⟩

/-- `215521752191_t0000`（easy_4#537）
M-05 pin: payload module `Kepler.LP.M05.T215521752191t0000` (packed .dat bound certificate). -/
theorem lpT215521752191t0000 : LpTerminalCertifiedPinned "215521752191_t0000" :=
  ⟨Kepler.LP.M05.T215521752191t0000.pin⟩

/-- `16330448683_t0000`（easy_4#538）
M-05 pin: payload module `Kepler.LP.M05.T16330448683t0000` (packed .dat bound certificate). -/
theorem lpT16330448683t0000 : LpTerminalCertifiedPinned "16330448683_t0000" :=
  ⟨Kepler.LP.M05.T16330448683t0000.pin⟩

/-- `120844175365_t0000`（easy_4#539）
M-05 pin: payload module `Kepler.LP.M05.T120844175365t0000` (packed .dat bound certificate). -/
theorem lpT120844175365t0000 : LpTerminalCertifiedPinned "120844175365_t0000" :=
  ⟨Kepler.LP.M05.T120844175365t0000.pin⟩

/-- `145942074980_t0000`（easy_4#541）
M-05 pin: payload module `Kepler.LP.M05.T145942074980t0000` (packed .dat bound certificate). -/
theorem lpT145942074980t0000 : LpTerminalCertifiedPinned "145942074980_t0000" :=
  ⟨Kepler.LP.M05.T145942074980t0000.pin⟩

/-- `24487323467_t0000`（easy_4#542）
M-05 pin: payload module `Kepler.LP.M05.T24487323467t0000` (packed .dat bound certificate). -/
theorem lpT24487323467t0000 : LpTerminalCertifiedPinned "24487323467_t0000" :=
  ⟨Kepler.LP.M05.T24487323467t0000.pin⟩

/-- `91041310800_t0000`（easy_4#543）
M-05 pin: payload module `Kepler.LP.M05.T91041310800t0000` (packed .dat bound certificate). -/
theorem lpT91041310800t0000 : LpTerminalCertifiedPinned "91041310800_t0000" :=
  ⟨Kepler.LP.M05.T91041310800t0000.pin⟩

/-- `2351009385_t0000`（easy_4#544）
M-05 pin: payload module `Kepler.LP.M05.T2351009385t0000` (packed .dat bound certificate). -/
theorem lpT2351009385t0000 : LpTerminalCertifiedPinned "2351009385_t0000" :=
  ⟨Kepler.LP.M05.T2351009385t0000.pin⟩

/-- `239858623909_t0000`（easy_4#545）
M-05 pin: payload module `Kepler.LP.M05.T239858623909t0000` (packed .dat bound certificate). -/
theorem lpT239858623909t0000 : LpTerminalCertifiedPinned "239858623909_t0000" :=
  ⟨Kepler.LP.M05.T239858623909t0000.pin⟩

/-- `113678005702_t0000`（easy_4#546）
M-05 pin: payload module `Kepler.LP.M05.T113678005702t0000` (packed .dat bound certificate). -/
theorem lpT113678005702t0000 : LpTerminalCertifiedPinned "113678005702_t0000" :=
  ⟨Kepler.LP.M05.T113678005702t0000.pin⟩

/-- `79080059909_t0000`（easy_4#547）
M-05 pin: payload module `Kepler.LP.M05.T79080059909t0000` (packed .dat bound certificate). -/
theorem lpT79080059909t0000 : LpTerminalCertifiedPinned "79080059909_t0000" :=
  ⟨Kepler.LP.M05.T79080059909t0000.pin⟩

/-- `134682281220_t0000`（easy_4#548）
M-05 pin: payload module `Kepler.LP.M05.T134682281220t0000` (packed .dat bound certificate). -/
theorem lpT134682281220t0000 : LpTerminalCertifiedPinned "134682281220_t0000" :=
  ⟨Kepler.LP.M05.T134682281220t0000.pin⟩

/-- `164895350607_t0000`（easy_4#549）
M-05 pin: payload module `Kepler.LP.M05.T164895350607t0000` (packed .dat bound certificate). -/
theorem lpT164895350607t0000 : LpTerminalCertifiedPinned "164895350607_t0000" :=
  ⟨Kepler.LP.M05.T164895350607t0000.pin⟩

/-- `32597786260_t0000`（easy_4#550）
M-05 pin: payload module `Kepler.LP.M05.T32597786260t0000` (packed .dat bound certificate). -/
theorem lpT32597786260t0000 : LpTerminalCertifiedPinned "32597786260_t0000" :=
  ⟨Kepler.LP.M05.T32597786260t0000.pin⟩

/-- `70381133867_t0000`（easy_4#551）
M-05 pin: payload module `Kepler.LP.M05.T70381133867t0000` (packed .dat bound certificate). -/
theorem lpT70381133867t0000 : LpTerminalCertifiedPinned "70381133867_t0000" :=
  ⟨Kepler.LP.M05.T70381133867t0000.pin⟩

/-- `250877996311_t0000`（easy_4#552）
M-05 pin: payload module `Kepler.LP.M05.T250877996311t0000` (packed .dat bound certificate). -/
theorem lpT250877996311t0000 : LpTerminalCertifiedPinned "250877996311_t0000" :=
  ⟨Kepler.LP.M05.T250877996311t0000.pin⟩

/-- `88603782344_t0000`（easy_4#553）
M-05 pin: payload module `Kepler.LP.M05.T88603782344t0000` (packed .dat bound certificate). -/
theorem lpT88603782344t0000 : LpTerminalCertifiedPinned "88603782344_t0000" :=
  ⟨Kepler.LP.M05.T88603782344t0000.pin⟩

/-- `44253548111_t0000`（easy_4#554）
M-05 pin: payload module `Kepler.LP.M05.T44253548111t0000` (packed .dat bound certificate). -/
theorem lpT44253548111t0000 : LpTerminalCertifiedPinned "44253548111_t0000" :=
  ⟨Kepler.LP.M05.T44253548111t0000.pin⟩

/-- `4620949823_t0000`（easy_4#555）
M-05 pin: payload module `Kepler.LP.M05.T4620949823t0000` (packed .dat bound certificate). -/
theorem lpT4620949823t0000 : LpTerminalCertifiedPinned "4620949823_t0000" :=
  ⟨Kepler.LP.M05.T4620949823t0000.pin⟩

/-- `129173519924_t0000`（easy_4#556）
M-05 pin: payload module `Kepler.LP.M05.T129173519924t0000` (packed .dat bound certificate). -/
theorem lpT129173519924t0000 : LpTerminalCertifiedPinned "129173519924_t0000" :=
  ⟨Kepler.LP.M05.T129173519924t0000.pin⟩

/-- `124178577269_t0000`（easy_4#557）
M-05 pin: payload module `Kepler.LP.M05.T124178577269t0000` (packed .dat bound certificate). -/
theorem lpT124178577269t0000 : LpTerminalCertifiedPinned "124178577269_t0000" :=
  ⟨Kepler.LP.M05.T124178577269t0000.pin⟩

/-- `134224092158_t0000`（easy_4#558）
M-05 pin: payload module `Kepler.LP.M05.T134224092158t0000` (packed .dat bound certificate). -/
theorem lpT134224092158t0000 : LpTerminalCertifiedPinned "134224092158_t0000" :=
  ⟨Kepler.LP.M05.T134224092158t0000.pin⟩

/-- `213205482917_t0000`（easy_4#559）
M-05 pin: payload module `Kepler.LP.M05.T213205482917t0000` (packed .dat bound certificate). -/
theorem lpT213205482917t0000 : LpTerminalCertifiedPinned "213205482917_t0000" :=
  ⟨Kepler.LP.M05.T213205482917t0000.pin⟩

/-- `215379996262_t0000`（easy_4#560）
M-05 pin: payload module `Kepler.LP.M05.T215379996262t0000` (packed .dat bound certificate). -/
theorem lpT215379996262t0000 : LpTerminalCertifiedPinned "215379996262_t0000" :=
  ⟨Kepler.LP.M05.T215379996262t0000.pin⟩

/-- `9298064833_t0000`（easy_4#561）
M-05 pin: payload module `Kepler.LP.M05.T9298064833t0000` (packed .dat bound certificate). -/
theorem lpT9298064833t0000 : LpTerminalCertifiedPinned "9298064833_t0000" :=
  ⟨Kepler.LP.M05.T9298064833t0000.pin⟩

/-- `120420173733_t0000`（easy_4#562）
M-05 pin: payload module `Kepler.LP.M05.T120420173733t0000` (packed .dat bound certificate). -/
theorem lpT120420173733t0000 : LpTerminalCertifiedPinned "120420173733_t0000" :=
  ⟨Kepler.LP.M05.T120420173733t0000.pin⟩

/-- `201032765393_t0000`（easy_4#563）
M-05 pin: payload module `Kepler.LP.M05.T201032765393t0000` (packed .dat bound certificate). -/
theorem lpT201032765393t0000 : LpTerminalCertifiedPinned "201032765393_t0000" :=
  ⟨Kepler.LP.M05.T201032765393t0000.pin⟩

/-- `241606695513_t0000`（easy_4#564）
M-05 pin: payload module `Kepler.LP.M05.T241606695513t0000` (packed .dat bound certificate). -/
theorem lpT241606695513t0000 : LpTerminalCertifiedPinned "241606695513_t0000" :=
  ⟨Kepler.LP.M05.T241606695513t0000.pin⟩

/-- `79962474876_t0000`（easy_4#565）
M-05 pin: payload module `Kepler.LP.M05.T79962474876t0000` (packed .dat bound certificate). -/
theorem lpT79962474876t0000 : LpTerminalCertifiedPinned "79962474876_t0000" :=
  ⟨Kepler.LP.M05.T79962474876t0000.pin⟩

/-- `204382658395_t0000`（easy_4#566）
M-05 pin: payload module `Kepler.LP.M05.T204382658395t0000` (packed .dat bound certificate). -/
theorem lpT204382658395t0000 : LpTerminalCertifiedPinned "204382658395_t0000" :=
  ⟨Kepler.LP.M05.T204382658395t0000.pin⟩

/-- `221237556730_t0000`（easy_4#567）
M-05 pin: payload module `Kepler.LP.M05.T221237556730t0000` (packed .dat bound certificate). -/
theorem lpT221237556730t0000 : LpTerminalCertifiedPinned "221237556730_t0000" :=
  ⟨Kepler.LP.M05.T221237556730t0000.pin⟩

/-- `211869832242_t0000`（easy_4#568）
M-05 pin: payload module `Kepler.LP.M05.T211869832242t0000` (packed .dat bound certificate). -/
theorem lpT211869832242t0000 : LpTerminalCertifiedPinned "211869832242_t0000" :=
  ⟨Kepler.LP.M05.T211869832242t0000.pin⟩

/-- `28547450495_t0000`（easy_4#569）
M-05 pin: payload module `Kepler.LP.M05.T28547450495t0000` (packed .dat bound certificate). -/
theorem lpT28547450495t0000 : LpTerminalCertifiedPinned "28547450495_t0000" :=
  ⟨Kepler.LP.M05.T28547450495t0000.pin⟩

/-- `188775765165_t0000`（easy_4#570）
M-05 pin: payload module `Kepler.LP.M05.T188775765165t0000` (packed .dat bound certificate). -/
theorem lpT188775765165t0000 : LpTerminalCertifiedPinned "188775765165_t0000" :=
  ⟨Kepler.LP.M05.T188775765165t0000.pin⟩

/-- `4793640517_t0000`（easy_4#571）
M-05 pin: payload module `Kepler.LP.M05.T4793640517t0000` (packed .dat bound certificate). -/
theorem lpT4793640517t0000 : LpTerminalCertifiedPinned "4793640517_t0000" :=
  ⟨Kepler.LP.M05.T4793640517t0000.pin⟩

/-- `65504892826_t0000`（easy_4#572）
M-05 pin: payload module `Kepler.LP.M05.T65504892826t0000` (packed .dat bound certificate). -/
theorem lpT65504892826t0000 : LpTerminalCertifiedPinned "65504892826_t0000" :=
  ⟨Kepler.LP.M05.T65504892826t0000.pin⟩

/-- `121906050723_t0000`（easy_4#573）
M-05 pin: payload module `Kepler.LP.M05.T121906050723t0000` (packed .dat bound certificate). -/
theorem lpT121906050723t0000 : LpTerminalCertifiedPinned "121906050723_t0000" :=
  ⟨Kepler.LP.M05.T121906050723t0000.pin⟩

/-- `142396875503_t0000`（easy_4#574）
M-05 pin: payload module `Kepler.LP.M05.T142396875503t0000` (packed .dat bound certificate). -/
theorem lpT142396875503t0000 : LpTerminalCertifiedPinned "142396875503_t0000" :=
  ⟨Kepler.LP.M05.T142396875503t0000.pin⟩

/-- `193053859383_t0000`（easy_4#575）
M-05 pin: payload module `Kepler.LP.M05.T193053859383t0000` (packed .dat bound certificate). -/
theorem lpT193053859383t0000 : LpTerminalCertifiedPinned "193053859383_t0000" :=
  ⟨Kepler.LP.M05.T193053859383t0000.pin⟩

/-- `142417123978_t0000`（easy_4#576）
M-05 pin: payload module `Kepler.LP.M05.T142417123978t0000` (packed .dat bound certificate). -/
theorem lpT142417123978t0000 : LpTerminalCertifiedPinned "142417123978_t0000" :=
  ⟨Kepler.LP.M05.T142417123978t0000.pin⟩

/-- `60632443863_t0000`（easy_4#577）
M-05 pin: payload module `Kepler.LP.M05.T60632443863t0000` (packed .dat bound certificate). -/
theorem lpT60632443863t0000 : LpTerminalCertifiedPinned "60632443863_t0000" :=
  ⟨Kepler.LP.M05.T60632443863t0000.pin⟩

/-- `215319211040_t0000`（easy_4#578）
M-05 pin: payload module `Kepler.LP.M05.T215319211040t0000` (packed .dat bound certificate). -/
theorem lpT215319211040t0000 : LpTerminalCertifiedPinned "215319211040_t0000" :=
  ⟨Kepler.LP.M05.T215319211040t0000.pin⟩

/-- `234722718761_t0000`（easy_4#579）
M-05 pin: payload module `Kepler.LP.M05.T234722718761t0000` (packed .dat bound certificate). -/
theorem lpT234722718761t0000 : LpTerminalCertifiedPinned "234722718761_t0000" :=
  ⟨Kepler.LP.M05.T234722718761t0000.pin⟩

/-- `99289470112_t0000`（easy_4#580）
M-05 pin: payload module `Kepler.LP.M05.T99289470112t0000` (packed .dat bound certificate). -/
theorem lpT99289470112t0000 : LpTerminalCertifiedPinned "99289470112_t0000" :=
  ⟨Kepler.LP.M05.T99289470112t0000.pin⟩

/-- `84805708571_t0000`（easy_4#581）
M-05 pin: payload module `Kepler.LP.M05.T84805708571t0000` (packed .dat bound certificate). -/
theorem lpT84805708571t0000 : LpTerminalCertifiedPinned "84805708571_t0000" :=
  ⟨Kepler.LP.M05.T84805708571t0000.pin⟩

/-- `203837806967_t0000`（easy_4#582）
M-05 pin: payload module `Kepler.LP.M05.T203837806967t0000` (packed .dat bound certificate). -/
theorem lpT203837806967t0000 : LpTerminalCertifiedPinned "203837806967_t0000" :=
  ⟨Kepler.LP.M05.T203837806967t0000.pin⟩

/-- `89650167933_t0000`（easy_4#583）
M-05 pin: payload module `Kepler.LP.M05.T89650167933t0000` (packed .dat bound certificate). -/
theorem lpT89650167933t0000 : LpTerminalCertifiedPinned "89650167933_t0000" :=
  ⟨Kepler.LP.M05.T89650167933t0000.pin⟩

/-- `101795798177_t0000`（easy_4#584）
M-05 pin: payload module `Kepler.LP.M05.T101795798177t0000` (packed .dat bound certificate). -/
theorem lpT101795798177t0000 : LpTerminalCertifiedPinned "101795798177_t0000" :=
  ⟨Kepler.LP.M05.T101795798177t0000.pin⟩

/-- `19839643721_t0000`（easy_4#585）
M-05 pin: payload module `Kepler.LP.M05.T19839643721t0000` (packed .dat bound certificate). -/
theorem lpT19839643721t0000 : LpTerminalCertifiedPinned "19839643721_t0000" :=
  ⟨Kepler.LP.M05.T19839643721t0000.pin⟩

/-- `235264802116_t0000`（easy_4#586）
M-05 pin: payload module `Kepler.LP.M05.T235264802116t0000` (packed .dat bound certificate). -/
theorem lpT235264802116t0000 : LpTerminalCertifiedPinned "235264802116_t0000" :=
  ⟨Kepler.LP.M05.T235264802116t0000.pin⟩

/-- `190339062706_t0000`（easy_4#587）
M-05 pin: payload module `Kepler.LP.M05.T190339062706t0000` (packed .dat bound certificate). -/
theorem lpT190339062706t0000 : LpTerminalCertifiedPinned "190339062706_t0000" :=
  ⟨Kepler.LP.M05.T190339062706t0000.pin⟩

/-- `79429498215_t0000`（easy_4#588）
M-05 pin: payload module `Kepler.LP.M05.T79429498215t0000` (packed .dat bound certificate). -/
theorem lpT79429498215t0000 : LpTerminalCertifiedPinned "79429498215_t0000" :=
  ⟨Kepler.LP.M05.T79429498215t0000.pin⟩

/-- `68340769295_t0000`（easy_4#589）
M-05 pin: payload module `Kepler.LP.M05.T68340769295t0000` (packed .dat bound certificate). -/
theorem lpT68340769295t0000 : LpTerminalCertifiedPinned "68340769295_t0000" :=
  ⟨Kepler.LP.M05.T68340769295t0000.pin⟩

/-- `26662670422_t0000`（easy_4#590）
M-05 pin: payload module `Kepler.LP.M05.T26662670422t0000` (packed .dat bound certificate). -/
theorem lpT26662670422t0000 : LpTerminalCertifiedPinned "26662670422_t0000" :=
  ⟨Kepler.LP.M05.T26662670422t0000.pin⟩

/-- `236763999918_t0000`（easy_4#591）
M-05 pin: payload module `Kepler.LP.M05.T236763999918t0000` (packed .dat bound certificate). -/
theorem lpT236763999918t0000 : LpTerminalCertifiedPinned "236763999918_t0000" :=
  ⟨Kepler.LP.M05.T236763999918t0000.pin⟩

/-- `24105305972_t0000`（easy_4#592）
M-05 pin: payload module `Kepler.LP.M05.T24105305972t0000` (packed .dat bound certificate). -/
theorem lpT24105305972t0000 : LpTerminalCertifiedPinned "24105305972_t0000" :=
  ⟨Kepler.LP.M05.T24105305972t0000.pin⟩

/-- `120186590642_t0000`（easy_4#593）
M-05 pin: payload module `Kepler.LP.M05.T120186590642t0000` (packed .dat bound certificate). -/
theorem lpT120186590642t0000 : LpTerminalCertifiedPinned "120186590642_t0000" :=
  ⟨Kepler.LP.M05.T120186590642t0000.pin⟩

/-- `118595264742_t0000`（easy_4#594）
M-05 pin: payload module `Kepler.LP.M05.T118595264742t0000` (packed .dat bound certificate). -/
theorem lpT118595264742t0000 : LpTerminalCertifiedPinned "118595264742_t0000" :=
  ⟨Kepler.LP.M05.T118595264742t0000.pin⟩

/-- `64794926306_t0000`（easy_4#595）
M-05 pin: payload module `Kepler.LP.M05.T64794926306t0000` (packed .dat bound certificate). -/
theorem lpT64794926306t0000 : LpTerminalCertifiedPinned "64794926306_t0000" :=
  ⟨Kepler.LP.M05.T64794926306t0000.pin⟩

/-- `245830579704_t0000`（easy_4#596）
M-05 pin: payload module `Kepler.LP.M05.T245830579704t0000` (packed .dat bound certificate). -/
theorem lpT245830579704t0000 : LpTerminalCertifiedPinned "245830579704_t0000" :=
  ⟨Kepler.LP.M05.T245830579704t0000.pin⟩

/-- `78463609045_t0000`（easy_4#597）
M-05 pin: payload module `Kepler.LP.M05.T78463609045t0000` (packed .dat bound certificate). -/
theorem lpT78463609045t0000 : LpTerminalCertifiedPinned "78463609045_t0000" :=
  ⟨Kepler.LP.M05.T78463609045t0000.pin⟩

/-- `159026301316_t0000`（easy_4#598）
M-05 pin: payload module `Kepler.LP.M05.T159026301316t0000` (packed .dat bound certificate). -/
theorem lpT159026301316t0000 : LpTerminalCertifiedPinned "159026301316_t0000" :=
  ⟨Kepler.LP.M05.T159026301316t0000.pin⟩

/-- `71177506149_t0000`（easy_4#599）
M-05 pin: payload module `Kepler.LP.M05.T71177506149t0000` (packed .dat bound certificate). -/
theorem lpT71177506149t0000 : LpTerminalCertifiedPinned "71177506149_t0000" :=
  ⟨Kepler.LP.M05.T71177506149t0000.pin⟩

/-- `247062525045_t0000`（easy_4#601）
M-05 pin: payload module `Kepler.LP.M05.T247062525045t0000` (packed .dat bound certificate). -/
theorem lpT247062525045t0000 : LpTerminalCertifiedPinned "247062525045_t0000" :=
  ⟨Kepler.LP.M05.T247062525045t0000.pin⟩

/-- `192061491235_t0000`（easy_4#602）
M-05 pin: payload module `Kepler.LP.M05.T192061491235t0000` (packed .dat bound certificate). -/
theorem lpT192061491235t0000 : LpTerminalCertifiedPinned "192061491235_t0000" :=
  ⟨Kepler.LP.M05.T192061491235t0000.pin⟩

/-- `49426005369_t0000`（easy_4#603）
M-05 pin: payload module `Kepler.LP.M05.T49426005369t0000` (packed .dat bound certificate). -/
theorem lpT49426005369t0000 : LpTerminalCertifiedPinned "49426005369_t0000" :=
  ⟨Kepler.LP.M05.T49426005369t0000.pin⟩

/-- `199977901787_t0000`（easy_4#604）
M-05 pin: payload module `Kepler.LP.M05.T199977901787t0000` (packed .dat bound certificate). -/
theorem lpT199977901787t0000 : LpTerminalCertifiedPinned "199977901787_t0000" :=
  ⟨Kepler.LP.M05.T199977901787t0000.pin⟩

/-- `78735255137_t0000`（easy_4#605）
M-05 pin: payload module `Kepler.LP.M05.T78735255137t0000` (packed .dat bound certificate). -/
theorem lpT78735255137t0000 : LpTerminalCertifiedPinned "78735255137_t0000" :=
  ⟨Kepler.LP.M05.T78735255137t0000.pin⟩

/-- `185996612049_t0000`（easy_4#606）
M-05 pin: payload module `Kepler.LP.M05.T185996612049t0000` (packed .dat bound certificate). -/
theorem lpT185996612049t0000 : LpTerminalCertifiedPinned "185996612049_t0000" :=
  ⟨Kepler.LP.M05.T185996612049t0000.pin⟩

/-- `43313181566_t0000`（easy_4#607）
M-05 pin: payload module `Kepler.LP.M05.T43313181566t0000` (packed .dat bound certificate). -/
theorem lpT43313181566t0000 : LpTerminalCertifiedPinned "43313181566_t0000" :=
  ⟨Kepler.LP.M05.T43313181566t0000.pin⟩

/-- `134520493711_t0000`（easy_4#608）
M-05 pin: payload module `Kepler.LP.M05.T134520493711t0000` (packed .dat bound certificate). -/
theorem lpT134520493711t0000 : LpTerminalCertifiedPinned "134520493711_t0000" :=
  ⟨Kepler.LP.M05.T134520493711t0000.pin⟩

/-- `191883407217_t0000`（easy_4#609）
M-05 pin: payload module `Kepler.LP.M05.T191883407217t0000` (packed .dat bound certificate). -/
theorem lpT191883407217t0000 : LpTerminalCertifiedPinned "191883407217_t0000" :=
  ⟨Kepler.LP.M05.T191883407217t0000.pin⟩

/-- `74666986761_t0000`（easy_4#610）
M-05 pin: payload module `Kepler.LP.M05.T74666986761t0000` (packed .dat bound certificate). -/
theorem lpT74666986761t0000 : LpTerminalCertifiedPinned "74666986761_t0000" :=
  ⟨Kepler.LP.M05.T74666986761t0000.pin⟩

/-- `149585833306_t0000`（easy_4#611）
M-05 pin: payload module `Kepler.LP.M05.T149585833306t0000` (packed .dat bound certificate). -/
theorem lpT149585833306t0000 : LpTerminalCertifiedPinned "149585833306_t0000" :=
  ⟨Kepler.LP.M05.T149585833306t0000.pin⟩

/-- `9982539946_t0000`（easy_4#612）
M-05 pin: payload module `Kepler.LP.M05.T9982539946t0000` (packed .dat bound certificate). -/
theorem lpT9982539946t0000 : LpTerminalCertifiedPinned "9982539946_t0000" :=
  ⟨Kepler.LP.M05.T9982539946t0000.pin⟩

/-- `174662300576_t0000`（easy_4#613）
M-05 pin: payload module `Kepler.LP.M05.T174662300576t0000` (packed .dat bound certificate). -/
theorem lpT174662300576t0000 : LpTerminalCertifiedPinned "174662300576_t0000" :=
  ⟨Kepler.LP.M05.T174662300576t0000.pin⟩

/-- `234155329307_t0000`（easy_4#614）
M-05 pin: payload module `Kepler.LP.M05.T234155329307t0000` (packed .dat bound certificate). -/
theorem lpT234155329307t0000 : LpTerminalCertifiedPinned "234155329307_t0000" :=
  ⟨Kepler.LP.M05.T234155329307t0000.pin⟩

/-- `13229163664_t0000`（easy_4#615）
M-05 pin: payload module `Kepler.LP.M05.T13229163664t0000` (packed .dat bound certificate). -/
theorem lpT13229163664t0000 : LpTerminalCertifiedPinned "13229163664_t0000" :=
  ⟨Kepler.LP.M05.T13229163664t0000.pin⟩

/-- `247120035918_t0000`（easy_4#616）
M-05 pin: payload module `Kepler.LP.M05.T247120035918t0000` (packed .dat bound certificate). -/
theorem lpT247120035918t0000 : LpTerminalCertifiedPinned "247120035918_t0000" :=
  ⟨Kepler.LP.M05.T247120035918t0000.pin⟩

/-- `114030130979_t0000`（easy_4#617）
M-05 pin: payload module `Kepler.LP.M05.T114030130979t0000` (packed .dat bound certificate). -/
theorem lpT114030130979t0000 : LpTerminalCertifiedPinned "114030130979_t0000" :=
  ⟨Kepler.LP.M05.T114030130979t0000.pin⟩

/-- `42551142939_t0000`（easy_4#618）
M-05 pin: payload module `Kepler.LP.M05.T42551142939t0000` (packed .dat bound certificate). -/
theorem lpT42551142939t0000 : LpTerminalCertifiedPinned "42551142939_t0000" :=
  ⟨Kepler.LP.M05.T42551142939t0000.pin⟩

/-- `125197417178_t0000`（easy_4#619）
M-05 pin: payload module `Kepler.LP.M05.T125197417178t0000` (packed .dat bound certificate). -/
theorem lpT125197417178t0000 : LpTerminalCertifiedPinned "125197417178_t0000" :=
  ⟨Kepler.LP.M05.T125197417178t0000.pin⟩

/-- `27594530273_t0000`（easy_4#620）
M-05 pin: payload module `Kepler.LP.M05.T27594530273t0000` (packed .dat bound certificate). -/
theorem lpT27594530273t0000 : LpTerminalCertifiedPinned "27594530273_t0000" :=
  ⟨Kepler.LP.M05.T27594530273t0000.pin⟩

/-- `12420907532_t0000`（easy_4#621）
M-05 pin: payload module `Kepler.LP.M05.T12420907532t0000` (packed .dat bound certificate). -/
theorem lpT12420907532t0000 : LpTerminalCertifiedPinned "12420907532_t0000" :=
  ⟨Kepler.LP.M05.T12420907532t0000.pin⟩

/-- `172473504066_t0000`（easy_4#622）
M-05 pin: payload module `Kepler.LP.M05.T172473504066t0000` (packed .dat bound certificate). -/
theorem lpT172473504066t0000 : LpTerminalCertifiedPinned "172473504066_t0000" :=
  ⟨Kepler.LP.M05.T172473504066t0000.pin⟩

/-- `54085858068_t0000`（easy_4#623）
M-05 pin: payload module `Kepler.LP.M05.T54085858068t0000` (packed .dat bound certificate). -/
theorem lpT54085858068t0000 : LpTerminalCertifiedPinned "54085858068_t0000" :=
  ⟨Kepler.LP.M05.T54085858068t0000.pin⟩

/-- `230736996071_t0000`（easy_4#624）
M-05 pin: payload module `Kepler.LP.M05.T230736996071t0000` (packed .dat bound certificate). -/
theorem lpT230736996071t0000 : LpTerminalCertifiedPinned "230736996071_t0000" :=
  ⟨Kepler.LP.M05.T230736996071t0000.pin⟩

/-- `195016732205_t0000`（easy_4#625）
M-05 pin: payload module `Kepler.LP.M05.T195016732205t0000` (packed .dat bound certificate). -/
theorem lpT195016732205t0000 : LpTerminalCertifiedPinned "195016732205_t0000" :=
  ⟨Kepler.LP.M05.T195016732205t0000.pin⟩

/-- `131590399045_t0000`（easy_4#626）
M-05 pin: payload module `Kepler.LP.M05.T131590399045t0000` (packed .dat bound certificate). -/
theorem lpT131590399045t0000 : LpTerminalCertifiedPinned "131590399045_t0000" :=
  ⟨Kepler.LP.M05.T131590399045t0000.pin⟩

/-- `233568880198_t0000`（easy_4#627）
M-05 pin: payload module `Kepler.LP.M05.T233568880198t0000` (packed .dat bound certificate). -/
theorem lpT233568880198t0000 : LpTerminalCertifiedPinned "233568880198_t0000" :=
  ⟨Kepler.LP.M05.T233568880198t0000.pin⟩

/-- `748415639_t0000`（easy_4#628）
M-05 pin: payload module `Kepler.LP.M05.T748415639t0000` (packed .dat bound certificate). -/
theorem lpT748415639t0000 : LpTerminalCertifiedPinned "748415639_t0000" :=
  ⟨Kepler.LP.M05.T748415639t0000.pin⟩

/-- `110640534744_t0000`（easy_4#629）
M-05 pin: payload module `Kepler.LP.M05.T110640534744t0000` (packed .dat bound certificate). -/
theorem lpT110640534744t0000 : LpTerminalCertifiedPinned "110640534744_t0000" :=
  ⟨Kepler.LP.M05.T110640534744t0000.pin⟩

/-- `218227223126_t0000`（easy_4#631）
M-05 pin: payload module `Kepler.LP.M05.T218227223126t0000` (packed .dat bound certificate). -/
theorem lpT218227223126t0000 : LpTerminalCertifiedPinned "218227223126_t0000" :=
  ⟨Kepler.LP.M05.T218227223126t0000.pin⟩

/-- `248944400548_t0000`（easy_4#632）
M-05 pin: payload module `Kepler.LP.M05.T248944400548t0000` (packed .dat bound certificate). -/
theorem lpT248944400548t0000 : LpTerminalCertifiedPinned "248944400548_t0000" :=
  ⟨Kepler.LP.M05.T248944400548t0000.pin⟩

/-- `71125391909_t0000`（easy_4#633）
M-05 pin: payload module `Kepler.LP.M05.T71125391909t0000` (packed .dat bound certificate). -/
theorem lpT71125391909t0000 : LpTerminalCertifiedPinned "71125391909_t0000" :=
  ⟨Kepler.LP.M05.T71125391909t0000.pin⟩

/-- `62299922760_t0000`（easy_4#634）
M-05 pin: payload module `Kepler.LP.M05.T62299922760t0000` (packed .dat bound certificate). -/
theorem lpT62299922760t0000 : LpTerminalCertifiedPinned "62299922760_t0000" :=
  ⟨Kepler.LP.M05.T62299922760t0000.pin⟩

/-- `100502922634_t0000`（easy_4#635）
M-05 pin: payload module `Kepler.LP.M05.T100502922634t0000` (packed .dat bound certificate). -/
theorem lpT100502922634t0000 : LpTerminalCertifiedPinned "100502922634_t0000" :=
  ⟨Kepler.LP.M05.T100502922634t0000.pin⟩

/-- `137161330850_t0000`（easy_4#636）
M-05 pin: payload module `Kepler.LP.M05.T137161330850t0000` (packed .dat bound certificate). -/
theorem lpT137161330850t0000 : LpTerminalCertifiedPinned "137161330850_t0000" :=
  ⟨Kepler.LP.M05.T137161330850t0000.pin⟩

/-- `241169139577_t0000`（easy_4#637）
M-05 pin: payload module `Kepler.LP.M05.T241169139577t0000` (packed .dat bound certificate). -/
theorem lpT241169139577t0000 : LpTerminalCertifiedPinned "241169139577_t0000" :=
  ⟨Kepler.LP.M05.T241169139577t0000.pin⟩

/-- `202022108320_t0000`（easy_4#638）
M-05 pin: payload module `Kepler.LP.M05.T202022108320t0000` (packed .dat bound certificate). -/
theorem lpT202022108320t0000 : LpTerminalCertifiedPinned "202022108320_t0000" :=
  ⟨Kepler.LP.M05.T202022108320t0000.pin⟩

/-- `226626950452_t0000`（easy_4#639）
M-05 pin: payload module `Kepler.LP.M05.T226626950452t0000` (packed .dat bound certificate). -/
theorem lpT226626950452t0000 : LpTerminalCertifiedPinned "226626950452_t0000" :=
  ⟨Kepler.LP.M05.T226626950452t0000.pin⟩

/-- `37468479120_t0000`（easy_4#640）
M-05 pin: payload module `Kepler.LP.M05.T37468479120t0000` (packed .dat bound certificate). -/
theorem lpT37468479120t0000 : LpTerminalCertifiedPinned "37468479120_t0000" :=
  ⟨Kepler.LP.M05.T37468479120t0000.pin⟩

/-- `153353314098_t0000`（easy_4#641）
M-05 pin: payload module `Kepler.LP.M05.T153353314098t0000` (packed .dat bound certificate). -/
theorem lpT153353314098t0000 : LpTerminalCertifiedPinned "153353314098_t0000" :=
  ⟨Kepler.LP.M05.T153353314098t0000.pin⟩

/-- `231567202550_t0000`（easy_4#642）
M-05 pin: payload module `Kepler.LP.M05.T231567202550t0000` (packed .dat bound certificate). -/
theorem lpT231567202550t0000 : LpTerminalCertifiedPinned "231567202550_t0000" :=
  ⟨Kepler.LP.M05.T231567202550t0000.pin⟩

/-- `219322828143_t0000`（easy_4#643）
M-05 pin: payload module `Kepler.LP.M05.T219322828143t0000` (packed .dat bound certificate). -/
theorem lpT219322828143t0000 : LpTerminalCertifiedPinned "219322828143_t0000" :=
  ⟨Kepler.LP.M05.T219322828143t0000.pin⟩

/-- `24547015300_t0000`（easy_4#644）
M-05 pin: payload module `Kepler.LP.M05.T24547015300t0000` (packed .dat bound certificate). -/
theorem lpT24547015300t0000 : LpTerminalCertifiedPinned "24547015300_t0000" :=
  ⟨Kepler.LP.M05.T24547015300t0000.pin⟩

/-- `205117733109_t0000`（easy_4#645）
M-05 pin: payload module `Kepler.LP.M05.T205117733109t0000` (packed .dat bound certificate). -/
theorem lpT205117733109t0000 : LpTerminalCertifiedPinned "205117733109_t0000" :=
  ⟨Kepler.LP.M05.T205117733109t0000.pin⟩

/-- `203448361919_t0000`（easy_4#646）
M-05 pin: payload module `Kepler.LP.M05.T203448361919t0000` (packed .dat bound certificate). -/
theorem lpT203448361919t0000 : LpTerminalCertifiedPinned "203448361919_t0000" :=
  ⟨Kepler.LP.M05.T203448361919t0000.pin⟩

/-- `78960149277_t0000`（easy_4#647）
M-05 pin: payload module `Kepler.LP.M05.T78960149277t0000` (packed .dat bound certificate). -/
theorem lpT78960149277t0000 : LpTerminalCertifiedPinned "78960149277_t0000" :=
  ⟨Kepler.LP.M05.T78960149277t0000.pin⟩

/-- `185588829169_t0000`（easy_4#648）
M-05 pin: payload module `Kepler.LP.M05.T185588829169t0000` (packed .dat bound certificate). -/
theorem lpT185588829169t0000 : LpTerminalCertifiedPinned "185588829169_t0000" :=
  ⟨Kepler.LP.M05.T185588829169t0000.pin⟩

/-- `173370390484_t0000`（easy_4#649）
M-05 pin: payload module `Kepler.LP.M05.T173370390484t0000` (packed .dat bound certificate). -/
theorem lpT173370390484t0000 : LpTerminalCertifiedPinned "173370390484_t0000" :=
  ⟨Kepler.LP.M05.T173370390484t0000.pin⟩

/-- `38380413155_t0000`（easy_4#650）
M-05 pin: payload module `Kepler.LP.M05.T38380413155t0000` (packed .dat bound certificate). -/
theorem lpT38380413155t0000 : LpTerminalCertifiedPinned "38380413155_t0000" :=
  ⟨Kepler.LP.M05.T38380413155t0000.pin⟩

/-- `16936111963_t0000`（easy_4#651）
M-05 pin: payload module `Kepler.LP.M05.T16936111963t0000` (packed .dat bound certificate). -/
theorem lpT16936111963t0000 : LpTerminalCertifiedPinned "16936111963_t0000" :=
  ⟨Kepler.LP.M05.T16936111963t0000.pin⟩

/-- `148346947919_t0000`（easy_4#652）
M-05 pin: payload module `Kepler.LP.M05.T148346947919t0000` (packed .dat bound certificate). -/
theorem lpT148346947919t0000 : LpTerminalCertifiedPinned "148346947919_t0000" :=
  ⟨Kepler.LP.M05.T148346947919t0000.pin⟩

/-- `234169436583_t0000`（easy_4#653）
M-05 pin: payload module `Kepler.LP.M05.T234169436583t0000` (packed .dat bound certificate). -/
theorem lpT234169436583t0000 : LpTerminalCertifiedPinned "234169436583_t0000" :=
  ⟨Kepler.LP.M05.T234169436583t0000.pin⟩

/-- `36575326295_t0000`（easy_4#654）
M-05 pin: payload module `Kepler.LP.M05.T36575326295t0000` (packed .dat bound certificate). -/
theorem lpT36575326295t0000 : LpTerminalCertifiedPinned "36575326295_t0000" :=
  ⟨Kepler.LP.M05.T36575326295t0000.pin⟩

/-- `230034825897_t0000`（easy_4#655）
M-05 pin: payload module `Kepler.LP.M05.T230034825897t0000` (packed .dat bound certificate). -/
theorem lpT230034825897t0000 : LpTerminalCertifiedPinned "230034825897_t0000" :=
  ⟨Kepler.LP.M05.T230034825897t0000.pin⟩

/-- `105853478555_t0000`（easy_4#656）
M-05 pin: payload module `Kepler.LP.M05.T105853478555t0000` (packed .dat bound certificate). -/
theorem lpT105853478555t0000 : LpTerminalCertifiedPinned "105853478555_t0000" :=
  ⟨Kepler.LP.M05.T105853478555t0000.pin⟩

/-- `197073363286_t0000`（easy_4#657）
M-05 pin: payload module `Kepler.LP.M05.T197073363286t0000` (packed .dat bound certificate). -/
theorem lpT197073363286t0000 : LpTerminalCertifiedPinned "197073363286_t0000" :=
  ⟨Kepler.LP.M05.T197073363286t0000.pin⟩

/-- `236676351237_t0000`（easy_4#658）
M-05 pin: payload module `Kepler.LP.M05.T236676351237t0000` (packed .dat bound certificate). -/
theorem lpT236676351237t0000 : LpTerminalCertifiedPinned "236676351237_t0000" :=
  ⟨Kepler.LP.M05.T236676351237t0000.pin⟩

/-- `130845235998_t0000`（easy_4#659）
M-05 pin: payload module `Kepler.LP.M05.T130845235998t0000` (packed .dat bound certificate). -/
theorem lpT130845235998t0000 : LpTerminalCertifiedPinned "130845235998_t0000" :=
  ⟨Kepler.LP.M05.T130845235998t0000.pin⟩

/-- `191308461669_t0000`（easy_4#660）
M-05 pin: payload module `Kepler.LP.M05.T191308461669t0000` (packed .dat bound certificate). -/
theorem lpT191308461669t0000 : LpTerminalCertifiedPinned "191308461669_t0000" :=
  ⟨Kepler.LP.M05.T191308461669t0000.pin⟩

/-- `45779163178_t0000`（easy_4#661）
M-05 pin: payload module `Kepler.LP.M05.T45779163178t0000` (packed .dat bound certificate). -/
theorem lpT45779163178t0000 : LpTerminalCertifiedPinned "45779163178_t0000" :=
  ⟨Kepler.LP.M05.T45779163178t0000.pin⟩

/-- `158072539949_t0000`（easy_4#662）
M-05 pin: payload module `Kepler.LP.M05.T158072539949t0000` (packed .dat bound certificate). -/
theorem lpT158072539949t0000 : LpTerminalCertifiedPinned "158072539949_t0000" :=
  ⟨Kepler.LP.M05.T158072539949t0000.pin⟩

/-- `44093974855_t0000`（easy_4#663）
M-05 pin: payload module `Kepler.LP.M05.T44093974855t0000` (packed .dat bound certificate). -/
theorem lpT44093974855t0000 : LpTerminalCertifiedPinned "44093974855_t0000" :=
  ⟨Kepler.LP.M05.T44093974855t0000.pin⟩

/-- `115342486786_t0000`（easy_4#664）
M-05 pin: payload module `Kepler.LP.M05.T115342486786t0000` (packed .dat bound certificate). -/
theorem lpT115342486786t0000 : LpTerminalCertifiedPinned "115342486786_t0000" :=
  ⟨Kepler.LP.M05.T115342486786t0000.pin⟩

/-- `15979187464_t0000`（easy_4#665）
M-05 pin: payload module `Kepler.LP.M05.T15979187464t0000` (packed .dat bound certificate). -/
theorem lpT15979187464t0000 : LpTerminalCertifiedPinned "15979187464_t0000" :=
  ⟨Kepler.LP.M05.T15979187464t0000.pin⟩

/-- `103006721781_t0000`（easy_4#666）
M-05 pin: payload module `Kepler.LP.M05.T103006721781t0000` (packed .dat bound certificate). -/
theorem lpT103006721781t0000 : LpTerminalCertifiedPinned "103006721781_t0000" :=
  ⟨Kepler.LP.M05.T103006721781t0000.pin⟩

/-- `164649362192_t0000`（easy_4#667）
M-05 pin: payload module `Kepler.LP.M05.T164649362192t0000` (packed .dat bound certificate). -/
theorem lpT164649362192t0000 : LpTerminalCertifiedPinned "164649362192_t0000" :=
  ⟨Kepler.LP.M05.T164649362192t0000.pin⟩

/-- `16470443763_t0000`（easy_4#668）
M-05 pin: payload module `Kepler.LP.M05.T16470443763t0000` (packed .dat bound certificate). -/
theorem lpT16470443763t0000 : LpTerminalCertifiedPinned "16470443763_t0000" :=
  ⟨Kepler.LP.M05.T16470443763t0000.pin⟩

/-- `67490009912_t0000`（easy_4#669）
M-05 pin: payload module `Kepler.LP.M05.T67490009912t0000` (packed .dat bound certificate). -/
theorem lpT67490009912t0000 : LpTerminalCertifiedPinned "67490009912_t0000" :=
  ⟨Kepler.LP.M05.T67490009912t0000.pin⟩

/-- `57602522951_t0000`（easy_4#670）
M-05 pin: payload module `Kepler.LP.M05.T57602522951t0000` (packed .dat bound certificate). -/
theorem lpT57602522951t0000 : LpTerminalCertifiedPinned "57602522951_t0000" :=
  ⟨Kepler.LP.M05.T57602522951t0000.pin⟩

/-- `186661460283_t0000`（easy_4#671）
M-05 pin: payload module `Kepler.LP.M05.T186661460283t0000` (packed .dat bound certificate). -/
theorem lpT186661460283t0000 : LpTerminalCertifiedPinned "186661460283_t0000" :=
  ⟨Kepler.LP.M05.T186661460283t0000.pin⟩

/-- `61425275254_t0000`（easy_4#672）
M-05 pin: payload module `Kepler.LP.M05.T61425275254t0000` (packed .dat bound certificate). -/
theorem lpT61425275254t0000 : LpTerminalCertifiedPinned "61425275254_t0000" :=
  ⟨Kepler.LP.M05.T61425275254t0000.pin⟩

/-- `121873712640_t0000`（easy_4#673）
M-05 pin: payload module `Kepler.LP.M05.T121873712640t0000` (packed .dat bound certificate). -/
theorem lpT121873712640t0000 : LpTerminalCertifiedPinned "121873712640_t0000" :=
  ⟨Kepler.LP.M05.T121873712640t0000.pin⟩

/-- `188585846502_t0000`（easy_4#674）
M-05 pin: payload module `Kepler.LP.M05.T188585846502t0000` (packed .dat bound certificate). -/
theorem lpT188585846502t0000 : LpTerminalCertifiedPinned "188585846502_t0000" :=
  ⟨Kepler.LP.M05.T188585846502t0000.pin⟩

/-- `131403455945_t0000`（easy_4#675）
M-05 pin: payload module `Kepler.LP.M05.T131403455945t0000` (packed .dat bound certificate). -/
theorem lpT131403455945t0000 : LpTerminalCertifiedPinned "131403455945_t0000" :=
  ⟨Kepler.LP.M05.T131403455945t0000.pin⟩

/-- `104409465852_t0000`（easy_4#676）
M-05 pin: payload module `Kepler.LP.M05.T104409465852t0000` (packed .dat bound certificate). -/
theorem lpT104409465852t0000 : LpTerminalCertifiedPinned "104409465852_t0000" :=
  ⟨Kepler.LP.M05.T104409465852t0000.pin⟩

/-- `250740674950_t0000`（easy_4#677）
M-05 pin: payload module `Kepler.LP.M05.T250740674950t0000` (packed .dat bound certificate). -/
theorem lpT250740674950t0000 : LpTerminalCertifiedPinned "250740674950_t0000" :=
  ⟨Kepler.LP.M05.T250740674950t0000.pin⟩

/-- `166388993312_t0000`（easy_4#678）
M-05 pin: payload module `Kepler.LP.M05.T166388993312t0000` (packed .dat bound certificate). -/
theorem lpT166388993312t0000 : LpTerminalCertifiedPinned "166388993312_t0000" :=
  ⟨Kepler.LP.M05.T166388993312t0000.pin⟩

/-- `181888900461_t0000`（easy_4#679）
M-05 pin: payload module `Kepler.LP.M05.T181888900461t0000` (packed .dat bound certificate). -/
theorem lpT181888900461t0000 : LpTerminalCertifiedPinned "181888900461_t0000" :=
  ⟨Kepler.LP.M05.T181888900461t0000.pin⟩

/-- `98251082162_t0000`（easy_4#680）
M-05 pin: payload module `Kepler.LP.M05.T98251082162t0000` (packed .dat bound certificate). -/
theorem lpT98251082162t0000 : LpTerminalCertifiedPinned "98251082162_t0000" :=
  ⟨Kepler.LP.M05.T98251082162t0000.pin⟩

/-- `149727643987_t0000`（easy_4#681）
M-05 pin: payload module `Kepler.LP.M05.T149727643987t0000` (packed .dat bound certificate). -/
theorem lpT149727643987t0000 : LpTerminalCertifiedPinned "149727643987_t0000" :=
  ⟨Kepler.LP.M05.T149727643987t0000.pin⟩

/-- `100122766843_t0000`（easy_4#682）
M-05 pin: payload module `Kepler.LP.M05.T100122766843t0000` (packed .dat bound certificate). -/
theorem lpT100122766843t0000 : LpTerminalCertifiedPinned "100122766843_t0000" :=
  ⟨Kepler.LP.M05.T100122766843t0000.pin⟩

/-- `183389543042_t0000`（easy_4#684）
M-05 pin: payload module `Kepler.LP.M05.T183389543042t0000` (packed .dat bound certificate). -/
theorem lpT183389543042t0000 : LpTerminalCertifiedPinned "183389543042_t0000" :=
  ⟨Kepler.LP.M05.T183389543042t0000.pin⟩

/-- `174114241893_t0000`（easy_4#685）
M-05 pin: payload module `Kepler.LP.M05.T174114241893t0000` (packed .dat bound certificate). -/
theorem lpT174114241893t0000 : LpTerminalCertifiedPinned "174114241893_t0000" :=
  ⟨Kepler.LP.M05.T174114241893t0000.pin⟩

/-- `68451136790_t0000`（easy_4#686）
M-05 pin: payload module `Kepler.LP.M05.T68451136790t0000` (packed .dat bound certificate). -/
theorem lpT68451136790t0000 : LpTerminalCertifiedPinned "68451136790_t0000" :=
  ⟨Kepler.LP.M05.T68451136790t0000.pin⟩

/-- `40051589297_t0000`（easy_4#687）
M-05 pin: payload module `Kepler.LP.M05.T40051589297t0000` (packed .dat bound certificate). -/
theorem lpT40051589297t0000 : LpTerminalCertifiedPinned "40051589297_t0000" :=
  ⟨Kepler.LP.M05.T40051589297t0000.pin⟩

/-- `195652066193_t0000`（easy_4#688）
M-05 pin: payload module `Kepler.LP.M05.T195652066193t0000` (packed .dat bound certificate). -/
theorem lpT195652066193t0000 : LpTerminalCertifiedPinned "195652066193_t0000" :=
  ⟨Kepler.LP.M05.T195652066193t0000.pin⟩

/-- `144663789010_t0000`（easy_4#689）
M-05 pin: payload module `Kepler.LP.M05.T144663789010t0000` (packed .dat bound certificate). -/
theorem lpT144663789010t0000 : LpTerminalCertifiedPinned "144663789010_t0000" :=
  ⟨Kepler.LP.M05.T144663789010t0000.pin⟩

/-- `108103897045_t0000`（easy_4#690）
M-05 pin: payload module `Kepler.LP.M05.T108103897045t0000` (packed .dat bound certificate). -/
theorem lpT108103897045t0000 : LpTerminalCertifiedPinned "108103897045_t0000" :=
  ⟨Kepler.LP.M05.T108103897045t0000.pin⟩

/-- `158989240379_t0000`（easy_4#691）
M-05 pin: payload module `Kepler.LP.M05.T158989240379t0000` (packed .dat bound certificate). -/
theorem lpT158989240379t0000 : LpTerminalCertifiedPinned "158989240379_t0000" :=
  ⟨Kepler.LP.M05.T158989240379t0000.pin⟩

/-- `15764978690_t0000`（easy_4#692）
M-05 pin: payload module `Kepler.LP.M05.T15764978690t0000` (packed .dat bound certificate). -/
theorem lpT15764978690t0000 : LpTerminalCertifiedPinned "15764978690_t0000" :=
  ⟨Kepler.LP.M05.T15764978690t0000.pin⟩

/-- `138672793094_t0000`（easy_4#693）
M-05 pin: payload module `Kepler.LP.M05.T138672793094t0000` (packed .dat bound certificate). -/
theorem lpT138672793094t0000 : LpTerminalCertifiedPinned "138672793094_t0000" :=
  ⟨Kepler.LP.M05.T138672793094t0000.pin⟩

/-- `123566874243_t0000`（easy_4#694）
M-05 pin: payload module `Kepler.LP.M05.T123566874243t0000` (packed .dat bound certificate). -/
theorem lpT123566874243t0000 : LpTerminalCertifiedPinned "123566874243_t0000" :=
  ⟨Kepler.LP.M05.T123566874243t0000.pin⟩

/-- `50041918770_t0000`（easy_4#695）
M-05 pin: payload module `Kepler.LP.M05.T50041918770t0000` (packed .dat bound certificate). -/
theorem lpT50041918770t0000 : LpTerminalCertifiedPinned "50041918770_t0000" :=
  ⟨Kepler.LP.M05.T50041918770t0000.pin⟩

/-- `180325916271_t0000`（easy_4#696）
M-05 pin: payload module `Kepler.LP.M05.T180325916271t0000` (packed .dat bound certificate). -/
theorem lpT180325916271t0000 : LpTerminalCertifiedPinned "180325916271_t0000" :=
  ⟨Kepler.LP.M05.T180325916271t0000.pin⟩

/-- `156441499145_t0000`（easy_4#697）
M-05 pin: payload module `Kepler.LP.M05.T156441499145t0000` (packed .dat bound certificate). -/
theorem lpT156441499145t0000 : LpTerminalCertifiedPinned "156441499145_t0000" :=
  ⟨Kepler.LP.M05.T156441499145t0000.pin⟩

/-- `246458155924_t0000`（easy_4#698）
M-05 pin: payload module `Kepler.LP.M05.T246458155924t0000` (packed .dat bound certificate). -/
theorem lpT246458155924t0000 : LpTerminalCertifiedPinned "246458155924_t0000" :=
  ⟨Kepler.LP.M05.T246458155924t0000.pin⟩

/-- `39956377005_t0000`（easy_4#699）
M-05 pin: payload module `Kepler.LP.M05.T39956377005t0000` (packed .dat bound certificate). -/
theorem lpT39956377005t0000 : LpTerminalCertifiedPinned "39956377005_t0000" :=
  ⟨Kepler.LP.M05.T39956377005t0000.pin⟩

/-- `17619663905_t0000`（easy_4#700）
M-05 pin: payload module `Kepler.LP.M05.T17619663905t0000` (packed .dat bound certificate). -/
theorem lpT17619663905t0000 : LpTerminalCertifiedPinned "17619663905_t0000" :=
  ⟨Kepler.LP.M05.T17619663905t0000.pin⟩

/-- `115597495557_t0000`（easy_4#701）
M-05 pin: payload module `Kepler.LP.M05.T115597495557t0000` (packed .dat bound certificate). -/
theorem lpT115597495557t0000 : LpTerminalCertifiedPinned "115597495557_t0000" :=
  ⟨Kepler.LP.M05.T115597495557t0000.pin⟩

/-- `16832568698_t0000`（easy_4#702）
M-05 pin: payload module `Kepler.LP.M05.T16832568698t0000` (packed .dat bound certificate). -/
theorem lpT16832568698t0000 : LpTerminalCertifiedPinned "16832568698_t0000" :=
  ⟨Kepler.LP.M05.T16832568698t0000.pin⟩

/-- `170500890609_t0000`（easy_4#703）
M-05 pin: payload module `Kepler.LP.M05.T170500890609t0000` (packed .dat bound certificate). -/
theorem lpT170500890609t0000 : LpTerminalCertifiedPinned "170500890609_t0000" :=
  ⟨Kepler.LP.M05.T170500890609t0000.pin⟩

/-- `115700830274_t0000`（easy_4#704）
M-05 pin: payload module `Kepler.LP.M05.T115700830274t0000` (packed .dat bound certificate). -/
theorem lpT115700830274t0000 : LpTerminalCertifiedPinned "115700830274_t0000" :=
  ⟨Kepler.LP.M05.T115700830274t0000.pin⟩

/-- `103745199808_t0000`（easy_4#705）
M-05 pin: payload module `Kepler.LP.M05.T103745199808t0000` (packed .dat bound certificate). -/
theorem lpT103745199808t0000 : LpTerminalCertifiedPinned "103745199808_t0000" :=
  ⟨Kepler.LP.M05.T103745199808t0000.pin⟩

/-- `105897801003_t0000`（easy_4#706）
M-05 pin: payload module `Kepler.LP.M05.T105897801003t0000` (packed .dat bound certificate). -/
theorem lpT105897801003t0000 : LpTerminalCertifiedPinned "105897801003_t0000" :=
  ⟨Kepler.LP.M05.T105897801003t0000.pin⟩

/-- `97678986391_t0000`（easy_4#707）
M-05 pin: payload module `Kepler.LP.M05.T97678986391t0000` (packed .dat bound certificate). -/
theorem lpT97678986391t0000 : LpTerminalCertifiedPinned "97678986391_t0000" :=
  ⟨Kepler.LP.M05.T97678986391t0000.pin⟩

/-- `124014803311_t0000`（easy_4#708）
M-05 pin: payload module `Kepler.LP.M05.T124014803311t0000` (packed .dat bound certificate). -/
theorem lpT124014803311t0000 : LpTerminalCertifiedPinned "124014803311_t0000" :=
  ⟨Kepler.LP.M05.T124014803311t0000.pin⟩

/-- `141324866813_t0000`（easy_4#709）
M-05 pin: payload module `Kepler.LP.M05.T141324866813t0000` (packed .dat bound certificate). -/
theorem lpT141324866813t0000 : LpTerminalCertifiedPinned "141324866813_t0000" :=
  ⟨Kepler.LP.M05.T141324866813t0000.pin⟩

/-- `27906924154_t0000`（easy_4#710）
M-05 pin: payload module `Kepler.LP.M05.T27906924154t0000` (packed .dat bound certificate). -/
theorem lpT27906924154t0000 : LpTerminalCertifiedPinned "27906924154_t0000" :=
  ⟨Kepler.LP.M05.T27906924154t0000.pin⟩

/-- `66970945276_t0000`（easy_4#711）
M-05 pin: payload module `Kepler.LP.M05.T66970945276t0000` (packed .dat bound certificate). -/
theorem lpT66970945276t0000 : LpTerminalCertifiedPinned "66970945276_t0000" :=
  ⟨Kepler.LP.M05.T66970945276t0000.pin⟩

/-- `60483061279_t0000`（easy_4#712）
M-05 pin: payload module `Kepler.LP.M05.T60483061279t0000` (packed .dat bound certificate). -/
theorem lpT60483061279t0000 : LpTerminalCertifiedPinned "60483061279_t0000" :=
  ⟨Kepler.LP.M05.T60483061279t0000.pin⟩

/-- `245854214525_t0000`（easy_4#713）
M-05 pin: payload module `Kepler.LP.M05.T245854214525t0000` (packed .dat bound certificate). -/
theorem lpT245854214525t0000 : LpTerminalCertifiedPinned "245854214525_t0000" :=
  ⟨Kepler.LP.M05.T245854214525t0000.pin⟩

/-- `80206804831_t0000`（easy_4#714）
M-05 pin: payload module `Kepler.LP.M05.T80206804831t0000` (packed .dat bound certificate). -/
theorem lpT80206804831t0000 : LpTerminalCertifiedPinned "80206804831_t0000" :=
  ⟨Kepler.LP.M05.T80206804831t0000.pin⟩

/-- `204704619076_t0000`（easy_4#715）
M-05 pin: payload module `Kepler.LP.M05.T204704619076t0000` (packed .dat bound certificate). -/
theorem lpT204704619076t0000 : LpTerminalCertifiedPinned "204704619076_t0000" :=
  ⟨Kepler.LP.M05.T204704619076t0000.pin⟩

/-- `158439784803_t0000`（easy_4#716）
M-05 pin: payload module `Kepler.LP.M05.T158439784803t0000` (packed .dat bound certificate). -/
theorem lpT158439784803t0000 : LpTerminalCertifiedPinned "158439784803_t0000" :=
  ⟨Kepler.LP.M05.T158439784803t0000.pin⟩

/-- `96553424836_t0000`（easy_4#717）
M-05 pin: payload module `Kepler.LP.M05.T96553424836t0000` (packed .dat bound certificate). -/
theorem lpT96553424836t0000 : LpTerminalCertifiedPinned "96553424836_t0000" :=
  ⟨Kepler.LP.M05.T96553424836t0000.pin⟩

/-- `67200821613_t0000`（easy_4#718）
M-05 pin: payload module `Kepler.LP.M05.T67200821613t0000` (packed .dat bound certificate). -/
theorem lpT67200821613t0000 : LpTerminalCertifiedPinned "67200821613_t0000" :=
  ⟨Kepler.LP.M05.T67200821613t0000.pin⟩

theorem lpAllRoot58Pinned : AllLpTerminalCertifiedPinned lpRootIds58 := by
  intro id hid
  simp only [lpRootIds58, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT113191436379t0000
  rcases hid with rfl | hid
  · exact lpT199314635139t0000
  rcases hid with rfl | hid
  · exact lpT121491088006t0000
  rcases hid with rfl | hid
  · exact lpT178633602712t0000
  rcases hid with rfl | hid
  · exact lpT70423869426t0000
  rcases hid with rfl | hid
  · exact lpT93133914492t0000
  rcases hid with rfl | hid
  · exact lpT208027463135t0000
  rcases hid with rfl | hid
  · exact lpT209493009540t0000
  rcases hid with rfl | hid
  · exact lpT10823063309t0000
  rcases hid with rfl | hid
  · exact lpT137262459479t0000
  rcases hid with rfl | hid
  · exact lpT246563146551t0000
  rcases hid with rfl | hid
  · exact lpT234923635320t0000
  rcases hid with rfl | hid
  · exact lpT190257668459t0000
  rcases hid with rfl | hid
  · exact lpT99452501088t0000
  rcases hid with rfl | hid
  · exact lpT162703508203t0000
  rcases hid with rfl | hid
  · exact lpT79836255944t0000
  rcases hid with rfl | hid
  · exact lpT42546151874t0000
  rcases hid with rfl | hid
  · exact lpT60231519703t0000
  rcases hid with rfl | hid
  · exact lpT44699762902t0000
  rcases hid with rfl | hid
  · exact lpT23149661539t0000
  rcases hid with rfl | hid
  · exact lpT203040359939t0000
  rcases hid with rfl | hid
  · exact lpT162474321611t0000
  rcases hid with rfl | hid
  · exact lpT90583543825t0000
  rcases hid with rfl | hid
  · exact lpT238476566159t0000
  rcases hid with rfl | hid
  · exact lpT78992999096t0000
  rcases hid with rfl | hid
  · exact lpT207663458723t0000
  rcases hid with rfl | hid
  · exact lpT174002825503t0000
  rcases hid with rfl | hid
  · exact lpT49957603275t0000
  rcases hid with rfl | hid
  · exact lpT232337821732t0000
  rcases hid with rfl | hid
  · exact lpT107217264005t0000
  rcases hid with rfl | hid
  · exact lpT240667998909t0000
  rcases hid with rfl | hid
  · exact lpT142117057999t0000
  rcases hid with rfl | hid
  · exact lpT243212337719t0000
  rcases hid with rfl | hid
  · exact lpT194785485034t0000
  rcases hid with rfl | hid
  · exact lpT206537406552t0000
  rcases hid with rfl | hid
  · exact lpT230203513540t0000
  rcases hid with rfl | hid
  · exact lpT126411578077t0000
  rcases hid with rfl | hid
  · exact lpT173167232496t0000
  rcases hid with rfl | hid
  · exact lpT9896328104t0000
  rcases hid with rfl | hid
  · exact lpT170325498621t0000
  rcases hid with rfl | hid
  · exact lpT28917957901t0000
  rcases hid with rfl | hid
  · exact lpT186704343558t0000
  rcases hid with rfl | hid
  · exact lpT250107328511t0000
  rcases hid with rfl | hid
  · exact lpT162175094219t0000
  rcases hid with rfl | hid
  · exact lpT197989974641t0000
  rcases hid with rfl | hid
  · exact lpT38781636612t0000
  rcases hid with rfl | hid
  · exact lpT34725191009t0000
  rcases hid with rfl | hid
  · exact lpT80749869783t0000
  rcases hid with rfl | hid
  · exact lpT117793436946t0000
  rcases hid with rfl | hid
  · exact lpT58991699260t0000
  rcases hid with rfl | hid
  · exact lpT12801317226t0000
  rcases hid with rfl | hid
  · exact lpT225452996764t0000
  rcases hid with rfl | hid
  · exact lpT206756661717t0000
  rcases hid with rfl | hid
  · exact lpT44922184159t0000
  rcases hid with rfl | hid
  · exact lpT53158635253t0000
  rcases hid with rfl | hid
  · exact lpT132468096942t0000
  rcases hid with rfl | hid
  · exact lpT170036035661t0000
  rcases hid with rfl | hid
  · exact lpT76993948975t0000
  rcases hid with rfl | hid
  · exact lpT120790385551t0000
  rcases hid with rfl | hid
  · exact lpT230688039569t0000
  rcases hid with rfl | hid
  · exact lpT102396199447t0000
  rcases hid with rfl | hid
  · exact lpT110554876172t0000
  rcases hid with rfl | hid
  · exact lpT241875449881t0000
  rcases hid with rfl | hid
  · exact lpT158546014601t0000
  rcases hid with rfl | hid
  · exact lpT82243427478t0000
  rcases hid with rfl | hid
  · exact lpT236114926067t0000
  rcases hid with rfl | hid
  · exact lpT193810512952t0000
  rcases hid with rfl | hid
  · exact lpT28642565377t0000
  rcases hid with rfl | hid
  · exact lpT130418531726t0000
  rcases hid with rfl | hid
  · exact lpT91193599125t0000
  rcases hid with rfl | hid
  · exact lpT189086739662t0000
  rcases hid with rfl | hid
  · exact lpT236174297449t0000
  rcases hid with rfl | hid
  · exact lpT215521752191t0000
  rcases hid with rfl | hid
  · exact lpT16330448683t0000
  rcases hid with rfl | hid
  · exact lpT120844175365t0000
  rcases hid with rfl | hid
  · exact lpT145942074980t0000
  rcases hid with rfl | hid
  · exact lpT24487323467t0000
  rcases hid with rfl | hid
  · exact lpT91041310800t0000
  rcases hid with rfl | hid
  · exact lpT2351009385t0000
  rcases hid with rfl | hid
  · exact lpT239858623909t0000
  rcases hid with rfl | hid
  · exact lpT113678005702t0000
  rcases hid with rfl | hid
  · exact lpT79080059909t0000
  rcases hid with rfl | hid
  · exact lpT134682281220t0000
  rcases hid with rfl | hid
  · exact lpT164895350607t0000
  rcases hid with rfl | hid
  · exact lpT32597786260t0000
  rcases hid with rfl | hid
  · exact lpT70381133867t0000
  rcases hid with rfl | hid
  · exact lpT250877996311t0000
  rcases hid with rfl | hid
  · exact lpT88603782344t0000
  rcases hid with rfl | hid
  · exact lpT44253548111t0000
  rcases hid with rfl | hid
  · exact lpT4620949823t0000
  rcases hid with rfl | hid
  · exact lpT129173519924t0000
  rcases hid with rfl | hid
  · exact lpT124178577269t0000
  rcases hid with rfl | hid
  · exact lpT134224092158t0000
  rcases hid with rfl | hid
  · exact lpT213205482917t0000
  rcases hid with rfl | hid
  · exact lpT215379996262t0000
  rcases hid with rfl | hid
  · exact lpT9298064833t0000
  rcases hid with rfl | hid
  · exact lpT120420173733t0000
  rcases hid with rfl | hid
  · exact lpT201032765393t0000
  rcases hid with rfl | hid
  · exact lpT241606695513t0000
  rcases hid with rfl | hid
  · exact lpT79962474876t0000
  rcases hid with rfl | hid
  · exact lpT204382658395t0000
  rcases hid with rfl | hid
  · exact lpT221237556730t0000
  rcases hid with rfl | hid
  · exact lpT211869832242t0000
  rcases hid with rfl | hid
  · exact lpT28547450495t0000
  rcases hid with rfl | hid
  · exact lpT188775765165t0000
  rcases hid with rfl | hid
  · exact lpT4793640517t0000
  rcases hid with rfl | hid
  · exact lpT65504892826t0000
  rcases hid with rfl | hid
  · exact lpT121906050723t0000
  rcases hid with rfl | hid
  · exact lpT142396875503t0000
  rcases hid with rfl | hid
  · exact lpT193053859383t0000
  rcases hid with rfl | hid
  · exact lpT142417123978t0000
  rcases hid with rfl | hid
  · exact lpT60632443863t0000
  rcases hid with rfl | hid
  · exact lpT215319211040t0000
  rcases hid with rfl | hid
  · exact lpT234722718761t0000
  rcases hid with rfl | hid
  · exact lpT99289470112t0000
  rcases hid with rfl | hid
  · exact lpT84805708571t0000
  rcases hid with rfl | hid
  · exact lpT203837806967t0000
  rcases hid with rfl | hid
  · exact lpT89650167933t0000
  rcases hid with rfl | hid
  · exact lpT101795798177t0000
  rcases hid with rfl | hid
  · exact lpT19839643721t0000
  rcases hid with rfl | hid
  · exact lpT235264802116t0000
  rcases hid with rfl | hid
  · exact lpT190339062706t0000
  rcases hid with rfl | hid
  · exact lpT79429498215t0000
  rcases hid with rfl | hid
  · exact lpT68340769295t0000
  rcases hid with rfl | hid
  · exact lpT26662670422t0000
  rcases hid with rfl | hid
  · exact lpT236763999918t0000
  rcases hid with rfl | hid
  · exact lpT24105305972t0000
  rcases hid with rfl | hid
  · exact lpT120186590642t0000
  rcases hid with rfl | hid
  · exact lpT118595264742t0000
  rcases hid with rfl | hid
  · exact lpT64794926306t0000
  rcases hid with rfl | hid
  · exact lpT245830579704t0000
  rcases hid with rfl | hid
  · exact lpT78463609045t0000
  rcases hid with rfl | hid
  · exact lpT159026301316t0000
  rcases hid with rfl | hid
  · exact lpT71177506149t0000
  rcases hid with rfl | hid
  · exact lpT247062525045t0000
  rcases hid with rfl | hid
  · exact lpT192061491235t0000
  rcases hid with rfl | hid
  · exact lpT49426005369t0000
  rcases hid with rfl | hid
  · exact lpT199977901787t0000
  rcases hid with rfl | hid
  · exact lpT78735255137t0000
  rcases hid with rfl | hid
  · exact lpT185996612049t0000
  rcases hid with rfl | hid
  · exact lpT43313181566t0000
  rcases hid with rfl | hid
  · exact lpT134520493711t0000
  rcases hid with rfl | hid
  · exact lpT191883407217t0000
  rcases hid with rfl | hid
  · exact lpT74666986761t0000
  rcases hid with rfl | hid
  · exact lpT149585833306t0000
  rcases hid with rfl | hid
  · exact lpT9982539946t0000
  rcases hid with rfl | hid
  · exact lpT174662300576t0000
  rcases hid with rfl | hid
  · exact lpT234155329307t0000
  rcases hid with rfl | hid
  · exact lpT13229163664t0000
  rcases hid with rfl | hid
  · exact lpT247120035918t0000
  rcases hid with rfl | hid
  · exact lpT114030130979t0000
  rcases hid with rfl | hid
  · exact lpT42551142939t0000
  rcases hid with rfl | hid
  · exact lpT125197417178t0000
  rcases hid with rfl | hid
  · exact lpT27594530273t0000
  rcases hid with rfl | hid
  · exact lpT12420907532t0000
  rcases hid with rfl | hid
  · exact lpT172473504066t0000
  rcases hid with rfl | hid
  · exact lpT54085858068t0000
  rcases hid with rfl | hid
  · exact lpT230736996071t0000
  rcases hid with rfl | hid
  · exact lpT195016732205t0000
  rcases hid with rfl | hid
  · exact lpT131590399045t0000
  rcases hid with rfl | hid
  · exact lpT233568880198t0000
  rcases hid with rfl | hid
  · exact lpT748415639t0000
  rcases hid with rfl | hid
  · exact lpT110640534744t0000
  rcases hid with rfl | hid
  · exact lpT218227223126t0000
  rcases hid with rfl | hid
  · exact lpT248944400548t0000
  rcases hid with rfl | hid
  · exact lpT71125391909t0000
  rcases hid with rfl | hid
  · exact lpT62299922760t0000
  rcases hid with rfl | hid
  · exact lpT100502922634t0000
  rcases hid with rfl | hid
  · exact lpT137161330850t0000
  rcases hid with rfl | hid
  · exact lpT241169139577t0000
  rcases hid with rfl | hid
  · exact lpT202022108320t0000
  rcases hid with rfl | hid
  · exact lpT226626950452t0000
  rcases hid with rfl | hid
  · exact lpT37468479120t0000
  rcases hid with rfl | hid
  · exact lpT153353314098t0000
  rcases hid with rfl | hid
  · exact lpT231567202550t0000
  rcases hid with rfl | hid
  · exact lpT219322828143t0000
  rcases hid with rfl | hid
  · exact lpT24547015300t0000
  rcases hid with rfl | hid
  · exact lpT205117733109t0000
  rcases hid with rfl | hid
  · exact lpT203448361919t0000
  rcases hid with rfl | hid
  · exact lpT78960149277t0000
  rcases hid with rfl | hid
  · exact lpT185588829169t0000
  rcases hid with rfl | hid
  · exact lpT173370390484t0000
  rcases hid with rfl | hid
  · exact lpT38380413155t0000
  rcases hid with rfl | hid
  · exact lpT16936111963t0000
  rcases hid with rfl | hid
  · exact lpT148346947919t0000
  rcases hid with rfl | hid
  · exact lpT234169436583t0000
  rcases hid with rfl | hid
  · exact lpT36575326295t0000
  rcases hid with rfl | hid
  · exact lpT230034825897t0000
  rcases hid with rfl | hid
  · exact lpT105853478555t0000
  rcases hid with rfl | hid
  · exact lpT197073363286t0000
  rcases hid with rfl | hid
  · exact lpT236676351237t0000
  rcases hid with rfl | hid
  · exact lpT130845235998t0000
  rcases hid with rfl | hid
  · exact lpT191308461669t0000
  rcases hid with rfl | hid
  · exact lpT45779163178t0000
  rcases hid with rfl | hid
  · exact lpT158072539949t0000
  rcases hid with rfl | hid
  · exact lpT44093974855t0000
  rcases hid with rfl | hid
  · exact lpT115342486786t0000
  rcases hid with rfl | hid
  · exact lpT15979187464t0000
  rcases hid with rfl | hid
  · exact lpT103006721781t0000
  rcases hid with rfl | hid
  · exact lpT164649362192t0000
  rcases hid with rfl | hid
  · exact lpT16470443763t0000
  rcases hid with rfl | hid
  · exact lpT67490009912t0000
  rcases hid with rfl | hid
  · exact lpT57602522951t0000
  rcases hid with rfl | hid
  · exact lpT186661460283t0000
  rcases hid with rfl | hid
  · exact lpT61425275254t0000
  rcases hid with rfl | hid
  · exact lpT121873712640t0000
  rcases hid with rfl | hid
  · exact lpT188585846502t0000
  rcases hid with rfl | hid
  · exact lpT131403455945t0000
  rcases hid with rfl | hid
  · exact lpT104409465852t0000
  rcases hid with rfl | hid
  · exact lpT250740674950t0000
  rcases hid with rfl | hid
  · exact lpT166388993312t0000
  rcases hid with rfl | hid
  · exact lpT181888900461t0000
  rcases hid with rfl | hid
  · exact lpT98251082162t0000
  rcases hid with rfl | hid
  · exact lpT149727643987t0000
  rcases hid with rfl | hid
  · exact lpT100122766843t0000
  rcases hid with rfl | hid
  · exact lpT183389543042t0000
  rcases hid with rfl | hid
  · exact lpT174114241893t0000
  rcases hid with rfl | hid
  · exact lpT68451136790t0000
  rcases hid with rfl | hid
  · exact lpT40051589297t0000
  rcases hid with rfl | hid
  · exact lpT195652066193t0000
  rcases hid with rfl | hid
  · exact lpT144663789010t0000
  rcases hid with rfl | hid
  · exact lpT108103897045t0000
  rcases hid with rfl | hid
  · exact lpT158989240379t0000
  rcases hid with rfl | hid
  · exact lpT15764978690t0000
  rcases hid with rfl | hid
  · exact lpT138672793094t0000
  rcases hid with rfl | hid
  · exact lpT123566874243t0000
  rcases hid with rfl | hid
  · exact lpT50041918770t0000
  rcases hid with rfl | hid
  · exact lpT180325916271t0000
  rcases hid with rfl | hid
  · exact lpT156441499145t0000
  rcases hid with rfl | hid
  · exact lpT246458155924t0000
  rcases hid with rfl | hid
  · exact lpT39956377005t0000
  rcases hid with rfl | hid
  · exact lpT17619663905t0000
  rcases hid with rfl | hid
  · exact lpT115597495557t0000
  rcases hid with rfl | hid
  · exact lpT16832568698t0000
  rcases hid with rfl | hid
  · exact lpT170500890609t0000
  rcases hid with rfl | hid
  · exact lpT115700830274t0000
  rcases hid with rfl | hid
  · exact lpT103745199808t0000
  rcases hid with rfl | hid
  · exact lpT105897801003t0000
  rcases hid with rfl | hid
  · exact lpT97678986391t0000
  rcases hid with rfl | hid
  · exact lpT124014803311t0000
  rcases hid with rfl | hid
  · exact lpT141324866813t0000
  rcases hid with rfl | hid
  · exact lpT27906924154t0000
  rcases hid with rfl | hid
  · exact lpT66970945276t0000
  rcases hid with rfl | hid
  · exact lpT60483061279t0000
  rcases hid with rfl | hid
  · exact lpT245854214525t0000
  rcases hid with rfl | hid
  · exact lpT80206804831t0000
  rcases hid with rfl | hid
  · exact lpT204704619076t0000
  rcases hid with rfl | hid
  · exact lpT158439784803t0000
  rcases hid with rfl | hid
  · exact lpT96553424836t0000
  rcases hid with rfl | hnil
  · exact lpT67200821613t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot58 : AllLpTerminalCertified lpRootIds58 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot58Pinned

end Kepler.Text.LP
