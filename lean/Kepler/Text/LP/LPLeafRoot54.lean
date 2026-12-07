/-
  Kepler/Text/LP/LPLeafRoot54 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T96981272435t0000
import Kepler.LP.M05.T60847729631t0000
import Kepler.LP.M05.T757136376t0000
import Kepler.LP.M05.T170655963018t0000
import Kepler.LP.M05.T78480851071t0000
import Kepler.LP.M05.T67052041366t0000
import Kepler.LP.M05.T116900777714t0000
import Kepler.LP.M05.T148424928369t0000
import Kepler.LP.M05.T9697441444t0000
import Kepler.LP.M05.T94750538107t0000
import Kepler.LP.M05.T208783827475t0000
import Kepler.LP.M05.T203507120752t0000
import Kepler.LP.M05.T84627148051t0000
import Kepler.LP.M05.T174275398552t0000
import Kepler.LP.M05.T42325704617t0000
import Kepler.LP.M05.T10962236648t0000
import Kepler.LP.M05.T77164241350t0000
import Kepler.LP.M05.T91638394440t0000
import Kepler.LP.M05.T69739719792t0000
import Kepler.LP.M05.T167665549638t0000
import Kepler.LP.M05.T64347993711t0000
import Kepler.LP.M05.T12548870866t0000
import Kepler.LP.M05.T108275604179t0000
import Kepler.LP.M05.T66566239129t0000
import Kepler.LP.M05.T99370403392t0000
import Kepler.LP.M05.T140306325071t0000
import Kepler.LP.M05.T7643980386t0000
import Kepler.LP.M05.T165238985916t0000
import Kepler.LP.M05.T142817643692t0000
import Kepler.LP.M05.T122040905867t0000
import Kepler.LP.M05.T157891637158t0000
import Kepler.LP.M05.T216500005129t0000
import Kepler.LP.M05.T190069771698t0000
import Kepler.LP.M05.T250830317822t0000
import Kepler.LP.M05.T211362345259t0000
import Kepler.LP.M05.T213247549143t0000
import Kepler.LP.M05.T112854598898t0000
import Kepler.LP.M05.T150383296556t0000
import Kepler.LP.M05.T62383465622t0000
import Kepler.LP.M05.T236735382319t0000
import Kepler.LP.M05.T239789856635t0000
import Kepler.LP.M05.T192029865226t0000
import Kepler.LP.M05.T233372139832t0000
import Kepler.LP.M05.T158444940942t0000
import Kepler.LP.M05.T165718234354t0000
import Kepler.LP.M05.T72385448436t0000
import Kepler.LP.M05.T189102075072t0000
import Kepler.LP.M05.T19440542750t0000
import Kepler.LP.M05.T250848185521t0000
import Kepler.LP.M05.T186799548844t0000
import Kepler.LP.M05.T76687050823t0000
import Kepler.LP.M05.T131178188777t0000
import Kepler.LP.M05.T11062404093t0000
import Kepler.LP.M05.T64985938853t0000
import Kepler.LP.M05.T240892874261t0000
import Kepler.LP.M05.T135930518403t0000
import Kepler.LP.M05.T94522146530t0000
import Kepler.LP.M05.T209986500083t0000
import Kepler.LP.M05.T171905436523t0000
import Kepler.LP.M05.T128664888261t0000
import Kepler.LP.M05.T170195004578t0000
import Kepler.LP.M05.T237800519064t0000
import Kepler.LP.M05.T231702497601t0000
import Kepler.LP.M05.T80439991902t0000
import Kepler.LP.M05.T133059141628t0000
import Kepler.LP.M05.T169660485202t0000
import Kepler.LP.M05.T118721224640t0000
import Kepler.LP.M05.T203777640333t0000
import Kepler.LP.M05.T189523720017t0000
import Kepler.LP.M05.T10248928308t0000
import Kepler.LP.M05.T74130399734t0000
import Kepler.LP.M05.T233008476716t0000
import Kepler.LP.M05.T189266743864t0000
import Kepler.LP.M05.T137445123833t0000
import Kepler.LP.M05.T104116174527t0000
import Kepler.LP.M05.T12324293468t0000
import Kepler.LP.M05.T161806995831t0000
import Kepler.LP.M05.T24284376569t0000
import Kepler.LP.M05.T242753274281t0000
import Kepler.LP.M05.T93943037394t0000
import Kepler.LP.M05.T17280182306t0000
import Kepler.LP.M05.T170746652888t0000
import Kepler.LP.M05.T44907759418t0000
import Kepler.LP.M05.T93690120317t0000
import Kepler.LP.M05.T217498497764t0000
import Kepler.LP.M05.T173912514124t0000
import Kepler.LP.M05.T13795250758t0000
import Kepler.LP.M05.T62746654681t0000
import Kepler.LP.M05.T145086054736t0000
import Kepler.LP.M05.T133584908550t0000
import Kepler.LP.M05.T30976879296t0000
import Kepler.LP.M05.T246858986091t0000
import Kepler.LP.M05.T84967075969t0000
import Kepler.LP.M05.T155506644425t0000
import Kepler.LP.M05.T189273186853t0000
import Kepler.LP.M05.T239280477281t0000
import Kepler.LP.M05.T167771927509t0000
import Kepler.LP.M05.T124546462170t0000
import Kepler.LP.M05.T83287267288t0000
import Kepler.LP.M05.T166567292431t0000
import Kepler.LP.M05.T170557161192t0000
import Kepler.LP.M05.T23127783865t0000
import Kepler.LP.M05.T126924292046t0000
import Kepler.LP.M05.T199465539831t0000
import Kepler.LP.M05.T206687040541t0000
import Kepler.LP.M05.T216874497905t0000
import Kepler.LP.M05.T63917576180t0000
import Kepler.LP.M05.T230221854626t0000
import Kepler.LP.M05.T249697056744t0000
import Kepler.LP.M05.T242877313473t0000
import Kepler.LP.M05.T156381280437t0000
import Kepler.LP.M05.T49769457476t0000
import Kepler.LP.M05.T28853148437t0000
import Kepler.LP.M05.T183496881867t0000
import Kepler.LP.M05.T194593950854t0000
import Kepler.LP.M05.T45906557418t0000
import Kepler.LP.M05.T38743162298t0000
import Kepler.LP.M05.T149706067312t0000
import Kepler.LP.M05.T185364044554t0000
import Kepler.LP.M05.T82796673109t0000
import Kepler.LP.M05.T74475174768t0000
import Kepler.LP.M05.T177062413923t0000
import Kepler.LP.M05.T204974408177t0000
import Kepler.LP.M05.T97041744849t0000
import Kepler.LP.M05.T196127004787t0000
import Kepler.LP.M05.T87712986841t0000
import Kepler.LP.M05.T49490789415t0000
import Kepler.LP.M05.T152702494814t0000
import Kepler.LP.M05.T63626733509t0000
import Kepler.LP.M05.T56720583t0000
import Kepler.LP.M05.T66084648730t0000
import Kepler.LP.M05.T81637184082t0000
import Kepler.LP.M05.T74656469272t0000
import Kepler.LP.M05.T114353324000t0000
import Kepler.LP.M05.T187057665317t0000
import Kepler.LP.M05.T177384409596t0000
import Kepler.LP.M05.T36806017230t0000
import Kepler.LP.M05.T216997704901t0000
import Kepler.LP.M05.T96208405704t0000
import Kepler.LP.M05.T60040532976t0000
import Kepler.LP.M05.T42973260420t0000
import Kepler.LP.M05.T158718032522t0000
import Kepler.LP.M05.T235134484990t0000
import Kepler.LP.M05.T225005531269t0000
import Kepler.LP.M05.T114867758911t0000
import Kepler.LP.M05.T19858759778t0000
import Kepler.LP.M05.T99070920569t0000
import Kepler.LP.M05.T244572049723t0000
import Kepler.LP.M05.T167585569471t0000
import Kepler.LP.M05.T55896562241t0000
import Kepler.LP.M05.T235476393827t0000
import Kepler.LP.M05.T186837928777t0000
import Kepler.LP.M05.T98053951600t0000
import Kepler.LP.M05.T103522101200t0000
import Kepler.LP.M05.T149775905469t0000
import Kepler.LP.M05.T177791858469t0000
import Kepler.LP.M05.T236693685291t0000
import Kepler.LP.M05.T83115627451t0000
import Kepler.LP.M05.T61003694585t0000
import Kepler.LP.M05.T80791710713t0000
import Kepler.LP.M05.T216881799181t0000
import Kepler.LP.M05.T206536058797t0000
import Kepler.LP.M05.T172123072540t0000
import Kepler.LP.M05.T126895642946t0000
import Kepler.LP.M05.T147117149734t0000
import Kepler.LP.M05.T69642095867t0000
import Kepler.LP.M05.T239744221777t0000
import Kepler.LP.M05.T125163866407t0000
import Kepler.LP.M05.T229916220181t0000
import Kepler.LP.M05.T94295814018t0000
import Kepler.LP.M05.T180777122366t0000
import Kepler.LP.M05.T133162379030t0000
import Kepler.LP.M05.T190307566485t0000
import Kepler.LP.M05.T177768831832t0000
import Kepler.LP.M05.T20671047178t0000
import Kepler.LP.M05.T185214128969t0000
import Kepler.LP.M05.T4794093520t0000
import Kepler.LP.M05.T28419742916t0000
import Kepler.LP.M05.T104780933986t0000
import Kepler.LP.M05.T57577832441t0000
import Kepler.LP.M05.T95346867197t0000
import Kepler.LP.M05.T207775919901t0000
import Kepler.LP.M05.T77667919274t0000
import Kepler.LP.M05.T147056464127t0000
import Kepler.LP.M05.T134346702289t0000
import Kepler.LP.M05.T144788047627t0000
import Kepler.LP.M05.T52613384636t0000
import Kepler.LP.M05.T79600341407t0000
import Kepler.LP.M05.T194041500448t0000
import Kepler.LP.M05.T226968789983t0000
import Kepler.LP.M05.T182834151834t0000
import Kepler.LP.M05.T134018489916t0000
import Kepler.LP.M05.T249045267866t0000
import Kepler.LP.M05.T126756096581t0000
import Kepler.LP.M05.T123204881189t0000
import Kepler.LP.M05.T14960139950t0000
import Kepler.LP.M05.T126742274413t0000
import Kepler.LP.M05.T18440175018t0000
import Kepler.LP.M05.T58012564798t0000
import Kepler.LP.M05.T91398542445t0000
import Kepler.LP.M05.T11833868152t0000
import Kepler.LP.M05.T141609889041t0000
import Kepler.LP.M05.T21233587501t0000
import Kepler.LP.M05.T196860776586t0000
import Kepler.LP.M05.T198195074689t0000
import Kepler.LP.M05.T25842914140t0000
import Kepler.LP.M05.T29850666868t0000
import Kepler.LP.M05.T214849646187t0000
import Kepler.LP.M05.T246265525290t0000
import Kepler.LP.M05.T132093542652t0000
import Kepler.LP.M05.T146020290705t0000
import Kepler.LP.M05.T240147386624t0000
import Kepler.LP.M05.T22491113810t0000
import Kepler.LP.M05.T134173633596t0000
import Kepler.LP.M05.T220786922700t0000
import Kepler.LP.M05.T151804712930t0000
import Kepler.LP.M05.T125954643066t0000
import Kepler.LP.M05.T36149923540t0000
import Kepler.LP.M05.T218303498481t0000
import Kepler.LP.M05.T144580909912t0000
import Kepler.LP.M05.T90776000592t0000
import Kepler.LP.M05.T242678510422t0000
import Kepler.LP.M05.T13495637908t0000
import Kepler.LP.M05.T227614603748t0000
import Kepler.LP.M05.T211803801482t0000
import Kepler.LP.M05.T150798931048t0000
import Kepler.LP.M05.T207037543647t0000
import Kepler.LP.M05.T33968111329t0000
import Kepler.LP.M05.T42106323087t0000
import Kepler.LP.M05.T45770550674t0000
import Kepler.LP.M05.T29120417023t0000
import Kepler.LP.M05.T85455748802t0000
import Kepler.LP.M05.T98379650630t0000
import Kepler.LP.M05.T207918300265t0000
import Kepler.LP.M05.T106819142460t0000
import Kepler.LP.M05.T219088450077t0000
import Kepler.LP.M05.T113265316180t0000
import Kepler.LP.M05.T60276486094t0000
import Kepler.LP.M05.T83827843190t0000
import Kepler.LP.M05.T31580660281t0000
import Kepler.LP.M05.T146999185345t0000
import Kepler.LP.M05.T140480973465t0000
import Kepler.LP.M05.T18268446667t0000
import Kepler.LP.M05.T153929027168t0000
import Kepler.LP.M05.T155502144781t0000
import Kepler.LP.M05.T122526068934t0000
import Kepler.LP.M05.T47486767728t0000
import Kepler.LP.M05.T79342034711t0000
import Kepler.LP.M05.T53818517765t0000
import Kepler.LP.M05.T177694034883t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `96981272435_t0000`（easy_24#342）
M-05 pin: payload module `Kepler.LP.M05.T96981272435t0000` (packed .dat bound certificate). -/
theorem lpT96981272435t0000 : LpTerminalCertifiedPinned "96981272435_t0000" :=
  ⟨Kepler.LP.M05.T96981272435t0000.pin⟩

/-- `60847729631_t0000`（easy_24#343）
M-05 pin: payload module `Kepler.LP.M05.T60847729631t0000` (packed .dat bound certificate). -/
theorem lpT60847729631t0000 : LpTerminalCertifiedPinned "60847729631_t0000" :=
  ⟨Kepler.LP.M05.T60847729631t0000.pin⟩

/-- `757136376_t0000`（easy_24#344）
M-05 pin: payload module `Kepler.LP.M05.T757136376t0000` (packed .dat bound certificate). -/
theorem lpT757136376t0000 : LpTerminalCertifiedPinned "757136376_t0000" :=
  ⟨Kepler.LP.M05.T757136376t0000.pin⟩

/-- `170655963018_t0000`（easy_24#345）
M-05 pin: payload module `Kepler.LP.M05.T170655963018t0000` (packed .dat bound certificate). -/
theorem lpT170655963018t0000 : LpTerminalCertifiedPinned "170655963018_t0000" :=
  ⟨Kepler.LP.M05.T170655963018t0000.pin⟩

/-- `78480851071_t0000`（easy_24#346）
M-05 pin: payload module `Kepler.LP.M05.T78480851071t0000` (packed .dat bound certificate). -/
theorem lpT78480851071t0000 : LpTerminalCertifiedPinned "78480851071_t0000" :=
  ⟨Kepler.LP.M05.T78480851071t0000.pin⟩

/-- `67052041366_t0000`（easy_24#347）
M-05 pin: payload module `Kepler.LP.M05.T67052041366t0000` (packed .dat bound certificate). -/
theorem lpT67052041366t0000 : LpTerminalCertifiedPinned "67052041366_t0000" :=
  ⟨Kepler.LP.M05.T67052041366t0000.pin⟩

/-- `116900777714_t0000`（easy_24#348）
M-05 pin: payload module `Kepler.LP.M05.T116900777714t0000` (packed .dat bound certificate). -/
theorem lpT116900777714t0000 : LpTerminalCertifiedPinned "116900777714_t0000" :=
  ⟨Kepler.LP.M05.T116900777714t0000.pin⟩

/-- `148424928369_t0000`（easy_24#349）
M-05 pin: payload module `Kepler.LP.M05.T148424928369t0000` (packed .dat bound certificate). -/
theorem lpT148424928369t0000 : LpTerminalCertifiedPinned "148424928369_t0000" :=
  ⟨Kepler.LP.M05.T148424928369t0000.pin⟩

/-- `9697441444_t0000`（easy_24#350）
M-05 pin: payload module `Kepler.LP.M05.T9697441444t0000` (packed .dat bound certificate). -/
theorem lpT9697441444t0000 : LpTerminalCertifiedPinned "9697441444_t0000" :=
  ⟨Kepler.LP.M05.T9697441444t0000.pin⟩

/-- `94750538107_t0000`（easy_24#351）
M-05 pin: payload module `Kepler.LP.M05.T94750538107t0000` (packed .dat bound certificate). -/
theorem lpT94750538107t0000 : LpTerminalCertifiedPinned "94750538107_t0000" :=
  ⟨Kepler.LP.M05.T94750538107t0000.pin⟩

/-- `208783827475_t0000`（easy_24#352）
M-05 pin: payload module `Kepler.LP.M05.T208783827475t0000` (packed .dat bound certificate). -/
theorem lpT208783827475t0000 : LpTerminalCertifiedPinned "208783827475_t0000" :=
  ⟨Kepler.LP.M05.T208783827475t0000.pin⟩

/-- `203507120752_t0000`（easy_24#353）
M-05 pin: payload module `Kepler.LP.M05.T203507120752t0000` (packed .dat bound certificate). -/
theorem lpT203507120752t0000 : LpTerminalCertifiedPinned "203507120752_t0000" :=
  ⟨Kepler.LP.M05.T203507120752t0000.pin⟩

/-- `84627148051_t0000`（easy_24#354）
M-05 pin: payload module `Kepler.LP.M05.T84627148051t0000` (packed .dat bound certificate). -/
theorem lpT84627148051t0000 : LpTerminalCertifiedPinned "84627148051_t0000" :=
  ⟨Kepler.LP.M05.T84627148051t0000.pin⟩

/-- `174275398552_t0000`（easy_24#355）
M-05 pin: payload module `Kepler.LP.M05.T174275398552t0000` (packed .dat bound certificate). -/
theorem lpT174275398552t0000 : LpTerminalCertifiedPinned "174275398552_t0000" :=
  ⟨Kepler.LP.M05.T174275398552t0000.pin⟩

/-- `42325704617_t0000`（easy_24#356）
M-05 pin: payload module `Kepler.LP.M05.T42325704617t0000` (packed .dat bound certificate). -/
theorem lpT42325704617t0000 : LpTerminalCertifiedPinned "42325704617_t0000" :=
  ⟨Kepler.LP.M05.T42325704617t0000.pin⟩

/-- `10962236648_t0000`（easy_24#357）
M-05 pin: payload module `Kepler.LP.M05.T10962236648t0000` (packed .dat bound certificate). -/
theorem lpT10962236648t0000 : LpTerminalCertifiedPinned "10962236648_t0000" :=
  ⟨Kepler.LP.M05.T10962236648t0000.pin⟩

/-- `77164241350_t0000`（easy_24#358）
M-05 pin: payload module `Kepler.LP.M05.T77164241350t0000` (packed .dat bound certificate). -/
theorem lpT77164241350t0000 : LpTerminalCertifiedPinned "77164241350_t0000" :=
  ⟨Kepler.LP.M05.T77164241350t0000.pin⟩

/-- `91638394440_t0000`（easy_24#359）
M-05 pin: payload module `Kepler.LP.M05.T91638394440t0000` (packed .dat bound certificate). -/
theorem lpT91638394440t0000 : LpTerminalCertifiedPinned "91638394440_t0000" :=
  ⟨Kepler.LP.M05.T91638394440t0000.pin⟩

/-- `69739719792_t0000`（easy_24#360）
M-05 pin: payload module `Kepler.LP.M05.T69739719792t0000` (packed .dat bound certificate). -/
theorem lpT69739719792t0000 : LpTerminalCertifiedPinned "69739719792_t0000" :=
  ⟨Kepler.LP.M05.T69739719792t0000.pin⟩

/-- `167665549638_t0000`（easy_24#361）
M-05 pin: payload module `Kepler.LP.M05.T167665549638t0000` (packed .dat bound certificate). -/
theorem lpT167665549638t0000 : LpTerminalCertifiedPinned "167665549638_t0000" :=
  ⟨Kepler.LP.M05.T167665549638t0000.pin⟩

/-- `64347993711_t0000`（easy_24#362）
M-05 pin: payload module `Kepler.LP.M05.T64347993711t0000` (packed .dat bound certificate). -/
theorem lpT64347993711t0000 : LpTerminalCertifiedPinned "64347993711_t0000" :=
  ⟨Kepler.LP.M05.T64347993711t0000.pin⟩

/-- `12548870866_t0000`（easy_24#363）
M-05 pin: payload module `Kepler.LP.M05.T12548870866t0000` (packed .dat bound certificate). -/
theorem lpT12548870866t0000 : LpTerminalCertifiedPinned "12548870866_t0000" :=
  ⟨Kepler.LP.M05.T12548870866t0000.pin⟩

/-- `108275604179_t0000`（easy_24#364）
M-05 pin: payload module `Kepler.LP.M05.T108275604179t0000` (packed .dat bound certificate). -/
theorem lpT108275604179t0000 : LpTerminalCertifiedPinned "108275604179_t0000" :=
  ⟨Kepler.LP.M05.T108275604179t0000.pin⟩

/-- `66566239129_t0000`（easy_24#365）
M-05 pin: payload module `Kepler.LP.M05.T66566239129t0000` (packed .dat bound certificate). -/
theorem lpT66566239129t0000 : LpTerminalCertifiedPinned "66566239129_t0000" :=
  ⟨Kepler.LP.M05.T66566239129t0000.pin⟩

/-- `99370403392_t0000`（easy_24#366）
M-05 pin: payload module `Kepler.LP.M05.T99370403392t0000` (packed .dat bound certificate). -/
theorem lpT99370403392t0000 : LpTerminalCertifiedPinned "99370403392_t0000" :=
  ⟨Kepler.LP.M05.T99370403392t0000.pin⟩

/-- `140306325071_t0000`（easy_24#367）
M-05 pin: payload module `Kepler.LP.M05.T140306325071t0000` (packed .dat bound certificate). -/
theorem lpT140306325071t0000 : LpTerminalCertifiedPinned "140306325071_t0000" :=
  ⟨Kepler.LP.M05.T140306325071t0000.pin⟩

/-- `7643980386_t0000`（easy_24#368）
M-05 pin: payload module `Kepler.LP.M05.T7643980386t0000` (packed .dat bound certificate). -/
theorem lpT7643980386t0000 : LpTerminalCertifiedPinned "7643980386_t0000" :=
  ⟨Kepler.LP.M05.T7643980386t0000.pin⟩

/-- `165238985916_t0000`（easy_24#369）
M-05 pin: payload module `Kepler.LP.M05.T165238985916t0000` (packed .dat bound certificate). -/
theorem lpT165238985916t0000 : LpTerminalCertifiedPinned "165238985916_t0000" :=
  ⟨Kepler.LP.M05.T165238985916t0000.pin⟩

/-- `142817643692_t0000`（easy_24#370）
M-05 pin: payload module `Kepler.LP.M05.T142817643692t0000` (packed .dat bound certificate). -/
theorem lpT142817643692t0000 : LpTerminalCertifiedPinned "142817643692_t0000" :=
  ⟨Kepler.LP.M05.T142817643692t0000.pin⟩

/-- `122040905867_t0000`（easy_24#371）
M-05 pin: payload module `Kepler.LP.M05.T122040905867t0000` (packed .dat bound certificate). -/
theorem lpT122040905867t0000 : LpTerminalCertifiedPinned "122040905867_t0000" :=
  ⟨Kepler.LP.M05.T122040905867t0000.pin⟩

/-- `157891637158_t0000`（easy_24#372）
M-05 pin: payload module `Kepler.LP.M05.T157891637158t0000` (packed .dat bound certificate). -/
theorem lpT157891637158t0000 : LpTerminalCertifiedPinned "157891637158_t0000" :=
  ⟨Kepler.LP.M05.T157891637158t0000.pin⟩

/-- `216500005129_t0000`（easy_24#373）
M-05 pin: payload module `Kepler.LP.M05.T216500005129t0000` (packed .dat bound certificate). -/
theorem lpT216500005129t0000 : LpTerminalCertifiedPinned "216500005129_t0000" :=
  ⟨Kepler.LP.M05.T216500005129t0000.pin⟩

/-- `190069771698_t0000`（easy_24#374）
M-05 pin: payload module `Kepler.LP.M05.T190069771698t0000` (packed .dat bound certificate). -/
theorem lpT190069771698t0000 : LpTerminalCertifiedPinned "190069771698_t0000" :=
  ⟨Kepler.LP.M05.T190069771698t0000.pin⟩

/-- `250830317822_t0000`（easy_24#375）
M-05 pin: payload module `Kepler.LP.M05.T250830317822t0000` (packed .dat bound certificate). -/
theorem lpT250830317822t0000 : LpTerminalCertifiedPinned "250830317822_t0000" :=
  ⟨Kepler.LP.M05.T250830317822t0000.pin⟩

/-- `211362345259_t0000`（easy_24#376）
M-05 pin: payload module `Kepler.LP.M05.T211362345259t0000` (packed .dat bound certificate). -/
theorem lpT211362345259t0000 : LpTerminalCertifiedPinned "211362345259_t0000" :=
  ⟨Kepler.LP.M05.T211362345259t0000.pin⟩

/-- `213247549143_t0000`（easy_24#377）
M-05 pin: payload module `Kepler.LP.M05.T213247549143t0000` (packed .dat bound certificate). -/
theorem lpT213247549143t0000 : LpTerminalCertifiedPinned "213247549143_t0000" :=
  ⟨Kepler.LP.M05.T213247549143t0000.pin⟩

/-- `112854598898_t0000`（easy_24#378）
M-05 pin: payload module `Kepler.LP.M05.T112854598898t0000` (packed .dat bound certificate). -/
theorem lpT112854598898t0000 : LpTerminalCertifiedPinned "112854598898_t0000" :=
  ⟨Kepler.LP.M05.T112854598898t0000.pin⟩

/-- `150383296556_t0000`（easy_24#379）
M-05 pin: payload module `Kepler.LP.M05.T150383296556t0000` (packed .dat bound certificate). -/
theorem lpT150383296556t0000 : LpTerminalCertifiedPinned "150383296556_t0000" :=
  ⟨Kepler.LP.M05.T150383296556t0000.pin⟩

/-- `62383465622_t0000`（easy_24#380）
M-05 pin: payload module `Kepler.LP.M05.T62383465622t0000` (packed .dat bound certificate). -/
theorem lpT62383465622t0000 : LpTerminalCertifiedPinned "62383465622_t0000" :=
  ⟨Kepler.LP.M05.T62383465622t0000.pin⟩

/-- `236735382319_t0000`（easy_24#381）
M-05 pin: payload module `Kepler.LP.M05.T236735382319t0000` (packed .dat bound certificate). -/
theorem lpT236735382319t0000 : LpTerminalCertifiedPinned "236735382319_t0000" :=
  ⟨Kepler.LP.M05.T236735382319t0000.pin⟩

/-- `239789856635_t0000`（easy_24#382）
M-05 pin: payload module `Kepler.LP.M05.T239789856635t0000` (packed .dat bound certificate). -/
theorem lpT239789856635t0000 : LpTerminalCertifiedPinned "239789856635_t0000" :=
  ⟨Kepler.LP.M05.T239789856635t0000.pin⟩

/-- `192029865226_t0000`（easy_24#383）
M-05 pin: payload module `Kepler.LP.M05.T192029865226t0000` (packed .dat bound certificate). -/
theorem lpT192029865226t0000 : LpTerminalCertifiedPinned "192029865226_t0000" :=
  ⟨Kepler.LP.M05.T192029865226t0000.pin⟩

/-- `233372139832_t0000`（easy_24#384）
M-05 pin: payload module `Kepler.LP.M05.T233372139832t0000` (packed .dat bound certificate). -/
theorem lpT233372139832t0000 : LpTerminalCertifiedPinned "233372139832_t0000" :=
  ⟨Kepler.LP.M05.T233372139832t0000.pin⟩

/-- `158444940942_t0000`（easy_24#385）
M-05 pin: payload module `Kepler.LP.M05.T158444940942t0000` (packed .dat bound certificate). -/
theorem lpT158444940942t0000 : LpTerminalCertifiedPinned "158444940942_t0000" :=
  ⟨Kepler.LP.M05.T158444940942t0000.pin⟩

/-- `165718234354_t0000`（easy_24#386）
M-05 pin: payload module `Kepler.LP.M05.T165718234354t0000` (packed .dat bound certificate). -/
theorem lpT165718234354t0000 : LpTerminalCertifiedPinned "165718234354_t0000" :=
  ⟨Kepler.LP.M05.T165718234354t0000.pin⟩

/-- `72385448436_t0000`（easy_24#387）
M-05 pin: payload module `Kepler.LP.M05.T72385448436t0000` (packed .dat bound certificate). -/
theorem lpT72385448436t0000 : LpTerminalCertifiedPinned "72385448436_t0000" :=
  ⟨Kepler.LP.M05.T72385448436t0000.pin⟩

/-- `189102075072_t0000`（easy_24#388）
M-05 pin: payload module `Kepler.LP.M05.T189102075072t0000` (packed .dat bound certificate). -/
theorem lpT189102075072t0000 : LpTerminalCertifiedPinned "189102075072_t0000" :=
  ⟨Kepler.LP.M05.T189102075072t0000.pin⟩

/-- `19440542750_t0000`（easy_24#389）
M-05 pin: payload module `Kepler.LP.M05.T19440542750t0000` (packed .dat bound certificate). -/
theorem lpT19440542750t0000 : LpTerminalCertifiedPinned "19440542750_t0000" :=
  ⟨Kepler.LP.M05.T19440542750t0000.pin⟩

/-- `250848185521_t0000`（easy_24#390）
M-05 pin: payload module `Kepler.LP.M05.T250848185521t0000` (packed .dat bound certificate). -/
theorem lpT250848185521t0000 : LpTerminalCertifiedPinned "250848185521_t0000" :=
  ⟨Kepler.LP.M05.T250848185521t0000.pin⟩

/-- `186799548844_t0000`（easy_24#391）
M-05 pin: payload module `Kepler.LP.M05.T186799548844t0000` (packed .dat bound certificate). -/
theorem lpT186799548844t0000 : LpTerminalCertifiedPinned "186799548844_t0000" :=
  ⟨Kepler.LP.M05.T186799548844t0000.pin⟩

/-- `76687050823_t0000`（easy_24#392）
M-05 pin: payload module `Kepler.LP.M05.T76687050823t0000` (packed .dat bound certificate). -/
theorem lpT76687050823t0000 : LpTerminalCertifiedPinned "76687050823_t0000" :=
  ⟨Kepler.LP.M05.T76687050823t0000.pin⟩

/-- `131178188777_t0000`（easy_24#393）
M-05 pin: payload module `Kepler.LP.M05.T131178188777t0000` (packed .dat bound certificate). -/
theorem lpT131178188777t0000 : LpTerminalCertifiedPinned "131178188777_t0000" :=
  ⟨Kepler.LP.M05.T131178188777t0000.pin⟩

/-- `11062404093_t0000`（easy_24#394）
M-05 pin: payload module `Kepler.LP.M05.T11062404093t0000` (packed .dat bound certificate). -/
theorem lpT11062404093t0000 : LpTerminalCertifiedPinned "11062404093_t0000" :=
  ⟨Kepler.LP.M05.T11062404093t0000.pin⟩

/-- `64985938853_t0000`（easy_24#395）
M-05 pin: payload module `Kepler.LP.M05.T64985938853t0000` (packed .dat bound certificate). -/
theorem lpT64985938853t0000 : LpTerminalCertifiedPinned "64985938853_t0000" :=
  ⟨Kepler.LP.M05.T64985938853t0000.pin⟩

/-- `240892874261_t0000`（easy_24#396）
M-05 pin: payload module `Kepler.LP.M05.T240892874261t0000` (packed .dat bound certificate). -/
theorem lpT240892874261t0000 : LpTerminalCertifiedPinned "240892874261_t0000" :=
  ⟨Kepler.LP.M05.T240892874261t0000.pin⟩

/-- `135930518403_t0000`（easy_24#397）
M-05 pin: payload module `Kepler.LP.M05.T135930518403t0000` (packed .dat bound certificate). -/
theorem lpT135930518403t0000 : LpTerminalCertifiedPinned "135930518403_t0000" :=
  ⟨Kepler.LP.M05.T135930518403t0000.pin⟩

/-- `94522146530_t0000`（easy_24#398）
M-05 pin: payload module `Kepler.LP.M05.T94522146530t0000` (packed .dat bound certificate). -/
theorem lpT94522146530t0000 : LpTerminalCertifiedPinned "94522146530_t0000" :=
  ⟨Kepler.LP.M05.T94522146530t0000.pin⟩

/-- `209986500083_t0000`（easy_24#399）
M-05 pin: payload module `Kepler.LP.M05.T209986500083t0000` (packed .dat bound certificate). -/
theorem lpT209986500083t0000 : LpTerminalCertifiedPinned "209986500083_t0000" :=
  ⟨Kepler.LP.M05.T209986500083t0000.pin⟩

/-- `171905436523_t0000`（easy_24#400）
M-05 pin: payload module `Kepler.LP.M05.T171905436523t0000` (packed .dat bound certificate). -/
theorem lpT171905436523t0000 : LpTerminalCertifiedPinned "171905436523_t0000" :=
  ⟨Kepler.LP.M05.T171905436523t0000.pin⟩

/-- `128664888261_t0000`（easy_24#401）
M-05 pin: payload module `Kepler.LP.M05.T128664888261t0000` (packed .dat bound certificate). -/
theorem lpT128664888261t0000 : LpTerminalCertifiedPinned "128664888261_t0000" :=
  ⟨Kepler.LP.M05.T128664888261t0000.pin⟩

/-- `170195004578_t0000`（easy_24#402）
M-05 pin: payload module `Kepler.LP.M05.T170195004578t0000` (packed .dat bound certificate). -/
theorem lpT170195004578t0000 : LpTerminalCertifiedPinned "170195004578_t0000" :=
  ⟨Kepler.LP.M05.T170195004578t0000.pin⟩

/-- `237800519064_t0000`（easy_24#403）
M-05 pin: payload module `Kepler.LP.M05.T237800519064t0000` (packed .dat bound certificate). -/
theorem lpT237800519064t0000 : LpTerminalCertifiedPinned "237800519064_t0000" :=
  ⟨Kepler.LP.M05.T237800519064t0000.pin⟩

/-- `231702497601_t0000`（easy_24#404）
M-05 pin: payload module `Kepler.LP.M05.T231702497601t0000` (packed .dat bound certificate). -/
theorem lpT231702497601t0000 : LpTerminalCertifiedPinned "231702497601_t0000" :=
  ⟨Kepler.LP.M05.T231702497601t0000.pin⟩

/-- `80439991902_t0000`（easy_24#405）
M-05 pin: payload module `Kepler.LP.M05.T80439991902t0000` (packed .dat bound certificate). -/
theorem lpT80439991902t0000 : LpTerminalCertifiedPinned "80439991902_t0000" :=
  ⟨Kepler.LP.M05.T80439991902t0000.pin⟩

/-- `133059141628_t0000`（easy_24#406）
M-05 pin: payload module `Kepler.LP.M05.T133059141628t0000` (packed .dat bound certificate). -/
theorem lpT133059141628t0000 : LpTerminalCertifiedPinned "133059141628_t0000" :=
  ⟨Kepler.LP.M05.T133059141628t0000.pin⟩

/-- `169660485202_t0000`（easy_24#407）
M-05 pin: payload module `Kepler.LP.M05.T169660485202t0000` (packed .dat bound certificate). -/
theorem lpT169660485202t0000 : LpTerminalCertifiedPinned "169660485202_t0000" :=
  ⟨Kepler.LP.M05.T169660485202t0000.pin⟩

/-- `118721224640_t0000`（easy_24#408）
M-05 pin: payload module `Kepler.LP.M05.T118721224640t0000` (packed .dat bound certificate). -/
theorem lpT118721224640t0000 : LpTerminalCertifiedPinned "118721224640_t0000" :=
  ⟨Kepler.LP.M05.T118721224640t0000.pin⟩

/-- `203777640333_t0000`（easy_24#409）
M-05 pin: payload module `Kepler.LP.M05.T203777640333t0000` (packed .dat bound certificate). -/
theorem lpT203777640333t0000 : LpTerminalCertifiedPinned "203777640333_t0000" :=
  ⟨Kepler.LP.M05.T203777640333t0000.pin⟩

/-- `189523720017_t0000`（easy_24#410）
M-05 pin: payload module `Kepler.LP.M05.T189523720017t0000` (packed .dat bound certificate). -/
theorem lpT189523720017t0000 : LpTerminalCertifiedPinned "189523720017_t0000" :=
  ⟨Kepler.LP.M05.T189523720017t0000.pin⟩

/-- `10248928308_t0000`（easy_24#411）
M-05 pin: payload module `Kepler.LP.M05.T10248928308t0000` (packed .dat bound certificate). -/
theorem lpT10248928308t0000 : LpTerminalCertifiedPinned "10248928308_t0000" :=
  ⟨Kepler.LP.M05.T10248928308t0000.pin⟩

/-- `74130399734_t0000`（easy_24#412）
M-05 pin: payload module `Kepler.LP.M05.T74130399734t0000` (packed .dat bound certificate). -/
theorem lpT74130399734t0000 : LpTerminalCertifiedPinned "74130399734_t0000" :=
  ⟨Kepler.LP.M05.T74130399734t0000.pin⟩

/-- `233008476716_t0000`（easy_24#413）
M-05 pin: payload module `Kepler.LP.M05.T233008476716t0000` (packed .dat bound certificate). -/
theorem lpT233008476716t0000 : LpTerminalCertifiedPinned "233008476716_t0000" :=
  ⟨Kepler.LP.M05.T233008476716t0000.pin⟩

/-- `189266743864_t0000`（easy_24#414）
M-05 pin: payload module `Kepler.LP.M05.T189266743864t0000` (packed .dat bound certificate). -/
theorem lpT189266743864t0000 : LpTerminalCertifiedPinned "189266743864_t0000" :=
  ⟨Kepler.LP.M05.T189266743864t0000.pin⟩

/-- `137445123833_t0000`（easy_24#415）
M-05 pin: payload module `Kepler.LP.M05.T137445123833t0000` (packed .dat bound certificate). -/
theorem lpT137445123833t0000 : LpTerminalCertifiedPinned "137445123833_t0000" :=
  ⟨Kepler.LP.M05.T137445123833t0000.pin⟩

/-- `104116174527_t0000`（easy_24#416）
M-05 pin: payload module `Kepler.LP.M05.T104116174527t0000` (packed .dat bound certificate). -/
theorem lpT104116174527t0000 : LpTerminalCertifiedPinned "104116174527_t0000" :=
  ⟨Kepler.LP.M05.T104116174527t0000.pin⟩

/-- `12324293468_t0000`（easy_24#417）
M-05 pin: payload module `Kepler.LP.M05.T12324293468t0000` (packed .dat bound certificate). -/
theorem lpT12324293468t0000 : LpTerminalCertifiedPinned "12324293468_t0000" :=
  ⟨Kepler.LP.M05.T12324293468t0000.pin⟩

/-- `161806995831_t0000`（easy_24#418）
M-05 pin: payload module `Kepler.LP.M05.T161806995831t0000` (packed .dat bound certificate). -/
theorem lpT161806995831t0000 : LpTerminalCertifiedPinned "161806995831_t0000" :=
  ⟨Kepler.LP.M05.T161806995831t0000.pin⟩

/-- `24284376569_t0000`（easy_24#419）
M-05 pin: payload module `Kepler.LP.M05.T24284376569t0000` (packed .dat bound certificate). -/
theorem lpT24284376569t0000 : LpTerminalCertifiedPinned "24284376569_t0000" :=
  ⟨Kepler.LP.M05.T24284376569t0000.pin⟩

/-- `242753274281_t0000`（easy_24#420）
M-05 pin: payload module `Kepler.LP.M05.T242753274281t0000` (packed .dat bound certificate). -/
theorem lpT242753274281t0000 : LpTerminalCertifiedPinned "242753274281_t0000" :=
  ⟨Kepler.LP.M05.T242753274281t0000.pin⟩

/-- `93943037394_t0000`（easy_24#421）
M-05 pin: payload module `Kepler.LP.M05.T93943037394t0000` (packed .dat bound certificate). -/
theorem lpT93943037394t0000 : LpTerminalCertifiedPinned "93943037394_t0000" :=
  ⟨Kepler.LP.M05.T93943037394t0000.pin⟩

/-- `17280182306_t0000`（easy_24#422）
M-05 pin: payload module `Kepler.LP.M05.T17280182306t0000` (packed .dat bound certificate). -/
theorem lpT17280182306t0000 : LpTerminalCertifiedPinned "17280182306_t0000" :=
  ⟨Kepler.LP.M05.T17280182306t0000.pin⟩

/-- `170746652888_t0000`（easy_24#423）
M-05 pin: payload module `Kepler.LP.M05.T170746652888t0000` (packed .dat bound certificate). -/
theorem lpT170746652888t0000 : LpTerminalCertifiedPinned "170746652888_t0000" :=
  ⟨Kepler.LP.M05.T170746652888t0000.pin⟩

/-- `44907759418_t0000`（easy_24#424）
M-05 pin: payload module `Kepler.LP.M05.T44907759418t0000` (packed .dat bound certificate). -/
theorem lpT44907759418t0000 : LpTerminalCertifiedPinned "44907759418_t0000" :=
  ⟨Kepler.LP.M05.T44907759418t0000.pin⟩

/-- `93690120317_t0000`（easy_24#425）
M-05 pin: payload module `Kepler.LP.M05.T93690120317t0000` (packed .dat bound certificate). -/
theorem lpT93690120317t0000 : LpTerminalCertifiedPinned "93690120317_t0000" :=
  ⟨Kepler.LP.M05.T93690120317t0000.pin⟩

/-- `217498497764_t0000`（easy_24#426）
M-05 pin: payload module `Kepler.LP.M05.T217498497764t0000` (packed .dat bound certificate). -/
theorem lpT217498497764t0000 : LpTerminalCertifiedPinned "217498497764_t0000" :=
  ⟨Kepler.LP.M05.T217498497764t0000.pin⟩

/-- `173912514124_t0000`（easy_24#427）
M-05 pin: payload module `Kepler.LP.M05.T173912514124t0000` (packed .dat bound certificate). -/
theorem lpT173912514124t0000 : LpTerminalCertifiedPinned "173912514124_t0000" :=
  ⟨Kepler.LP.M05.T173912514124t0000.pin⟩

/-- `13795250758_t0000`（easy_24#428）
M-05 pin: payload module `Kepler.LP.M05.T13795250758t0000` (packed .dat bound certificate). -/
theorem lpT13795250758t0000 : LpTerminalCertifiedPinned "13795250758_t0000" :=
  ⟨Kepler.LP.M05.T13795250758t0000.pin⟩

/-- `62746654681_t0000`（easy_24#429）
M-05 pin: payload module `Kepler.LP.M05.T62746654681t0000` (packed .dat bound certificate). -/
theorem lpT62746654681t0000 : LpTerminalCertifiedPinned "62746654681_t0000" :=
  ⟨Kepler.LP.M05.T62746654681t0000.pin⟩

/-- `145086054736_t0000`（easy_24#430）
M-05 pin: payload module `Kepler.LP.M05.T145086054736t0000` (packed .dat bound certificate). -/
theorem lpT145086054736t0000 : LpTerminalCertifiedPinned "145086054736_t0000" :=
  ⟨Kepler.LP.M05.T145086054736t0000.pin⟩

/-- `133584908550_t0000`（easy_24#431）
M-05 pin: payload module `Kepler.LP.M05.T133584908550t0000` (packed .dat bound certificate). -/
theorem lpT133584908550t0000 : LpTerminalCertifiedPinned "133584908550_t0000" :=
  ⟨Kepler.LP.M05.T133584908550t0000.pin⟩

/-- `30976879296_t0000`（easy_24#432）
M-05 pin: payload module `Kepler.LP.M05.T30976879296t0000` (packed .dat bound certificate). -/
theorem lpT30976879296t0000 : LpTerminalCertifiedPinned "30976879296_t0000" :=
  ⟨Kepler.LP.M05.T30976879296t0000.pin⟩

/-- `246858986091_t0000`（easy_24#433）
M-05 pin: payload module `Kepler.LP.M05.T246858986091t0000` (packed .dat bound certificate). -/
theorem lpT246858986091t0000 : LpTerminalCertifiedPinned "246858986091_t0000" :=
  ⟨Kepler.LP.M05.T246858986091t0000.pin⟩

/-- `84967075969_t0000`（easy_24#434）
M-05 pin: payload module `Kepler.LP.M05.T84967075969t0000` (packed .dat bound certificate). -/
theorem lpT84967075969t0000 : LpTerminalCertifiedPinned "84967075969_t0000" :=
  ⟨Kepler.LP.M05.T84967075969t0000.pin⟩

/-- `155506644425_t0000`（easy_24#435）
M-05 pin: payload module `Kepler.LP.M05.T155506644425t0000` (packed .dat bound certificate). -/
theorem lpT155506644425t0000 : LpTerminalCertifiedPinned "155506644425_t0000" :=
  ⟨Kepler.LP.M05.T155506644425t0000.pin⟩

/-- `189273186853_t0000`（easy_24#436）
M-05 pin: payload module `Kepler.LP.M05.T189273186853t0000` (packed .dat bound certificate). -/
theorem lpT189273186853t0000 : LpTerminalCertifiedPinned "189273186853_t0000" :=
  ⟨Kepler.LP.M05.T189273186853t0000.pin⟩

/-- `239280477281_t0000`（easy_24#437）
M-05 pin: payload module `Kepler.LP.M05.T239280477281t0000` (packed .dat bound certificate). -/
theorem lpT239280477281t0000 : LpTerminalCertifiedPinned "239280477281_t0000" :=
  ⟨Kepler.LP.M05.T239280477281t0000.pin⟩

/-- `167771927509_t0000`（easy_24#438）
M-05 pin: payload module `Kepler.LP.M05.T167771927509t0000` (packed .dat bound certificate). -/
theorem lpT167771927509t0000 : LpTerminalCertifiedPinned "167771927509_t0000" :=
  ⟨Kepler.LP.M05.T167771927509t0000.pin⟩

/-- `124546462170_t0000`（easy_24#439）
M-05 pin: payload module `Kepler.LP.M05.T124546462170t0000` (packed .dat bound certificate). -/
theorem lpT124546462170t0000 : LpTerminalCertifiedPinned "124546462170_t0000" :=
  ⟨Kepler.LP.M05.T124546462170t0000.pin⟩

/-- `83287267288_t0000`（easy_24#440）
M-05 pin: payload module `Kepler.LP.M05.T83287267288t0000` (packed .dat bound certificate). -/
theorem lpT83287267288t0000 : LpTerminalCertifiedPinned "83287267288_t0000" :=
  ⟨Kepler.LP.M05.T83287267288t0000.pin⟩

/-- `166567292431_t0000`（easy_24#441）
M-05 pin: payload module `Kepler.LP.M05.T166567292431t0000` (packed .dat bound certificate). -/
theorem lpT166567292431t0000 : LpTerminalCertifiedPinned "166567292431_t0000" :=
  ⟨Kepler.LP.M05.T166567292431t0000.pin⟩

/-- `170557161192_t0000`（easy_24#442）
M-05 pin: payload module `Kepler.LP.M05.T170557161192t0000` (packed .dat bound certificate). -/
theorem lpT170557161192t0000 : LpTerminalCertifiedPinned "170557161192_t0000" :=
  ⟨Kepler.LP.M05.T170557161192t0000.pin⟩

/-- `23127783865_t0000`（easy_24#443）
M-05 pin: payload module `Kepler.LP.M05.T23127783865t0000` (packed .dat bound certificate). -/
theorem lpT23127783865t0000 : LpTerminalCertifiedPinned "23127783865_t0000" :=
  ⟨Kepler.LP.M05.T23127783865t0000.pin⟩

/-- `126924292046_t0000`（easy_24#444）
M-05 pin: payload module `Kepler.LP.M05.T126924292046t0000` (packed .dat bound certificate). -/
theorem lpT126924292046t0000 : LpTerminalCertifiedPinned "126924292046_t0000" :=
  ⟨Kepler.LP.M05.T126924292046t0000.pin⟩

/-- `199465539831_t0000`（easy_24#445）
M-05 pin: payload module `Kepler.LP.M05.T199465539831t0000` (packed .dat bound certificate). -/
theorem lpT199465539831t0000 : LpTerminalCertifiedPinned "199465539831_t0000" :=
  ⟨Kepler.LP.M05.T199465539831t0000.pin⟩

/-- `206687040541_t0000`（easy_24#446）
M-05 pin: payload module `Kepler.LP.M05.T206687040541t0000` (packed .dat bound certificate). -/
theorem lpT206687040541t0000 : LpTerminalCertifiedPinned "206687040541_t0000" :=
  ⟨Kepler.LP.M05.T206687040541t0000.pin⟩

/-- `216874497905_t0000`（easy_24#447）
M-05 pin: payload module `Kepler.LP.M05.T216874497905t0000` (packed .dat bound certificate). -/
theorem lpT216874497905t0000 : LpTerminalCertifiedPinned "216874497905_t0000" :=
  ⟨Kepler.LP.M05.T216874497905t0000.pin⟩

/-- `63917576180_t0000`（easy_24#448）
M-05 pin: payload module `Kepler.LP.M05.T63917576180t0000` (packed .dat bound certificate). -/
theorem lpT63917576180t0000 : LpTerminalCertifiedPinned "63917576180_t0000" :=
  ⟨Kepler.LP.M05.T63917576180t0000.pin⟩

/-- `230221854626_t0000`（easy_24#449）
M-05 pin: payload module `Kepler.LP.M05.T230221854626t0000` (packed .dat bound certificate). -/
theorem lpT230221854626t0000 : LpTerminalCertifiedPinned "230221854626_t0000" :=
  ⟨Kepler.LP.M05.T230221854626t0000.pin⟩

/-- `249697056744_t0000`（easy_24#450）
M-05 pin: payload module `Kepler.LP.M05.T249697056744t0000` (packed .dat bound certificate). -/
theorem lpT249697056744t0000 : LpTerminalCertifiedPinned "249697056744_t0000" :=
  ⟨Kepler.LP.M05.T249697056744t0000.pin⟩

/-- `242877313473_t0000`（easy_24#451）
M-05 pin: payload module `Kepler.LP.M05.T242877313473t0000` (packed .dat bound certificate). -/
theorem lpT242877313473t0000 : LpTerminalCertifiedPinned "242877313473_t0000" :=
  ⟨Kepler.LP.M05.T242877313473t0000.pin⟩

/-- `156381280437_t0000`（easy_24#452）
M-05 pin: payload module `Kepler.LP.M05.T156381280437t0000` (packed .dat bound certificate). -/
theorem lpT156381280437t0000 : LpTerminalCertifiedPinned "156381280437_t0000" :=
  ⟨Kepler.LP.M05.T156381280437t0000.pin⟩

/-- `49769457476_t0000`（easy_24#453）
M-05 pin: payload module `Kepler.LP.M05.T49769457476t0000` (packed .dat bound certificate). -/
theorem lpT49769457476t0000 : LpTerminalCertifiedPinned "49769457476_t0000" :=
  ⟨Kepler.LP.M05.T49769457476t0000.pin⟩

/-- `28853148437_t0000`（easy_24#454）
M-05 pin: payload module `Kepler.LP.M05.T28853148437t0000` (packed .dat bound certificate). -/
theorem lpT28853148437t0000 : LpTerminalCertifiedPinned "28853148437_t0000" :=
  ⟨Kepler.LP.M05.T28853148437t0000.pin⟩

/-- `183496881867_t0000`（easy_24#455）
M-05 pin: payload module `Kepler.LP.M05.T183496881867t0000` (packed .dat bound certificate). -/
theorem lpT183496881867t0000 : LpTerminalCertifiedPinned "183496881867_t0000" :=
  ⟨Kepler.LP.M05.T183496881867t0000.pin⟩

/-- `194593950854_t0000`（easy_24#456）
M-05 pin: payload module `Kepler.LP.M05.T194593950854t0000` (packed .dat bound certificate). -/
theorem lpT194593950854t0000 : LpTerminalCertifiedPinned "194593950854_t0000" :=
  ⟨Kepler.LP.M05.T194593950854t0000.pin⟩

/-- `45906557418_t0000`（easy_24#457）
M-05 pin: payload module `Kepler.LP.M05.T45906557418t0000` (packed .dat bound certificate). -/
theorem lpT45906557418t0000 : LpTerminalCertifiedPinned "45906557418_t0000" :=
  ⟨Kepler.LP.M05.T45906557418t0000.pin⟩

/-- `38743162298_t0000`（easy_24#458）
M-05 pin: payload module `Kepler.LP.M05.T38743162298t0000` (packed .dat bound certificate). -/
theorem lpT38743162298t0000 : LpTerminalCertifiedPinned "38743162298_t0000" :=
  ⟨Kepler.LP.M05.T38743162298t0000.pin⟩

/-- `149706067312_t0000`（easy_24#459）
M-05 pin: payload module `Kepler.LP.M05.T149706067312t0000` (packed .dat bound certificate). -/
theorem lpT149706067312t0000 : LpTerminalCertifiedPinned "149706067312_t0000" :=
  ⟨Kepler.LP.M05.T149706067312t0000.pin⟩

/-- `185364044554_t0000`（easy_24#460）
M-05 pin: payload module `Kepler.LP.M05.T185364044554t0000` (packed .dat bound certificate). -/
theorem lpT185364044554t0000 : LpTerminalCertifiedPinned "185364044554_t0000" :=
  ⟨Kepler.LP.M05.T185364044554t0000.pin⟩

/-- `82796673109_t0000`（easy_24#461）
M-05 pin: payload module `Kepler.LP.M05.T82796673109t0000` (packed .dat bound certificate). -/
theorem lpT82796673109t0000 : LpTerminalCertifiedPinned "82796673109_t0000" :=
  ⟨Kepler.LP.M05.T82796673109t0000.pin⟩

/-- `74475174768_t0000`（easy_24#462）
M-05 pin: payload module `Kepler.LP.M05.T74475174768t0000` (packed .dat bound certificate). -/
theorem lpT74475174768t0000 : LpTerminalCertifiedPinned "74475174768_t0000" :=
  ⟨Kepler.LP.M05.T74475174768t0000.pin⟩

/-- `177062413923_t0000`（easy_24#463）
M-05 pin: payload module `Kepler.LP.M05.T177062413923t0000` (packed .dat bound certificate). -/
theorem lpT177062413923t0000 : LpTerminalCertifiedPinned "177062413923_t0000" :=
  ⟨Kepler.LP.M05.T177062413923t0000.pin⟩

/-- `204974408177_t0000`（easy_24#464）
M-05 pin: payload module `Kepler.LP.M05.T204974408177t0000` (packed .dat bound certificate). -/
theorem lpT204974408177t0000 : LpTerminalCertifiedPinned "204974408177_t0000" :=
  ⟨Kepler.LP.M05.T204974408177t0000.pin⟩

/-- `97041744849_t0000`（easy_24#465）
M-05 pin: payload module `Kepler.LP.M05.T97041744849t0000` (packed .dat bound certificate). -/
theorem lpT97041744849t0000 : LpTerminalCertifiedPinned "97041744849_t0000" :=
  ⟨Kepler.LP.M05.T97041744849t0000.pin⟩

/-- `196127004787_t0000`（easy_24#466）
M-05 pin: payload module `Kepler.LP.M05.T196127004787t0000` (packed .dat bound certificate). -/
theorem lpT196127004787t0000 : LpTerminalCertifiedPinned "196127004787_t0000" :=
  ⟨Kepler.LP.M05.T196127004787t0000.pin⟩

/-- `87712986841_t0000`（easy_24#467）
M-05 pin: payload module `Kepler.LP.M05.T87712986841t0000` (packed .dat bound certificate). -/
theorem lpT87712986841t0000 : LpTerminalCertifiedPinned "87712986841_t0000" :=
  ⟨Kepler.LP.M05.T87712986841t0000.pin⟩

/-- `49490789415_t0000`（easy_24#468）
M-05 pin: payload module `Kepler.LP.M05.T49490789415t0000` (packed .dat bound certificate). -/
theorem lpT49490789415t0000 : LpTerminalCertifiedPinned "49490789415_t0000" :=
  ⟨Kepler.LP.M05.T49490789415t0000.pin⟩

/-- `152702494814_t0000`（easy_24#469）
M-05 pin: payload module `Kepler.LP.M05.T152702494814t0000` (packed .dat bound certificate). -/
theorem lpT152702494814t0000 : LpTerminalCertifiedPinned "152702494814_t0000" :=
  ⟨Kepler.LP.M05.T152702494814t0000.pin⟩

/-- `63626733509_t0000`（easy_24#470）
M-05 pin: payload module `Kepler.LP.M05.T63626733509t0000` (packed .dat bound certificate). -/
theorem lpT63626733509t0000 : LpTerminalCertifiedPinned "63626733509_t0000" :=
  ⟨Kepler.LP.M05.T63626733509t0000.pin⟩

/-- `56720583_t0000`（easy_24#471）
M-05 pin: payload module `Kepler.LP.M05.T56720583t0000` (packed .dat bound certificate). -/
theorem lpT56720583t0000 : LpTerminalCertifiedPinned "56720583_t0000" :=
  ⟨Kepler.LP.M05.T56720583t0000.pin⟩

/-- `66084648730_t0000`（easy_24#472）
M-05 pin: payload module `Kepler.LP.M05.T66084648730t0000` (packed .dat bound certificate). -/
theorem lpT66084648730t0000 : LpTerminalCertifiedPinned "66084648730_t0000" :=
  ⟨Kepler.LP.M05.T66084648730t0000.pin⟩

/-- `81637184082_t0000`（easy_24#473）
M-05 pin: payload module `Kepler.LP.M05.T81637184082t0000` (packed .dat bound certificate). -/
theorem lpT81637184082t0000 : LpTerminalCertifiedPinned "81637184082_t0000" :=
  ⟨Kepler.LP.M05.T81637184082t0000.pin⟩

/-- `74656469272_t0000`（easy_24#474）
M-05 pin: payload module `Kepler.LP.M05.T74656469272t0000` (packed .dat bound certificate). -/
theorem lpT74656469272t0000 : LpTerminalCertifiedPinned "74656469272_t0000" :=
  ⟨Kepler.LP.M05.T74656469272t0000.pin⟩

/-- `114353324000_t0000`（easy_24#475）
M-05 pin: payload module `Kepler.LP.M05.T114353324000t0000` (packed .dat bound certificate). -/
theorem lpT114353324000t0000 : LpTerminalCertifiedPinned "114353324000_t0000" :=
  ⟨Kepler.LP.M05.T114353324000t0000.pin⟩

/-- `187057665317_t0000`（easy_24#476）
M-05 pin: payload module `Kepler.LP.M05.T187057665317t0000` (packed .dat bound certificate). -/
theorem lpT187057665317t0000 : LpTerminalCertifiedPinned "187057665317_t0000" :=
  ⟨Kepler.LP.M05.T187057665317t0000.pin⟩

/-- `177384409596_t0000`（easy_24#477）
M-05 pin: payload module `Kepler.LP.M05.T177384409596t0000` (packed .dat bound certificate). -/
theorem lpT177384409596t0000 : LpTerminalCertifiedPinned "177384409596_t0000" :=
  ⟨Kepler.LP.M05.T177384409596t0000.pin⟩

/-- `36806017230_t0000`（easy_24#478）
M-05 pin: payload module `Kepler.LP.M05.T36806017230t0000` (packed .dat bound certificate). -/
theorem lpT36806017230t0000 : LpTerminalCertifiedPinned "36806017230_t0000" :=
  ⟨Kepler.LP.M05.T36806017230t0000.pin⟩

/-- `216997704901_t0000`（easy_24#479）
M-05 pin: payload module `Kepler.LP.M05.T216997704901t0000` (packed .dat bound certificate). -/
theorem lpT216997704901t0000 : LpTerminalCertifiedPinned "216997704901_t0000" :=
  ⟨Kepler.LP.M05.T216997704901t0000.pin⟩

/-- `96208405704_t0000`（easy_24#480）
M-05 pin: payload module `Kepler.LP.M05.T96208405704t0000` (packed .dat bound certificate). -/
theorem lpT96208405704t0000 : LpTerminalCertifiedPinned "96208405704_t0000" :=
  ⟨Kepler.LP.M05.T96208405704t0000.pin⟩

/-- `60040532976_t0000`（easy_24#481）
M-05 pin: payload module `Kepler.LP.M05.T60040532976t0000` (packed .dat bound certificate). -/
theorem lpT60040532976t0000 : LpTerminalCertifiedPinned "60040532976_t0000" :=
  ⟨Kepler.LP.M05.T60040532976t0000.pin⟩

/-- `42973260420_t0000`（easy_24#482）
M-05 pin: payload module `Kepler.LP.M05.T42973260420t0000` (packed .dat bound certificate). -/
theorem lpT42973260420t0000 : LpTerminalCertifiedPinned "42973260420_t0000" :=
  ⟨Kepler.LP.M05.T42973260420t0000.pin⟩

/-- `158718032522_t0000`（easy_24#483）
M-05 pin: payload module `Kepler.LP.M05.T158718032522t0000` (packed .dat bound certificate). -/
theorem lpT158718032522t0000 : LpTerminalCertifiedPinned "158718032522_t0000" :=
  ⟨Kepler.LP.M05.T158718032522t0000.pin⟩

/-- `235134484990_t0000`（easy_24#484）
M-05 pin: payload module `Kepler.LP.M05.T235134484990t0000` (packed .dat bound certificate). -/
theorem lpT235134484990t0000 : LpTerminalCertifiedPinned "235134484990_t0000" :=
  ⟨Kepler.LP.M05.T235134484990t0000.pin⟩

/-- `225005531269_t0000`（easy_24#485）
M-05 pin: payload module `Kepler.LP.M05.T225005531269t0000` (packed .dat bound certificate). -/
theorem lpT225005531269t0000 : LpTerminalCertifiedPinned "225005531269_t0000" :=
  ⟨Kepler.LP.M05.T225005531269t0000.pin⟩

/-- `114867758911_t0000`（easy_24#486）
M-05 pin: payload module `Kepler.LP.M05.T114867758911t0000` (packed .dat bound certificate). -/
theorem lpT114867758911t0000 : LpTerminalCertifiedPinned "114867758911_t0000" :=
  ⟨Kepler.LP.M05.T114867758911t0000.pin⟩

/-- `19858759778_t0000`（easy_24#487）
M-05 pin: payload module `Kepler.LP.M05.T19858759778t0000` (packed .dat bound certificate). -/
theorem lpT19858759778t0000 : LpTerminalCertifiedPinned "19858759778_t0000" :=
  ⟨Kepler.LP.M05.T19858759778t0000.pin⟩

/-- `99070920569_t0000`（easy_24#488）
M-05 pin: payload module `Kepler.LP.M05.T99070920569t0000` (packed .dat bound certificate). -/
theorem lpT99070920569t0000 : LpTerminalCertifiedPinned "99070920569_t0000" :=
  ⟨Kepler.LP.M05.T99070920569t0000.pin⟩

/-- `244572049723_t0000`（easy_24#489）
M-05 pin: payload module `Kepler.LP.M05.T244572049723t0000` (packed .dat bound certificate). -/
theorem lpT244572049723t0000 : LpTerminalCertifiedPinned "244572049723_t0000" :=
  ⟨Kepler.LP.M05.T244572049723t0000.pin⟩

/-- `167585569471_t0000`（easy_24#490）
M-05 pin: payload module `Kepler.LP.M05.T167585569471t0000` (packed .dat bound certificate). -/
theorem lpT167585569471t0000 : LpTerminalCertifiedPinned "167585569471_t0000" :=
  ⟨Kepler.LP.M05.T167585569471t0000.pin⟩

/-- `55896562241_t0000`（easy_24#491）
M-05 pin: payload module `Kepler.LP.M05.T55896562241t0000` (packed .dat bound certificate). -/
theorem lpT55896562241t0000 : LpTerminalCertifiedPinned "55896562241_t0000" :=
  ⟨Kepler.LP.M05.T55896562241t0000.pin⟩

/-- `235476393827_t0000`（easy_24#492）
M-05 pin: payload module `Kepler.LP.M05.T235476393827t0000` (packed .dat bound certificate). -/
theorem lpT235476393827t0000 : LpTerminalCertifiedPinned "235476393827_t0000" :=
  ⟨Kepler.LP.M05.T235476393827t0000.pin⟩

/-- `186837928777_t0000`（easy_24#493）
M-05 pin: payload module `Kepler.LP.M05.T186837928777t0000` (packed .dat bound certificate). -/
theorem lpT186837928777t0000 : LpTerminalCertifiedPinned "186837928777_t0000" :=
  ⟨Kepler.LP.M05.T186837928777t0000.pin⟩

/-- `98053951600_t0000`（easy_24#494）
M-05 pin: payload module `Kepler.LP.M05.T98053951600t0000` (packed .dat bound certificate). -/
theorem lpT98053951600t0000 : LpTerminalCertifiedPinned "98053951600_t0000" :=
  ⟨Kepler.LP.M05.T98053951600t0000.pin⟩

/-- `103522101200_t0000`（easy_24#495）
M-05 pin: payload module `Kepler.LP.M05.T103522101200t0000` (packed .dat bound certificate). -/
theorem lpT103522101200t0000 : LpTerminalCertifiedPinned "103522101200_t0000" :=
  ⟨Kepler.LP.M05.T103522101200t0000.pin⟩

/-- `149775905469_t0000`（easy_24#496）
M-05 pin: payload module `Kepler.LP.M05.T149775905469t0000` (packed .dat bound certificate). -/
theorem lpT149775905469t0000 : LpTerminalCertifiedPinned "149775905469_t0000" :=
  ⟨Kepler.LP.M05.T149775905469t0000.pin⟩

/-- `177791858469_t0000`（easy_24#497）
M-05 pin: payload module `Kepler.LP.M05.T177791858469t0000` (packed .dat bound certificate). -/
theorem lpT177791858469t0000 : LpTerminalCertifiedPinned "177791858469_t0000" :=
  ⟨Kepler.LP.M05.T177791858469t0000.pin⟩

/-- `236693685291_t0000`（easy_24#498）
M-05 pin: payload module `Kepler.LP.M05.T236693685291t0000` (packed .dat bound certificate). -/
theorem lpT236693685291t0000 : LpTerminalCertifiedPinned "236693685291_t0000" :=
  ⟨Kepler.LP.M05.T236693685291t0000.pin⟩

/-- `83115627451_t0000`（easy_24#499）
M-05 pin: payload module `Kepler.LP.M05.T83115627451t0000` (packed .dat bound certificate). -/
theorem lpT83115627451t0000 : LpTerminalCertifiedPinned "83115627451_t0000" :=
  ⟨Kepler.LP.M05.T83115627451t0000.pin⟩

/-- `61003694585_t0000`（easy_24#500）
M-05 pin: payload module `Kepler.LP.M05.T61003694585t0000` (packed .dat bound certificate). -/
theorem lpT61003694585t0000 : LpTerminalCertifiedPinned "61003694585_t0000" :=
  ⟨Kepler.LP.M05.T61003694585t0000.pin⟩

/-- `80791710713_t0000`（easy_24#501）
M-05 pin: payload module `Kepler.LP.M05.T80791710713t0000` (packed .dat bound certificate). -/
theorem lpT80791710713t0000 : LpTerminalCertifiedPinned "80791710713_t0000" :=
  ⟨Kepler.LP.M05.T80791710713t0000.pin⟩

/-- `216881799181_t0000`（easy_24#502）
M-05 pin: payload module `Kepler.LP.M05.T216881799181t0000` (packed .dat bound certificate). -/
theorem lpT216881799181t0000 : LpTerminalCertifiedPinned "216881799181_t0000" :=
  ⟨Kepler.LP.M05.T216881799181t0000.pin⟩

/-- `206536058797_t0000`（easy_24#503）
M-05 pin: payload module `Kepler.LP.M05.T206536058797t0000` (packed .dat bound certificate). -/
theorem lpT206536058797t0000 : LpTerminalCertifiedPinned "206536058797_t0000" :=
  ⟨Kepler.LP.M05.T206536058797t0000.pin⟩

/-- `172123072540_t0000`（easy_24#504）
M-05 pin: payload module `Kepler.LP.M05.T172123072540t0000` (packed .dat bound certificate). -/
theorem lpT172123072540t0000 : LpTerminalCertifiedPinned "172123072540_t0000" :=
  ⟨Kepler.LP.M05.T172123072540t0000.pin⟩

/-- `126895642946_t0000`（easy_24#505）
M-05 pin: payload module `Kepler.LP.M05.T126895642946t0000` (packed .dat bound certificate). -/
theorem lpT126895642946t0000 : LpTerminalCertifiedPinned "126895642946_t0000" :=
  ⟨Kepler.LP.M05.T126895642946t0000.pin⟩

/-- `147117149734_t0000`（easy_24#506）
M-05 pin: payload module `Kepler.LP.M05.T147117149734t0000` (packed .dat bound certificate). -/
theorem lpT147117149734t0000 : LpTerminalCertifiedPinned "147117149734_t0000" :=
  ⟨Kepler.LP.M05.T147117149734t0000.pin⟩

/-- `69642095867_t0000`（easy_24#507）
M-05 pin: payload module `Kepler.LP.M05.T69642095867t0000` (packed .dat bound certificate). -/
theorem lpT69642095867t0000 : LpTerminalCertifiedPinned "69642095867_t0000" :=
  ⟨Kepler.LP.M05.T69642095867t0000.pin⟩

/-- `239744221777_t0000`（easy_24#508）
M-05 pin: payload module `Kepler.LP.M05.T239744221777t0000` (packed .dat bound certificate). -/
theorem lpT239744221777t0000 : LpTerminalCertifiedPinned "239744221777_t0000" :=
  ⟨Kepler.LP.M05.T239744221777t0000.pin⟩

/-- `125163866407_t0000`（easy_24#509）
M-05 pin: payload module `Kepler.LP.M05.T125163866407t0000` (packed .dat bound certificate). -/
theorem lpT125163866407t0000 : LpTerminalCertifiedPinned "125163866407_t0000" :=
  ⟨Kepler.LP.M05.T125163866407t0000.pin⟩

/-- `229916220181_t0000`（easy_24#510）
M-05 pin: payload module `Kepler.LP.M05.T229916220181t0000` (packed .dat bound certificate). -/
theorem lpT229916220181t0000 : LpTerminalCertifiedPinned "229916220181_t0000" :=
  ⟨Kepler.LP.M05.T229916220181t0000.pin⟩

/-- `94295814018_t0000`（easy_24#511）
M-05 pin: payload module `Kepler.LP.M05.T94295814018t0000` (packed .dat bound certificate). -/
theorem lpT94295814018t0000 : LpTerminalCertifiedPinned "94295814018_t0000" :=
  ⟨Kepler.LP.M05.T94295814018t0000.pin⟩

/-- `180777122366_t0000`（easy_24#512）
M-05 pin: payload module `Kepler.LP.M05.T180777122366t0000` (packed .dat bound certificate). -/
theorem lpT180777122366t0000 : LpTerminalCertifiedPinned "180777122366_t0000" :=
  ⟨Kepler.LP.M05.T180777122366t0000.pin⟩

/-- `133162379030_t0000`（easy_24#514）
M-05 pin: payload module `Kepler.LP.M05.T133162379030t0000` (packed .dat bound certificate). -/
theorem lpT133162379030t0000 : LpTerminalCertifiedPinned "133162379030_t0000" :=
  ⟨Kepler.LP.M05.T133162379030t0000.pin⟩

/-- `190307566485_t0000`（easy_24#515）
M-05 pin: payload module `Kepler.LP.M05.T190307566485t0000` (packed .dat bound certificate). -/
theorem lpT190307566485t0000 : LpTerminalCertifiedPinned "190307566485_t0000" :=
  ⟨Kepler.LP.M05.T190307566485t0000.pin⟩

/-- `177768831832_t0000`（easy_24#516）
M-05 pin: payload module `Kepler.LP.M05.T177768831832t0000` (packed .dat bound certificate). -/
theorem lpT177768831832t0000 : LpTerminalCertifiedPinned "177768831832_t0000" :=
  ⟨Kepler.LP.M05.T177768831832t0000.pin⟩

/-- `20671047178_t0000`（easy_24#517）
M-05 pin: payload module `Kepler.LP.M05.T20671047178t0000` (packed .dat bound certificate). -/
theorem lpT20671047178t0000 : LpTerminalCertifiedPinned "20671047178_t0000" :=
  ⟨Kepler.LP.M05.T20671047178t0000.pin⟩

/-- `185214128969_t0000`（easy_24#518）
M-05 pin: payload module `Kepler.LP.M05.T185214128969t0000` (packed .dat bound certificate). -/
theorem lpT185214128969t0000 : LpTerminalCertifiedPinned "185214128969_t0000" :=
  ⟨Kepler.LP.M05.T185214128969t0000.pin⟩

/-- `4794093520_t0000`（easy_24#519）
M-05 pin: payload module `Kepler.LP.M05.T4794093520t0000` (packed .dat bound certificate). -/
theorem lpT4794093520t0000 : LpTerminalCertifiedPinned "4794093520_t0000" :=
  ⟨Kepler.LP.M05.T4794093520t0000.pin⟩

/-- `28419742916_t0000`（easy_24#520）
M-05 pin: payload module `Kepler.LP.M05.T28419742916t0000` (packed .dat bound certificate). -/
theorem lpT28419742916t0000 : LpTerminalCertifiedPinned "28419742916_t0000" :=
  ⟨Kepler.LP.M05.T28419742916t0000.pin⟩

/-- `104780933986_t0000`（easy_24#521）
M-05 pin: payload module `Kepler.LP.M05.T104780933986t0000` (packed .dat bound certificate). -/
theorem lpT104780933986t0000 : LpTerminalCertifiedPinned "104780933986_t0000" :=
  ⟨Kepler.LP.M05.T104780933986t0000.pin⟩

/-- `57577832441_t0000`（easy_24#522）
M-05 pin: payload module `Kepler.LP.M05.T57577832441t0000` (packed .dat bound certificate). -/
theorem lpT57577832441t0000 : LpTerminalCertifiedPinned "57577832441_t0000" :=
  ⟨Kepler.LP.M05.T57577832441t0000.pin⟩

/-- `95346867197_t0000`（easy_24#523）
M-05 pin: payload module `Kepler.LP.M05.T95346867197t0000` (packed .dat bound certificate). -/
theorem lpT95346867197t0000 : LpTerminalCertifiedPinned "95346867197_t0000" :=
  ⟨Kepler.LP.M05.T95346867197t0000.pin⟩

/-- `207775919901_t0000`（easy_24#524）
M-05 pin: payload module `Kepler.LP.M05.T207775919901t0000` (packed .dat bound certificate). -/
theorem lpT207775919901t0000 : LpTerminalCertifiedPinned "207775919901_t0000" :=
  ⟨Kepler.LP.M05.T207775919901t0000.pin⟩

/-- `77667919274_t0000`（easy_24#525）
M-05 pin: payload module `Kepler.LP.M05.T77667919274t0000` (packed .dat bound certificate). -/
theorem lpT77667919274t0000 : LpTerminalCertifiedPinned "77667919274_t0000" :=
  ⟨Kepler.LP.M05.T77667919274t0000.pin⟩

/-- `147056464127_t0000`（easy_24#526）
M-05 pin: payload module `Kepler.LP.M05.T147056464127t0000` (packed .dat bound certificate). -/
theorem lpT147056464127t0000 : LpTerminalCertifiedPinned "147056464127_t0000" :=
  ⟨Kepler.LP.M05.T147056464127t0000.pin⟩

/-- `134346702289_t0000`（easy_24#527）
M-05 pin: payload module `Kepler.LP.M05.T134346702289t0000` (packed .dat bound certificate). -/
theorem lpT134346702289t0000 : LpTerminalCertifiedPinned "134346702289_t0000" :=
  ⟨Kepler.LP.M05.T134346702289t0000.pin⟩

/-- `144788047627_t0000`（easy_24#528）
M-05 pin: payload module `Kepler.LP.M05.T144788047627t0000` (packed .dat bound certificate). -/
theorem lpT144788047627t0000 : LpTerminalCertifiedPinned "144788047627_t0000" :=
  ⟨Kepler.LP.M05.T144788047627t0000.pin⟩

/-- `52613384636_t0000`（easy_24#529）
M-05 pin: payload module `Kepler.LP.M05.T52613384636t0000` (packed .dat bound certificate). -/
theorem lpT52613384636t0000 : LpTerminalCertifiedPinned "52613384636_t0000" :=
  ⟨Kepler.LP.M05.T52613384636t0000.pin⟩

/-- `79600341407_t0000`（easy_24#530）
M-05 pin: payload module `Kepler.LP.M05.T79600341407t0000` (packed .dat bound certificate). -/
theorem lpT79600341407t0000 : LpTerminalCertifiedPinned "79600341407_t0000" :=
  ⟨Kepler.LP.M05.T79600341407t0000.pin⟩

/-- `194041500448_t0000`（easy_24#531）
M-05 pin: payload module `Kepler.LP.M05.T194041500448t0000` (packed .dat bound certificate). -/
theorem lpT194041500448t0000 : LpTerminalCertifiedPinned "194041500448_t0000" :=
  ⟨Kepler.LP.M05.T194041500448t0000.pin⟩

/-- `226968789983_t0000`（easy_24#532）
M-05 pin: payload module `Kepler.LP.M05.T226968789983t0000` (packed .dat bound certificate). -/
theorem lpT226968789983t0000 : LpTerminalCertifiedPinned "226968789983_t0000" :=
  ⟨Kepler.LP.M05.T226968789983t0000.pin⟩

/-- `182834151834_t0000`（easy_24#533）
M-05 pin: payload module `Kepler.LP.M05.T182834151834t0000` (packed .dat bound certificate). -/
theorem lpT182834151834t0000 : LpTerminalCertifiedPinned "182834151834_t0000" :=
  ⟨Kepler.LP.M05.T182834151834t0000.pin⟩

/-- `134018489916_t0000`（easy_24#534）
M-05 pin: payload module `Kepler.LP.M05.T134018489916t0000` (packed .dat bound certificate). -/
theorem lpT134018489916t0000 : LpTerminalCertifiedPinned "134018489916_t0000" :=
  ⟨Kepler.LP.M05.T134018489916t0000.pin⟩

/-- `249045267866_t0000`（easy_24#535）
M-05 pin: payload module `Kepler.LP.M05.T249045267866t0000` (packed .dat bound certificate). -/
theorem lpT249045267866t0000 : LpTerminalCertifiedPinned "249045267866_t0000" :=
  ⟨Kepler.LP.M05.T249045267866t0000.pin⟩

/-- `126756096581_t0000`（easy_24#536）
M-05 pin: payload module `Kepler.LP.M05.T126756096581t0000` (packed .dat bound certificate). -/
theorem lpT126756096581t0000 : LpTerminalCertifiedPinned "126756096581_t0000" :=
  ⟨Kepler.LP.M05.T126756096581t0000.pin⟩

/-- `123204881189_t0000`（easy_24#537）
M-05 pin: payload module `Kepler.LP.M05.T123204881189t0000` (packed .dat bound certificate). -/
theorem lpT123204881189t0000 : LpTerminalCertifiedPinned "123204881189_t0000" :=
  ⟨Kepler.LP.M05.T123204881189t0000.pin⟩

/-- `14960139950_t0000`（easy_24#538）
M-05 pin: payload module `Kepler.LP.M05.T14960139950t0000` (packed .dat bound certificate). -/
theorem lpT14960139950t0000 : LpTerminalCertifiedPinned "14960139950_t0000" :=
  ⟨Kepler.LP.M05.T14960139950t0000.pin⟩

/-- `126742274413_t0000`（easy_24#539）
M-05 pin: payload module `Kepler.LP.M05.T126742274413t0000` (packed .dat bound certificate). -/
theorem lpT126742274413t0000 : LpTerminalCertifiedPinned "126742274413_t0000" :=
  ⟨Kepler.LP.M05.T126742274413t0000.pin⟩

/-- `18440175018_t0000`（easy_24#540）
M-05 pin: payload module `Kepler.LP.M05.T18440175018t0000` (packed .dat bound certificate). -/
theorem lpT18440175018t0000 : LpTerminalCertifiedPinned "18440175018_t0000" :=
  ⟨Kepler.LP.M05.T18440175018t0000.pin⟩

/-- `58012564798_t0000`（easy_24#541）
M-05 pin: payload module `Kepler.LP.M05.T58012564798t0000` (packed .dat bound certificate). -/
theorem lpT58012564798t0000 : LpTerminalCertifiedPinned "58012564798_t0000" :=
  ⟨Kepler.LP.M05.T58012564798t0000.pin⟩

/-- `91398542445_t0000`（easy_24#542）
M-05 pin: payload module `Kepler.LP.M05.T91398542445t0000` (packed .dat bound certificate). -/
theorem lpT91398542445t0000 : LpTerminalCertifiedPinned "91398542445_t0000" :=
  ⟨Kepler.LP.M05.T91398542445t0000.pin⟩

/-- `11833868152_t0000`（easy_24#543）
M-05 pin: payload module `Kepler.LP.M05.T11833868152t0000` (packed .dat bound certificate). -/
theorem lpT11833868152t0000 : LpTerminalCertifiedPinned "11833868152_t0000" :=
  ⟨Kepler.LP.M05.T11833868152t0000.pin⟩

/-- `141609889041_t0000`（easy_24#544）
M-05 pin: payload module `Kepler.LP.M05.T141609889041t0000` (packed .dat bound certificate). -/
theorem lpT141609889041t0000 : LpTerminalCertifiedPinned "141609889041_t0000" :=
  ⟨Kepler.LP.M05.T141609889041t0000.pin⟩

/-- `21233587501_t0000`（easy_24#545）
M-05 pin: payload module `Kepler.LP.M05.T21233587501t0000` (packed .dat bound certificate). -/
theorem lpT21233587501t0000 : LpTerminalCertifiedPinned "21233587501_t0000" :=
  ⟨Kepler.LP.M05.T21233587501t0000.pin⟩

/-- `196860776586_t0000`（easy_24#546）
M-05 pin: payload module `Kepler.LP.M05.T196860776586t0000` (packed .dat bound certificate). -/
theorem lpT196860776586t0000 : LpTerminalCertifiedPinned "196860776586_t0000" :=
  ⟨Kepler.LP.M05.T196860776586t0000.pin⟩

/-- `198195074689_t0000`（easy_24#547）
M-05 pin: payload module `Kepler.LP.M05.T198195074689t0000` (packed .dat bound certificate). -/
theorem lpT198195074689t0000 : LpTerminalCertifiedPinned "198195074689_t0000" :=
  ⟨Kepler.LP.M05.T198195074689t0000.pin⟩

/-- `25842914140_t0000`（easy_24#548）
M-05 pin: payload module `Kepler.LP.M05.T25842914140t0000` (packed .dat bound certificate). -/
theorem lpT25842914140t0000 : LpTerminalCertifiedPinned "25842914140_t0000" :=
  ⟨Kepler.LP.M05.T25842914140t0000.pin⟩

/-- `29850666868_t0000`（easy_24#549）
M-05 pin: payload module `Kepler.LP.M05.T29850666868t0000` (packed .dat bound certificate). -/
theorem lpT29850666868t0000 : LpTerminalCertifiedPinned "29850666868_t0000" :=
  ⟨Kepler.LP.M05.T29850666868t0000.pin⟩

/-- `214849646187_t0000`（easy_24#550）
M-05 pin: payload module `Kepler.LP.M05.T214849646187t0000` (packed .dat bound certificate). -/
theorem lpT214849646187t0000 : LpTerminalCertifiedPinned "214849646187_t0000" :=
  ⟨Kepler.LP.M05.T214849646187t0000.pin⟩

/-- `246265525290_t0000`（easy_24#551）
M-05 pin: payload module `Kepler.LP.M05.T246265525290t0000` (packed .dat bound certificate). -/
theorem lpT246265525290t0000 : LpTerminalCertifiedPinned "246265525290_t0000" :=
  ⟨Kepler.LP.M05.T246265525290t0000.pin⟩

/-- `132093542652_t0000`（easy_24#552）
M-05 pin: payload module `Kepler.LP.M05.T132093542652t0000` (packed .dat bound certificate). -/
theorem lpT132093542652t0000 : LpTerminalCertifiedPinned "132093542652_t0000" :=
  ⟨Kepler.LP.M05.T132093542652t0000.pin⟩

/-- `146020290705_t0000`（easy_24#553）
M-05 pin: payload module `Kepler.LP.M05.T146020290705t0000` (packed .dat bound certificate). -/
theorem lpT146020290705t0000 : LpTerminalCertifiedPinned "146020290705_t0000" :=
  ⟨Kepler.LP.M05.T146020290705t0000.pin⟩

/-- `240147386624_t0000`（easy_24#554）
M-05 pin: payload module `Kepler.LP.M05.T240147386624t0000` (packed .dat bound certificate). -/
theorem lpT240147386624t0000 : LpTerminalCertifiedPinned "240147386624_t0000" :=
  ⟨Kepler.LP.M05.T240147386624t0000.pin⟩

/-- `22491113810_t0000`（easy_24#555）
M-05 pin: payload module `Kepler.LP.M05.T22491113810t0000` (packed .dat bound certificate). -/
theorem lpT22491113810t0000 : LpTerminalCertifiedPinned "22491113810_t0000" :=
  ⟨Kepler.LP.M05.T22491113810t0000.pin⟩

/-- `134173633596_t0000`（easy_24#556）
M-05 pin: payload module `Kepler.LP.M05.T134173633596t0000` (packed .dat bound certificate). -/
theorem lpT134173633596t0000 : LpTerminalCertifiedPinned "134173633596_t0000" :=
  ⟨Kepler.LP.M05.T134173633596t0000.pin⟩

/-- `220786922700_t0000`（easy_24#557）
M-05 pin: payload module `Kepler.LP.M05.T220786922700t0000` (packed .dat bound certificate). -/
theorem lpT220786922700t0000 : LpTerminalCertifiedPinned "220786922700_t0000" :=
  ⟨Kepler.LP.M05.T220786922700t0000.pin⟩

/-- `151804712930_t0000`（easy_24#558）
M-05 pin: payload module `Kepler.LP.M05.T151804712930t0000` (packed .dat bound certificate). -/
theorem lpT151804712930t0000 : LpTerminalCertifiedPinned "151804712930_t0000" :=
  ⟨Kepler.LP.M05.T151804712930t0000.pin⟩

/-- `125954643066_t0000`（easy_24#559）
M-05 pin: payload module `Kepler.LP.M05.T125954643066t0000` (packed .dat bound certificate). -/
theorem lpT125954643066t0000 : LpTerminalCertifiedPinned "125954643066_t0000" :=
  ⟨Kepler.LP.M05.T125954643066t0000.pin⟩

/-- `36149923540_t0000`（easy_24#560）
M-05 pin: payload module `Kepler.LP.M05.T36149923540t0000` (packed .dat bound certificate). -/
theorem lpT36149923540t0000 : LpTerminalCertifiedPinned "36149923540_t0000" :=
  ⟨Kepler.LP.M05.T36149923540t0000.pin⟩

/-- `218303498481_t0000`（easy_24#561）
M-05 pin: payload module `Kepler.LP.M05.T218303498481t0000` (packed .dat bound certificate). -/
theorem lpT218303498481t0000 : LpTerminalCertifiedPinned "218303498481_t0000" :=
  ⟨Kepler.LP.M05.T218303498481t0000.pin⟩

/-- `144580909912_t0000`（easy_24#562）
M-05 pin: payload module `Kepler.LP.M05.T144580909912t0000` (packed .dat bound certificate). -/
theorem lpT144580909912t0000 : LpTerminalCertifiedPinned "144580909912_t0000" :=
  ⟨Kepler.LP.M05.T144580909912t0000.pin⟩

/-- `90776000592_t0000`（easy_24#563）
M-05 pin: payload module `Kepler.LP.M05.T90776000592t0000` (packed .dat bound certificate). -/
theorem lpT90776000592t0000 : LpTerminalCertifiedPinned "90776000592_t0000" :=
  ⟨Kepler.LP.M05.T90776000592t0000.pin⟩

/-- `242678510422_t0000`（easy_24#564）
M-05 pin: payload module `Kepler.LP.M05.T242678510422t0000` (packed .dat bound certificate). -/
theorem lpT242678510422t0000 : LpTerminalCertifiedPinned "242678510422_t0000" :=
  ⟨Kepler.LP.M05.T242678510422t0000.pin⟩

/-- `13495637908_t0000`（easy_24#565）
M-05 pin: payload module `Kepler.LP.M05.T13495637908t0000` (packed .dat bound certificate). -/
theorem lpT13495637908t0000 : LpTerminalCertifiedPinned "13495637908_t0000" :=
  ⟨Kepler.LP.M05.T13495637908t0000.pin⟩

/-- `227614603748_t0000`（easy_24#566）
M-05 pin: payload module `Kepler.LP.M05.T227614603748t0000` (packed .dat bound certificate). -/
theorem lpT227614603748t0000 : LpTerminalCertifiedPinned "227614603748_t0000" :=
  ⟨Kepler.LP.M05.T227614603748t0000.pin⟩

/-- `211803801482_t0000`（easy_24#567）
M-05 pin: payload module `Kepler.LP.M05.T211803801482t0000` (packed .dat bound certificate). -/
theorem lpT211803801482t0000 : LpTerminalCertifiedPinned "211803801482_t0000" :=
  ⟨Kepler.LP.M05.T211803801482t0000.pin⟩

/-- `150798931048_t0000`（easy_24#568）
M-05 pin: payload module `Kepler.LP.M05.T150798931048t0000` (packed .dat bound certificate). -/
theorem lpT150798931048t0000 : LpTerminalCertifiedPinned "150798931048_t0000" :=
  ⟨Kepler.LP.M05.T150798931048t0000.pin⟩

/-- `207037543647_t0000`（easy_24#569）
M-05 pin: payload module `Kepler.LP.M05.T207037543647t0000` (packed .dat bound certificate). -/
theorem lpT207037543647t0000 : LpTerminalCertifiedPinned "207037543647_t0000" :=
  ⟨Kepler.LP.M05.T207037543647t0000.pin⟩

/-- `33968111329_t0000`（easy_24#570）
M-05 pin: payload module `Kepler.LP.M05.T33968111329t0000` (packed .dat bound certificate). -/
theorem lpT33968111329t0000 : LpTerminalCertifiedPinned "33968111329_t0000" :=
  ⟨Kepler.LP.M05.T33968111329t0000.pin⟩

/-- `42106323087_t0000`（easy_24#571）
M-05 pin: payload module `Kepler.LP.M05.T42106323087t0000` (packed .dat bound certificate). -/
theorem lpT42106323087t0000 : LpTerminalCertifiedPinned "42106323087_t0000" :=
  ⟨Kepler.LP.M05.T42106323087t0000.pin⟩

/-- `45770550674_t0000`（easy_24#572）
M-05 pin: payload module `Kepler.LP.M05.T45770550674t0000` (packed .dat bound certificate). -/
theorem lpT45770550674t0000 : LpTerminalCertifiedPinned "45770550674_t0000" :=
  ⟨Kepler.LP.M05.T45770550674t0000.pin⟩

/-- `29120417023_t0000`（easy_24#573）
M-05 pin: payload module `Kepler.LP.M05.T29120417023t0000` (packed .dat bound certificate). -/
theorem lpT29120417023t0000 : LpTerminalCertifiedPinned "29120417023_t0000" :=
  ⟨Kepler.LP.M05.T29120417023t0000.pin⟩

/-- `85455748802_t0000`（easy_24#574）
M-05 pin: payload module `Kepler.LP.M05.T85455748802t0000` (packed .dat bound certificate). -/
theorem lpT85455748802t0000 : LpTerminalCertifiedPinned "85455748802_t0000" :=
  ⟨Kepler.LP.M05.T85455748802t0000.pin⟩

/-- `98379650630_t0000`（easy_24#575）
M-05 pin: payload module `Kepler.LP.M05.T98379650630t0000` (packed .dat bound certificate). -/
theorem lpT98379650630t0000 : LpTerminalCertifiedPinned "98379650630_t0000" :=
  ⟨Kepler.LP.M05.T98379650630t0000.pin⟩

/-- `207918300265_t0000`（easy_24#576）
M-05 pin: payload module `Kepler.LP.M05.T207918300265t0000` (packed .dat bound certificate). -/
theorem lpT207918300265t0000 : LpTerminalCertifiedPinned "207918300265_t0000" :=
  ⟨Kepler.LP.M05.T207918300265t0000.pin⟩

/-- `106819142460_t0000`（easy_24#577）
M-05 pin: payload module `Kepler.LP.M05.T106819142460t0000` (packed .dat bound certificate). -/
theorem lpT106819142460t0000 : LpTerminalCertifiedPinned "106819142460_t0000" :=
  ⟨Kepler.LP.M05.T106819142460t0000.pin⟩

/-- `219088450077_t0000`（easy_24#578）
M-05 pin: payload module `Kepler.LP.M05.T219088450077t0000` (packed .dat bound certificate). -/
theorem lpT219088450077t0000 : LpTerminalCertifiedPinned "219088450077_t0000" :=
  ⟨Kepler.LP.M05.T219088450077t0000.pin⟩

/-- `113265316180_t0000`（easy_24#579）
M-05 pin: payload module `Kepler.LP.M05.T113265316180t0000` (packed .dat bound certificate). -/
theorem lpT113265316180t0000 : LpTerminalCertifiedPinned "113265316180_t0000" :=
  ⟨Kepler.LP.M05.T113265316180t0000.pin⟩

/-- `60276486094_t0000`（easy_24#580）
M-05 pin: payload module `Kepler.LP.M05.T60276486094t0000` (packed .dat bound certificate). -/
theorem lpT60276486094t0000 : LpTerminalCertifiedPinned "60276486094_t0000" :=
  ⟨Kepler.LP.M05.T60276486094t0000.pin⟩

/-- `83827843190_t0000`（easy_24#581）
M-05 pin: payload module `Kepler.LP.M05.T83827843190t0000` (packed .dat bound certificate). -/
theorem lpT83827843190t0000 : LpTerminalCertifiedPinned "83827843190_t0000" :=
  ⟨Kepler.LP.M05.T83827843190t0000.pin⟩

/-- `31580660281_t0000`（easy_24#582）
M-05 pin: payload module `Kepler.LP.M05.T31580660281t0000` (packed .dat bound certificate). -/
theorem lpT31580660281t0000 : LpTerminalCertifiedPinned "31580660281_t0000" :=
  ⟨Kepler.LP.M05.T31580660281t0000.pin⟩

/-- `146999185345_t0000`（easy_24#583）
M-05 pin: payload module `Kepler.LP.M05.T146999185345t0000` (packed .dat bound certificate). -/
theorem lpT146999185345t0000 : LpTerminalCertifiedPinned "146999185345_t0000" :=
  ⟨Kepler.LP.M05.T146999185345t0000.pin⟩

/-- `140480973465_t0000`（easy_24#584）
M-05 pin: payload module `Kepler.LP.M05.T140480973465t0000` (packed .dat bound certificate). -/
theorem lpT140480973465t0000 : LpTerminalCertifiedPinned "140480973465_t0000" :=
  ⟨Kepler.LP.M05.T140480973465t0000.pin⟩

/-- `18268446667_t0000`（easy_24#585）
M-05 pin: payload module `Kepler.LP.M05.T18268446667t0000` (packed .dat bound certificate). -/
theorem lpT18268446667t0000 : LpTerminalCertifiedPinned "18268446667_t0000" :=
  ⟨Kepler.LP.M05.T18268446667t0000.pin⟩

/-- `153929027168_t0000`（easy_24#586）
M-05 pin: payload module `Kepler.LP.M05.T153929027168t0000` (packed .dat bound certificate). -/
theorem lpT153929027168t0000 : LpTerminalCertifiedPinned "153929027168_t0000" :=
  ⟨Kepler.LP.M05.T153929027168t0000.pin⟩

/-- `155502144781_t0000`（easy_24#587）
M-05 pin: payload module `Kepler.LP.M05.T155502144781t0000` (packed .dat bound certificate). -/
theorem lpT155502144781t0000 : LpTerminalCertifiedPinned "155502144781_t0000" :=
  ⟨Kepler.LP.M05.T155502144781t0000.pin⟩

/-- `122526068934_t0000`（easy_3#1）
M-05 pin: payload module `Kepler.LP.M05.T122526068934t0000` (packed .dat bound certificate). -/
theorem lpT122526068934t0000 : LpTerminalCertifiedPinned "122526068934_t0000" :=
  ⟨Kepler.LP.M05.T122526068934t0000.pin⟩

/-- `47486767728_t0000`（easy_3#2）
M-05 pin: payload module `Kepler.LP.M05.T47486767728t0000` (packed .dat bound certificate). -/
theorem lpT47486767728t0000 : LpTerminalCertifiedPinned "47486767728_t0000" :=
  ⟨Kepler.LP.M05.T47486767728t0000.pin⟩

/-- `79342034711_t0000`（easy_3#3）
M-05 pin: payload module `Kepler.LP.M05.T79342034711t0000` (packed .dat bound certificate). -/
theorem lpT79342034711t0000 : LpTerminalCertifiedPinned "79342034711_t0000" :=
  ⟨Kepler.LP.M05.T79342034711t0000.pin⟩

/-- `53818517765_t0000`（easy_3#5）
M-05 pin: payload module `Kepler.LP.M05.T53818517765t0000` (packed .dat bound certificate). -/
theorem lpT53818517765t0000 : LpTerminalCertifiedPinned "53818517765_t0000" :=
  ⟨Kepler.LP.M05.T53818517765t0000.pin⟩

/-- `177694034883_t0000`（easy_3#7）
M-05 pin: payload module `Kepler.LP.M05.T177694034883t0000` (packed .dat bound certificate). -/
theorem lpT177694034883t0000 : LpTerminalCertifiedPinned "177694034883_t0000" :=
  ⟨Kepler.LP.M05.T177694034883t0000.pin⟩

theorem lpAllRoot54Pinned : AllLpTerminalCertifiedPinned lpRootIds54 := by
  intro id hid
  simp only [lpRootIds54, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT96981272435t0000
  rcases hid with rfl | hid
  · exact lpT60847729631t0000
  rcases hid with rfl | hid
  · exact lpT757136376t0000
  rcases hid with rfl | hid
  · exact lpT170655963018t0000
  rcases hid with rfl | hid
  · exact lpT78480851071t0000
  rcases hid with rfl | hid
  · exact lpT67052041366t0000
  rcases hid with rfl | hid
  · exact lpT116900777714t0000
  rcases hid with rfl | hid
  · exact lpT148424928369t0000
  rcases hid with rfl | hid
  · exact lpT9697441444t0000
  rcases hid with rfl | hid
  · exact lpT94750538107t0000
  rcases hid with rfl | hid
  · exact lpT208783827475t0000
  rcases hid with rfl | hid
  · exact lpT203507120752t0000
  rcases hid with rfl | hid
  · exact lpT84627148051t0000
  rcases hid with rfl | hid
  · exact lpT174275398552t0000
  rcases hid with rfl | hid
  · exact lpT42325704617t0000
  rcases hid with rfl | hid
  · exact lpT10962236648t0000
  rcases hid with rfl | hid
  · exact lpT77164241350t0000
  rcases hid with rfl | hid
  · exact lpT91638394440t0000
  rcases hid with rfl | hid
  · exact lpT69739719792t0000
  rcases hid with rfl | hid
  · exact lpT167665549638t0000
  rcases hid with rfl | hid
  · exact lpT64347993711t0000
  rcases hid with rfl | hid
  · exact lpT12548870866t0000
  rcases hid with rfl | hid
  · exact lpT108275604179t0000
  rcases hid with rfl | hid
  · exact lpT66566239129t0000
  rcases hid with rfl | hid
  · exact lpT99370403392t0000
  rcases hid with rfl | hid
  · exact lpT140306325071t0000
  rcases hid with rfl | hid
  · exact lpT7643980386t0000
  rcases hid with rfl | hid
  · exact lpT165238985916t0000
  rcases hid with rfl | hid
  · exact lpT142817643692t0000
  rcases hid with rfl | hid
  · exact lpT122040905867t0000
  rcases hid with rfl | hid
  · exact lpT157891637158t0000
  rcases hid with rfl | hid
  · exact lpT216500005129t0000
  rcases hid with rfl | hid
  · exact lpT190069771698t0000
  rcases hid with rfl | hid
  · exact lpT250830317822t0000
  rcases hid with rfl | hid
  · exact lpT211362345259t0000
  rcases hid with rfl | hid
  · exact lpT213247549143t0000
  rcases hid with rfl | hid
  · exact lpT112854598898t0000
  rcases hid with rfl | hid
  · exact lpT150383296556t0000
  rcases hid with rfl | hid
  · exact lpT62383465622t0000
  rcases hid with rfl | hid
  · exact lpT236735382319t0000
  rcases hid with rfl | hid
  · exact lpT239789856635t0000
  rcases hid with rfl | hid
  · exact lpT192029865226t0000
  rcases hid with rfl | hid
  · exact lpT233372139832t0000
  rcases hid with rfl | hid
  · exact lpT158444940942t0000
  rcases hid with rfl | hid
  · exact lpT165718234354t0000
  rcases hid with rfl | hid
  · exact lpT72385448436t0000
  rcases hid with rfl | hid
  · exact lpT189102075072t0000
  rcases hid with rfl | hid
  · exact lpT19440542750t0000
  rcases hid with rfl | hid
  · exact lpT250848185521t0000
  rcases hid with rfl | hid
  · exact lpT186799548844t0000
  rcases hid with rfl | hid
  · exact lpT76687050823t0000
  rcases hid with rfl | hid
  · exact lpT131178188777t0000
  rcases hid with rfl | hid
  · exact lpT11062404093t0000
  rcases hid with rfl | hid
  · exact lpT64985938853t0000
  rcases hid with rfl | hid
  · exact lpT240892874261t0000
  rcases hid with rfl | hid
  · exact lpT135930518403t0000
  rcases hid with rfl | hid
  · exact lpT94522146530t0000
  rcases hid with rfl | hid
  · exact lpT209986500083t0000
  rcases hid with rfl | hid
  · exact lpT171905436523t0000
  rcases hid with rfl | hid
  · exact lpT128664888261t0000
  rcases hid with rfl | hid
  · exact lpT170195004578t0000
  rcases hid with rfl | hid
  · exact lpT237800519064t0000
  rcases hid with rfl | hid
  · exact lpT231702497601t0000
  rcases hid with rfl | hid
  · exact lpT80439991902t0000
  rcases hid with rfl | hid
  · exact lpT133059141628t0000
  rcases hid with rfl | hid
  · exact lpT169660485202t0000
  rcases hid with rfl | hid
  · exact lpT118721224640t0000
  rcases hid with rfl | hid
  · exact lpT203777640333t0000
  rcases hid with rfl | hid
  · exact lpT189523720017t0000
  rcases hid with rfl | hid
  · exact lpT10248928308t0000
  rcases hid with rfl | hid
  · exact lpT74130399734t0000
  rcases hid with rfl | hid
  · exact lpT233008476716t0000
  rcases hid with rfl | hid
  · exact lpT189266743864t0000
  rcases hid with rfl | hid
  · exact lpT137445123833t0000
  rcases hid with rfl | hid
  · exact lpT104116174527t0000
  rcases hid with rfl | hid
  · exact lpT12324293468t0000
  rcases hid with rfl | hid
  · exact lpT161806995831t0000
  rcases hid with rfl | hid
  · exact lpT24284376569t0000
  rcases hid with rfl | hid
  · exact lpT242753274281t0000
  rcases hid with rfl | hid
  · exact lpT93943037394t0000
  rcases hid with rfl | hid
  · exact lpT17280182306t0000
  rcases hid with rfl | hid
  · exact lpT170746652888t0000
  rcases hid with rfl | hid
  · exact lpT44907759418t0000
  rcases hid with rfl | hid
  · exact lpT93690120317t0000
  rcases hid with rfl | hid
  · exact lpT217498497764t0000
  rcases hid with rfl | hid
  · exact lpT173912514124t0000
  rcases hid with rfl | hid
  · exact lpT13795250758t0000
  rcases hid with rfl | hid
  · exact lpT62746654681t0000
  rcases hid with rfl | hid
  · exact lpT145086054736t0000
  rcases hid with rfl | hid
  · exact lpT133584908550t0000
  rcases hid with rfl | hid
  · exact lpT30976879296t0000
  rcases hid with rfl | hid
  · exact lpT246858986091t0000
  rcases hid with rfl | hid
  · exact lpT84967075969t0000
  rcases hid with rfl | hid
  · exact lpT155506644425t0000
  rcases hid with rfl | hid
  · exact lpT189273186853t0000
  rcases hid with rfl | hid
  · exact lpT239280477281t0000
  rcases hid with rfl | hid
  · exact lpT167771927509t0000
  rcases hid with rfl | hid
  · exact lpT124546462170t0000
  rcases hid with rfl | hid
  · exact lpT83287267288t0000
  rcases hid with rfl | hid
  · exact lpT166567292431t0000
  rcases hid with rfl | hid
  · exact lpT170557161192t0000
  rcases hid with rfl | hid
  · exact lpT23127783865t0000
  rcases hid with rfl | hid
  · exact lpT126924292046t0000
  rcases hid with rfl | hid
  · exact lpT199465539831t0000
  rcases hid with rfl | hid
  · exact lpT206687040541t0000
  rcases hid with rfl | hid
  · exact lpT216874497905t0000
  rcases hid with rfl | hid
  · exact lpT63917576180t0000
  rcases hid with rfl | hid
  · exact lpT230221854626t0000
  rcases hid with rfl | hid
  · exact lpT249697056744t0000
  rcases hid with rfl | hid
  · exact lpT242877313473t0000
  rcases hid with rfl | hid
  · exact lpT156381280437t0000
  rcases hid with rfl | hid
  · exact lpT49769457476t0000
  rcases hid with rfl | hid
  · exact lpT28853148437t0000
  rcases hid with rfl | hid
  · exact lpT183496881867t0000
  rcases hid with rfl | hid
  · exact lpT194593950854t0000
  rcases hid with rfl | hid
  · exact lpT45906557418t0000
  rcases hid with rfl | hid
  · exact lpT38743162298t0000
  rcases hid with rfl | hid
  · exact lpT149706067312t0000
  rcases hid with rfl | hid
  · exact lpT185364044554t0000
  rcases hid with rfl | hid
  · exact lpT82796673109t0000
  rcases hid with rfl | hid
  · exact lpT74475174768t0000
  rcases hid with rfl | hid
  · exact lpT177062413923t0000
  rcases hid with rfl | hid
  · exact lpT204974408177t0000
  rcases hid with rfl | hid
  · exact lpT97041744849t0000
  rcases hid with rfl | hid
  · exact lpT196127004787t0000
  rcases hid with rfl | hid
  · exact lpT87712986841t0000
  rcases hid with rfl | hid
  · exact lpT49490789415t0000
  rcases hid with rfl | hid
  · exact lpT152702494814t0000
  rcases hid with rfl | hid
  · exact lpT63626733509t0000
  rcases hid with rfl | hid
  · exact lpT56720583t0000
  rcases hid with rfl | hid
  · exact lpT66084648730t0000
  rcases hid with rfl | hid
  · exact lpT81637184082t0000
  rcases hid with rfl | hid
  · exact lpT74656469272t0000
  rcases hid with rfl | hid
  · exact lpT114353324000t0000
  rcases hid with rfl | hid
  · exact lpT187057665317t0000
  rcases hid with rfl | hid
  · exact lpT177384409596t0000
  rcases hid with rfl | hid
  · exact lpT36806017230t0000
  rcases hid with rfl | hid
  · exact lpT216997704901t0000
  rcases hid with rfl | hid
  · exact lpT96208405704t0000
  rcases hid with rfl | hid
  · exact lpT60040532976t0000
  rcases hid with rfl | hid
  · exact lpT42973260420t0000
  rcases hid with rfl | hid
  · exact lpT158718032522t0000
  rcases hid with rfl | hid
  · exact lpT235134484990t0000
  rcases hid with rfl | hid
  · exact lpT225005531269t0000
  rcases hid with rfl | hid
  · exact lpT114867758911t0000
  rcases hid with rfl | hid
  · exact lpT19858759778t0000
  rcases hid with rfl | hid
  · exact lpT99070920569t0000
  rcases hid with rfl | hid
  · exact lpT244572049723t0000
  rcases hid with rfl | hid
  · exact lpT167585569471t0000
  rcases hid with rfl | hid
  · exact lpT55896562241t0000
  rcases hid with rfl | hid
  · exact lpT235476393827t0000
  rcases hid with rfl | hid
  · exact lpT186837928777t0000
  rcases hid with rfl | hid
  · exact lpT98053951600t0000
  rcases hid with rfl | hid
  · exact lpT103522101200t0000
  rcases hid with rfl | hid
  · exact lpT149775905469t0000
  rcases hid with rfl | hid
  · exact lpT177791858469t0000
  rcases hid with rfl | hid
  · exact lpT236693685291t0000
  rcases hid with rfl | hid
  · exact lpT83115627451t0000
  rcases hid with rfl | hid
  · exact lpT61003694585t0000
  rcases hid with rfl | hid
  · exact lpT80791710713t0000
  rcases hid with rfl | hid
  · exact lpT216881799181t0000
  rcases hid with rfl | hid
  · exact lpT206536058797t0000
  rcases hid with rfl | hid
  · exact lpT172123072540t0000
  rcases hid with rfl | hid
  · exact lpT126895642946t0000
  rcases hid with rfl | hid
  · exact lpT147117149734t0000
  rcases hid with rfl | hid
  · exact lpT69642095867t0000
  rcases hid with rfl | hid
  · exact lpT239744221777t0000
  rcases hid with rfl | hid
  · exact lpT125163866407t0000
  rcases hid with rfl | hid
  · exact lpT229916220181t0000
  rcases hid with rfl | hid
  · exact lpT94295814018t0000
  rcases hid with rfl | hid
  · exact lpT180777122366t0000
  rcases hid with rfl | hid
  · exact lpT133162379030t0000
  rcases hid with rfl | hid
  · exact lpT190307566485t0000
  rcases hid with rfl | hid
  · exact lpT177768831832t0000
  rcases hid with rfl | hid
  · exact lpT20671047178t0000
  rcases hid with rfl | hid
  · exact lpT185214128969t0000
  rcases hid with rfl | hid
  · exact lpT4794093520t0000
  rcases hid with rfl | hid
  · exact lpT28419742916t0000
  rcases hid with rfl | hid
  · exact lpT104780933986t0000
  rcases hid with rfl | hid
  · exact lpT57577832441t0000
  rcases hid with rfl | hid
  · exact lpT95346867197t0000
  rcases hid with rfl | hid
  · exact lpT207775919901t0000
  rcases hid with rfl | hid
  · exact lpT77667919274t0000
  rcases hid with rfl | hid
  · exact lpT147056464127t0000
  rcases hid with rfl | hid
  · exact lpT134346702289t0000
  rcases hid with rfl | hid
  · exact lpT144788047627t0000
  rcases hid with rfl | hid
  · exact lpT52613384636t0000
  rcases hid with rfl | hid
  · exact lpT79600341407t0000
  rcases hid with rfl | hid
  · exact lpT194041500448t0000
  rcases hid with rfl | hid
  · exact lpT226968789983t0000
  rcases hid with rfl | hid
  · exact lpT182834151834t0000
  rcases hid with rfl | hid
  · exact lpT134018489916t0000
  rcases hid with rfl | hid
  · exact lpT249045267866t0000
  rcases hid with rfl | hid
  · exact lpT126756096581t0000
  rcases hid with rfl | hid
  · exact lpT123204881189t0000
  rcases hid with rfl | hid
  · exact lpT14960139950t0000
  rcases hid with rfl | hid
  · exact lpT126742274413t0000
  rcases hid with rfl | hid
  · exact lpT18440175018t0000
  rcases hid with rfl | hid
  · exact lpT58012564798t0000
  rcases hid with rfl | hid
  · exact lpT91398542445t0000
  rcases hid with rfl | hid
  · exact lpT11833868152t0000
  rcases hid with rfl | hid
  · exact lpT141609889041t0000
  rcases hid with rfl | hid
  · exact lpT21233587501t0000
  rcases hid with rfl | hid
  · exact lpT196860776586t0000
  rcases hid with rfl | hid
  · exact lpT198195074689t0000
  rcases hid with rfl | hid
  · exact lpT25842914140t0000
  rcases hid with rfl | hid
  · exact lpT29850666868t0000
  rcases hid with rfl | hid
  · exact lpT214849646187t0000
  rcases hid with rfl | hid
  · exact lpT246265525290t0000
  rcases hid with rfl | hid
  · exact lpT132093542652t0000
  rcases hid with rfl | hid
  · exact lpT146020290705t0000
  rcases hid with rfl | hid
  · exact lpT240147386624t0000
  rcases hid with rfl | hid
  · exact lpT22491113810t0000
  rcases hid with rfl | hid
  · exact lpT134173633596t0000
  rcases hid with rfl | hid
  · exact lpT220786922700t0000
  rcases hid with rfl | hid
  · exact lpT151804712930t0000
  rcases hid with rfl | hid
  · exact lpT125954643066t0000
  rcases hid with rfl | hid
  · exact lpT36149923540t0000
  rcases hid with rfl | hid
  · exact lpT218303498481t0000
  rcases hid with rfl | hid
  · exact lpT144580909912t0000
  rcases hid with rfl | hid
  · exact lpT90776000592t0000
  rcases hid with rfl | hid
  · exact lpT242678510422t0000
  rcases hid with rfl | hid
  · exact lpT13495637908t0000
  rcases hid with rfl | hid
  · exact lpT227614603748t0000
  rcases hid with rfl | hid
  · exact lpT211803801482t0000
  rcases hid with rfl | hid
  · exact lpT150798931048t0000
  rcases hid with rfl | hid
  · exact lpT207037543647t0000
  rcases hid with rfl | hid
  · exact lpT33968111329t0000
  rcases hid with rfl | hid
  · exact lpT42106323087t0000
  rcases hid with rfl | hid
  · exact lpT45770550674t0000
  rcases hid with rfl | hid
  · exact lpT29120417023t0000
  rcases hid with rfl | hid
  · exact lpT85455748802t0000
  rcases hid with rfl | hid
  · exact lpT98379650630t0000
  rcases hid with rfl | hid
  · exact lpT207918300265t0000
  rcases hid with rfl | hid
  · exact lpT106819142460t0000
  rcases hid with rfl | hid
  · exact lpT219088450077t0000
  rcases hid with rfl | hid
  · exact lpT113265316180t0000
  rcases hid with rfl | hid
  · exact lpT60276486094t0000
  rcases hid with rfl | hid
  · exact lpT83827843190t0000
  rcases hid with rfl | hid
  · exact lpT31580660281t0000
  rcases hid with rfl | hid
  · exact lpT146999185345t0000
  rcases hid with rfl | hid
  · exact lpT140480973465t0000
  rcases hid with rfl | hid
  · exact lpT18268446667t0000
  rcases hid with rfl | hid
  · exact lpT153929027168t0000
  rcases hid with rfl | hid
  · exact lpT155502144781t0000
  rcases hid with rfl | hid
  · exact lpT122526068934t0000
  rcases hid with rfl | hid
  · exact lpT47486767728t0000
  rcases hid with rfl | hid
  · exact lpT79342034711t0000
  rcases hid with rfl | hid
  · exact lpT53818517765t0000
  rcases hid with rfl | hnil
  · exact lpT177694034883t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot54 : AllLpTerminalCertified lpRootIds54 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot54Pinned

end Kepler.Text.LP
