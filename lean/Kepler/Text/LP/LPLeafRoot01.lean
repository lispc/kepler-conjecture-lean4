/-
  Kepler/Text/LP/LPLeafRoot01 — LP 终端 per-record 骨架层（T2 波 2026-10-08，机器生成，勿手改）。

  生成器：`lean/scripts/gen_lp_skeleton.py`（root 批叶（单终端图根 LP）；再生成会覆盖本文件）。
  记录清单来源：reference/flyspeck/formal_lp/glpk/binary
  的 {easy,hard}_*.dat 确定性重放（parse_lpcert.py 已提交读器，
  DFS 序 = ti 序）。信任模型：叶 = open `sorry` 骨架（deferred-compute），
  闭合 = LP 重跑产物模块（`socert.py --col-major` 形，PilotCM204880136538
  在库样板）转发；语义核心与退化防线见 `Kepler.Text.LP.LPCert`。
-/

import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.LP.M05.T129415524378t0000
import Kepler.LP.M05.T32184604211t0000
import Kepler.LP.M05.T17775366096t0000
import Kepler.LP.M05.T163014868921t0000
import Kepler.LP.M05.T88272605224t0000
import Kepler.LP.M05.T228894577034t0000
import Kepler.LP.M05.T69352926824t0000
import Kepler.LP.M05.T103625876421t0000
import Kepler.LP.M05.T118493385525t0000
import Kepler.LP.M05.T126277364257t0000
import Kepler.LP.M05.T120085360274t0000
import Kepler.LP.M05.T186376946947t0000
import Kepler.LP.M05.T122631921259t0000
import Kepler.LP.M05.T206084941231t0000
import Kepler.LP.M05.T240472105316t0000
import Kepler.LP.M05.T202307239495t0000
import Kepler.LP.M05.T165988105394t0000
import Kepler.LP.M05.T134970428618t0000
import Kepler.LP.M05.T79875493663t0000
import Kepler.LP.M05.T149390149058t0000
import Kepler.LP.M05.T220123225861t0000
import Kepler.LP.M05.T79439386028t0000
import Kepler.LP.M05.T129877686184t0000
import Kepler.LP.M05.T172471833893t0000
import Kepler.LP.M05.T33668652428t0000
import Kepler.LP.M05.T42541722481t0000
import Kepler.LP.M05.T130941201907t0000
import Kepler.LP.M05.T78088903461t0000
import Kepler.LP.M05.T151566215354t0000
import Kepler.LP.M05.T129566744340t0000
import Kepler.LP.M05.T55283067058t0000
import Kepler.LP.M05.T245629714328t0000
import Kepler.LP.M05.T82537562570t0000
import Kepler.LP.M05.T232881655988t0000
import Kepler.LP.M05.T18984470828t0000
import Kepler.LP.M05.T243038496270t0000
import Kepler.LP.M05.T14050129641t0000
import Kepler.LP.M05.T77934546518t0000
import Kepler.LP.M05.T85834929653t0000
import Kepler.LP.M05.T222702986068t0000
import Kepler.LP.M05.T23098267827t0000
import Kepler.LP.M05.T215487141765t0000
import Kepler.LP.M05.T81201416368t0000
import Kepler.LP.M05.T165427706846t0000
import Kepler.LP.M05.T241841827992t0000
import Kepler.LP.M05.T180339862871t0000
import Kepler.LP.M05.T124042587714t0000
import Kepler.LP.M05.T145812826056t0000
import Kepler.LP.M05.T117671611282t0000
import Kepler.LP.M05.T26675359371t0000
import Kepler.LP.M05.T41828533851t0000
import Kepler.LP.M05.T22356104736t0000
import Kepler.LP.M05.T180055418914t0000
import Kepler.LP.M05.T212023815624t0000
import Kepler.LP.M05.T89586068784t0000
import Kepler.LP.M05.T148491025628t0000
import Kepler.LP.M05.T29773116608t0000
import Kepler.LP.M05.T22305972792t0000
import Kepler.LP.M05.T200728421982t0000
import Kepler.LP.M05.T186264771561t0000
import Kepler.LP.M05.T51558252952t0000
import Kepler.LP.M05.T30484276138t0000
import Kepler.LP.M05.T89149246885t0000
import Kepler.LP.M05.T2944832596t0000
import Kepler.LP.M05.T219955817888t0000
import Kepler.LP.M05.T220777842352t0000
import Kepler.LP.M05.T171491949597t0000
import Kepler.LP.M05.T75370969700t0000
import Kepler.LP.M05.T250459777520t0000
import Kepler.LP.M05.T27526423031t0000
import Kepler.LP.M05.T89032258215t0000
import Kepler.LP.M05.T17242494543t0000
import Kepler.LP.M05.T177831984715t0000
import Kepler.LP.M05.T70992284920t0000
import Kepler.LP.M05.T15520386742t0000
import Kepler.LP.M05.T187800289251t0000
import Kepler.LP.M05.T140510996186t0000
import Kepler.LP.M05.T83887093958t0000
import Kepler.LP.M05.T22219233800t0000
import Kepler.LP.M05.T50423079615t0000
import Kepler.LP.M05.T36648108267t0000
import Kepler.LP.M05.T72875076057t0000
import Kepler.LP.M05.T99892349579t0000
import Kepler.LP.M05.T60966234649t0000
import Kepler.LP.M05.T102614930807t0000
import Kepler.LP.M05.T1007256557t0000
import Kepler.LP.M05.T197752026053t0000
import Kepler.LP.M05.T173016422225t0000
import Kepler.LP.M05.T168896118144t0000
import Kepler.LP.M05.T161602314274t0000
import Kepler.LP.M05.T128738985055t0000
import Kepler.LP.M05.T102414115691t0000
import Kepler.LP.M05.T32265054277t0000
import Kepler.LP.M05.T122738725196t0000
import Kepler.LP.M05.T232677999054t0000
import Kepler.LP.M05.T237944984565t0000
import Kepler.LP.M05.T121482145920t0000
import Kepler.LP.M05.T25905100580t0000
import Kepler.LP.M05.T159077635409t0000
import Kepler.LP.M05.T230086812698t0000
import Kepler.LP.M05.T134761968349t0000
import Kepler.LP.M05.T93799381489t0000
import Kepler.LP.M05.T129466088092t0000
import Kepler.LP.M05.T2525968556t0000
import Kepler.LP.M05.T155823367717t0000
import Kepler.LP.M05.T113755161950t0000
import Kepler.LP.M05.T35980390973t0000
import Kepler.LP.M05.T44681749247t0000
import Kepler.LP.M05.T150252133052t0000
import Kepler.LP.M05.T49963682810t0000
import Kepler.LP.M05.T16868568308t0000
import Kepler.LP.M05.T46007347463t0000
import Kepler.LP.M05.T156301253597t0000
import Kepler.LP.M05.T178504843043t0000
import Kepler.LP.M05.T127755271039t0000
import Kepler.LP.M05.T224116252297t0000
import Kepler.LP.M05.T110999880825t0000
import Kepler.LP.M05.T55322662258t0000
import Kepler.LP.M05.T92767915838t0000
import Kepler.LP.M05.T156458513362t0000
import Kepler.LP.M05.T209704316183t0000
import Kepler.LP.M05.T240148156912t0000
import Kepler.LP.M05.T100448722256t0000
import Kepler.LP.M05.T123669598151t0000
import Kepler.LP.M05.T117315395166t0000
import Kepler.LP.M05.T243987102341t0000
import Kepler.LP.M05.T101109541856t0000
import Kepler.LP.M05.T165234796283t0000
import Kepler.LP.M05.T68473527055t0000
import Kepler.LP.M05.T225568761046t0000
import Kepler.LP.M05.T137262240773t0000
import Kepler.LP.M05.T200903139467t0000
import Kepler.LP.M05.T225080473702t0000
import Kepler.LP.M05.T187507729644t0000
import Kepler.LP.M05.T10569549713t0000
import Kepler.LP.M05.T149636271377t0000
import Kepler.LP.M05.T62994821671t0000
import Kepler.LP.M05.T127798640027t0000
import Kepler.LP.M05.T230385959845t0000
import Kepler.LP.M05.T150856753256t0000
import Kepler.LP.M05.T236350664960t0000
import Kepler.LP.M05.T252005711168t0000
import Kepler.LP.M05.T176904286304t0000
import Kepler.LP.M05.T212703745841t0000
import Kepler.LP.M05.T228271905934t0000
import Kepler.LP.M05.T217653982145t0000
import Kepler.LP.M05.T2065605646t0000
import Kepler.LP.M05.T198212396976t0000
import Kepler.LP.M05.T233614690567t0000
import Kepler.LP.M05.T192962534414t0000
import Kepler.LP.M05.T182681154506t0000
import Kepler.LP.M05.T212944674778t0000
import Kepler.LP.M05.T249367825957t0000
import Kepler.LP.M05.T29514518864t0000
import Kepler.LP.M05.T40002874339t0000
import Kepler.LP.M05.T226135617444t0000
import Kepler.LP.M05.T203379365988t0000
import Kepler.LP.M05.T18876048902t0000
import Kepler.LP.M05.T199395759768t0000
import Kepler.LP.M05.T179973837052t0000
import Kepler.LP.M05.T156476914501t0000
import Kepler.LP.M05.T145307980271t0000
import Kepler.LP.M05.T220133572240t0000
import Kepler.LP.M05.T233597819546t0000
import Kepler.LP.M05.T29898190901t0000
import Kepler.LP.M05.T202648290203t0000
import Kepler.LP.M05.T13933943855t0000
import Kepler.LP.M05.T167092882038t0000
import Kepler.LP.M05.T59954188491t0000
import Kepler.LP.M05.T207351071541t0000
import Kepler.LP.M05.T53999589275t0000
import Kepler.LP.M05.T129478149818t0000
import Kepler.LP.M05.T34852307930t0000
import Kepler.LP.M05.T212616626937t0000
import Kepler.LP.M05.T104265306577t0000
import Kepler.LP.M05.T171494800174t0000
import Kepler.LP.M05.T174285103155t0000
import Kepler.LP.M05.T218516794238t0000
import Kepler.LP.M05.T241789062936t0000
import Kepler.LP.M05.T41961010710t0000
import Kepler.LP.M05.T81116281925t0000
import Kepler.LP.M05.T130563013169t0000
import Kepler.LP.M05.T128546381300t0000
import Kepler.LP.M05.T24418178505t0000
import Kepler.LP.M05.T215556242332t0000
import Kepler.LP.M05.T122435422049t0000
import Kepler.LP.M05.T120248904495t0000
import Kepler.LP.M05.T61480696283t0000
import Kepler.LP.M05.T7897620665t0000
import Kepler.LP.M05.T21843795814t0000
import Kepler.LP.M05.T13439420724t0000
import Kepler.LP.M05.T195910557727t0000
import Kepler.LP.M05.T99242439739t0000
import Kepler.LP.M05.T83261378405t0000
import Kepler.LP.M05.T108523530541t0000
import Kepler.LP.M05.T237595323901t0000
import Kepler.LP.M05.T36895957769t0000
import Kepler.LP.M05.T66053006628t0000
import Kepler.LP.M05.T124118661947t0000
import Kepler.LP.M05.T175809979852t0000
import Kepler.LP.M05.T50872537794t0000
import Kepler.LP.M05.T149963611877t0000
import Kepler.LP.M05.T170164237997t0000
import Kepler.LP.M05.T132871742725t0000
import Kepler.LP.M05.T198468978327t0000
import Kepler.LP.M05.T141952021079t0000
import Kepler.LP.M05.T58316499662t0000
import Kepler.LP.M05.T42826640664t0000
import Kepler.LP.M05.T229115650833t0000
import Kepler.LP.M05.T229303372480t0000
import Kepler.LP.M05.T187537437505t0000
import Kepler.LP.M05.T144197473368t0000
import Kepler.LP.M05.T99604063337t0000
import Kepler.LP.M05.T164252302428t0000
import Kepler.LP.M05.T177095939625t0000
import Kepler.LP.M05.T74878872017t0000
import Kepler.LP.M05.T181212641345t0000
import Kepler.LP.M05.T92285891651t0000
import Kepler.LP.M05.T210295690442t0000
import Kepler.LP.M05.T131246516873t0000
import Kepler.LP.M05.T111934385758t0000
import Kepler.LP.M05.T54433797446t0000
import Kepler.LP.M05.T24152712205t0000
import Kepler.LP.M05.T19108061245t0000
import Kepler.LP.M05.T190977943242t0000
import Kepler.LP.M05.T238231940654t0000
import Kepler.LP.M05.T72221685240t0000
import Kepler.LP.M05.T249230519023t0000
import Kepler.LP.M05.T185731363276t0000
import Kepler.LP.M05.T27166339819t0000
import Kepler.LP.M05.T59940243900t0000
import Kepler.LP.M05.T154515937598t0000
import Kepler.LP.M05.T103720801601t0000
import Kepler.LP.M05.T150950593633t0000
import Kepler.LP.M05.T137764481590t0000
import Kepler.LP.M05.T239770612278t0000
import Kepler.LP.M05.T132015516724t0000
import Kepler.LP.M05.T42090689535t0000
import Kepler.LP.M05.T88133289302t0000
import Kepler.LP.M05.T123170123822t0000
import Kepler.LP.M05.T121790720672t0000
import Kepler.LP.M05.T126944167937t0000
import Kepler.LP.M05.T84981192067t0000
import Kepler.LP.M05.T25184033834t0000
import Kepler.LP.M05.T1146552082t0000
import Kepler.LP.M05.T192579239054t0000
import Kepler.LP.M05.T111566670661t0000
import Kepler.LP.M05.T75205086756t0000
import Kepler.LP.M05.T204903105747t0000
import Kepler.LP.M05.T167707474428t0000
set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- `129415524378_t0000`（easy_1#281）
M-05 pin: payload module `Kepler.LP.M05.T129415524378t0000` (packed .dat bound certificate). -/
theorem lpT129415524378t0000 : LpTerminalCertifiedPinned "129415524378_t0000" :=
  ⟨Kepler.LP.M05.T129415524378t0000.pin⟩

/-- `32184604211_t0000`（easy_1#282）
M-05 pin: payload module `Kepler.LP.M05.T32184604211t0000` (packed .dat bound certificate). -/
theorem lpT32184604211t0000 : LpTerminalCertifiedPinned "32184604211_t0000" :=
  ⟨Kepler.LP.M05.T32184604211t0000.pin⟩

/-- `17775366096_t0000`（easy_1#283）
M-05 pin: payload module `Kepler.LP.M05.T17775366096t0000` (packed .dat bound certificate). -/
theorem lpT17775366096t0000 : LpTerminalCertifiedPinned "17775366096_t0000" :=
  ⟨Kepler.LP.M05.T17775366096t0000.pin⟩

/-- `163014868921_t0000`（easy_1#284）
M-05 pin: payload module `Kepler.LP.M05.T163014868921t0000` (packed .dat bound certificate). -/
theorem lpT163014868921t0000 : LpTerminalCertifiedPinned "163014868921_t0000" :=
  ⟨Kepler.LP.M05.T163014868921t0000.pin⟩

/-- `88272605224_t0000`（easy_1#285）
M-05 pin: payload module `Kepler.LP.M05.T88272605224t0000` (packed .dat bound certificate). -/
theorem lpT88272605224t0000 : LpTerminalCertifiedPinned "88272605224_t0000" :=
  ⟨Kepler.LP.M05.T88272605224t0000.pin⟩

/-- `228894577034_t0000`（easy_1#286）
M-05 pin: payload module `Kepler.LP.M05.T228894577034t0000` (packed .dat bound certificate). -/
theorem lpT228894577034t0000 : LpTerminalCertifiedPinned "228894577034_t0000" :=
  ⟨Kepler.LP.M05.T228894577034t0000.pin⟩

/-- `69352926824_t0000`（easy_1#287）
M-05 pin: payload module `Kepler.LP.M05.T69352926824t0000` (packed .dat bound certificate). -/
theorem lpT69352926824t0000 : LpTerminalCertifiedPinned "69352926824_t0000" :=
  ⟨Kepler.LP.M05.T69352926824t0000.pin⟩

/-- `103625876421_t0000`（easy_1#288）
M-05 pin: payload module `Kepler.LP.M05.T103625876421t0000` (packed .dat bound certificate). -/
theorem lpT103625876421t0000 : LpTerminalCertifiedPinned "103625876421_t0000" :=
  ⟨Kepler.LP.M05.T103625876421t0000.pin⟩

/-- `118493385525_t0000`（easy_1#289）
M-05 pin: payload module `Kepler.LP.M05.T118493385525t0000` (packed .dat bound certificate). -/
theorem lpT118493385525t0000 : LpTerminalCertifiedPinned "118493385525_t0000" :=
  ⟨Kepler.LP.M05.T118493385525t0000.pin⟩

/-- `126277364257_t0000`（easy_1#290）
M-05 pin: payload module `Kepler.LP.M05.T126277364257t0000` (packed .dat bound certificate). -/
theorem lpT126277364257t0000 : LpTerminalCertifiedPinned "126277364257_t0000" :=
  ⟨Kepler.LP.M05.T126277364257t0000.pin⟩

/-- `120085360274_t0000`（easy_1#293）
M-05 pin: payload module `Kepler.LP.M05.T120085360274t0000` (packed .dat bound certificate). -/
theorem lpT120085360274t0000 : LpTerminalCertifiedPinned "120085360274_t0000" :=
  ⟨Kepler.LP.M05.T120085360274t0000.pin⟩

/-- `186376946947_t0000`（easy_1#294）
M-05 pin: payload module `Kepler.LP.M05.T186376946947t0000` (packed .dat bound certificate). -/
theorem lpT186376946947t0000 : LpTerminalCertifiedPinned "186376946947_t0000" :=
  ⟨Kepler.LP.M05.T186376946947t0000.pin⟩

/-- `122631921259_t0000`（easy_1#295）
M-05 pin: payload module `Kepler.LP.M05.T122631921259t0000` (packed .dat bound certificate). -/
theorem lpT122631921259t0000 : LpTerminalCertifiedPinned "122631921259_t0000" :=
  ⟨Kepler.LP.M05.T122631921259t0000.pin⟩

/-- `206084941231_t0000`（easy_1#296）
M-05 pin: payload module `Kepler.LP.M05.T206084941231t0000` (packed .dat bound certificate). -/
theorem lpT206084941231t0000 : LpTerminalCertifiedPinned "206084941231_t0000" :=
  ⟨Kepler.LP.M05.T206084941231t0000.pin⟩

/-- `240472105316_t0000`（easy_1#297）
M-05 pin: payload module `Kepler.LP.M05.T240472105316t0000` (packed .dat bound certificate). -/
theorem lpT240472105316t0000 : LpTerminalCertifiedPinned "240472105316_t0000" :=
  ⟨Kepler.LP.M05.T240472105316t0000.pin⟩

/-- `202307239495_t0000`（easy_1#298）
M-05 pin: payload module `Kepler.LP.M05.T202307239495t0000` (packed .dat bound certificate). -/
theorem lpT202307239495t0000 : LpTerminalCertifiedPinned "202307239495_t0000" :=
  ⟨Kepler.LP.M05.T202307239495t0000.pin⟩

/-- `165988105394_t0000`（easy_1#299）
M-05 pin: payload module `Kepler.LP.M05.T165988105394t0000` (packed .dat bound certificate). -/
theorem lpT165988105394t0000 : LpTerminalCertifiedPinned "165988105394_t0000" :=
  ⟨Kepler.LP.M05.T165988105394t0000.pin⟩

/-- `134970428618_t0000`（easy_1#300）
M-05 pin: payload module `Kepler.LP.M05.T134970428618t0000` (packed .dat bound certificate). -/
theorem lpT134970428618t0000 : LpTerminalCertifiedPinned "134970428618_t0000" :=
  ⟨Kepler.LP.M05.T134970428618t0000.pin⟩

/-- `79875493663_t0000`（easy_1#301）
M-05 pin: payload module `Kepler.LP.M05.T79875493663t0000` (packed .dat bound certificate). -/
theorem lpT79875493663t0000 : LpTerminalCertifiedPinned "79875493663_t0000" :=
  ⟨Kepler.LP.M05.T79875493663t0000.pin⟩

/-- `149390149058_t0000`（easy_1#302）
M-05 pin: payload module `Kepler.LP.M05.T149390149058t0000` (packed .dat bound certificate). -/
theorem lpT149390149058t0000 : LpTerminalCertifiedPinned "149390149058_t0000" :=
  ⟨Kepler.LP.M05.T149390149058t0000.pin⟩

/-- `220123225861_t0000`（easy_1#303）
M-05 pin: payload module `Kepler.LP.M05.T220123225861t0000` (packed .dat bound certificate). -/
theorem lpT220123225861t0000 : LpTerminalCertifiedPinned "220123225861_t0000" :=
  ⟨Kepler.LP.M05.T220123225861t0000.pin⟩

/-- `79439386028_t0000`（easy_1#304）
M-05 pin: payload module `Kepler.LP.M05.T79439386028t0000` (packed .dat bound certificate). -/
theorem lpT79439386028t0000 : LpTerminalCertifiedPinned "79439386028_t0000" :=
  ⟨Kepler.LP.M05.T79439386028t0000.pin⟩

/-- `129877686184_t0000`（easy_1#305）
M-05 pin: payload module `Kepler.LP.M05.T129877686184t0000` (packed .dat bound certificate). -/
theorem lpT129877686184t0000 : LpTerminalCertifiedPinned "129877686184_t0000" :=
  ⟨Kepler.LP.M05.T129877686184t0000.pin⟩

/-- `172471833893_t0000`（easy_1#307）
M-05 pin: payload module `Kepler.LP.M05.T172471833893t0000` (packed .dat bound certificate). -/
theorem lpT172471833893t0000 : LpTerminalCertifiedPinned "172471833893_t0000" :=
  ⟨Kepler.LP.M05.T172471833893t0000.pin⟩

/-- `33668652428_t0000`（easy_1#308）
M-05 pin: payload module `Kepler.LP.M05.T33668652428t0000` (packed .dat bound certificate). -/
theorem lpT33668652428t0000 : LpTerminalCertifiedPinned "33668652428_t0000" :=
  ⟨Kepler.LP.M05.T33668652428t0000.pin⟩

/-- `42541722481_t0000`（easy_1#309）
M-05 pin: payload module `Kepler.LP.M05.T42541722481t0000` (packed .dat bound certificate). -/
theorem lpT42541722481t0000 : LpTerminalCertifiedPinned "42541722481_t0000" :=
  ⟨Kepler.LP.M05.T42541722481t0000.pin⟩

/-- `130941201907_t0000`（easy_1#310）
M-05 pin: payload module `Kepler.LP.M05.T130941201907t0000` (packed .dat bound certificate). -/
theorem lpT130941201907t0000 : LpTerminalCertifiedPinned "130941201907_t0000" :=
  ⟨Kepler.LP.M05.T130941201907t0000.pin⟩

/-- `78088903461_t0000`（easy_1#312）
M-05 pin: payload module `Kepler.LP.M05.T78088903461t0000` (packed .dat bound certificate). -/
theorem lpT78088903461t0000 : LpTerminalCertifiedPinned "78088903461_t0000" :=
  ⟨Kepler.LP.M05.T78088903461t0000.pin⟩

/-- `151566215354_t0000`（easy_1#313）
M-05 pin: payload module `Kepler.LP.M05.T151566215354t0000` (packed .dat bound certificate). -/
theorem lpT151566215354t0000 : LpTerminalCertifiedPinned "151566215354_t0000" :=
  ⟨Kepler.LP.M05.T151566215354t0000.pin⟩

/-- `129566744340_t0000`（easy_1#314）
M-05 pin: payload module `Kepler.LP.M05.T129566744340t0000` (packed .dat bound certificate). -/
theorem lpT129566744340t0000 : LpTerminalCertifiedPinned "129566744340_t0000" :=
  ⟨Kepler.LP.M05.T129566744340t0000.pin⟩

/-- `55283067058_t0000`（easy_1#315）
M-05 pin: payload module `Kepler.LP.M05.T55283067058t0000` (packed .dat bound certificate). -/
theorem lpT55283067058t0000 : LpTerminalCertifiedPinned "55283067058_t0000" :=
  ⟨Kepler.LP.M05.T55283067058t0000.pin⟩

/-- `245629714328_t0000`（easy_1#318）
M-05 pin: payload module `Kepler.LP.M05.T245629714328t0000` (packed .dat bound certificate). -/
theorem lpT245629714328t0000 : LpTerminalCertifiedPinned "245629714328_t0000" :=
  ⟨Kepler.LP.M05.T245629714328t0000.pin⟩

/-- `82537562570_t0000`（easy_1#320）
M-05 pin: payload module `Kepler.LP.M05.T82537562570t0000` (packed .dat bound certificate). -/
theorem lpT82537562570t0000 : LpTerminalCertifiedPinned "82537562570_t0000" :=
  ⟨Kepler.LP.M05.T82537562570t0000.pin⟩

/-- `232881655988_t0000`（easy_1#321）
M-05 pin: payload module `Kepler.LP.M05.T232881655988t0000` (packed .dat bound certificate). -/
theorem lpT232881655988t0000 : LpTerminalCertifiedPinned "232881655988_t0000" :=
  ⟨Kepler.LP.M05.T232881655988t0000.pin⟩

/-- `18984470828_t0000`（easy_1#322）
M-05 pin: payload module `Kepler.LP.M05.T18984470828t0000` (packed .dat bound certificate). -/
theorem lpT18984470828t0000 : LpTerminalCertifiedPinned "18984470828_t0000" :=
  ⟨Kepler.LP.M05.T18984470828t0000.pin⟩

/-- `243038496270_t0000`（easy_1#323）
M-05 pin: payload module `Kepler.LP.M05.T243038496270t0000` (packed .dat bound certificate). -/
theorem lpT243038496270t0000 : LpTerminalCertifiedPinned "243038496270_t0000" :=
  ⟨Kepler.LP.M05.T243038496270t0000.pin⟩

/-- `14050129641_t0000`（easy_1#324）
M-05 pin: payload module `Kepler.LP.M05.T14050129641t0000` (packed .dat bound certificate). -/
theorem lpT14050129641t0000 : LpTerminalCertifiedPinned "14050129641_t0000" :=
  ⟨Kepler.LP.M05.T14050129641t0000.pin⟩

/-- `77934546518_t0000`（easy_1#325）
M-05 pin: payload module `Kepler.LP.M05.T77934546518t0000` (packed .dat bound certificate). -/
theorem lpT77934546518t0000 : LpTerminalCertifiedPinned "77934546518_t0000" :=
  ⟨Kepler.LP.M05.T77934546518t0000.pin⟩

/-- `85834929653_t0000`（easy_1#326）
M-05 pin: payload module `Kepler.LP.M05.T85834929653t0000` (packed .dat bound certificate). -/
theorem lpT85834929653t0000 : LpTerminalCertifiedPinned "85834929653_t0000" :=
  ⟨Kepler.LP.M05.T85834929653t0000.pin⟩

/-- `222702986068_t0000`（easy_1#327）
M-05 pin: payload module `Kepler.LP.M05.T222702986068t0000` (packed .dat bound certificate). -/
theorem lpT222702986068t0000 : LpTerminalCertifiedPinned "222702986068_t0000" :=
  ⟨Kepler.LP.M05.T222702986068t0000.pin⟩

/-- `23098267827_t0000`（easy_1#329）
M-05 pin: payload module `Kepler.LP.M05.T23098267827t0000` (packed .dat bound certificate). -/
theorem lpT23098267827t0000 : LpTerminalCertifiedPinned "23098267827_t0000" :=
  ⟨Kepler.LP.M05.T23098267827t0000.pin⟩

/-- `215487141765_t0000`（easy_1#330）
M-05 pin: payload module `Kepler.LP.M05.T215487141765t0000` (packed .dat bound certificate). -/
theorem lpT215487141765t0000 : LpTerminalCertifiedPinned "215487141765_t0000" :=
  ⟨Kepler.LP.M05.T215487141765t0000.pin⟩

/-- `81201416368_t0000`（easy_1#331）
M-05 pin: payload module `Kepler.LP.M05.T81201416368t0000` (packed .dat bound certificate). -/
theorem lpT81201416368t0000 : LpTerminalCertifiedPinned "81201416368_t0000" :=
  ⟨Kepler.LP.M05.T81201416368t0000.pin⟩

/-- `165427706846_t0000`（easy_1#332）
M-05 pin: payload module `Kepler.LP.M05.T165427706846t0000` (packed .dat bound certificate). -/
theorem lpT165427706846t0000 : LpTerminalCertifiedPinned "165427706846_t0000" :=
  ⟨Kepler.LP.M05.T165427706846t0000.pin⟩

/-- `241841827992_t0000`（easy_1#333）
M-05 pin: payload module `Kepler.LP.M05.T241841827992t0000` (packed .dat bound certificate). -/
theorem lpT241841827992t0000 : LpTerminalCertifiedPinned "241841827992_t0000" :=
  ⟨Kepler.LP.M05.T241841827992t0000.pin⟩

/-- `180339862871_t0000`（easy_1#334）
M-05 pin: payload module `Kepler.LP.M05.T180339862871t0000` (packed .dat bound certificate). -/
theorem lpT180339862871t0000 : LpTerminalCertifiedPinned "180339862871_t0000" :=
  ⟨Kepler.LP.M05.T180339862871t0000.pin⟩

/-- `124042587714_t0000`（easy_1#335）
M-05 pin: payload module `Kepler.LP.M05.T124042587714t0000` (packed .dat bound certificate). -/
theorem lpT124042587714t0000 : LpTerminalCertifiedPinned "124042587714_t0000" :=
  ⟨Kepler.LP.M05.T124042587714t0000.pin⟩

/-- `145812826056_t0000`（easy_1#336）
M-05 pin: payload module `Kepler.LP.M05.T145812826056t0000` (packed .dat bound certificate). -/
theorem lpT145812826056t0000 : LpTerminalCertifiedPinned "145812826056_t0000" :=
  ⟨Kepler.LP.M05.T145812826056t0000.pin⟩

/-- `117671611282_t0000`（easy_1#337）
M-05 pin: payload module `Kepler.LP.M05.T117671611282t0000` (packed .dat bound certificate). -/
theorem lpT117671611282t0000 : LpTerminalCertifiedPinned "117671611282_t0000" :=
  ⟨Kepler.LP.M05.T117671611282t0000.pin⟩

/-- `26675359371_t0000`（easy_1#338）
M-05 pin: payload module `Kepler.LP.M05.T26675359371t0000` (packed .dat bound certificate). -/
theorem lpT26675359371t0000 : LpTerminalCertifiedPinned "26675359371_t0000" :=
  ⟨Kepler.LP.M05.T26675359371t0000.pin⟩

/-- `41828533851_t0000`（easy_1#339）
M-05 pin: payload module `Kepler.LP.M05.T41828533851t0000` (packed .dat bound certificate). -/
theorem lpT41828533851t0000 : LpTerminalCertifiedPinned "41828533851_t0000" :=
  ⟨Kepler.LP.M05.T41828533851t0000.pin⟩

/-- `22356104736_t0000`（easy_1#341）
M-05 pin: payload module `Kepler.LP.M05.T22356104736t0000` (packed .dat bound certificate). -/
theorem lpT22356104736t0000 : LpTerminalCertifiedPinned "22356104736_t0000" :=
  ⟨Kepler.LP.M05.T22356104736t0000.pin⟩

/-- `180055418914_t0000`（easy_1#342）
M-05 pin: payload module `Kepler.LP.M05.T180055418914t0000` (packed .dat bound certificate). -/
theorem lpT180055418914t0000 : LpTerminalCertifiedPinned "180055418914_t0000" :=
  ⟨Kepler.LP.M05.T180055418914t0000.pin⟩

/-- `212023815624_t0000`（easy_1#343）
M-05 pin: payload module `Kepler.LP.M05.T212023815624t0000` (packed .dat bound certificate). -/
theorem lpT212023815624t0000 : LpTerminalCertifiedPinned "212023815624_t0000" :=
  ⟨Kepler.LP.M05.T212023815624t0000.pin⟩

/-- `89586068784_t0000`（easy_1#344）
M-05 pin: payload module `Kepler.LP.M05.T89586068784t0000` (packed .dat bound certificate). -/
theorem lpT89586068784t0000 : LpTerminalCertifiedPinned "89586068784_t0000" :=
  ⟨Kepler.LP.M05.T89586068784t0000.pin⟩

/-- `148491025628_t0000`（easy_1#345）
M-05 pin: payload module `Kepler.LP.M05.T148491025628t0000` (packed .dat bound certificate). -/
theorem lpT148491025628t0000 : LpTerminalCertifiedPinned "148491025628_t0000" :=
  ⟨Kepler.LP.M05.T148491025628t0000.pin⟩

/-- `29773116608_t0000`（easy_1#346）
M-05 pin: payload module `Kepler.LP.M05.T29773116608t0000` (packed .dat bound certificate). -/
theorem lpT29773116608t0000 : LpTerminalCertifiedPinned "29773116608_t0000" :=
  ⟨Kepler.LP.M05.T29773116608t0000.pin⟩

/-- `22305972792_t0000`（easy_1#347）
M-05 pin: payload module `Kepler.LP.M05.T22305972792t0000` (packed .dat bound certificate). -/
theorem lpT22305972792t0000 : LpTerminalCertifiedPinned "22305972792_t0000" :=
  ⟨Kepler.LP.M05.T22305972792t0000.pin⟩

/-- `200728421982_t0000`（easy_1#348）
M-05 pin: payload module `Kepler.LP.M05.T200728421982t0000` (packed .dat bound certificate). -/
theorem lpT200728421982t0000 : LpTerminalCertifiedPinned "200728421982_t0000" :=
  ⟨Kepler.LP.M05.T200728421982t0000.pin⟩

/-- `186264771561_t0000`（easy_1#350）
M-05 pin: payload module `Kepler.LP.M05.T186264771561t0000` (packed .dat bound certificate). -/
theorem lpT186264771561t0000 : LpTerminalCertifiedPinned "186264771561_t0000" :=
  ⟨Kepler.LP.M05.T186264771561t0000.pin⟩

/-- `51558252952_t0000`（easy_1#351）
M-05 pin: payload module `Kepler.LP.M05.T51558252952t0000` (packed .dat bound certificate). -/
theorem lpT51558252952t0000 : LpTerminalCertifiedPinned "51558252952_t0000" :=
  ⟨Kepler.LP.M05.T51558252952t0000.pin⟩

/-- `30484276138_t0000`（easy_1#352）
M-05 pin: payload module `Kepler.LP.M05.T30484276138t0000` (packed .dat bound certificate). -/
theorem lpT30484276138t0000 : LpTerminalCertifiedPinned "30484276138_t0000" :=
  ⟨Kepler.LP.M05.T30484276138t0000.pin⟩

/-- `89149246885_t0000`（easy_1#353）
M-05 pin: payload module `Kepler.LP.M05.T89149246885t0000` (packed .dat bound certificate). -/
theorem lpT89149246885t0000 : LpTerminalCertifiedPinned "89149246885_t0000" :=
  ⟨Kepler.LP.M05.T89149246885t0000.pin⟩

/-- `2944832596_t0000`（easy_1#354）
M-05 pin: payload module `Kepler.LP.M05.T2944832596t0000` (packed .dat bound certificate). -/
theorem lpT2944832596t0000 : LpTerminalCertifiedPinned "2944832596_t0000" :=
  ⟨Kepler.LP.M05.T2944832596t0000.pin⟩

/-- `219955817888_t0000`（easy_1#355）
M-05 pin: payload module `Kepler.LP.M05.T219955817888t0000` (packed .dat bound certificate). -/
theorem lpT219955817888t0000 : LpTerminalCertifiedPinned "219955817888_t0000" :=
  ⟨Kepler.LP.M05.T219955817888t0000.pin⟩

/-- `220777842352_t0000`（easy_1#356）
M-05 pin: payload module `Kepler.LP.M05.T220777842352t0000` (packed .dat bound certificate). -/
theorem lpT220777842352t0000 : LpTerminalCertifiedPinned "220777842352_t0000" :=
  ⟨Kepler.LP.M05.T220777842352t0000.pin⟩

/-- `171491949597_t0000`（easy_1#357）
M-05 pin: payload module `Kepler.LP.M05.T171491949597t0000` (packed .dat bound certificate). -/
theorem lpT171491949597t0000 : LpTerminalCertifiedPinned "171491949597_t0000" :=
  ⟨Kepler.LP.M05.T171491949597t0000.pin⟩

/-- `75370969700_t0000`（easy_1#358）
M-05 pin: payload module `Kepler.LP.M05.T75370969700t0000` (packed .dat bound certificate). -/
theorem lpT75370969700t0000 : LpTerminalCertifiedPinned "75370969700_t0000" :=
  ⟨Kepler.LP.M05.T75370969700t0000.pin⟩

/-- `250459777520_t0000`（easy_1#359）
M-05 pin: payload module `Kepler.LP.M05.T250459777520t0000` (packed .dat bound certificate). -/
theorem lpT250459777520t0000 : LpTerminalCertifiedPinned "250459777520_t0000" :=
  ⟨Kepler.LP.M05.T250459777520t0000.pin⟩

/-- `27526423031_t0000`（easy_1#360）
M-05 pin: payload module `Kepler.LP.M05.T27526423031t0000` (packed .dat bound certificate). -/
theorem lpT27526423031t0000 : LpTerminalCertifiedPinned "27526423031_t0000" :=
  ⟨Kepler.LP.M05.T27526423031t0000.pin⟩

/-- `89032258215_t0000`（easy_1#362）
M-05 pin: payload module `Kepler.LP.M05.T89032258215t0000` (packed .dat bound certificate). -/
theorem lpT89032258215t0000 : LpTerminalCertifiedPinned "89032258215_t0000" :=
  ⟨Kepler.LP.M05.T89032258215t0000.pin⟩

/-- `17242494543_t0000`（easy_1#364）
M-05 pin: payload module `Kepler.LP.M05.T17242494543t0000` (packed .dat bound certificate). -/
theorem lpT17242494543t0000 : LpTerminalCertifiedPinned "17242494543_t0000" :=
  ⟨Kepler.LP.M05.T17242494543t0000.pin⟩

/-- `177831984715_t0000`（easy_1#365）
M-05 pin: payload module `Kepler.LP.M05.T177831984715t0000` (packed .dat bound certificate). -/
theorem lpT177831984715t0000 : LpTerminalCertifiedPinned "177831984715_t0000" :=
  ⟨Kepler.LP.M05.T177831984715t0000.pin⟩

/-- `70992284920_t0000`（easy_1#366）
M-05 pin: payload module `Kepler.LP.M05.T70992284920t0000` (packed .dat bound certificate). -/
theorem lpT70992284920t0000 : LpTerminalCertifiedPinned "70992284920_t0000" :=
  ⟨Kepler.LP.M05.T70992284920t0000.pin⟩

/-- `15520386742_t0000`（easy_1#367）
M-05 pin: payload module `Kepler.LP.M05.T15520386742t0000` (packed .dat bound certificate). -/
theorem lpT15520386742t0000 : LpTerminalCertifiedPinned "15520386742_t0000" :=
  ⟨Kepler.LP.M05.T15520386742t0000.pin⟩

/-- `187800289251_t0000`（easy_1#368）
M-05 pin: payload module `Kepler.LP.M05.T187800289251t0000` (packed .dat bound certificate). -/
theorem lpT187800289251t0000 : LpTerminalCertifiedPinned "187800289251_t0000" :=
  ⟨Kepler.LP.M05.T187800289251t0000.pin⟩

/-- `140510996186_t0000`（easy_1#369）
M-05 pin: payload module `Kepler.LP.M05.T140510996186t0000` (packed .dat bound certificate). -/
theorem lpT140510996186t0000 : LpTerminalCertifiedPinned "140510996186_t0000" :=
  ⟨Kepler.LP.M05.T140510996186t0000.pin⟩

/-- `83887093958_t0000`（easy_1#370）
M-05 pin: payload module `Kepler.LP.M05.T83887093958t0000` (packed .dat bound certificate). -/
theorem lpT83887093958t0000 : LpTerminalCertifiedPinned "83887093958_t0000" :=
  ⟨Kepler.LP.M05.T83887093958t0000.pin⟩

/-- `22219233800_t0000`（easy_1#371）
M-05 pin: payload module `Kepler.LP.M05.T22219233800t0000` (packed .dat bound certificate). -/
theorem lpT22219233800t0000 : LpTerminalCertifiedPinned "22219233800_t0000" :=
  ⟨Kepler.LP.M05.T22219233800t0000.pin⟩

/-- `50423079615_t0000`（easy_1#372）
M-05 pin: payload module `Kepler.LP.M05.T50423079615t0000` (packed .dat bound certificate). -/
theorem lpT50423079615t0000 : LpTerminalCertifiedPinned "50423079615_t0000" :=
  ⟨Kepler.LP.M05.T50423079615t0000.pin⟩

/-- `36648108267_t0000`（easy_1#373）
M-05 pin: payload module `Kepler.LP.M05.T36648108267t0000` (packed .dat bound certificate). -/
theorem lpT36648108267t0000 : LpTerminalCertifiedPinned "36648108267_t0000" :=
  ⟨Kepler.LP.M05.T36648108267t0000.pin⟩

/-- `72875076057_t0000`（easy_1#374）
M-05 pin: payload module `Kepler.LP.M05.T72875076057t0000` (packed .dat bound certificate). -/
theorem lpT72875076057t0000 : LpTerminalCertifiedPinned "72875076057_t0000" :=
  ⟨Kepler.LP.M05.T72875076057t0000.pin⟩

/-- `99892349579_t0000`（easy_1#375）
M-05 pin: payload module `Kepler.LP.M05.T99892349579t0000` (packed .dat bound certificate). -/
theorem lpT99892349579t0000 : LpTerminalCertifiedPinned "99892349579_t0000" :=
  ⟨Kepler.LP.M05.T99892349579t0000.pin⟩

/-- `60966234649_t0000`（easy_1#376）
M-05 pin: payload module `Kepler.LP.M05.T60966234649t0000` (packed .dat bound certificate). -/
theorem lpT60966234649t0000 : LpTerminalCertifiedPinned "60966234649_t0000" :=
  ⟨Kepler.LP.M05.T60966234649t0000.pin⟩

/-- `102614930807_t0000`（easy_1#377）
M-05 pin: payload module `Kepler.LP.M05.T102614930807t0000` (packed .dat bound certificate). -/
theorem lpT102614930807t0000 : LpTerminalCertifiedPinned "102614930807_t0000" :=
  ⟨Kepler.LP.M05.T102614930807t0000.pin⟩

/-- `1007256557_t0000`（easy_1#378）
M-05 pin: payload module `Kepler.LP.M05.T1007256557t0000` (packed .dat bound certificate). -/
theorem lpT1007256557t0000 : LpTerminalCertifiedPinned "1007256557_t0000" :=
  ⟨Kepler.LP.M05.T1007256557t0000.pin⟩

/-- `197752026053_t0000`（easy_1#379）
M-05 pin: payload module `Kepler.LP.M05.T197752026053t0000` (packed .dat bound certificate). -/
theorem lpT197752026053t0000 : LpTerminalCertifiedPinned "197752026053_t0000" :=
  ⟨Kepler.LP.M05.T197752026053t0000.pin⟩

/-- `173016422225_t0000`（easy_1#380）
M-05 pin: payload module `Kepler.LP.M05.T173016422225t0000` (packed .dat bound certificate). -/
theorem lpT173016422225t0000 : LpTerminalCertifiedPinned "173016422225_t0000" :=
  ⟨Kepler.LP.M05.T173016422225t0000.pin⟩

/-- `168896118144_t0000`（easy_1#383）
M-05 pin: payload module `Kepler.LP.M05.T168896118144t0000` (packed .dat bound certificate). -/
theorem lpT168896118144t0000 : LpTerminalCertifiedPinned "168896118144_t0000" :=
  ⟨Kepler.LP.M05.T168896118144t0000.pin⟩

/-- `161602314274_t0000`（easy_1#384）
M-05 pin: payload module `Kepler.LP.M05.T161602314274t0000` (packed .dat bound certificate). -/
theorem lpT161602314274t0000 : LpTerminalCertifiedPinned "161602314274_t0000" :=
  ⟨Kepler.LP.M05.T161602314274t0000.pin⟩

/-- `128738985055_t0000`（easy_1#385）
M-05 pin: payload module `Kepler.LP.M05.T128738985055t0000` (packed .dat bound certificate). -/
theorem lpT128738985055t0000 : LpTerminalCertifiedPinned "128738985055_t0000" :=
  ⟨Kepler.LP.M05.T128738985055t0000.pin⟩

/-- `102414115691_t0000`（easy_1#386）
M-05 pin: payload module `Kepler.LP.M05.T102414115691t0000` (packed .dat bound certificate). -/
theorem lpT102414115691t0000 : LpTerminalCertifiedPinned "102414115691_t0000" :=
  ⟨Kepler.LP.M05.T102414115691t0000.pin⟩

/-- `32265054277_t0000`（easy_1#387）
M-05 pin: payload module `Kepler.LP.M05.T32265054277t0000` (packed .dat bound certificate). -/
theorem lpT32265054277t0000 : LpTerminalCertifiedPinned "32265054277_t0000" :=
  ⟨Kepler.LP.M05.T32265054277t0000.pin⟩

/-- `122738725196_t0000`（easy_1#388）
M-05 pin: payload module `Kepler.LP.M05.T122738725196t0000` (packed .dat bound certificate). -/
theorem lpT122738725196t0000 : LpTerminalCertifiedPinned "122738725196_t0000" :=
  ⟨Kepler.LP.M05.T122738725196t0000.pin⟩

/-- `232677999054_t0000`（easy_1#390）
M-05 pin: payload module `Kepler.LP.M05.T232677999054t0000` (packed .dat bound certificate). -/
theorem lpT232677999054t0000 : LpTerminalCertifiedPinned "232677999054_t0000" :=
  ⟨Kepler.LP.M05.T232677999054t0000.pin⟩

/-- `237944984565_t0000`（easy_1#391）
M-05 pin: payload module `Kepler.LP.M05.T237944984565t0000` (packed .dat bound certificate). -/
theorem lpT237944984565t0000 : LpTerminalCertifiedPinned "237944984565_t0000" :=
  ⟨Kepler.LP.M05.T237944984565t0000.pin⟩

/-- `121482145920_t0000`（easy_1#395）
M-05 pin: payload module `Kepler.LP.M05.T121482145920t0000` (packed .dat bound certificate). -/
theorem lpT121482145920t0000 : LpTerminalCertifiedPinned "121482145920_t0000" :=
  ⟨Kepler.LP.M05.T121482145920t0000.pin⟩

/-- `25905100580_t0000`（easy_1#397）
M-05 pin: payload module `Kepler.LP.M05.T25905100580t0000` (packed .dat bound certificate). -/
theorem lpT25905100580t0000 : LpTerminalCertifiedPinned "25905100580_t0000" :=
  ⟨Kepler.LP.M05.T25905100580t0000.pin⟩

/-- `159077635409_t0000`（easy_1#399）
M-05 pin: payload module `Kepler.LP.M05.T159077635409t0000` (packed .dat bound certificate). -/
theorem lpT159077635409t0000 : LpTerminalCertifiedPinned "159077635409_t0000" :=
  ⟨Kepler.LP.M05.T159077635409t0000.pin⟩

/-- `230086812698_t0000`（easy_1#400）
M-05 pin: payload module `Kepler.LP.M05.T230086812698t0000` (packed .dat bound certificate). -/
theorem lpT230086812698t0000 : LpTerminalCertifiedPinned "230086812698_t0000" :=
  ⟨Kepler.LP.M05.T230086812698t0000.pin⟩

/-- `134761968349_t0000`（easy_1#401）
M-05 pin: payload module `Kepler.LP.M05.T134761968349t0000` (packed .dat bound certificate). -/
theorem lpT134761968349t0000 : LpTerminalCertifiedPinned "134761968349_t0000" :=
  ⟨Kepler.LP.M05.T134761968349t0000.pin⟩

/-- `93799381489_t0000`（easy_1#402）
M-05 pin: payload module `Kepler.LP.M05.T93799381489t0000` (packed .dat bound certificate). -/
theorem lpT93799381489t0000 : LpTerminalCertifiedPinned "93799381489_t0000" :=
  ⟨Kepler.LP.M05.T93799381489t0000.pin⟩

/-- `129466088092_t0000`（easy_1#403）
M-05 pin: payload module `Kepler.LP.M05.T129466088092t0000` (packed .dat bound certificate). -/
theorem lpT129466088092t0000 : LpTerminalCertifiedPinned "129466088092_t0000" :=
  ⟨Kepler.LP.M05.T129466088092t0000.pin⟩

/-- `2525968556_t0000`（easy_1#404）
M-05 pin: payload module `Kepler.LP.M05.T2525968556t0000` (packed .dat bound certificate). -/
theorem lpT2525968556t0000 : LpTerminalCertifiedPinned "2525968556_t0000" :=
  ⟨Kepler.LP.M05.T2525968556t0000.pin⟩

/-- `155823367717_t0000`（easy_1#405）
M-05 pin: payload module `Kepler.LP.M05.T155823367717t0000` (packed .dat bound certificate). -/
theorem lpT155823367717t0000 : LpTerminalCertifiedPinned "155823367717_t0000" :=
  ⟨Kepler.LP.M05.T155823367717t0000.pin⟩

/-- `113755161950_t0000`（easy_1#406）
M-05 pin: payload module `Kepler.LP.M05.T113755161950t0000` (packed .dat bound certificate). -/
theorem lpT113755161950t0000 : LpTerminalCertifiedPinned "113755161950_t0000" :=
  ⟨Kepler.LP.M05.T113755161950t0000.pin⟩

/-- `35980390973_t0000`（easy_1#407）
M-05 pin: payload module `Kepler.LP.M05.T35980390973t0000` (packed .dat bound certificate). -/
theorem lpT35980390973t0000 : LpTerminalCertifiedPinned "35980390973_t0000" :=
  ⟨Kepler.LP.M05.T35980390973t0000.pin⟩

/-- `44681749247_t0000`（easy_1#409）
M-05 pin: payload module `Kepler.LP.M05.T44681749247t0000` (packed .dat bound certificate). -/
theorem lpT44681749247t0000 : LpTerminalCertifiedPinned "44681749247_t0000" :=
  ⟨Kepler.LP.M05.T44681749247t0000.pin⟩

/-- `150252133052_t0000`（easy_1#410）
M-05 pin: payload module `Kepler.LP.M05.T150252133052t0000` (packed .dat bound certificate). -/
theorem lpT150252133052t0000 : LpTerminalCertifiedPinned "150252133052_t0000" :=
  ⟨Kepler.LP.M05.T150252133052t0000.pin⟩

/-- `49963682810_t0000`（easy_1#411）
M-05 pin: payload module `Kepler.LP.M05.T49963682810t0000` (packed .dat bound certificate). -/
theorem lpT49963682810t0000 : LpTerminalCertifiedPinned "49963682810_t0000" :=
  ⟨Kepler.LP.M05.T49963682810t0000.pin⟩

/-- `16868568308_t0000`（easy_1#412）
M-05 pin: payload module `Kepler.LP.M05.T16868568308t0000` (packed .dat bound certificate). -/
theorem lpT16868568308t0000 : LpTerminalCertifiedPinned "16868568308_t0000" :=
  ⟨Kepler.LP.M05.T16868568308t0000.pin⟩

/-- `46007347463_t0000`（easy_1#413）
M-05 pin: payload module `Kepler.LP.M05.T46007347463t0000` (packed .dat bound certificate). -/
theorem lpT46007347463t0000 : LpTerminalCertifiedPinned "46007347463_t0000" :=
  ⟨Kepler.LP.M05.T46007347463t0000.pin⟩

/-- `156301253597_t0000`（easy_1#416）
M-05 pin: payload module `Kepler.LP.M05.T156301253597t0000` (packed .dat bound certificate). -/
theorem lpT156301253597t0000 : LpTerminalCertifiedPinned "156301253597_t0000" :=
  ⟨Kepler.LP.M05.T156301253597t0000.pin⟩

/-- `178504843043_t0000`（easy_1#417）
M-05 pin: payload module `Kepler.LP.M05.T178504843043t0000` (packed .dat bound certificate). -/
theorem lpT178504843043t0000 : LpTerminalCertifiedPinned "178504843043_t0000" :=
  ⟨Kepler.LP.M05.T178504843043t0000.pin⟩

/-- `127755271039_t0000`（easy_1#418）
M-05 pin: payload module `Kepler.LP.M05.T127755271039t0000` (packed .dat bound certificate). -/
theorem lpT127755271039t0000 : LpTerminalCertifiedPinned "127755271039_t0000" :=
  ⟨Kepler.LP.M05.T127755271039t0000.pin⟩

/-- `224116252297_t0000`（easy_1#419）
M-05 pin: payload module `Kepler.LP.M05.T224116252297t0000` (packed .dat bound certificate). -/
theorem lpT224116252297t0000 : LpTerminalCertifiedPinned "224116252297_t0000" :=
  ⟨Kepler.LP.M05.T224116252297t0000.pin⟩

/-- `110999880825_t0000`（easy_1#420）
M-05 pin: payload module `Kepler.LP.M05.T110999880825t0000` (packed .dat bound certificate). -/
theorem lpT110999880825t0000 : LpTerminalCertifiedPinned "110999880825_t0000" :=
  ⟨Kepler.LP.M05.T110999880825t0000.pin⟩

/-- `55322662258_t0000`（easy_1#421）
M-05 pin: payload module `Kepler.LP.M05.T55322662258t0000` (packed .dat bound certificate). -/
theorem lpT55322662258t0000 : LpTerminalCertifiedPinned "55322662258_t0000" :=
  ⟨Kepler.LP.M05.T55322662258t0000.pin⟩

/-- `92767915838_t0000`（easy_1#422）
M-05 pin: payload module `Kepler.LP.M05.T92767915838t0000` (packed .dat bound certificate). -/
theorem lpT92767915838t0000 : LpTerminalCertifiedPinned "92767915838_t0000" :=
  ⟨Kepler.LP.M05.T92767915838t0000.pin⟩

/-- `156458513362_t0000`（easy_1#423）
M-05 pin: payload module `Kepler.LP.M05.T156458513362t0000` (packed .dat bound certificate). -/
theorem lpT156458513362t0000 : LpTerminalCertifiedPinned "156458513362_t0000" :=
  ⟨Kepler.LP.M05.T156458513362t0000.pin⟩

/-- `209704316183_t0000`（easy_10#1）
M-05 pin: payload module `Kepler.LP.M05.T209704316183t0000` (packed .dat bound certificate). -/
theorem lpT209704316183t0000 : LpTerminalCertifiedPinned "209704316183_t0000" :=
  ⟨Kepler.LP.M05.T209704316183t0000.pin⟩

/-- `240148156912_t0000`（easy_10#2）
M-05 pin: payload module `Kepler.LP.M05.T240148156912t0000` (packed .dat bound certificate). -/
theorem lpT240148156912t0000 : LpTerminalCertifiedPinned "240148156912_t0000" :=
  ⟨Kepler.LP.M05.T240148156912t0000.pin⟩

/-- `100448722256_t0000`（easy_10#3）
M-05 pin: payload module `Kepler.LP.M05.T100448722256t0000` (packed .dat bound certificate). -/
theorem lpT100448722256t0000 : LpTerminalCertifiedPinned "100448722256_t0000" :=
  ⟨Kepler.LP.M05.T100448722256t0000.pin⟩

/-- `123669598151_t0000`（easy_10#4）
M-05 pin: payload module `Kepler.LP.M05.T123669598151t0000` (packed .dat bound certificate). -/
theorem lpT123669598151t0000 : LpTerminalCertifiedPinned "123669598151_t0000" :=
  ⟨Kepler.LP.M05.T123669598151t0000.pin⟩

/-- `117315395166_t0000`（easy_10#5）
M-05 pin: payload module `Kepler.LP.M05.T117315395166t0000` (packed .dat bound certificate). -/
theorem lpT117315395166t0000 : LpTerminalCertifiedPinned "117315395166_t0000" :=
  ⟨Kepler.LP.M05.T117315395166t0000.pin⟩

/-- `243987102341_t0000`（easy_10#6）
M-05 pin: payload module `Kepler.LP.M05.T243987102341t0000` (packed .dat bound certificate). -/
theorem lpT243987102341t0000 : LpTerminalCertifiedPinned "243987102341_t0000" :=
  ⟨Kepler.LP.M05.T243987102341t0000.pin⟩

/-- `101109541856_t0000`（easy_10#7）
M-05 pin: payload module `Kepler.LP.M05.T101109541856t0000` (packed .dat bound certificate). -/
theorem lpT101109541856t0000 : LpTerminalCertifiedPinned "101109541856_t0000" :=
  ⟨Kepler.LP.M05.T101109541856t0000.pin⟩

/-- `165234796283_t0000`（easy_10#8）
M-05 pin: payload module `Kepler.LP.M05.T165234796283t0000` (packed .dat bound certificate). -/
theorem lpT165234796283t0000 : LpTerminalCertifiedPinned "165234796283_t0000" :=
  ⟨Kepler.LP.M05.T165234796283t0000.pin⟩

/-- `68473527055_t0000`（easy_10#9）
M-05 pin: payload module `Kepler.LP.M05.T68473527055t0000` (packed .dat bound certificate). -/
theorem lpT68473527055t0000 : LpTerminalCertifiedPinned "68473527055_t0000" :=
  ⟨Kepler.LP.M05.T68473527055t0000.pin⟩

/-- `225568761046_t0000`（easy_10#10）
M-05 pin: payload module `Kepler.LP.M05.T225568761046t0000` (packed .dat bound certificate). -/
theorem lpT225568761046t0000 : LpTerminalCertifiedPinned "225568761046_t0000" :=
  ⟨Kepler.LP.M05.T225568761046t0000.pin⟩

/-- `137262240773_t0000`（easy_10#11）
M-05 pin: payload module `Kepler.LP.M05.T137262240773t0000` (packed .dat bound certificate). -/
theorem lpT137262240773t0000 : LpTerminalCertifiedPinned "137262240773_t0000" :=
  ⟨Kepler.LP.M05.T137262240773t0000.pin⟩

/-- `200903139467_t0000`（easy_10#12）
M-05 pin: payload module `Kepler.LP.M05.T200903139467t0000` (packed .dat bound certificate). -/
theorem lpT200903139467t0000 : LpTerminalCertifiedPinned "200903139467_t0000" :=
  ⟨Kepler.LP.M05.T200903139467t0000.pin⟩

/-- `225080473702_t0000`（easy_10#13）
M-05 pin: payload module `Kepler.LP.M05.T225080473702t0000` (packed .dat bound certificate). -/
theorem lpT225080473702t0000 : LpTerminalCertifiedPinned "225080473702_t0000" :=
  ⟨Kepler.LP.M05.T225080473702t0000.pin⟩

/-- `187507729644_t0000`（easy_10#14）
M-05 pin: payload module `Kepler.LP.M05.T187507729644t0000` (packed .dat bound certificate). -/
theorem lpT187507729644t0000 : LpTerminalCertifiedPinned "187507729644_t0000" :=
  ⟨Kepler.LP.M05.T187507729644t0000.pin⟩

/-- `10569549713_t0000`（easy_10#15）
M-05 pin: payload module `Kepler.LP.M05.T10569549713t0000` (packed .dat bound certificate). -/
theorem lpT10569549713t0000 : LpTerminalCertifiedPinned "10569549713_t0000" :=
  ⟨Kepler.LP.M05.T10569549713t0000.pin⟩

/-- `149636271377_t0000`（easy_10#16）
M-05 pin: payload module `Kepler.LP.M05.T149636271377t0000` (packed .dat bound certificate). -/
theorem lpT149636271377t0000 : LpTerminalCertifiedPinned "149636271377_t0000" :=
  ⟨Kepler.LP.M05.T149636271377t0000.pin⟩

/-- `62994821671_t0000`（easy_10#17）
M-05 pin: payload module `Kepler.LP.M05.T62994821671t0000` (packed .dat bound certificate). -/
theorem lpT62994821671t0000 : LpTerminalCertifiedPinned "62994821671_t0000" :=
  ⟨Kepler.LP.M05.T62994821671t0000.pin⟩

/-- `127798640027_t0000`（easy_10#18）
M-05 pin: payload module `Kepler.LP.M05.T127798640027t0000` (packed .dat bound certificate). -/
theorem lpT127798640027t0000 : LpTerminalCertifiedPinned "127798640027_t0000" :=
  ⟨Kepler.LP.M05.T127798640027t0000.pin⟩

/-- `230385959845_t0000`（easy_10#19）
M-05 pin: payload module `Kepler.LP.M05.T230385959845t0000` (packed .dat bound certificate). -/
theorem lpT230385959845t0000 : LpTerminalCertifiedPinned "230385959845_t0000" :=
  ⟨Kepler.LP.M05.T230385959845t0000.pin⟩

/-- `150856753256_t0000`（easy_10#20）
M-05 pin: payload module `Kepler.LP.M05.T150856753256t0000` (packed .dat bound certificate). -/
theorem lpT150856753256t0000 : LpTerminalCertifiedPinned "150856753256_t0000" :=
  ⟨Kepler.LP.M05.T150856753256t0000.pin⟩

/-- `236350664960_t0000`（easy_10#21）
M-05 pin: payload module `Kepler.LP.M05.T236350664960t0000` (packed .dat bound certificate). -/
theorem lpT236350664960t0000 : LpTerminalCertifiedPinned "236350664960_t0000" :=
  ⟨Kepler.LP.M05.T236350664960t0000.pin⟩

/-- `252005711168_t0000`（easy_10#22）
M-05 pin: payload module `Kepler.LP.M05.T252005711168t0000` (packed .dat bound certificate). -/
theorem lpT252005711168t0000 : LpTerminalCertifiedPinned "252005711168_t0000" :=
  ⟨Kepler.LP.M05.T252005711168t0000.pin⟩

/-- `176904286304_t0000`（easy_10#23）
M-05 pin: payload module `Kepler.LP.M05.T176904286304t0000` (packed .dat bound certificate). -/
theorem lpT176904286304t0000 : LpTerminalCertifiedPinned "176904286304_t0000" :=
  ⟨Kepler.LP.M05.T176904286304t0000.pin⟩

/-- `212703745841_t0000`（easy_10#24）
M-05 pin: payload module `Kepler.LP.M05.T212703745841t0000` (packed .dat bound certificate). -/
theorem lpT212703745841t0000 : LpTerminalCertifiedPinned "212703745841_t0000" :=
  ⟨Kepler.LP.M05.T212703745841t0000.pin⟩

/-- `228271905934_t0000`（easy_10#25）
M-05 pin: payload module `Kepler.LP.M05.T228271905934t0000` (packed .dat bound certificate). -/
theorem lpT228271905934t0000 : LpTerminalCertifiedPinned "228271905934_t0000" :=
  ⟨Kepler.LP.M05.T228271905934t0000.pin⟩

/-- `217653982145_t0000`（easy_10#26）
M-05 pin: payload module `Kepler.LP.M05.T217653982145t0000` (packed .dat bound certificate). -/
theorem lpT217653982145t0000 : LpTerminalCertifiedPinned "217653982145_t0000" :=
  ⟨Kepler.LP.M05.T217653982145t0000.pin⟩

/-- `2065605646_t0000`（easy_10#27）
M-05 pin: payload module `Kepler.LP.M05.T2065605646t0000` (packed .dat bound certificate). -/
theorem lpT2065605646t0000 : LpTerminalCertifiedPinned "2065605646_t0000" :=
  ⟨Kepler.LP.M05.T2065605646t0000.pin⟩

/-- `198212396976_t0000`（easy_10#28）
M-05 pin: payload module `Kepler.LP.M05.T198212396976t0000` (packed .dat bound certificate). -/
theorem lpT198212396976t0000 : LpTerminalCertifiedPinned "198212396976_t0000" :=
  ⟨Kepler.LP.M05.T198212396976t0000.pin⟩

/-- `233614690567_t0000`（easy_10#29）
M-05 pin: payload module `Kepler.LP.M05.T233614690567t0000` (packed .dat bound certificate). -/
theorem lpT233614690567t0000 : LpTerminalCertifiedPinned "233614690567_t0000" :=
  ⟨Kepler.LP.M05.T233614690567t0000.pin⟩

/-- `192962534414_t0000`（easy_10#30）
M-05 pin: payload module `Kepler.LP.M05.T192962534414t0000` (packed .dat bound certificate). -/
theorem lpT192962534414t0000 : LpTerminalCertifiedPinned "192962534414_t0000" :=
  ⟨Kepler.LP.M05.T192962534414t0000.pin⟩

/-- `182681154506_t0000`（easy_10#31）
M-05 pin: payload module `Kepler.LP.M05.T182681154506t0000` (packed .dat bound certificate). -/
theorem lpT182681154506t0000 : LpTerminalCertifiedPinned "182681154506_t0000" :=
  ⟨Kepler.LP.M05.T182681154506t0000.pin⟩

/-- `212944674778_t0000`（easy_10#32）
M-05 pin: payload module `Kepler.LP.M05.T212944674778t0000` (packed .dat bound certificate). -/
theorem lpT212944674778t0000 : LpTerminalCertifiedPinned "212944674778_t0000" :=
  ⟨Kepler.LP.M05.T212944674778t0000.pin⟩

/-- `249367825957_t0000`（easy_10#33）
M-05 pin: payload module `Kepler.LP.M05.T249367825957t0000` (packed .dat bound certificate). -/
theorem lpT249367825957t0000 : LpTerminalCertifiedPinned "249367825957_t0000" :=
  ⟨Kepler.LP.M05.T249367825957t0000.pin⟩

/-- `29514518864_t0000`（easy_10#34）
M-05 pin: payload module `Kepler.LP.M05.T29514518864t0000` (packed .dat bound certificate). -/
theorem lpT29514518864t0000 : LpTerminalCertifiedPinned "29514518864_t0000" :=
  ⟨Kepler.LP.M05.T29514518864t0000.pin⟩

/-- `40002874339_t0000`（easy_10#35）
M-05 pin: payload module `Kepler.LP.M05.T40002874339t0000` (packed .dat bound certificate). -/
theorem lpT40002874339t0000 : LpTerminalCertifiedPinned "40002874339_t0000" :=
  ⟨Kepler.LP.M05.T40002874339t0000.pin⟩

/-- `226135617444_t0000`（easy_10#36）
M-05 pin: payload module `Kepler.LP.M05.T226135617444t0000` (packed .dat bound certificate). -/
theorem lpT226135617444t0000 : LpTerminalCertifiedPinned "226135617444_t0000" :=
  ⟨Kepler.LP.M05.T226135617444t0000.pin⟩

/-- `203379365988_t0000`（easy_10#37）
M-05 pin: payload module `Kepler.LP.M05.T203379365988t0000` (packed .dat bound certificate). -/
theorem lpT203379365988t0000 : LpTerminalCertifiedPinned "203379365988_t0000" :=
  ⟨Kepler.LP.M05.T203379365988t0000.pin⟩

/-- `18876048902_t0000`（easy_10#38）
M-05 pin: payload module `Kepler.LP.M05.T18876048902t0000` (packed .dat bound certificate). -/
theorem lpT18876048902t0000 : LpTerminalCertifiedPinned "18876048902_t0000" :=
  ⟨Kepler.LP.M05.T18876048902t0000.pin⟩

/-- `199395759768_t0000`（easy_10#39）
M-05 pin: payload module `Kepler.LP.M05.T199395759768t0000` (packed .dat bound certificate). -/
theorem lpT199395759768t0000 : LpTerminalCertifiedPinned "199395759768_t0000" :=
  ⟨Kepler.LP.M05.T199395759768t0000.pin⟩

/-- `179973837052_t0000`（easy_10#40）
M-05 pin: payload module `Kepler.LP.M05.T179973837052t0000` (packed .dat bound certificate). -/
theorem lpT179973837052t0000 : LpTerminalCertifiedPinned "179973837052_t0000" :=
  ⟨Kepler.LP.M05.T179973837052t0000.pin⟩

/-- `156476914501_t0000`（easy_10#41）
M-05 pin: payload module `Kepler.LP.M05.T156476914501t0000` (packed .dat bound certificate). -/
theorem lpT156476914501t0000 : LpTerminalCertifiedPinned "156476914501_t0000" :=
  ⟨Kepler.LP.M05.T156476914501t0000.pin⟩

/-- `145307980271_t0000`（easy_10#42）
M-05 pin: payload module `Kepler.LP.M05.T145307980271t0000` (packed .dat bound certificate). -/
theorem lpT145307980271t0000 : LpTerminalCertifiedPinned "145307980271_t0000" :=
  ⟨Kepler.LP.M05.T145307980271t0000.pin⟩

/-- `220133572240_t0000`（easy_10#43）
M-05 pin: payload module `Kepler.LP.M05.T220133572240t0000` (packed .dat bound certificate). -/
theorem lpT220133572240t0000 : LpTerminalCertifiedPinned "220133572240_t0000" :=
  ⟨Kepler.LP.M05.T220133572240t0000.pin⟩

/-- `233597819546_t0000`（easy_10#44）
M-05 pin: payload module `Kepler.LP.M05.T233597819546t0000` (packed .dat bound certificate). -/
theorem lpT233597819546t0000 : LpTerminalCertifiedPinned "233597819546_t0000" :=
  ⟨Kepler.LP.M05.T233597819546t0000.pin⟩

/-- `29898190901_t0000`（easy_10#45）
M-05 pin: payload module `Kepler.LP.M05.T29898190901t0000` (packed .dat bound certificate). -/
theorem lpT29898190901t0000 : LpTerminalCertifiedPinned "29898190901_t0000" :=
  ⟨Kepler.LP.M05.T29898190901t0000.pin⟩

/-- `202648290203_t0000`（easy_10#46）
M-05 pin: payload module `Kepler.LP.M05.T202648290203t0000` (packed .dat bound certificate). -/
theorem lpT202648290203t0000 : LpTerminalCertifiedPinned "202648290203_t0000" :=
  ⟨Kepler.LP.M05.T202648290203t0000.pin⟩

/-- `13933943855_t0000`（easy_10#47）
M-05 pin: payload module `Kepler.LP.M05.T13933943855t0000` (packed .dat bound certificate). -/
theorem lpT13933943855t0000 : LpTerminalCertifiedPinned "13933943855_t0000" :=
  ⟨Kepler.LP.M05.T13933943855t0000.pin⟩

/-- `167092882038_t0000`（easy_10#48）
M-05 pin: payload module `Kepler.LP.M05.T167092882038t0000` (packed .dat bound certificate). -/
theorem lpT167092882038t0000 : LpTerminalCertifiedPinned "167092882038_t0000" :=
  ⟨Kepler.LP.M05.T167092882038t0000.pin⟩

/-- `59954188491_t0000`（easy_10#49）
M-05 pin: payload module `Kepler.LP.M05.T59954188491t0000` (packed .dat bound certificate). -/
theorem lpT59954188491t0000 : LpTerminalCertifiedPinned "59954188491_t0000" :=
  ⟨Kepler.LP.M05.T59954188491t0000.pin⟩

/-- `207351071541_t0000`（easy_10#50）
M-05 pin: payload module `Kepler.LP.M05.T207351071541t0000` (packed .dat bound certificate). -/
theorem lpT207351071541t0000 : LpTerminalCertifiedPinned "207351071541_t0000" :=
  ⟨Kepler.LP.M05.T207351071541t0000.pin⟩

/-- `53999589275_t0000`（easy_10#51）
M-05 pin: payload module `Kepler.LP.M05.T53999589275t0000` (packed .dat bound certificate). -/
theorem lpT53999589275t0000 : LpTerminalCertifiedPinned "53999589275_t0000" :=
  ⟨Kepler.LP.M05.T53999589275t0000.pin⟩

/-- `129478149818_t0000`（easy_10#52）
M-05 pin: payload module `Kepler.LP.M05.T129478149818t0000` (packed .dat bound certificate). -/
theorem lpT129478149818t0000 : LpTerminalCertifiedPinned "129478149818_t0000" :=
  ⟨Kepler.LP.M05.T129478149818t0000.pin⟩

/-- `34852307930_t0000`（easy_10#53）
M-05 pin: payload module `Kepler.LP.M05.T34852307930t0000` (packed .dat bound certificate). -/
theorem lpT34852307930t0000 : LpTerminalCertifiedPinned "34852307930_t0000" :=
  ⟨Kepler.LP.M05.T34852307930t0000.pin⟩

/-- `212616626937_t0000`（easy_10#54）
M-05 pin: payload module `Kepler.LP.M05.T212616626937t0000` (packed .dat bound certificate). -/
theorem lpT212616626937t0000 : LpTerminalCertifiedPinned "212616626937_t0000" :=
  ⟨Kepler.LP.M05.T212616626937t0000.pin⟩

/-- `104265306577_t0000`（easy_10#55）
M-05 pin: payload module `Kepler.LP.M05.T104265306577t0000` (packed .dat bound certificate). -/
theorem lpT104265306577t0000 : LpTerminalCertifiedPinned "104265306577_t0000" :=
  ⟨Kepler.LP.M05.T104265306577t0000.pin⟩

/-- `171494800174_t0000`（easy_10#56）
M-05 pin: payload module `Kepler.LP.M05.T171494800174t0000` (packed .dat bound certificate). -/
theorem lpT171494800174t0000 : LpTerminalCertifiedPinned "171494800174_t0000" :=
  ⟨Kepler.LP.M05.T171494800174t0000.pin⟩

/-- `174285103155_t0000`（easy_10#57）
M-05 pin: payload module `Kepler.LP.M05.T174285103155t0000` (packed .dat bound certificate). -/
theorem lpT174285103155t0000 : LpTerminalCertifiedPinned "174285103155_t0000" :=
  ⟨Kepler.LP.M05.T174285103155t0000.pin⟩

/-- `218516794238_t0000`（easy_10#58）
M-05 pin: payload module `Kepler.LP.M05.T218516794238t0000` (packed .dat bound certificate). -/
theorem lpT218516794238t0000 : LpTerminalCertifiedPinned "218516794238_t0000" :=
  ⟨Kepler.LP.M05.T218516794238t0000.pin⟩

/-- `241789062936_t0000`（easy_10#59）
M-05 pin: payload module `Kepler.LP.M05.T241789062936t0000` (packed .dat bound certificate). -/
theorem lpT241789062936t0000 : LpTerminalCertifiedPinned "241789062936_t0000" :=
  ⟨Kepler.LP.M05.T241789062936t0000.pin⟩

/-- `41961010710_t0000`（easy_10#60）
M-05 pin: payload module `Kepler.LP.M05.T41961010710t0000` (packed .dat bound certificate). -/
theorem lpT41961010710t0000 : LpTerminalCertifiedPinned "41961010710_t0000" :=
  ⟨Kepler.LP.M05.T41961010710t0000.pin⟩

/-- `81116281925_t0000`（easy_10#61）
M-05 pin: payload module `Kepler.LP.M05.T81116281925t0000` (packed .dat bound certificate). -/
theorem lpT81116281925t0000 : LpTerminalCertifiedPinned "81116281925_t0000" :=
  ⟨Kepler.LP.M05.T81116281925t0000.pin⟩

/-- `130563013169_t0000`（easy_10#62）
M-05 pin: payload module `Kepler.LP.M05.T130563013169t0000` (packed .dat bound certificate). -/
theorem lpT130563013169t0000 : LpTerminalCertifiedPinned "130563013169_t0000" :=
  ⟨Kepler.LP.M05.T130563013169t0000.pin⟩

/-- `128546381300_t0000`（easy_10#63）
M-05 pin: payload module `Kepler.LP.M05.T128546381300t0000` (packed .dat bound certificate). -/
theorem lpT128546381300t0000 : LpTerminalCertifiedPinned "128546381300_t0000" :=
  ⟨Kepler.LP.M05.T128546381300t0000.pin⟩

/-- `24418178505_t0000`（easy_10#64）
M-05 pin: payload module `Kepler.LP.M05.T24418178505t0000` (packed .dat bound certificate). -/
theorem lpT24418178505t0000 : LpTerminalCertifiedPinned "24418178505_t0000" :=
  ⟨Kepler.LP.M05.T24418178505t0000.pin⟩

/-- `215556242332_t0000`（easy_10#65）
M-05 pin: payload module `Kepler.LP.M05.T215556242332t0000` (packed .dat bound certificate). -/
theorem lpT215556242332t0000 : LpTerminalCertifiedPinned "215556242332_t0000" :=
  ⟨Kepler.LP.M05.T215556242332t0000.pin⟩

/-- `122435422049_t0000`（easy_10#66）
M-05 pin: payload module `Kepler.LP.M05.T122435422049t0000` (packed .dat bound certificate). -/
theorem lpT122435422049t0000 : LpTerminalCertifiedPinned "122435422049_t0000" :=
  ⟨Kepler.LP.M05.T122435422049t0000.pin⟩

/-- `120248904495_t0000`（easy_10#67）
M-05 pin: payload module `Kepler.LP.M05.T120248904495t0000` (packed .dat bound certificate). -/
theorem lpT120248904495t0000 : LpTerminalCertifiedPinned "120248904495_t0000" :=
  ⟨Kepler.LP.M05.T120248904495t0000.pin⟩

/-- `61480696283_t0000`（easy_10#68）
M-05 pin: payload module `Kepler.LP.M05.T61480696283t0000` (packed .dat bound certificate). -/
theorem lpT61480696283t0000 : LpTerminalCertifiedPinned "61480696283_t0000" :=
  ⟨Kepler.LP.M05.T61480696283t0000.pin⟩

/-- `7897620665_t0000`（easy_10#69）
M-05 pin: payload module `Kepler.LP.M05.T7897620665t0000` (packed .dat bound certificate). -/
theorem lpT7897620665t0000 : LpTerminalCertifiedPinned "7897620665_t0000" :=
  ⟨Kepler.LP.M05.T7897620665t0000.pin⟩

/-- `21843795814_t0000`（easy_10#70）
M-05 pin: payload module `Kepler.LP.M05.T21843795814t0000` (packed .dat bound certificate). -/
theorem lpT21843795814t0000 : LpTerminalCertifiedPinned "21843795814_t0000" :=
  ⟨Kepler.LP.M05.T21843795814t0000.pin⟩

/-- `13439420724_t0000`（easy_10#71）
M-05 pin: payload module `Kepler.LP.M05.T13439420724t0000` (packed .dat bound certificate). -/
theorem lpT13439420724t0000 : LpTerminalCertifiedPinned "13439420724_t0000" :=
  ⟨Kepler.LP.M05.T13439420724t0000.pin⟩

/-- `195910557727_t0000`（easy_10#72）
M-05 pin: payload module `Kepler.LP.M05.T195910557727t0000` (packed .dat bound certificate). -/
theorem lpT195910557727t0000 : LpTerminalCertifiedPinned "195910557727_t0000" :=
  ⟨Kepler.LP.M05.T195910557727t0000.pin⟩

/-- `99242439739_t0000`（easy_10#73）
M-05 pin: payload module `Kepler.LP.M05.T99242439739t0000` (packed .dat bound certificate). -/
theorem lpT99242439739t0000 : LpTerminalCertifiedPinned "99242439739_t0000" :=
  ⟨Kepler.LP.M05.T99242439739t0000.pin⟩

/-- `83261378405_t0000`（easy_10#74）
M-05 pin: payload module `Kepler.LP.M05.T83261378405t0000` (packed .dat bound certificate). -/
theorem lpT83261378405t0000 : LpTerminalCertifiedPinned "83261378405_t0000" :=
  ⟨Kepler.LP.M05.T83261378405t0000.pin⟩

/-- `108523530541_t0000`（easy_10#75）
M-05 pin: payload module `Kepler.LP.M05.T108523530541t0000` (packed .dat bound certificate). -/
theorem lpT108523530541t0000 : LpTerminalCertifiedPinned "108523530541_t0000" :=
  ⟨Kepler.LP.M05.T108523530541t0000.pin⟩

/-- `237595323901_t0000`（easy_10#76）
M-05 pin: payload module `Kepler.LP.M05.T237595323901t0000` (packed .dat bound certificate). -/
theorem lpT237595323901t0000 : LpTerminalCertifiedPinned "237595323901_t0000" :=
  ⟨Kepler.LP.M05.T237595323901t0000.pin⟩

/-- `36895957769_t0000`（easy_10#77）
M-05 pin: payload module `Kepler.LP.M05.T36895957769t0000` (packed .dat bound certificate). -/
theorem lpT36895957769t0000 : LpTerminalCertifiedPinned "36895957769_t0000" :=
  ⟨Kepler.LP.M05.T36895957769t0000.pin⟩

/-- `66053006628_t0000`（easy_10#78）
M-05 pin: payload module `Kepler.LP.M05.T66053006628t0000` (packed .dat bound certificate). -/
theorem lpT66053006628t0000 : LpTerminalCertifiedPinned "66053006628_t0000" :=
  ⟨Kepler.LP.M05.T66053006628t0000.pin⟩

/-- `124118661947_t0000`（easy_10#79）
M-05 pin: payload module `Kepler.LP.M05.T124118661947t0000` (packed .dat bound certificate). -/
theorem lpT124118661947t0000 : LpTerminalCertifiedPinned "124118661947_t0000" :=
  ⟨Kepler.LP.M05.T124118661947t0000.pin⟩

/-- `175809979852_t0000`（easy_10#80）
M-05 pin: payload module `Kepler.LP.M05.T175809979852t0000` (packed .dat bound certificate). -/
theorem lpT175809979852t0000 : LpTerminalCertifiedPinned "175809979852_t0000" :=
  ⟨Kepler.LP.M05.T175809979852t0000.pin⟩

/-- `50872537794_t0000`（easy_10#81）
M-05 pin: payload module `Kepler.LP.M05.T50872537794t0000` (packed .dat bound certificate). -/
theorem lpT50872537794t0000 : LpTerminalCertifiedPinned "50872537794_t0000" :=
  ⟨Kepler.LP.M05.T50872537794t0000.pin⟩

/-- `149963611877_t0000`（easy_10#82）
M-05 pin: payload module `Kepler.LP.M05.T149963611877t0000` (packed .dat bound certificate). -/
theorem lpT149963611877t0000 : LpTerminalCertifiedPinned "149963611877_t0000" :=
  ⟨Kepler.LP.M05.T149963611877t0000.pin⟩

/-- `170164237997_t0000`（easy_10#83）
M-05 pin: payload module `Kepler.LP.M05.T170164237997t0000` (packed .dat bound certificate). -/
theorem lpT170164237997t0000 : LpTerminalCertifiedPinned "170164237997_t0000" :=
  ⟨Kepler.LP.M05.T170164237997t0000.pin⟩

/-- `132871742725_t0000`（easy_10#84）
M-05 pin: payload module `Kepler.LP.M05.T132871742725t0000` (packed .dat bound certificate). -/
theorem lpT132871742725t0000 : LpTerminalCertifiedPinned "132871742725_t0000" :=
  ⟨Kepler.LP.M05.T132871742725t0000.pin⟩

/-- `198468978327_t0000`（easy_10#85）
M-05 pin: payload module `Kepler.LP.M05.T198468978327t0000` (packed .dat bound certificate). -/
theorem lpT198468978327t0000 : LpTerminalCertifiedPinned "198468978327_t0000" :=
  ⟨Kepler.LP.M05.T198468978327t0000.pin⟩

/-- `141952021079_t0000`（easy_10#86）
M-05 pin: payload module `Kepler.LP.M05.T141952021079t0000` (packed .dat bound certificate). -/
theorem lpT141952021079t0000 : LpTerminalCertifiedPinned "141952021079_t0000" :=
  ⟨Kepler.LP.M05.T141952021079t0000.pin⟩

/-- `58316499662_t0000`（easy_10#87）
M-05 pin: payload module `Kepler.LP.M05.T58316499662t0000` (packed .dat bound certificate). -/
theorem lpT58316499662t0000 : LpTerminalCertifiedPinned "58316499662_t0000" :=
  ⟨Kepler.LP.M05.T58316499662t0000.pin⟩

/-- `42826640664_t0000`（easy_10#88）
M-05 pin: payload module `Kepler.LP.M05.T42826640664t0000` (packed .dat bound certificate). -/
theorem lpT42826640664t0000 : LpTerminalCertifiedPinned "42826640664_t0000" :=
  ⟨Kepler.LP.M05.T42826640664t0000.pin⟩

/-- `229115650833_t0000`（easy_10#89）
M-05 pin: payload module `Kepler.LP.M05.T229115650833t0000` (packed .dat bound certificate). -/
theorem lpT229115650833t0000 : LpTerminalCertifiedPinned "229115650833_t0000" :=
  ⟨Kepler.LP.M05.T229115650833t0000.pin⟩

/-- `229303372480_t0000`（easy_10#90）
M-05 pin: payload module `Kepler.LP.M05.T229303372480t0000` (packed .dat bound certificate). -/
theorem lpT229303372480t0000 : LpTerminalCertifiedPinned "229303372480_t0000" :=
  ⟨Kepler.LP.M05.T229303372480t0000.pin⟩

/-- `187537437505_t0000`（easy_10#91）
M-05 pin: payload module `Kepler.LP.M05.T187537437505t0000` (packed .dat bound certificate). -/
theorem lpT187537437505t0000 : LpTerminalCertifiedPinned "187537437505_t0000" :=
  ⟨Kepler.LP.M05.T187537437505t0000.pin⟩

/-- `144197473368_t0000`（easy_10#92）
M-05 pin: payload module `Kepler.LP.M05.T144197473368t0000` (packed .dat bound certificate). -/
theorem lpT144197473368t0000 : LpTerminalCertifiedPinned "144197473368_t0000" :=
  ⟨Kepler.LP.M05.T144197473368t0000.pin⟩

/-- `99604063337_t0000`（easy_10#93）
M-05 pin: payload module `Kepler.LP.M05.T99604063337t0000` (packed .dat bound certificate). -/
theorem lpT99604063337t0000 : LpTerminalCertifiedPinned "99604063337_t0000" :=
  ⟨Kepler.LP.M05.T99604063337t0000.pin⟩

/-- `164252302428_t0000`（easy_10#94）
M-05 pin: payload module `Kepler.LP.M05.T164252302428t0000` (packed .dat bound certificate). -/
theorem lpT164252302428t0000 : LpTerminalCertifiedPinned "164252302428_t0000" :=
  ⟨Kepler.LP.M05.T164252302428t0000.pin⟩

/-- `177095939625_t0000`（easy_10#95）
M-05 pin: payload module `Kepler.LP.M05.T177095939625t0000` (packed .dat bound certificate). -/
theorem lpT177095939625t0000 : LpTerminalCertifiedPinned "177095939625_t0000" :=
  ⟨Kepler.LP.M05.T177095939625t0000.pin⟩

/-- `74878872017_t0000`（easy_10#96）
M-05 pin: payload module `Kepler.LP.M05.T74878872017t0000` (packed .dat bound certificate). -/
theorem lpT74878872017t0000 : LpTerminalCertifiedPinned "74878872017_t0000" :=
  ⟨Kepler.LP.M05.T74878872017t0000.pin⟩

/-- `181212641345_t0000`（easy_10#97）
M-05 pin: payload module `Kepler.LP.M05.T181212641345t0000` (packed .dat bound certificate). -/
theorem lpT181212641345t0000 : LpTerminalCertifiedPinned "181212641345_t0000" :=
  ⟨Kepler.LP.M05.T181212641345t0000.pin⟩

/-- `92285891651_t0000`（easy_10#98）
M-05 pin: payload module `Kepler.LP.M05.T92285891651t0000` (packed .dat bound certificate). -/
theorem lpT92285891651t0000 : LpTerminalCertifiedPinned "92285891651_t0000" :=
  ⟨Kepler.LP.M05.T92285891651t0000.pin⟩

/-- `210295690442_t0000`（easy_10#99）
M-05 pin: payload module `Kepler.LP.M05.T210295690442t0000` (packed .dat bound certificate). -/
theorem lpT210295690442t0000 : LpTerminalCertifiedPinned "210295690442_t0000" :=
  ⟨Kepler.LP.M05.T210295690442t0000.pin⟩

/-- `131246516873_t0000`（easy_10#100）
M-05 pin: payload module `Kepler.LP.M05.T131246516873t0000` (packed .dat bound certificate). -/
theorem lpT131246516873t0000 : LpTerminalCertifiedPinned "131246516873_t0000" :=
  ⟨Kepler.LP.M05.T131246516873t0000.pin⟩

/-- `111934385758_t0000`（easy_10#101）
M-05 pin: payload module `Kepler.LP.M05.T111934385758t0000` (packed .dat bound certificate). -/
theorem lpT111934385758t0000 : LpTerminalCertifiedPinned "111934385758_t0000" :=
  ⟨Kepler.LP.M05.T111934385758t0000.pin⟩

/-- `54433797446_t0000`（easy_10#102）
M-05 pin: payload module `Kepler.LP.M05.T54433797446t0000` (packed .dat bound certificate). -/
theorem lpT54433797446t0000 : LpTerminalCertifiedPinned "54433797446_t0000" :=
  ⟨Kepler.LP.M05.T54433797446t0000.pin⟩

/-- `24152712205_t0000`（easy_10#103）
M-05 pin: payload module `Kepler.LP.M05.T24152712205t0000` (packed .dat bound certificate). -/
theorem lpT24152712205t0000 : LpTerminalCertifiedPinned "24152712205_t0000" :=
  ⟨Kepler.LP.M05.T24152712205t0000.pin⟩

/-- `19108061245_t0000`（easy_10#104）
M-05 pin: payload module `Kepler.LP.M05.T19108061245t0000` (packed .dat bound certificate). -/
theorem lpT19108061245t0000 : LpTerminalCertifiedPinned "19108061245_t0000" :=
  ⟨Kepler.LP.M05.T19108061245t0000.pin⟩

/-- `190977943242_t0000`（easy_10#105）
M-05 pin: payload module `Kepler.LP.M05.T190977943242t0000` (packed .dat bound certificate). -/
theorem lpT190977943242t0000 : LpTerminalCertifiedPinned "190977943242_t0000" :=
  ⟨Kepler.LP.M05.T190977943242t0000.pin⟩

/-- `238231940654_t0000`（easy_10#106）
M-05 pin: payload module `Kepler.LP.M05.T238231940654t0000` (packed .dat bound certificate). -/
theorem lpT238231940654t0000 : LpTerminalCertifiedPinned "238231940654_t0000" :=
  ⟨Kepler.LP.M05.T238231940654t0000.pin⟩

/-- `72221685240_t0000`（easy_10#107）
M-05 pin: payload module `Kepler.LP.M05.T72221685240t0000` (packed .dat bound certificate). -/
theorem lpT72221685240t0000 : LpTerminalCertifiedPinned "72221685240_t0000" :=
  ⟨Kepler.LP.M05.T72221685240t0000.pin⟩

/-- `249230519023_t0000`（easy_10#108）
M-05 pin: payload module `Kepler.LP.M05.T249230519023t0000` (packed .dat bound certificate). -/
theorem lpT249230519023t0000 : LpTerminalCertifiedPinned "249230519023_t0000" :=
  ⟨Kepler.LP.M05.T249230519023t0000.pin⟩

/-- `185731363276_t0000`（easy_10#109）
M-05 pin: payload module `Kepler.LP.M05.T185731363276t0000` (packed .dat bound certificate). -/
theorem lpT185731363276t0000 : LpTerminalCertifiedPinned "185731363276_t0000" :=
  ⟨Kepler.LP.M05.T185731363276t0000.pin⟩

/-- `27166339819_t0000`（easy_10#110）
M-05 pin: payload module `Kepler.LP.M05.T27166339819t0000` (packed .dat bound certificate). -/
theorem lpT27166339819t0000 : LpTerminalCertifiedPinned "27166339819_t0000" :=
  ⟨Kepler.LP.M05.T27166339819t0000.pin⟩

/-- `59940243900_t0000`（easy_10#111）
M-05 pin: payload module `Kepler.LP.M05.T59940243900t0000` (packed .dat bound certificate). -/
theorem lpT59940243900t0000 : LpTerminalCertifiedPinned "59940243900_t0000" :=
  ⟨Kepler.LP.M05.T59940243900t0000.pin⟩

/-- `154515937598_t0000`（easy_10#112）
M-05 pin: payload module `Kepler.LP.M05.T154515937598t0000` (packed .dat bound certificate). -/
theorem lpT154515937598t0000 : LpTerminalCertifiedPinned "154515937598_t0000" :=
  ⟨Kepler.LP.M05.T154515937598t0000.pin⟩

/-- `103720801601_t0000`（easy_10#113）
M-05 pin: payload module `Kepler.LP.M05.T103720801601t0000` (packed .dat bound certificate). -/
theorem lpT103720801601t0000 : LpTerminalCertifiedPinned "103720801601_t0000" :=
  ⟨Kepler.LP.M05.T103720801601t0000.pin⟩

/-- `150950593633_t0000`（easy_10#114）
M-05 pin: payload module `Kepler.LP.M05.T150950593633t0000` (packed .dat bound certificate). -/
theorem lpT150950593633t0000 : LpTerminalCertifiedPinned "150950593633_t0000" :=
  ⟨Kepler.LP.M05.T150950593633t0000.pin⟩

/-- `137764481590_t0000`（easy_10#115）
M-05 pin: payload module `Kepler.LP.M05.T137764481590t0000` (packed .dat bound certificate). -/
theorem lpT137764481590t0000 : LpTerminalCertifiedPinned "137764481590_t0000" :=
  ⟨Kepler.LP.M05.T137764481590t0000.pin⟩

/-- `239770612278_t0000`（easy_10#116）
M-05 pin: payload module `Kepler.LP.M05.T239770612278t0000` (packed .dat bound certificate). -/
theorem lpT239770612278t0000 : LpTerminalCertifiedPinned "239770612278_t0000" :=
  ⟨Kepler.LP.M05.T239770612278t0000.pin⟩

/-- `132015516724_t0000`（easy_10#117）
M-05 pin: payload module `Kepler.LP.M05.T132015516724t0000` (packed .dat bound certificate). -/
theorem lpT132015516724t0000 : LpTerminalCertifiedPinned "132015516724_t0000" :=
  ⟨Kepler.LP.M05.T132015516724t0000.pin⟩

/-- `42090689535_t0000`（easy_10#118）
M-05 pin: payload module `Kepler.LP.M05.T42090689535t0000` (packed .dat bound certificate). -/
theorem lpT42090689535t0000 : LpTerminalCertifiedPinned "42090689535_t0000" :=
  ⟨Kepler.LP.M05.T42090689535t0000.pin⟩

/-- `88133289302_t0000`（easy_10#119）
M-05 pin: payload module `Kepler.LP.M05.T88133289302t0000` (packed .dat bound certificate). -/
theorem lpT88133289302t0000 : LpTerminalCertifiedPinned "88133289302_t0000" :=
  ⟨Kepler.LP.M05.T88133289302t0000.pin⟩

/-- `123170123822_t0000`（easy_10#120）
M-05 pin: payload module `Kepler.LP.M05.T123170123822t0000` (packed .dat bound certificate). -/
theorem lpT123170123822t0000 : LpTerminalCertifiedPinned "123170123822_t0000" :=
  ⟨Kepler.LP.M05.T123170123822t0000.pin⟩

/-- `121790720672_t0000`（easy_10#121）
M-05 pin: payload module `Kepler.LP.M05.T121790720672t0000` (packed .dat bound certificate). -/
theorem lpT121790720672t0000 : LpTerminalCertifiedPinned "121790720672_t0000" :=
  ⟨Kepler.LP.M05.T121790720672t0000.pin⟩

/-- `126944167937_t0000`（easy_10#122）
M-05 pin: payload module `Kepler.LP.M05.T126944167937t0000` (packed .dat bound certificate). -/
theorem lpT126944167937t0000 : LpTerminalCertifiedPinned "126944167937_t0000" :=
  ⟨Kepler.LP.M05.T126944167937t0000.pin⟩

/-- `84981192067_t0000`（easy_10#123）
M-05 pin: payload module `Kepler.LP.M05.T84981192067t0000` (packed .dat bound certificate). -/
theorem lpT84981192067t0000 : LpTerminalCertifiedPinned "84981192067_t0000" :=
  ⟨Kepler.LP.M05.T84981192067t0000.pin⟩

/-- `25184033834_t0000`（easy_10#124）
M-05 pin: payload module `Kepler.LP.M05.T25184033834t0000` (packed .dat bound certificate). -/
theorem lpT25184033834t0000 : LpTerminalCertifiedPinned "25184033834_t0000" :=
  ⟨Kepler.LP.M05.T25184033834t0000.pin⟩

/-- `1146552082_t0000`（easy_10#125）
M-05 pin: payload module `Kepler.LP.M05.T1146552082t0000` (packed .dat bound certificate). -/
theorem lpT1146552082t0000 : LpTerminalCertifiedPinned "1146552082_t0000" :=
  ⟨Kepler.LP.M05.T1146552082t0000.pin⟩

/-- `192579239054_t0000`（easy_10#126）
M-05 pin: payload module `Kepler.LP.M05.T192579239054t0000` (packed .dat bound certificate). -/
theorem lpT192579239054t0000 : LpTerminalCertifiedPinned "192579239054_t0000" :=
  ⟨Kepler.LP.M05.T192579239054t0000.pin⟩

/-- `111566670661_t0000`（easy_10#127）
M-05 pin: payload module `Kepler.LP.M05.T111566670661t0000` (packed .dat bound certificate). -/
theorem lpT111566670661t0000 : LpTerminalCertifiedPinned "111566670661_t0000" :=
  ⟨Kepler.LP.M05.T111566670661t0000.pin⟩

/-- `75205086756_t0000`（easy_10#128）
M-05 pin: payload module `Kepler.LP.M05.T75205086756t0000` (packed .dat bound certificate). -/
theorem lpT75205086756t0000 : LpTerminalCertifiedPinned "75205086756_t0000" :=
  ⟨Kepler.LP.M05.T75205086756t0000.pin⟩

/-- `204903105747_t0000`（easy_10#129）
M-05 pin: payload module `Kepler.LP.M05.T204903105747t0000` (packed .dat bound certificate). -/
theorem lpT204903105747t0000 : LpTerminalCertifiedPinned "204903105747_t0000" :=
  ⟨Kepler.LP.M05.T204903105747t0000.pin⟩

/-- `167707474428_t0000`（easy_10#130）
M-05 pin: payload module `Kepler.LP.M05.T167707474428t0000` (packed .dat bound certificate). -/
theorem lpT167707474428t0000 : LpTerminalCertifiedPinned "167707474428_t0000" :=
  ⟨Kepler.LP.M05.T167707474428t0000.pin⟩

theorem lpAllRoot01Pinned : AllLpTerminalCertifiedPinned lpRootIds01 := by
  intro id hid
  simp only [lpRootIds01, List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact lpT129415524378t0000
  rcases hid with rfl | hid
  · exact lpT32184604211t0000
  rcases hid with rfl | hid
  · exact lpT17775366096t0000
  rcases hid with rfl | hid
  · exact lpT163014868921t0000
  rcases hid with rfl | hid
  · exact lpT88272605224t0000
  rcases hid with rfl | hid
  · exact lpT228894577034t0000
  rcases hid with rfl | hid
  · exact lpT69352926824t0000
  rcases hid with rfl | hid
  · exact lpT103625876421t0000
  rcases hid with rfl | hid
  · exact lpT118493385525t0000
  rcases hid with rfl | hid
  · exact lpT126277364257t0000
  rcases hid with rfl | hid
  · exact lpT120085360274t0000
  rcases hid with rfl | hid
  · exact lpT186376946947t0000
  rcases hid with rfl | hid
  · exact lpT122631921259t0000
  rcases hid with rfl | hid
  · exact lpT206084941231t0000
  rcases hid with rfl | hid
  · exact lpT240472105316t0000
  rcases hid with rfl | hid
  · exact lpT202307239495t0000
  rcases hid with rfl | hid
  · exact lpT165988105394t0000
  rcases hid with rfl | hid
  · exact lpT134970428618t0000
  rcases hid with rfl | hid
  · exact lpT79875493663t0000
  rcases hid with rfl | hid
  · exact lpT149390149058t0000
  rcases hid with rfl | hid
  · exact lpT220123225861t0000
  rcases hid with rfl | hid
  · exact lpT79439386028t0000
  rcases hid with rfl | hid
  · exact lpT129877686184t0000
  rcases hid with rfl | hid
  · exact lpT172471833893t0000
  rcases hid with rfl | hid
  · exact lpT33668652428t0000
  rcases hid with rfl | hid
  · exact lpT42541722481t0000
  rcases hid with rfl | hid
  · exact lpT130941201907t0000
  rcases hid with rfl | hid
  · exact lpT78088903461t0000
  rcases hid with rfl | hid
  · exact lpT151566215354t0000
  rcases hid with rfl | hid
  · exact lpT129566744340t0000
  rcases hid with rfl | hid
  · exact lpT55283067058t0000
  rcases hid with rfl | hid
  · exact lpT245629714328t0000
  rcases hid with rfl | hid
  · exact lpT82537562570t0000
  rcases hid with rfl | hid
  · exact lpT232881655988t0000
  rcases hid with rfl | hid
  · exact lpT18984470828t0000
  rcases hid with rfl | hid
  · exact lpT243038496270t0000
  rcases hid with rfl | hid
  · exact lpT14050129641t0000
  rcases hid with rfl | hid
  · exact lpT77934546518t0000
  rcases hid with rfl | hid
  · exact lpT85834929653t0000
  rcases hid with rfl | hid
  · exact lpT222702986068t0000
  rcases hid with rfl | hid
  · exact lpT23098267827t0000
  rcases hid with rfl | hid
  · exact lpT215487141765t0000
  rcases hid with rfl | hid
  · exact lpT81201416368t0000
  rcases hid with rfl | hid
  · exact lpT165427706846t0000
  rcases hid with rfl | hid
  · exact lpT241841827992t0000
  rcases hid with rfl | hid
  · exact lpT180339862871t0000
  rcases hid with rfl | hid
  · exact lpT124042587714t0000
  rcases hid with rfl | hid
  · exact lpT145812826056t0000
  rcases hid with rfl | hid
  · exact lpT117671611282t0000
  rcases hid with rfl | hid
  · exact lpT26675359371t0000
  rcases hid with rfl | hid
  · exact lpT41828533851t0000
  rcases hid with rfl | hid
  · exact lpT22356104736t0000
  rcases hid with rfl | hid
  · exact lpT180055418914t0000
  rcases hid with rfl | hid
  · exact lpT212023815624t0000
  rcases hid with rfl | hid
  · exact lpT89586068784t0000
  rcases hid with rfl | hid
  · exact lpT148491025628t0000
  rcases hid with rfl | hid
  · exact lpT29773116608t0000
  rcases hid with rfl | hid
  · exact lpT22305972792t0000
  rcases hid with rfl | hid
  · exact lpT200728421982t0000
  rcases hid with rfl | hid
  · exact lpT186264771561t0000
  rcases hid with rfl | hid
  · exact lpT51558252952t0000
  rcases hid with rfl | hid
  · exact lpT30484276138t0000
  rcases hid with rfl | hid
  · exact lpT89149246885t0000
  rcases hid with rfl | hid
  · exact lpT2944832596t0000
  rcases hid with rfl | hid
  · exact lpT219955817888t0000
  rcases hid with rfl | hid
  · exact lpT220777842352t0000
  rcases hid with rfl | hid
  · exact lpT171491949597t0000
  rcases hid with rfl | hid
  · exact lpT75370969700t0000
  rcases hid with rfl | hid
  · exact lpT250459777520t0000
  rcases hid with rfl | hid
  · exact lpT27526423031t0000
  rcases hid with rfl | hid
  · exact lpT89032258215t0000
  rcases hid with rfl | hid
  · exact lpT17242494543t0000
  rcases hid with rfl | hid
  · exact lpT177831984715t0000
  rcases hid with rfl | hid
  · exact lpT70992284920t0000
  rcases hid with rfl | hid
  · exact lpT15520386742t0000
  rcases hid with rfl | hid
  · exact lpT187800289251t0000
  rcases hid with rfl | hid
  · exact lpT140510996186t0000
  rcases hid with rfl | hid
  · exact lpT83887093958t0000
  rcases hid with rfl | hid
  · exact lpT22219233800t0000
  rcases hid with rfl | hid
  · exact lpT50423079615t0000
  rcases hid with rfl | hid
  · exact lpT36648108267t0000
  rcases hid with rfl | hid
  · exact lpT72875076057t0000
  rcases hid with rfl | hid
  · exact lpT99892349579t0000
  rcases hid with rfl | hid
  · exact lpT60966234649t0000
  rcases hid with rfl | hid
  · exact lpT102614930807t0000
  rcases hid with rfl | hid
  · exact lpT1007256557t0000
  rcases hid with rfl | hid
  · exact lpT197752026053t0000
  rcases hid with rfl | hid
  · exact lpT173016422225t0000
  rcases hid with rfl | hid
  · exact lpT168896118144t0000
  rcases hid with rfl | hid
  · exact lpT161602314274t0000
  rcases hid with rfl | hid
  · exact lpT128738985055t0000
  rcases hid with rfl | hid
  · exact lpT102414115691t0000
  rcases hid with rfl | hid
  · exact lpT32265054277t0000
  rcases hid with rfl | hid
  · exact lpT122738725196t0000
  rcases hid with rfl | hid
  · exact lpT232677999054t0000
  rcases hid with rfl | hid
  · exact lpT237944984565t0000
  rcases hid with rfl | hid
  · exact lpT121482145920t0000
  rcases hid with rfl | hid
  · exact lpT25905100580t0000
  rcases hid with rfl | hid
  · exact lpT159077635409t0000
  rcases hid with rfl | hid
  · exact lpT230086812698t0000
  rcases hid with rfl | hid
  · exact lpT134761968349t0000
  rcases hid with rfl | hid
  · exact lpT93799381489t0000
  rcases hid with rfl | hid
  · exact lpT129466088092t0000
  rcases hid with rfl | hid
  · exact lpT2525968556t0000
  rcases hid with rfl | hid
  · exact lpT155823367717t0000
  rcases hid with rfl | hid
  · exact lpT113755161950t0000
  rcases hid with rfl | hid
  · exact lpT35980390973t0000
  rcases hid with rfl | hid
  · exact lpT44681749247t0000
  rcases hid with rfl | hid
  · exact lpT150252133052t0000
  rcases hid with rfl | hid
  · exact lpT49963682810t0000
  rcases hid with rfl | hid
  · exact lpT16868568308t0000
  rcases hid with rfl | hid
  · exact lpT46007347463t0000
  rcases hid with rfl | hid
  · exact lpT156301253597t0000
  rcases hid with rfl | hid
  · exact lpT178504843043t0000
  rcases hid with rfl | hid
  · exact lpT127755271039t0000
  rcases hid with rfl | hid
  · exact lpT224116252297t0000
  rcases hid with rfl | hid
  · exact lpT110999880825t0000
  rcases hid with rfl | hid
  · exact lpT55322662258t0000
  rcases hid with rfl | hid
  · exact lpT92767915838t0000
  rcases hid with rfl | hid
  · exact lpT156458513362t0000
  rcases hid with rfl | hid
  · exact lpT209704316183t0000
  rcases hid with rfl | hid
  · exact lpT240148156912t0000
  rcases hid with rfl | hid
  · exact lpT100448722256t0000
  rcases hid with rfl | hid
  · exact lpT123669598151t0000
  rcases hid with rfl | hid
  · exact lpT117315395166t0000
  rcases hid with rfl | hid
  · exact lpT243987102341t0000
  rcases hid with rfl | hid
  · exact lpT101109541856t0000
  rcases hid with rfl | hid
  · exact lpT165234796283t0000
  rcases hid with rfl | hid
  · exact lpT68473527055t0000
  rcases hid with rfl | hid
  · exact lpT225568761046t0000
  rcases hid with rfl | hid
  · exact lpT137262240773t0000
  rcases hid with rfl | hid
  · exact lpT200903139467t0000
  rcases hid with rfl | hid
  · exact lpT225080473702t0000
  rcases hid with rfl | hid
  · exact lpT187507729644t0000
  rcases hid with rfl | hid
  · exact lpT10569549713t0000
  rcases hid with rfl | hid
  · exact lpT149636271377t0000
  rcases hid with rfl | hid
  · exact lpT62994821671t0000
  rcases hid with rfl | hid
  · exact lpT127798640027t0000
  rcases hid with rfl | hid
  · exact lpT230385959845t0000
  rcases hid with rfl | hid
  · exact lpT150856753256t0000
  rcases hid with rfl | hid
  · exact lpT236350664960t0000
  rcases hid with rfl | hid
  · exact lpT252005711168t0000
  rcases hid with rfl | hid
  · exact lpT176904286304t0000
  rcases hid with rfl | hid
  · exact lpT212703745841t0000
  rcases hid with rfl | hid
  · exact lpT228271905934t0000
  rcases hid with rfl | hid
  · exact lpT217653982145t0000
  rcases hid with rfl | hid
  · exact lpT2065605646t0000
  rcases hid with rfl | hid
  · exact lpT198212396976t0000
  rcases hid with rfl | hid
  · exact lpT233614690567t0000
  rcases hid with rfl | hid
  · exact lpT192962534414t0000
  rcases hid with rfl | hid
  · exact lpT182681154506t0000
  rcases hid with rfl | hid
  · exact lpT212944674778t0000
  rcases hid with rfl | hid
  · exact lpT249367825957t0000
  rcases hid with rfl | hid
  · exact lpT29514518864t0000
  rcases hid with rfl | hid
  · exact lpT40002874339t0000
  rcases hid with rfl | hid
  · exact lpT226135617444t0000
  rcases hid with rfl | hid
  · exact lpT203379365988t0000
  rcases hid with rfl | hid
  · exact lpT18876048902t0000
  rcases hid with rfl | hid
  · exact lpT199395759768t0000
  rcases hid with rfl | hid
  · exact lpT179973837052t0000
  rcases hid with rfl | hid
  · exact lpT156476914501t0000
  rcases hid with rfl | hid
  · exact lpT145307980271t0000
  rcases hid with rfl | hid
  · exact lpT220133572240t0000
  rcases hid with rfl | hid
  · exact lpT233597819546t0000
  rcases hid with rfl | hid
  · exact lpT29898190901t0000
  rcases hid with rfl | hid
  · exact lpT202648290203t0000
  rcases hid with rfl | hid
  · exact lpT13933943855t0000
  rcases hid with rfl | hid
  · exact lpT167092882038t0000
  rcases hid with rfl | hid
  · exact lpT59954188491t0000
  rcases hid with rfl | hid
  · exact lpT207351071541t0000
  rcases hid with rfl | hid
  · exact lpT53999589275t0000
  rcases hid with rfl | hid
  · exact lpT129478149818t0000
  rcases hid with rfl | hid
  · exact lpT34852307930t0000
  rcases hid with rfl | hid
  · exact lpT212616626937t0000
  rcases hid with rfl | hid
  · exact lpT104265306577t0000
  rcases hid with rfl | hid
  · exact lpT171494800174t0000
  rcases hid with rfl | hid
  · exact lpT174285103155t0000
  rcases hid with rfl | hid
  · exact lpT218516794238t0000
  rcases hid with rfl | hid
  · exact lpT241789062936t0000
  rcases hid with rfl | hid
  · exact lpT41961010710t0000
  rcases hid with rfl | hid
  · exact lpT81116281925t0000
  rcases hid with rfl | hid
  · exact lpT130563013169t0000
  rcases hid with rfl | hid
  · exact lpT128546381300t0000
  rcases hid with rfl | hid
  · exact lpT24418178505t0000
  rcases hid with rfl | hid
  · exact lpT215556242332t0000
  rcases hid with rfl | hid
  · exact lpT122435422049t0000
  rcases hid with rfl | hid
  · exact lpT120248904495t0000
  rcases hid with rfl | hid
  · exact lpT61480696283t0000
  rcases hid with rfl | hid
  · exact lpT7897620665t0000
  rcases hid with rfl | hid
  · exact lpT21843795814t0000
  rcases hid with rfl | hid
  · exact lpT13439420724t0000
  rcases hid with rfl | hid
  · exact lpT195910557727t0000
  rcases hid with rfl | hid
  · exact lpT99242439739t0000
  rcases hid with rfl | hid
  · exact lpT83261378405t0000
  rcases hid with rfl | hid
  · exact lpT108523530541t0000
  rcases hid with rfl | hid
  · exact lpT237595323901t0000
  rcases hid with rfl | hid
  · exact lpT36895957769t0000
  rcases hid with rfl | hid
  · exact lpT66053006628t0000
  rcases hid with rfl | hid
  · exact lpT124118661947t0000
  rcases hid with rfl | hid
  · exact lpT175809979852t0000
  rcases hid with rfl | hid
  · exact lpT50872537794t0000
  rcases hid with rfl | hid
  · exact lpT149963611877t0000
  rcases hid with rfl | hid
  · exact lpT170164237997t0000
  rcases hid with rfl | hid
  · exact lpT132871742725t0000
  rcases hid with rfl | hid
  · exact lpT198468978327t0000
  rcases hid with rfl | hid
  · exact lpT141952021079t0000
  rcases hid with rfl | hid
  · exact lpT58316499662t0000
  rcases hid with rfl | hid
  · exact lpT42826640664t0000
  rcases hid with rfl | hid
  · exact lpT229115650833t0000
  rcases hid with rfl | hid
  · exact lpT229303372480t0000
  rcases hid with rfl | hid
  · exact lpT187537437505t0000
  rcases hid with rfl | hid
  · exact lpT144197473368t0000
  rcases hid with rfl | hid
  · exact lpT99604063337t0000
  rcases hid with rfl | hid
  · exact lpT164252302428t0000
  rcases hid with rfl | hid
  · exact lpT177095939625t0000
  rcases hid with rfl | hid
  · exact lpT74878872017t0000
  rcases hid with rfl | hid
  · exact lpT181212641345t0000
  rcases hid with rfl | hid
  · exact lpT92285891651t0000
  rcases hid with rfl | hid
  · exact lpT210295690442t0000
  rcases hid with rfl | hid
  · exact lpT131246516873t0000
  rcases hid with rfl | hid
  · exact lpT111934385758t0000
  rcases hid with rfl | hid
  · exact lpT54433797446t0000
  rcases hid with rfl | hid
  · exact lpT24152712205t0000
  rcases hid with rfl | hid
  · exact lpT19108061245t0000
  rcases hid with rfl | hid
  · exact lpT190977943242t0000
  rcases hid with rfl | hid
  · exact lpT238231940654t0000
  rcases hid with rfl | hid
  · exact lpT72221685240t0000
  rcases hid with rfl | hid
  · exact lpT249230519023t0000
  rcases hid with rfl | hid
  · exact lpT185731363276t0000
  rcases hid with rfl | hid
  · exact lpT27166339819t0000
  rcases hid with rfl | hid
  · exact lpT59940243900t0000
  rcases hid with rfl | hid
  · exact lpT154515937598t0000
  rcases hid with rfl | hid
  · exact lpT103720801601t0000
  rcases hid with rfl | hid
  · exact lpT150950593633t0000
  rcases hid with rfl | hid
  · exact lpT137764481590t0000
  rcases hid with rfl | hid
  · exact lpT239770612278t0000
  rcases hid with rfl | hid
  · exact lpT132015516724t0000
  rcases hid with rfl | hid
  · exact lpT42090689535t0000
  rcases hid with rfl | hid
  · exact lpT88133289302t0000
  rcases hid with rfl | hid
  · exact lpT123170123822t0000
  rcases hid with rfl | hid
  · exact lpT121790720672t0000
  rcases hid with rfl | hid
  · exact lpT126944167937t0000
  rcases hid with rfl | hid
  · exact lpT84981192067t0000
  rcases hid with rfl | hid
  · exact lpT25184033834t0000
  rcases hid with rfl | hid
  · exact lpT1146552082t0000
  rcases hid with rfl | hid
  · exact lpT192579239054t0000
  rcases hid with rfl | hid
  · exact lpT111566670661t0000
  rcases hid with rfl | hid
  · exact lpT75205086756t0000
  rcases hid with rfl | hid
  · exact lpT204903105747t0000
  rcases hid with rfl | hnil
  · exact lpT167707474428t0000
  · simp at hnil

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpAllRoot01 : AllLpTerminalCertified lpRootIds01 :=
  AllLpTerminalCertifiedPinned.toCertified lpAllRoot01Pinned

end Kepler.Text.LP
