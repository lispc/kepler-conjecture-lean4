/-
Auto-generated Iso-DAG shard S000 (p=0, wave=1, roots=45, splits=588, merges=0+9, words=1632).
-/
import Kepler.Graphs.ProdCert.Checker
import Kepler.Graphs.ArchiveData.Tri
import Kepler.Graphs.TriIsoCert.Roots

namespace Kepler.Graphs.TriIsoCert.S000
open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.ProdCert Kepler.Graphs.TriIsoCert.Roots

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

noncomputable def seeds_0 : List (Nat × PackedGraph) := []

noncomputable def steps_0 : List Nat := [
  187048, 1313, 649, 289
]

theorem valid_0 : checkRootPath 0 path_0 (unpackGraph pg_0) = true := by
  decide

theorem ok_0 : checkPackedIsoDag 0 TriData seeds_0 (unpackGraph pg_0) steps_0 = true := by
  decide

noncomputable def seeds_1 : List (Nat × PackedGraph) := []

noncomputable def steps_1 : List Nat := [
  187240, 1041, 529, 289
]

theorem valid_1 : checkRootPath 0 path_1 (unpackGraph pg_1) = true := by
  decide

theorem ok_1 : checkPackedIsoDag 0 TriData seeds_1 (unpackGraph pg_1) steps_1 = true := by
  decide

noncomputable def seeds_2 : List (Nat × PackedGraph) := []

noncomputable def steps_2 : List Nat := [
  2728, 1313, 40, 641, 2728, 2577, 1313, 641
]

theorem valid_2 : checkRootPath 0 path_2 (unpackGraph pg_2) = true := by
  decide

theorem ok_2 : checkPackedIsoDag 0 TriData seeds_2 (unpackGraph pg_2) steps_2 = true := by
  decide

noncomputable def seeds_4 : List (Nat × PackedGraph) := []

noncomputable def steps_4 : List Nat := [
  168, 12689649240082, 40, 641, 40, 13793455835154, 641, 40,
  289, 12689649240082, 168, 641, 40, 8321, 40, 8321,
  1313, 641, 289
]

theorem valid_4 : checkRootPath 0 path_4 (unpackGraph pg_4) = true := by
  decide

theorem ok_4 : checkPackedIsoDag 0 TriData seeds_4 (unpackGraph pg_4) steps_4 = true := by
  decide

noncomputable def seeds_6 : List (Nat × PackedGraph) := []

noncomputable def steps_6 : List Nat := [
  360, 321, 23400, 2065, 40, 2065, 1041, 529,
  40, 321, 187048, 2065, 1313, 40, 529, 168,
  940138562098628754, 40, 940279849342797970, 940138562098628754, 1313, 529, 321
]

theorem valid_6 : checkRootPath 0 path_6 (unpackGraph pg_6) = true := by
  decide

theorem ok_6 : checkPackedIsoDag 0 TriData seeds_6 (unpackGraph pg_6) steps_6 = true := by
  decide

noncomputable def seeds_8 : List (Nat × PackedGraph) := []

noncomputable def steps_8 : List Nat := [
  168, 13239405053970, 40, 641, 1153, 40, 641, 641,
  360, 1153, 1153, 8273, 641, 40, 17545, 17545,
  4417, 168, 641, 641, 40, 16513, 360, 16513,
  1153, 1153, 40, 1153, 1153, 168, 940138562098628754, 40,
  16513, 4417, 66697, 66697, 1153, 641, 321
]

theorem valid_8 : checkRootPath 0 path_8 (unpackGraph pg_8) = true := by
  decide

theorem ok_8 : checkPackedIsoDag 0 TriData seeds_8 (unpackGraph pg_8) steps_8 = true := by
  decide

noncomputable def seeds_10 : List (Nat × PackedGraph) := []

noncomputable def steps_10 : List Nat := [
  2920, 1041, 1384, 940138559951112210, 1041, 641
]

theorem valid_10 : checkRootPath 0 path_10 (unpackGraph pg_10) = true := by
  decide

theorem ok_10 : checkPackedIsoDag 0 TriData seeds_10 (unpackGraph pg_10) steps_10 = true := by
  decide

noncomputable def seeds_11 : List (Nat × PackedGraph) := []

noncomputable def steps_11 : List Nat := [
  168, 1313, 40, 904109762932148242, 1313, 40, 641, 1313,
  641
]

theorem valid_11 : checkRootPath 0 path_11 (unpackGraph pg_11) = true := by
  decide

theorem ok_11 : checkPackedIsoDag 0 TriData seeds_11 (unpackGraph pg_11) steps_11 = true := by
  decide

noncomputable def seeds_12 : List (Nat × PackedGraph) := []

noncomputable def steps_12 : List Nat := [
  168, 2337, 40, 8329, 40, 8329, 1313, 40,
  940279297439467538, 2337, 168, 1313, 40, 16521, 40, 16521,
  2337, 1313, 40, 641, 641, 168, 8329, 17697,
  40, 32905, 8329, 40, 4689, 32905, 32905, 2337,
  1313, 641
]

theorem valid_12 : checkRootPath 0 path_12 (unpackGraph pg_12) = true := by
  decide

theorem ok_12 : checkPackedIsoDag 0 TriData seeds_12 (unpackGraph pg_12) steps_12 = true := by
  decide

noncomputable def seeds_18 : List (Nat × PackedGraph) := []

noncomputable def steps_18 : List Nat := [
  23208, 1153, 1153, 360, 641, 2920, 13795628585234, 1153,
  40, 641, 2728, 2593, 40, 1153, 168, 5153,
  1012196708056697106, 1153, 641, 1384, 2081, 21864, 2337, 1153,
  289, 23208, 2081, 641, 360, 1153, 360, 28,
  40, 8321, 4129, 32, 2081, 40, 1153, 168,
  284, 5153, 352, 2081, 540, 16, 10273, 5153,
  32, 2081, 1153, 40, 641, 641, 168, 4641,
  40, 2593, 280802559734894009028335939522214173185653809084460823057090136132554005063899545629, 2593, 40, 1153, 1153, 168,
  9345, 40, 33409, 40, 149214471083470622025965161763221837761410555324866346741376675851555350669760682007199750, 33409, 4641, 2593,
  1153, 641, 40, 289, 289, 10920, 4129, 2337,
  40, 1313, 1313, 40, 2337, 280802559735114649231859900358293728037125977741893869447044208177739357010179129357, 2337, 1313,
  40, 641, 641, 641, 168, 1313, 4641, 40,
  259194555594040739858, 2337, 413815299163203854854794188456349045765351890027716773643925431047034433046146448359469, 2337, 1313, 641, 289
]

theorem valid_18 : checkRootPath 0 path_18 (unpackGraph pg_18) = true := by
  decide

theorem ok_18 : checkPackedIsoDag 0 TriData seeds_18 (unpackGraph pg_18) steps_18 = true := by
  decide

noncomputable def seeds_19 : List (Nat × PackedGraph) := []

noncomputable def steps_19 : List Nat := [
  10920, 2081, 1153, 40, 641, 641, 40, 1153,
  40, 3672416249776146, 1153, 641, 1384, 3954438834817042, 13239405053970, 1153,
  168, 641, 641, 40, 1153, 1153, 360, 49289,
  16513, 16513, 1153, 641, 40, 289, 3813151590647826, 1153,
  168, 641, 641, 641, 40, 1153, 1153, 1153,
  40, 2337, 32897, 32897, 32897, 1153, 641, 289
]

theorem valid_19 : checkRootPath 0 path_19 (unpackGraph pg_19) = true := by
  decide

theorem ok_19 : checkPackedIsoDag 0 TriData seeds_19 (unpackGraph pg_19) steps_19 = true := by
  decide

noncomputable def seeds_20 : List (Nat × PackedGraph) := []

noncomputable def steps_20 : List Nat := [
  360, 1153, 40, 8257, 40, 1153, 2728, 5409,
  1384, 8257, 5409, 3672418397259794, 1153
]

theorem valid_20 : checkRootPath 0 path_20 (unpackGraph pg_20) = true := by
  decide

theorem ok_20 : checkPackedIsoDag 0 TriData seeds_20 (unpackGraph pg_20) steps_20 = true := by
  decide

noncomputable def seeds_21 : List (Nat × PackedGraph) := []

noncomputable def steps_21 : List Nat := [
  360, 8257, 2689, 40, 8257, 2728, 33345, 8257,
  4641, 2689
]

theorem valid_21 : checkRootPath 0 path_21 (unpackGraph pg_21) = true := by
  decide

theorem ok_21 : checkPackedIsoDag 0 TriData seeds_21 (unpackGraph pg_21) steps_21 = true := by
  decide

noncomputable def seeds_23 : List (Nat × PackedGraph) := []

noncomputable def steps_23 : List Nat := [
  168, 1153, 360, 259230584391059736594, 40, 259158527346777589778, 40, 4193820549574099948200822810,
  2728, 33089, 5923666299259026, 4385, 5641639427639314, 1153
]

theorem valid_23 : checkRootPath 0 path_23 (unpackGraph pg_23) = true := by
  decide

theorem ok_23 : checkPackedIsoDag 0 TriData seeds_23 (unpackGraph pg_23) steps_23 = true := by
  decide

noncomputable def seeds_25 : List (Nat × PackedGraph) := []

noncomputable def steps_25 : List Nat := [
  10920, 34953, 360, 641, 1153, 2177, 2177, 1153,
  40, 641, 641, 641, 40, 1153, 1153, 360,
  2177, 2177, 16465, 1153, 641, 40, 34953, 34953,
  40, 8513, 2177, 2177, 1153, 168, 641, 641,
  641, 40, 1153, 1153, 1153, 360, 2177, 40,
  8193, 67721, 2177, 32897, 32897, 32897, 1153, 641,
  40, 34953, 34953, 8513, 1153, 168, 641, 641,
  641, 641, 40, 1153, 1153, 1153, 1153, 360,
  2177, 2177, 40, 5409, 32897, 32897, 2177, 65665,
  65665, 65665, 65665, 1153, 641, 321
]

theorem valid_25 : checkRootPath 0 path_25 (unpackGraph pg_25) = true := by
  decide

theorem ok_25 : checkPackedIsoDag 0 TriData seeds_25 (unpackGraph pg_25) steps_25 = true := by
  decide

noncomputable def seeds_27 : List (Nat × PackedGraph) := []

noncomputable def steps_27 : List Nat := [
  168, 249935154760167000082, 40, 16521, 40, 16521, 2689, 40,
  8201, 250511474809342330906, 168, 8201, 40, 32905, 1012478732780767250, 249935154760167000082,
  2689, 40, 1153, 1153, 168, 16521, 8201, 40,
  65673, 16521, 9249, 5409, 2689, 1153
]

theorem valid_27 : checkRootPath 0 path_27 (unpackGraph pg_27) = true := by
  decide

theorem ok_27 : checkPackedIsoDag 0 TriData seeds_27 (unpackGraph pg_27) steps_27 = true := by
  decide

noncomputable def seeds_28 : List (Nat × PackedGraph) := []

noncomputable def steps_28 : List Nat := [
  23208, 8457, 4233, 4233, 4233, 4233, 40, 904109765088053266,
  2177, 2177, 40, 28, 976308644214245394, 360, 4233, 1089,
  40, 2689, 16961, 3813153738131474, 40, 1089, 1089, 168,
  249971184109080873106, 40, 32905, 4233, 40, 16393, 168, 268454097713002743826,
  9249, 4233, 2689, 1089, 32, 3531126858156050, 40, 3813703493978130,
  3530577102342162, 3531678769874962, 32594823996948612621370718140527308281383187067627961982782023639519527436301, 3530577102342162, 40, 56011395090, 2728, 32905,
  8457, 4233, 3531676613937170, 40, 1012336893633333266, 265, 168, 3671314590664722,
  40, 577, 4233, 577, 13795620685842, 40, 32905, 40,
  28, 17489, 8201, 8201, 32, 8201, 360, 4233,
  32905, 4233, 4233, 40, 39010879199836139011009422569388392589904030659111480627668122964786544103547080802317, 32905, 32905, 32905,
  40, 1012618916209920018, 1012478180877469714, 1384, 4233, 40, 32905, 40,
  21014086030124728692005377266311356800725226474455471150376323651271203991544343400255756697622, 65673, 9505, 4233, 1089, 168, 1012619470269122578, 940138562107017234,
  40, 32905, 360, 86588436595068795026441588877117661188793966895099205875804895055107787355377294568580522180638, 16393, 16393, 4233, 40,
  32777, 4233, 168, 32777, 40, 65673, 32905, 40,
  2177, 2177, 2177, 168, 32777, 18977, 4233, 40,
  1089, 1089, 1089, 168, 32777, 17489, 9505, 40,
  131209, 32777, 17489, 4233, 40, 577, 577, 577,
  577, 28, 16, 16961, 8737, 40, 2689, 4233,
  40, 65673, 2689, 2689, 360, 4233, 32905, 4233,
  65673, 65673, 65673, 2689, 40, 32905, 16961, 8737,
  40, 133761, 168, 32905, 2689, 2689, 40, 131209,
  32905, 16961, 4233, 32, 577, 40, 265, 265,
  265, 265, 168, 1012627164703590426, 8457, 1012336893633333266, 904109765088053266, 280806268477632879978024991853200770601863203833023026022013750699604684435421659149,
  3530577102342162, 265
]

theorem valid_28 : checkRootPath 0 path_28 (unpackGraph pg_28) = true := by
  decide

theorem ok_28 : checkPackedIsoDag 0 TriData seeds_28 (unpackGraph pg_28) steps_28 = true := by
  decide

noncomputable def seeds_30 : List (Nat × PackedGraph) := []

noncomputable def steps_30 : List Nat := [
  168, 33873, 33873, 33873, 40, 577, 321, 321,
  40, 321, 321, 321, 321, 321, 168, 577,
  577, 577, 577, 40, 65601, 33873, 33873, 33873,
  1089, 40, 1089, 1089, 1089, 1089, 33873, 577,
  321
]

theorem valid_30 : checkRootPath 0 path_30 (unpackGraph pg_30) = true := by
  decide

theorem ok_30 : checkPackedIsoDag 0 TriData seeds_30 (unpackGraph pg_30) steps_30 = true := by
  decide

noncomputable def seeds_37 : List (Nat × PackedGraph) := []

noncomputable def steps_37 : List Nat := [
  10920, 4113, 40, 20497, 168, 16401, 2081, 40,
  4177, 1033, 1033, 1033, 40, 4177, 521, 521,
  40, 137, 265, 4177, 40, 81, 8273, 4177,
  4177, 4177, 4177, 168, 137, 137, 137, 137,
  137, 40, 32777, 1012620020024903698, 1012478180869048338, 1012337443380693010, 1012620054518861850, 265,
  40, 265, 265, 265, 265, 265, 168, 16401,
  66697, 66697, 66697, 521, 40, 32777, 521, 521,
  521, 521, 4659870925479295099670667306, 265, 137, 81
]

theorem valid_37 : checkRootPath 0 path_37 (unpackGraph pg_37) = true := by
  decide

theorem ok_37 : checkPackedIsoDag 0 TriData seeds_37 (unpackGraph pg_37) steps_37 = true := by
  decide

noncomputable def seeds_40 : List (Nat × PackedGraph) := []

noncomputable def steps_40 : List Nat := [
  23265106600, 16705, 976450483370100754, 3672970309011602
]

theorem valid_40 : checkRootPath 0 path_40 (unpackGraph pg_40) = true := by
  decide

theorem ok_40 : checkPackedIsoDag 0 TriData seeds_40 (unpackGraph pg_40) steps_40 = true := by
  decide

noncomputable def seeds_41 : List (Nat × PackedGraph) := []

noncomputable def steps_41 : List Nat := [
  45439656, 4225, 1041, 14341072619538
]

theorem valid_41 : checkRootPath 0 path_41 (unpackGraph pg_41) = true := by
  decide

theorem ok_41 : checkPackedIsoDag 0 TriData seeds_41 (unpackGraph pg_41) steps_41 = true := by
  decide

noncomputable def seeds_43 : List (Nat × PackedGraph) := []

noncomputable def steps_43 : List Nat := [
  5593768, 45257099282, 360, 11587981707282, 145, 145, 40, 3530025190590482,
  11587981707282, 43109615634
]

theorem valid_43 : checkRootPath 0 path_43 (unpackGraph pg_43) = true := by
  decide

theorem ok_43 : checkPackedIsoDag 0 TriData seeds_43 (unpackGraph pg_43) steps_43 = true := by
  decide

noncomputable def seeds_44 : List (Nat × PackedGraph) := []

noncomputable def steps_44 : List Nat := [
  2728, 1345, 21864, 1345, 1384, 1345, 641, 1345,
  1153
]

theorem valid_44 : checkRootPath 0 path_44 (unpackGraph pg_44) = true := by
  decide

theorem ok_44 : checkPackedIsoDag 0 TriData seeds_44 (unpackGraph pg_44) steps_44 = true := by
  decide

noncomputable def seeds_45 : List (Nat × PackedGraph) := []

noncomputable def steps_45 : List Nat := [
  168, 2305, 40, 1345, 40, 2305, 1345, 1384,
  4161, 2305, 168, 1345, 40, 2305, 40, 16705,
  2305, 1345, 40, 577, 577, 168, 1345, 1345,
  40, 2305, 2305, 40, 4673, 33089, 33089, 2305,
  1345, 577
]

theorem valid_45 : checkRootPath 0 path_45 (unpackGraph pg_45) = true := by
  decide

theorem ok_45 : checkPackedIsoDag 0 TriData seeds_45 (unpackGraph pg_45) steps_45 = true := by
  decide

noncomputable def seeds_46 : List (Nat × PackedGraph) := []

noncomputable def steps_46 : List Nat := [
  187240, 32769, 10241, 1384, 16513, 10241, 4161, 1384,
  10241, 68129
]

theorem valid_46 : checkRootPath 0 path_46 (unpackGraph pg_46) = true := by
  decide

theorem ok_46 : checkPackedIsoDag 0 TriData seeds_46 (unpackGraph pg_46) steps_46 = true := by
  decide

noncomputable def seeds_48 : List (Nat × PackedGraph) := []

noncomputable def steps_48 : List Nat := [
  187048, 641, 4417, 4417, 4417, 2305, 40, 1345,
  1345, 40, 2305, 40, 16513, 2305, 1345, 1384,
  8257, 40, 641, 4417, 641, 2305, 168, 1345,
  1345, 40, 2305, 2305, 360, 83568767734552548522730671703933120359975282168408703979302407511414642648350581236695158, 5441, 33089,
  33089, 2305, 1345, 40, 641, 641, 641, 168,
  34113, 34113, 34113, 40, 2305, 2305, 2305, 360,
  66353842543450256935186, 40, 91801082216644083357725525750486018648172623376229853689507374575658861579378899656841351921750, 10785, 5441, 416027909017725079578, 1048365690652297234, 1084958539292215314,
  2305, 1345, 641
]

theorem valid_48 : checkRootPath 0 path_48 (unpackGraph pg_48) = true := by
  decide

theorem ok_48 : checkPackedIsoDag 0 TriData seeds_48 (unpackGraph pg_48) steps_48 = true := by
  decide

noncomputable def seeds_49 : List (Nat × PackedGraph) := []

noncomputable def steps_49 : List Nat := [
  360, 641, 641, 40, 1153, 40, 33417, 1153,
  641, 168, 33417, 40, 1153, 641, 40, 641,
  641, 641, 168, 1153, 1153, 40, 32897, 6825052475167569798069522474,
  360, 8193, 66185, 32897, 32897, 66185, 1153, 641
]

theorem valid_49 : checkRootPath 0 path_49 (unpackGraph pg_49) = true := by
  decide

theorem ok_49 : checkPackedIsoDag 0 TriData seeds_49 (unpackGraph pg_49) steps_49 = true := by
  decide

noncomputable def seeds_50 : List (Nat × PackedGraph) := []

noncomputable def steps_50 : List Nat := [
  2728, 32897, 66185, 40, 641, 4417, 641, 2305,
  641, 40, 641, 641, 641, 641, 168, 1153,
  1153, 1153, 40, 65665, 2305, 2305, 360, 5441,
  32897, 32897, 65665, 65665, 65665, 131721, 1153, 641
]

theorem valid_50 : checkRootPath 0 path_50 (unpackGraph pg_50) = true := by
  decide

theorem ok_50 : checkPackedIsoDag 0 TriData seeds_50 (unpackGraph pg_50) steps_50 = true := by
  decide

noncomputable def seeds_51 : List (Nat × PackedGraph) := []

noncomputable def steps_51 : List Nat := [
  360, 139253484820371820045556792382983223440237296005613131654555146112191110819237596363227174, 5121, 40, 2123408312324609533360562001518108057436067510765898397400236339180830666247101904060454, 9217, 40, 5121,
  2728, 137802494019109321056397305465277227091201689631436835550835836355759486308388495103015075709030, 360, 131073, 9217, 5121
]

theorem valid_51 : checkRootPath 0 path_51 (unpackGraph pg_51) = true := by
  decide

theorem ok_51 : checkPackedIsoDag 0 TriData seeds_51 (unpackGraph pg_51) steps_51 = true := by
  decide

noncomputable def seeds_52 : List (Nat × PackedGraph) := []

noncomputable def steps_52 : List Nat := [
  23208, 1182565096134058273937700494820377826828004706838887694817408875832331208863410465890022981686, 18433, 5121, 40, 9217, 40, 4242197115056836950210231000928358641486459644977907660769876036936847325050104697701381177446,
  360, 131073, 9217, 40, 5121, 5121, 168, 9217,
  40, 3814259725928722, 40, 74785
]

theorem valid_52 : checkRootPath 0 path_52 (unpackGraph pg_52) = true := by
  decide

theorem ok_52 : checkPackedIsoDag 0 TriData seeds_52 (unpackGraph pg_52) steps_52 = true := by
  decide

noncomputable def seeds_53 : List (Nat × PackedGraph) := []

noncomputable def steps_53 : List Nat := [
  168, 940139114018736402, 40, 5377, 40, 11085860914110745245373967223532509677337288030161947971678665160257433220672554160619558, 1012478183033341970, 5377,
  40, 2305, 2305, 168, 18433, 40, 66817, 40,
  78364860564310423672444318062246276735017771967101322574400468795149553445767730757622591651870, 18433, 10785, 5377, 2305
]

theorem valid_53 : checkRootPath 0 path_53 (unpackGraph pg_53) = true := by
  decide

theorem ok_53 : checkPackedIsoDag 0 TriData seeds_53 (unpackGraph pg_53) steps_53 = true := by
  decide

noncomputable def seeds_54 : List (Nat × PackedGraph) := []

noncomputable def steps_54 : List Nat := [
  2728, 35073, 17409, 40, 5377, 2305, 40, 5377,
  5377, 40, 28, 3272637630036609794328889740729007727663838816436897114484728348787379156156698697411441721446, 9217, 32, 50109091771820944484729503944229281703211590987684691343793788830677790315866825550348541755405, 40,
  9217, 2728, 132353, 5377, 40, 2305, 2305, 2305,
  168, 5377, 5377, 40, 132353, 35073, 360, 35073,
  132353
]

theorem valid_54 : checkRootPath 0 path_54 (unpackGraph pg_54) = true := by
  decide

theorem ok_54 : checkPackedIsoDag 0 TriData seeds_54 (unpackGraph pg_54) steps_54 = true := by
  decide

noncomputable def seeds_56 : List (Nat × PackedGraph) := []

noncomputable def steps_56 : List Nat := [
  2728, 67841, 40, 2305, 17409, 259194556145952459026, 40, 5377,
  5377, 5377, 40, 28, 8705, 40, 32769, 32,
  1084535777071302674, 53449784972141300082996232966107078724331200982887420530118360690452484022913156896722975802261517
]

theorem valid_56 : checkRootPath 0 path_56 (unpackGraph pg_56) = true := by
  decide

theorem ok_56 : checkPackedIsoDag 0 TriData seeds_56 (unpackGraph pg_56) steps_56 = true := by
  decide

noncomputable def seeds_59 : List (Nat × PackedGraph) := []

noncomputable def steps_59 : List Nat := [
  10920, 135433, 40, 8449, 168, 135433, 8449, 4353,
  2305, 40, 1281, 1281, 1281, 1281, 9537, 1281,
  40, 135433, 135433, 135433, 4353, 2305, 168, 1281,
  1281, 1281, 1281, 9537
]

theorem valid_59 : checkRootPath 0 path_59 (unpackGraph pg_59) = true := by
  decide

theorem ok_59 : checkPackedIsoDag 0 TriData seeds_59 (unpackGraph pg_59) steps_59 = true := by
  decide

noncomputable def seeds_60 : List (Nat × PackedGraph) := []

noncomputable def steps_60 : List Nat := [
  360, 3672416258197778, 40, 4225, 40, 3672416258197778, 23208, 4225,
  2305, 1345, 40, 577, 2728, 33089, 4225, 10785,
  1345, 577
]

theorem valid_60 : checkRootPath 0 path_60 (unpackGraph pg_60) = true := by
  decide

theorem ok_60 : checkPackedIsoDag 0 TriData seeds_60 (unpackGraph pg_60) steps_60 = true := by
  decide

noncomputable def seeds_62 : List (Nat × PackedGraph) := []

noncomputable def steps_62 : List Nat := [
  360, 976449935770224914, 360, 976449935770224914, 360, 33089, 10497, 1345,
  16961
]

theorem valid_62 : checkRootPath 0 path_62 (unpackGraph pg_62) = true := by
  decide

theorem ok_62 : checkPackedIsoDag 0 TriData seeds_62 (unpackGraph pg_62) steps_62 = true := by
  decide

noncomputable def seeds_67 : List (Nat × PackedGraph) := []

noncomputable def steps_67 : List Nat := [
  168, 2305, 649, 40, 649, 2305, 168, 5377,
  2369, 1345, 649
]

theorem valid_67 : checkRootPath 0 path_67 (unpackGraph pg_67) = true := by
  decide

theorem ok_67 : checkPackedIsoDag 0 TriData seeds_67 (unpackGraph pg_67) steps_67 = true := by
  decide

noncomputable def seeds_68 : List (Nat × PackedGraph) := []

noncomputable def steps_68 : List Nat := [
  2728, 32905, 8457, 4353, 360, 32905, 2369, 5377,
  2369, 649, 649, 40, 649, 649, 4353, 649,
  168, 1345, 1345, 4353, 40, 65673, 40, 32905,
  16393, 360, 8457, 65673, 65673, 8457, 40, 4353,
  4353, 65673, 4353, 40, 32905, 2369, 2369, 168,
  4353, 4353, 40, 65673, 32905, 73993, 1345, 649
]

theorem valid_68 : checkRootPath 0 path_68 (unpackGraph pg_68) = true := by
  decide

theorem ok_68 : checkPackedIsoDag 0 TriData seeds_68 (unpackGraph pg_68) steps_68 = true := by
  decide

noncomputable def seeds_69 : List (Nat × PackedGraph) := []

noncomputable def steps_69 : List Nat := [
  2728, 65673, 16649, 8457, 40, 649, 4225, 4225,
  360, 65673, 360, 2177, 16649, 2177, 65673, 8457,
  40, 5249, 65673, 65673, 65673, 40, 2177, 2177,
  2177, 168, 70785, 70785, 40, 65673, 8457, 28,
  65673, 131209, 32, 649, 649, 40, 649, 649,
  649, 649, 649, 2728, 65673, 40, 131209, 40,
  65673, 8457, 4095180635506706, 40, 131209, 40, 65673, 360,
  42905557145210295838725311002650100969417403937094128984797533443900356406417418723162559907627021, 16649, 8457, 360, 4225, 4225, 65673, 131209,
  131209, 131209
]

theorem valid_69 : checkRootPath 0 path_69 (unpackGraph pg_69) = true := by
  decide

theorem ok_69 : checkPackedIsoDag 0 TriData seeds_69 (unpackGraph pg_69) steps_69 = true := by
  decide

noncomputable def seeds_70 : List (Nat × PackedGraph) := []

noncomputable def steps_70 : List Nat := [
  2728, 16905, 8329, 40, 521, 4225, 521, 40,
  3671866493995026, 521, 40, 1012478180877502482, 1345, 14347532371986, 360, 2369,
  16649, 16649, 33033, 259194555042129020946, 33033, 1345, 40, 521,
  521, 521, 521, 168, 16905, 34113, 940288647725942810, 40,
  65673, 16905, 360, 8329, 65673, 8329, 8329, 2625,
  40, 2625, 16905, 2625, 168, 34113, 16905, 40,
  65673, 35137, 8329, 3671866493995026, 521
]

theorem valid_70 : checkRootPath 0 path_70 (unpackGraph pg_70) = true := by
  decide

theorem ok_70 : checkPackedIsoDag 0 TriData seeds_70 (unpackGraph pg_70) steps_70 = true := by
  decide

noncomputable def seeds_71 : List (Nat × PackedGraph) := []

noncomputable def steps_71 : List Nat := [
  2728, 131209, 16649, 40, 649, 649, 8329, 40,
  649, 4225, 40, 34113, 649
]

theorem valid_71 : checkRootPath 0 path_71 (unpackGraph pg_71) = true := by
  decide

theorem ok_71 : checkPackedIsoDag 0 TriData seeds_71 (unpackGraph pg_71) steps_71 = true := by
  decide

noncomputable def seeds_80 : List (Nat × PackedGraph) := []

noncomputable def steps_80 : List Nat := [
  10920, 8209, 40, 41105, 168, 32913, 1384, 41105,
  40, 32913, 41105, 40, 2057, 2057, 40, 41105,
  32913, 32913, 2057, 40, 8273, 265, 1033, 1033,
  40, 8273, 521, 521, 265, 8273, 40, 81,
  16465, 8273, 8273, 8273, 8273, 265, 2728, 65545,
  16465, 1048647715376367634, 260347335843742517282, 259770875056944613402, 976166807214262290, 976026069725906962, 137, 40,
  137, 137, 137, 137, 137, 137, 137, 168,
  265, 265, 265, 265, 265, 265, 939997272706942994, 81
]

theorem valid_80 : checkRootPath 0 path_80 (unpackGraph pg_80) = true := by
  decide

theorem ok_80 : checkPackedIsoDag 0 TriData seeds_80 (unpackGraph pg_80) steps_80 = true := by
  decide

noncomputable def seeds_83 : List (Nat × PackedGraph) := []

noncomputable def steps_83 : List Nat := [
  2728, 81, 40, 3814255397243026, 81, 40, 273, 2728,
  8209, 33105, 33105, 273
]

theorem valid_83 : checkRootPath 0 path_83 (unpackGraph pg_83) = true := by
  decide

theorem ok_83 : checkPackedIsoDag 0 TriData seeds_83 (unpackGraph pg_83) steps_83 = true := by
  decide

noncomputable def seeds_84 : List (Nat × PackedGraph) := []

noncomputable def steps_84 : List Nat := [
  89565864, 4237573816354834, 8209, 40, 4129, 168, 4096834180548626, 4129,
  40, 2057, 2057, 1384, 5153, 168, 32913, 3954440982300690,
  2057, 360, 2697, 521, 521, 1033, 1033, 1033,
  521, 168, 265, 360, 137, 137, 137, 137,
  137, 360, 265, 265, 265, 40, 521, 521,
  2697, 521, 265, 3813703493945362, 16465, 2697, 265, 16465,
  137, 168, 15449174116370, 40, 4129, 15447026632722, 15447026632722, 40,
  137, 137, 2057, 137, 40, 137, 1033, 137,
  521, 137, 40, 137, 137, 137, 137, 137,
  137, 2728, 65545, 131721, 40, 65545, 360, 265,
  265, 265, 8273, 265, 65545, 131721, 40, 265,
  265, 4129, 265, 40, 265, 2057, 265, 2697,
  265, 40, 265, 265, 265, 265, 265, 265,
  168, 521, 521, 521, 521, 521, 2697, 137,
  1384, 16550816417810, 2728, 65545, 1384, 16548668934162, 168, 36897,
  40, 65545, 8273, 40, 36897, 168, 16465, 4129,
  40, 8273, 521, 2057, 2057, 2057, 40, 8273,
  1033, 1033, 1033, 521, 168, 265, 2728, 65545,
  21864, 65545, 360, 137, 137, 137, 137, 40977,
  137, 65545, 40, 4096836336388114, 2728, 131081, 40, 65545,
  36897, 1384, 36897, 65545, 65545, 4129, 40, 137,
  137, 2057, 137, 40, 137, 1033, 137, 521,
  137, 40, 137, 137, 137, 137, 137, 137,
  137, 2728, 65545, 40, 131081, 40, 65545, 40,
  131081, 3954990738081810, 2920, 265, 265, 265, 41105, 131081,
  40, 265, 265, 4129, 40, 265, 2057, 2697,
  265, 40, 81, 16465, 8273, 8273, 8273, 521,
  8273, 174760, 131081, 2728, 131081, 8273, 360, 65545,
  131081, 40, 137, 137, 137, 66185, 40, 137,
  137, 2057, 40, 137, 1033, 521, 137
]

theorem valid_84 : checkRootPath 0 path_84 (unpackGraph pg_84) = true := by
  decide

theorem ok_84 : checkPackedIsoDag 0 TriData seeds_84 (unpackGraph pg_84) steps_84 = true := by
  decide

noncomputable def seeds_85 : List (Nat × PackedGraph) := []

noncomputable def steps_85 : List Nat := [
  10920, 16401, 40, 8225, 168, 65681, 8225, 40,
  4105, 4105, 40, 82065, 65681, 65681, 4105, 40,
  16465, 521, 2057, 2057, 2057, 40, 16465, 1033,
  1033, 1033, 521, 168, 265, 337, 40, 81,
  32849, 16465, 16465, 16465, 16465, 521, 16465, 2728,
  131081, 33105, 16721, 16721, 33105, 33105, 521, 137
]

theorem valid_85 : checkRootPath 0 path_85 (unpackGraph pg_85) = true := by
  decide

theorem ok_85 : checkPackedIsoDag 0 TriData seeds_85 (unpackGraph pg_85) steps_85 = true := by
  decide

end Kepler.Graphs.TriIsoCert.S000
