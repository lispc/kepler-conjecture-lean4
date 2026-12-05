/-
Kepler.Text.QitnpeaTermFleet.FleetR_06 — lane `qitnpea-packed-terminal-w1` (2026-12-03);
compact re-emission by lane `qitnpea-fleet-compact-w1` (2026-12-05).

Re-emitted tag-10 g4 leaves with the **shared prelude** (`QitnpeaTermKit` /
`QitnpeaTermSound`), so that all fleet modules can be imported together.
Leaf data is verbatim from the landed tag-10 fleet; per leaf the packed
terminal `pCheckTermH W Cert (57/5000) = true` (one kernel decision) and the
leaf's local bank form are recorded.  The 413-line node table is shared and
each leaf emits only its 7 tag-6 constant nodes; `Shape/Vocab/NodesPos/
Hlo..Hwhi/Term` live in the shared builder (`g4Shape` / `mkCtxOf` / `g4LeafBank`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorCert.QitnpeaG4Common

namespace Kepler.Text.QitnpeaTermFleet

open Kepler.Text
open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.NLI6.T11Pilot
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)
open Kepler.Text.TaylorCert.Packed
open Kepler.Text.TaylorCert.S1Trace
open Kepler.Text.QitnpeaAlign
open Kepler.Text.TaylorCert.QitnpeaTerm
open Kepler.Text.QitnpeaRad2 (mkCtxOf)

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000


/-! ## R0096 -/
def R0096Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def R0096Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def R0096Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def R0096Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def R0096C0 : G4C := ⟨⟨(20016533620029 : Int), 999999999999⟩, ⟨(2001653362003 : Int), 99999999999⟩, ⟨(18564655531213 : Int), 999999999999⟩, ⟨(21369997691411 : Int), 999999999999⟩⟩
def R0096C1 : G4C := ⟨⟨(502480047597 : Int), 4999999999⟩, ⟨(100496009519401 : Int), 999999999999⟩, ⟨(90874965906099 : Int), 999999999999⟩, ⟨(109273219181153 : Int), 999999999999⟩⟩
def R0096C2 : G4C := ⟨⟨(23785746983349 : Int), 249999999999⟩, ⟨(95142987933397 : Int), 999999999999⟩, ⟨(43380520699159 : Int), 499999999999⟩, ⟨(6427752936871 : Int), 62499999999⟩⟩
def R0096C3 : G4C := ⟨⟨(502480047597 : Int), 4999999999⟩, ⟨(100496009519401 : Int), 999999999999⟩, ⟨(22706281110611 : Int), 249999999999⟩, ⟨(109314649652557 : Int), 999999999999⟩⟩
def R0096C4 : G4C := ⟨⟨(45831857029781 : Int), 499999999999⟩, ⟨(91663714059563 : Int), 999999999999⟩, ⟨(16405238583181 : Int), 199999999999⟩, ⟨(2509504013011 : Int), 24999999999⟩⟩
def R0096C5 : G4C := ⟨⟨(45831857029781 : Int), 499999999999⟩, ⟨(91663714059563 : Int), 999999999999⟩, ⟨(8203945840589 : Int), 99999999999⟩, ⟨(100369319091317 : Int), 999999999999⟩⟩
def R0096C6 : G4C := ⟨⟨(107897395050263 : Int), 999999999999⟩, ⟨(13487174381283 : Int), 124999999999⟩, ⟨(97861982869031 : Int), 999999999999⟩, ⟨(117075736283001 : Int), 999999999999⟩⟩

def R0096Cert : NLICert6 :=
  mkG4Cert R0096Lo R0096Hi R0096Cq R0096Wq R0096C0 R0096C1 R0096C2 R0096C3 R0096C4 R0096C5 R0096C6

noncomputable def R0096Ctx : NLCtx R0096Cert := mkCtxOf R0096Cert (by decide +kernel)

theorem R0096TermBank {x : Fin 6 → ℝ} (hx : x ∈ R0096Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  g4LeafBank R0096Lo R0096Hi R0096Cq R0096Wq R0096C0 R0096C1 R0096C2 R0096C3 R0096C4 R0096C5 R0096C6 R0096Ctx (by decide +kernel) (by decide +kernel) x hx hs

/-! ## R0097 -/
def R0097Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def R0097Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def R0097Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def R0097Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def R0097C0 : G4C := ⟨⟨(10158499313141 : Int), 499999999999⟩, ⟨(20316998626283 : Int), 999999999999⟩, ⟨(18849581000313 : Int), 999999999999⟩, ⟨(10842672208379 : Int), 499999999999⟩⟩
def R0097C1 : G4C := ⟨⟨(51002269576523 : Int), 499999999999⟩, ⟨(102004539153047 : Int), 999999999999⟩, ⟨(2883767944499 : Int), 31249999999⟩, ⟨(11087897743281 : Int), 99999999999⟩⟩
def R0097C2 : G4C := ⟨⟨(98925498011233 : Int), 999999999999⟩, ⟨(49462749005617 : Int), 499999999999⟩, ⟨(90282112648141 : Int), 999999999999⟩, ⟨(53436056294719 : Int), 499999999999⟩⟩
def R0097C3 : G4C := ⟨⟨(51002269576523 : Int), 499999999999⟩, ⟨(102004539153047 : Int), 999999999999⟩, ⟨(46110661616223 : Int), 499999999999⟩, ⟨(5546413155569 : Int), 49999999999⟩⟩
def R0097C4 : G4C := ⟨⟨(93039663509199 : Int), 999999999999⟩, ⟨(232599158773 : Int), 2499999999⟩, ⟨(16658666749251 : Int), 199999999999⟩, ⟨(101857638521837 : Int), 999999999999⟩⟩
def R0097C5 : G4C := ⟨⟨(93039663509199 : Int), 999999999999⟩, ⟨(232599158773 : Int), 2499999999⟩, ⟨(1301576765063 : Int), 15624999999⟩, ⟨(50925720100871 : Int), 499999999999⟩⟩
def R0097C6 : G4C := ⟨⟨(13689628213287 : Int), 124999999999⟩, ⟨(109517025706297 : Int), 999999999999⟩, ⟨(49687112050499 : Int), 499999999999⟩, ⟨(118796975649347 : Int), 999999999999⟩⟩

def R0097Cert : NLICert6 :=
  mkG4Cert R0097Lo R0097Hi R0097Cq R0097Wq R0097C0 R0097C1 R0097C2 R0097C3 R0097C4 R0097C5 R0097C6

noncomputable def R0097Ctx : NLCtx R0097Cert := mkCtxOf R0097Cert (by decide +kernel)

theorem R0097TermBank {x : Fin 6 → ℝ} (hx : x ∈ R0097Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  g4LeafBank R0097Lo R0097Hi R0097Cq R0097Wq R0097C0 R0097C1 R0097C2 R0097C3 R0097C4 R0097C5 R0097C6 R0097Ctx (by decide +kernel) (by decide +kernel) x hx hs

/-! ## R0098 -/
def R0098Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def R0098Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def R0098Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def R0098Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def R0098C0 : G4C := ⟨⟨(10006225767519 : Int), 499999999999⟩, ⟨(20012451535039 : Int), 999999999999⟩, ⟨(18581543172109 : Int), 999999999999⟩, ⟨(21347662312947 : Int), 999999999999⟩⟩
def R0098C1 : G4C := ⟨⟨(100475514799393 : Int), 999999999999⟩, ⟨(50237757399697 : Int), 499999999999⟩, ⟨(90967059334023 : Int), 999999999999⟩, ⟨(6822427475489 : Int), 62499999999⟩⟩
def R0098C2 : G4C := ⟨⟨(90485499117617 : Int), 999999999999⟩, ⟨(45242749558809 : Int), 499999999999⟩, ⟨(82535766540719 : Int), 999999999999⟩, ⟨(97791095416017 : Int), 999999999999⟩⟩
def R0098C3 : G4C := ⟨⟨(100475514799393 : Int), 999999999999⟩, ⟨(50237757399697 : Int), 499999999999⟩, ⟨(45458546581547 : Int), 499999999999⟩, ⟨(426564294281 : Int), 3906249999⟩⟩
def R0098C4 : G4C := ⟨⟨(48141553163659 : Int), 499999999999⟩, ⟨(96283106327319 : Int), 999999999999⟩, ⟨(86433914977031 : Int), 999999999999⟩, ⟨(4208572483837 : Int), 39999999999⟩⟩
def R0098C5 : G4C := ⟨⟨(91645020559557 : Int), 999999999999⟩, ⟨(45822510279779 : Int), 499999999999⟩, ⟨(41063345149197 : Int), 499999999999⟩, ⟨(100263783727501 : Int), 999999999999⟩⟩
def R0098C6 : G4C := ⟨⟨(53937695461907 : Int), 499999999999⟩, ⟨(21575078184763 : Int), 199999999999⟩, ⟨(48979952982627 : Int), 499999999999⟩, ⟨(14619153081879 : Int), 124999999999⟩⟩

def R0098Cert : NLICert6 :=
  mkG4Cert R0098Lo R0098Hi R0098Cq R0098Wq R0098C0 R0098C1 R0098C2 R0098C3 R0098C4 R0098C5 R0098C6

noncomputable def R0098Ctx : NLCtx R0098Cert := mkCtxOf R0098Cert (by decide +kernel)

theorem R0098TermBank {x : Fin 6 → ℝ} (hx : x ∈ R0098Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  g4LeafBank R0098Lo R0098Hi R0098Cq R0098Wq R0098C0 R0098C1 R0098C2 R0098C3 R0098C4 R0098C5 R0098C6 R0098Ctx (by decide +kernel) (by decide +kernel) x hx hs

/-! ## R0099 -/
def R0099Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def R0099Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def R0099Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def R0099Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def R0099C0 : G4C := ⟨⟨(1017430292227 : Int), 49999999999⟩, ⟨(20348605844541 : Int), 999999999999⟩, ⟨(756073826401 : Int), 39999999999⟩, ⟨(2169911865209 : Int), 99999999999⟩⟩
def R0099C1 : G4C := ⟨⟨(10216322793339 : Int), 99999999999⟩, ⟨(102163227933391 : Int), 999999999999⟩, ⟨(2313677920337 : Int), 24999999999⟩, ⟨(22189800767967 : Int), 199999999999⟩⟩
def R0099C2 : G4C := ⟨⟨(94363403827119 : Int), 999999999999⟩, ⟨(1179542547839 : Int), 12499999999⟩, ⟨(86154750068909 : Int), 999999999999⟩, ⟨(25478254213451 : Int), 249999999999⟩⟩
def R0099C3 : G4C := ⟨⟨(10216322793339 : Int), 99999999999⟩, ⟨(102163227933391 : Int), 999999999999⟩, ⟨(92487370838129 : Int), 999999999999⟩, ⟨(110998813142259 : Int), 999999999999⟩⟩
def R0099C4 : G4C := ⟨⟨(97900398495017 : Int), 999999999999⟩, ⟨(48950199247509 : Int), 499999999999⟩, ⟨(87933379205751 : Int), 999999999999⟩, ⟨(26735623324069 : Int), 249999999999⟩⟩
def R0099C5 : G4C := ⟨⟨(46592202802243 : Int), 499999999999⟩, ⟨(93184405604487 : Int), 999999999999⟩, ⟨(20886437358039 : Int), 249999999999⟩, ⟨(101915527018911 : Int), 999999999999⟩⟩
def R0099C6 : G4C := ⟨⟨(13710925210681 : Int), 124999999999⟩, ⟨(109687401685449 : Int), 999999999999⟩, ⟨(6228740010037 : Int), 62499999999⟩, ⟨(92868802749 : Int), 781249999⟩⟩

def R0099Cert : NLICert6 :=
  mkG4Cert R0099Lo R0099Hi R0099Cq R0099Wq R0099C0 R0099C1 R0099C2 R0099C3 R0099C4 R0099C5 R0099C6

noncomputable def R0099Ctx : NLCtx R0099Cert := mkCtxOf R0099Cert (by decide +kernel)

theorem R0099TermBank {x : Fin 6 → ℝ} (hx : x ∈ R0099Ctx.D) (hs : stmtBox x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 > 0.0057 :=
  g4LeafBank R0099Lo R0099Hi R0099Cq R0099Wq R0099C0 R0099C1 R0099C2 R0099C3 R0099C4 R0099C5 R0099C6 R0099Ctx (by decide +kernel) (by decide +kernel) x hx hs

end Kepler.Text.QitnpeaTermFleet
