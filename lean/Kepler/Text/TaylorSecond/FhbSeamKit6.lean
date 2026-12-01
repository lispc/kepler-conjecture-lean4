/-
Kepler.Text.TaylorSecond.FhbSeamKit6 — lane `fhb-seam-c-pilot-w1` (2026-12-02).

C-tier shared wrapper for the FHB R2-Hybrid seam leaves (`FhbSeam14287L*`).
It hoists, once for all leaves:

  * the six kit-constant bracket literals (`pi`, `sqrt8`, `sol0`, `const1`,
    `mm1`, `mm2`) and their `*_mem` widening facts — extracted
    **byte-identically** from the Gate-A pilot leaf `FhbSeam14287L57.lean`
    (lane `fhb-hybrid-pilot-w1`);
  * `litOK` / `preC` (the tag-7 shape predicate);
  * compact `NNode 6` constructors (`nq` / `ns` / `nk` / `n2`): the same
    ten fields with the same values as the expanded records, shorter source;
  * the generic semantic context `mkCtx` (box/centre/widths plus the two
    Taylor facts), the six `SJet` instances, the literal dispatcher
    `litJetOf`, the step `fhbSStep`, its agreement theorem and the leaf pass
    `fhbLeafPos`.

A C-tier leaf keeps only its box, its (compact) DAG and one `decide +kernel`;
its `leaf_pos` statement is unchanged (`sRoot fhbCert ctxC sStepC`).

Trust: builds on the frozen NLI6 kit; no new assumptions of any kind
(standard three only, printed at the tail).
-/
import Kepler.Text.TaylorSecond.NLI6.AccKit
import Kepler.Text.TaylorSecond.QitnpeaKit6

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace FhbSeamKit6

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QI dZero dOne dCst QR.toQ)

set_option autoImplicit false

/-! ## The six kit-constant literals (pi, sqrt8, sol0, const1, mm1, mm2)

Each tag-7 node of the DAG carries the jet6_v2 `roundOut` bracket of a named
constant; every bracket exactly contains the frozen `QitnpeaKit6` literal
(verified in `const_brackets.py`), so `mem` follows from the kit's `*_mem`
theorem by widening. -/
def piV : QI := ⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩, ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩

def piLit : Jet 6 := dCst piV

def s8V : QI := ⟨⟨(282842712474619 : Int), 99999999999999⟩, ⟨(14142135623730951 : Int), 4999999999999999⟩⟩

def s8Lit : Jet 6 := dCst s8V

def sol0V : QI := ⟨⟨(121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : Int), 220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509899999999999999999999⟩, ⟨(5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : Int), 9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964599999999999999999999⟩⟩

def sol0Lit : Jet 6 := dCst sol0V

def c1V : QI := ⟨⟨(121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : Int), 691872916739745278594442846375464475826796301172889509458269144625360179720838443304495394805032006436773169656414401648650732539334586806997306094789620019901981137107049221431577157503896794788213874999346625378307353260576599171729933687204853634987512605535706665852⟩, ⟨(5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : Int), 28842390391751347464451017130690340461509523535495677534448167639044665960476836080057997846785253988674959527072940522978834165737782527609449658885559179568957479950407612941171239779712327579135843732849299977374237915451532593107471220787502424877967945049171117639824409959504127040781541808609828307038673375814142793420518515⟩⟩

def c1Lit : Jet 6 := dCst c1V

def mm1V : QI := ⟨⟨(34339826639113038793282444604470758699720514011668185312335413954892541711783467947742473786804567336577486874705790933853273006734806488728007765029933502509304471734419697995128001915406751320996089269879069257473818471750602230022261744540826721192351912610673269877876165128956363 : Int), 33929923883025311017301699373319585863141618840735944937194547026550622262580705490059778240865859508809472719824776769962150384362466667548595906451207416544766537895889158098786508165051674403964522730496288080324639252431400314341488015107463036633483444119725715587199999999999999⟩, ⟨(71576922776858379620746998371185897562085893850918743857815809185748476961084499686683981509655309884109696995672016300382694591127174662684402500835179828658403625847358602665324403162387372126055649048681091467133806643433693560596853827910532873495069682765414334067464947962075796068628871199488170105506716814684433053355514316982430938246031 : Int), 70722533115202889064550685052988957105647030722031655817462115189019251025921761889391068283656702547873266689027577459202069602860218957860223922051516336493379285595435839835006653122955531992412648452949356059745107762096947721080486456277418846686685314786518025722048193204277223521541643610407398157029310536523595215261462219999999999999999⟩⟩

def mm1Lit : Jet 6 := dCst mm1V

def mm2V : QI := ⟨⟨(3449249125427482700915246815924313430645667307420676158703447316007969969569212109809500779975046761705685183587847678600082270705278565797021900628307132591433949062819388850320537133384489667542888244280978885493179024771075896494305789762830142927901632265331962578055038465751057 : Int), 135719695532101244069206797493278343452566475362943779748778188106202489050322821960239112963463438035237890879299107079848601537449866670194383625804829666179066151583556632395146032660206697615858090921985152321298557009725601257365952060429852146533933776478902862348799999999999999⟩, ⟨(89868916785034370062931612425852035601126491118633146457264069529313420236213764022023435555666049601438093447930530142663991421645095194734562717771363462325218662753877187115505353379124964386749125376807668634189360663144731084392892135592155188600155370620313674994744421884959026377082956267207532172581162450030373072264001916913393750431 : Int), 3536126655760144453227534252649447855282351536101582790873105759450962551296088094469553414182835127393663334451378872960103480143010947893011196102575816824668964279771791991750332656147776599620632422647467802987255388104847386054024322813870942334334265739325901286102409660213861176077082180520369907851465526826179760763073110999999999999999⟩⟩

def mm2Lit : Jet 6 := dCst mm2V

theorem piVMem : piV.toQI.mem Real.pi := by
  have h := HOL26.pi_mem
  simp only [QInterval.mem] at h
  have hlo : ((piV.lo.toQ : ℚ) : ℝ) ≤ (((314159265358979323846 : ℚ) / 10^20 : ℚ) : ℝ) := by norm_num [piV, QR.toQ]
  have hhi : (((314159265358979323847 : ℚ) / 10^20 : ℚ) : ℝ) ≤ ((piV.hi.toQ : ℚ) : ℝ) := by norm_num [piV, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

theorem s8VMem : s8V.toQI.mem (Real.sqrt 8) := by
  have h := HOL26.sqrt8_mem
  simp only [QInterval.mem] at h
  have hlo : ((s8V.lo.toQ : ℚ) : ℝ) ≤ (((28284271247461900 : ℚ) / 10^16 : ℚ) : ℝ) := by norm_num [s8V, QR.toQ]
  have hhi : (((28284271247461902 : ℚ) / 10^16 : ℚ) : ℝ) ≤ ((s8V.hi.toQ : ℚ) : ℝ) := by norm_num [s8V, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

theorem sol0VMem : sol0V.toQI.mem HOL26.sol0r := by
  have h := HOL26.sol0r_mem
  simp only [QInterval.mem] at h
  have hlo : ((sol0V.lo.toQ : ℚ) : ℝ) ≤ (((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 220229989381075599284311338037011406743383560767888937034516259567559829285294744364441019711621268395469142407407328334248034111591057427931598543268586476868001225203980331597303939645079898365821897451537638198418822743037521762599100744114971509900000000000000000000 : ℚ) : ℝ) := by norm_num [sol0V, QR.toQ]
  have hhi : (((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 9180818002866829050617951155749399374836768638830528970259386410196234127555010293013616747934926958219215519358827672689843271629580986699995840360442313656710424609208967010041006480539709560359887136079579856435883956610472351071360430794474074625293048743136279353618488062595505263620976378104241964245964600000000000000000000 : ℚ) : ℝ) ≤ ((sol0V.hi.toQ : ℚ) : ℝ) := by norm_num [sol0V, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

theorem c1VMem : c1V.toQI.mem HOL26.const1r := by
  have h := HOL26.const1r_mem
  simp only [QInterval.mem] at h
  have hlo : ((c1V.lo.toQ : ℚ) : ℝ) ≤ (((121409621406436400210237719588433102233788450814209929423056555411796724812877335915869189840573471532949897571370491944749071315685684027625163265732320295708012958473465265236922177418253521755660513634621181035499151025899619677175242729887239208680760799047278475377 : ℚ) / 691872916739745278594442846375464475826796301172889509458269144625360179720838443304495394805032006436773169656414401648650732539334586806997306094789620019901981137107049221431577157503896794788213874999346625378307353260576599171729933687204853634987512605535706665853 : ℚ) : ℝ) := by norm_num [c1V, QR.toQ]
  have hhi : (((5061252747198240602244696575608178521245434399878818948715012375918740681836149597117688886520483772256259238524312330003746137118954315943287692556596672548857703134127164189884181424712910195903042262040366434877396505469337041410689379594726296508726735861969043270744400059858053172940891925617891679837441569797592606531489081 : ℚ) / 28842390391751347464451017130690340461509523535495677534448167639044665960476836080057997846785253988674959527072940522978834165737782527609449658885559179568957479950407612941171239779712327579135843732849299977374237915451532593107471220787502424877967945049171117639824409959504127040781541808609828307038673375814142793420518516 : ℚ) : ℝ) ≤ ((c1V.hi.toQ : ℚ) : ℝ) := by norm_num [c1V, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

theorem mm1VMem : mm1V.toQI.mem HOL26.mm1r := by
  have h := HOL26.mm1r_mem
  simp only [QInterval.mem] at h
  have hlo : ((mm1V.lo.toQ : ℚ) : ℝ) ≤ (((34339826639113038793282444604470758699720514011668185312335413954892541711783467947742473786804567336577486874705790933853273006734806488728007765029933502509304471734419697995128001915406751320996089269879069257473818471750602230022261744540826721192351912610673269877876165128956363 : ℚ) / 33929923883025311017301699373319585863141618840735944937194547026550622262580705490059778240865859508809472719824776769962150384362466667548595906451207416544766537895889158098786508165051674403964522730496288080324639252431400314341488015107463036633483444119725715587200000000000000 : ℚ) : ℝ) := by norm_num [mm1V, QR.toQ]
  have hhi : (((71576922776858379620746998371185897562085893850918743857815809185748476961084499686683981509655309884109696995672016300382694591127174662684402500835179828658403625847358602665324403162387372126055649048681091467133806643433693560596853827910532873495069682765414334067464947962075796068628871199488170105506716814684433053355514316982430938246031 : ℚ) / 70722533115202889064550685052988957105647030722031655817462115189019251025921761889391068283656702547873266689027577459202069602860218957860223922051516336493379285595435839835006653122955531992412648452949356059745107762096947721080486456277418846686685314786518025722048193204277223521541643610407398157029310536523595215261462220000000000000000 : ℚ) : ℝ) ≤ ((mm1V.hi.toQ : ℚ) : ℝ) := by norm_num [mm1V, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

theorem mm2VMem : mm2V.toQI.mem HOL26.mm2r := by
  have h := HOL26.mm2r_mem
  simp only [QInterval.mem] at h
  have hlo : ((mm2V.lo.toQ : ℚ) : ℝ) ≤ (((3449249125427482700915246815924313430645667307420676158703447316007969969569212109809500779975046761705685183587847678600082270705278565797021900628307132591433949062819388850320537133384489667542888244280978885493179024771075896494305789762830142927901632265331962578055038465751057 : ℚ) / 135719695532101244069206797493278343452566475362943779748778188106202489050322821960239112963463438035237890879299107079848601537449866670194383625804829666179066151583556632395146032660206697615858090921985152321298557009725601257365952060429852146533933776478902862348800000000000000 : ℚ) : ℝ) := by norm_num [mm2V, QR.toQ]
  have hhi : (((89868916785034370062931612425852035601126491118633146457264069529313420236213764022023435555666049601438093447930530142663991421645095194734562717771363462325218662753877187115505353379124964386749125376807668634189360663144731084392892135592155188600155370620313674994744421884959026377082956267207532172581162450030373072264001916913393750431 : ℚ) / 3536126655760144453227534252649447855282351536101582790873105759450962551296088094469553414182835127393663334451378872960103480143010947893011196102575816824668964279771791991750332656147776599620632422647467802987255388104847386054024322813870942334334265739325901286102409660213861176077082180520369907851465526826179760763073111000000000000000 : ℚ) : ℝ) ≤ ((mm2V.hi.toQ : ℚ) : ℝ) := by norm_num [mm2V, QR.toQ]
  constructor
  · exact le_trans hlo h.1
  · exact le_trans h.2 hhi

/-- Shape precondition: tags `0`–`6`, tag `10`, and tag `7` only for the six
kit-constant literals. -/
def litOK (j : Jet 6) : Bool :=
  jetEqB j piLit || (jetEqB j s8Lit || (jetEqB j sol0Lit ||
    (jetEqB j c1Lit || (jetEqB j mm1Lit || jetEqB j mm2Lit))))

def preC (nd : NNode 6) : Bool :=
  nodeOK nd &&
    (decide (nd.op ≤ 6) || decide (nd.op = 10) || (decide (nd.op = 7) && litOK nd.lit))

/-! ## Compact node constructors (same ten fields, same values, shorter source) -/

/-- op-0 rational constant node. -/
def nq (n : Int) (d : Nat) : NNode 6 :=
  ⟨0, 0, 0, ⟨n, d⟩, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

/-- op-6 sqrt node with its four rational brackets. -/
def ns (a : Nat) (q0n : Int) (q0d : Nat) (q1n : Int) (q1d : Nat)
    (q2n : Int) (q2d : Nat) (q3n : Int) (q3d : Nat) : NNode 6 :=
  ⟨6, a, 0, ⟨q0n, q0d⟩, ⟨q1n, q1d⟩, ⟨q2n, q2d⟩, ⟨q3n, q3d⟩, 0, 0, dZeroJet 6⟩

/-- tag-7 literal node. -/
def nk (lit : Jet 6) : NNode 6 :=
  ⟨7, 0, 0, dZero, dZero, dZero, dZero, 0, 0, lit⟩

/-- Any other computable node. -/
def n2 (op a b : Nat) : NNode 6 :=
  ⟨op, a, b, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

/-! ## The generic semantic context -/

/-- The box of a certificate. -/
def mkD (cert : NLICert6) : Set (Fin 6 → ℝ) :=
  {x | ∀ i, ((cert.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((cert.hi i).toQ : ℝ)}

/-- The centre of a certificate. -/
def mkC (cert : NLICert6) : Fin 6 → ℝ := fun i => ((cert.cq i).toQ : ℝ)

/-- The widths of a certificate. -/
def mkW (cert : NLICert6) : Fin 6 → ℚ := fun i => (cert.wq i).toQ

theorem mkC_mem (cert : NLICert6)
    (hcLo : ∀ i, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hcHi : ∀ i, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ)) :
    mkC cert ∈ mkD cert :=
  fun i => ⟨hcLo i, hcHi i⟩

/-- The semantic context of a certificate, from its four box side conditions. -/
noncomputable def mkCtx (cert : NLICert6)
    (hcLo : ∀ i, ((cert.lo i).toQ : ℝ) ≤ ((cert.cq i).toQ : ℝ))
    (hcHi : ∀ i, ((cert.cq i).toQ : ℝ) ≤ ((cert.hi i).toQ : ℝ))
    (hwLo : ∀ i, ((cert.cq i).toQ : ℝ) - ((cert.lo i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ))
    (hwHi : ∀ i, ((cert.hi i).toQ : ℝ) - ((cert.cq i).toQ : ℝ) ≤ ((cert.wq i).toQ : ℝ)) :
    NLCtx cert where
  D := mkD cert
  c := mkC cert
  wQ := mkW cert
  hc := mkC_mem cert hcLo hcHi
  hcdef := rfl
  hW := by intro k; rfl
  hconv := by
    intro x hx t ht i
    simp only [mkD, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨ht0, ht1⟩ := ht
    have hc0 : ((cert.lo i).toQ : ℝ) ≤ mkC cert i := hcLo i
    have hc1 : mkC cert i ≤ ((cert.hi i).toQ : ℝ) := hcHi i
    have key : (mkC cert i) + t * (x i - mkC cert i) = (1 - t) * (mkC cert i) + t * x i := by ring
    rw [key]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (by linarith : (0:ℝ) ≤ mkC cert i - ((cert.lo i).toQ : ℝ)),
        mul_nonneg ht0 (by linarith : (0:ℝ) ≤ x i - ((cert.lo i).toQ : ℝ))]
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (by linarith : (0:ℝ) ≤ ((cert.hi i).toQ : ℝ) - mkC cert i),
        mul_nonneg ht0 (by linarith : (0:ℝ) ≤ ((cert.hi i).toQ : ℝ) - x i)]
  hw := by
    intro x hx i
    have h1 : ((cert.lo i).toQ : ℝ) ≤ x i := (hx i).1
    have h2 : x i ≤ ((cert.hi i).toQ : ℝ) := (hx i).2
    have h3 : |x i - ((cert.cq i).toQ : ℝ)| ≤ ((cert.wq i).toQ : ℝ) := by
      rw [abs_le]
      constructor
      · linarith [hwLo i, hcLo i, h1]
      · linarith [hwHi i, hcHi i, h2]
    simpa only [mkC, mkW] using h3

/-! ## The six `SJet` instances over a generic context -/

noncomputable def piS {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => Real.pi,
    gridJetN (hCstN Real.pi piV.toQI piVMem ctx.D ctx.c ctx.wQ ctx.hc),
    piLit, stepCstN Real.pi piV piVMem ctx.hc⟩

noncomputable def s8S {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => (Real.sqrt 8),
    gridJetN (hCstN (Real.sqrt 8) s8V.toQI s8VMem ctx.D ctx.c ctx.wQ ctx.hc),
    s8Lit, stepCstN (Real.sqrt 8) s8V s8VMem ctx.hc⟩

noncomputable def sol0S {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => HOL26.sol0r,
    gridJetN (hCstN HOL26.sol0r sol0V.toQI sol0VMem ctx.D ctx.c ctx.wQ ctx.hc),
    sol0Lit, stepCstN HOL26.sol0r sol0V sol0VMem ctx.hc⟩

noncomputable def c1S {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => HOL26.const1r,
    gridJetN (hCstN HOL26.const1r c1V.toQI c1VMem ctx.D ctx.c ctx.wQ ctx.hc),
    c1Lit, stepCstN HOL26.const1r c1V c1VMem ctx.hc⟩

noncomputable def mm1S {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => HOL26.mm1r,
    gridJetN (hCstN HOL26.mm1r mm1V.toQI mm1VMem ctx.D ctx.c ctx.wQ ctx.hc),
    mm1Lit, stepCstN HOL26.mm1r mm1V mm1VMem ctx.hc⟩

noncomputable def mm2S {cert : NLICert6} (ctx : NLCtx cert) : SJet ctx.D ctx.c ctx.wQ :=
  ⟨fun _ => HOL26.mm2r,
    gridJetN (hCstN HOL26.mm2r mm2V.toQI mm2VMem ctx.D ctx.c ctx.wQ ctx.hc),
    mm2Lit, stepCstN HOL26.mm2r mm2V mm2VMem ctx.hc⟩

/-- The tag-7 literal dispatcher (first match wins; `preC` guarantees a
match among the six). -/
noncomputable def litJetOf {cert : NLICert6} (ctx : NLCtx cert) (nd : NNode 6) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if jetEqB nd.lit piLit then some (piS ctx)
  else if jetEqB nd.lit s8Lit then some (s8S ctx)
  else if jetEqB nd.lit sol0Lit then some (sol0S ctx)
  else if jetEqB nd.lit c1Lit then some (c1S ctx)
  else if jetEqB nd.lit mm1Lit then some (mm1S ctx)
  else if jetEqB nd.lit mm2Lit then some (mm2S ctx)
  else none

theorem litJetOf_pi {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit piLit = true) :
    litJetOf ctx nd = some (piS ctx) := by
  simp only [litJetOf, if_pos h]

theorem litJetOf_sqrt8 {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit s8Lit = true) :
    litJetOf ctx nd = some (s8S ctx) := by
  simp only [litJetOf, if_pos h, if_neg (show ¬(jetEqB nd.lit piLit = true) from
        by rw [show nd.lit = s8Lit from jetEqB_eq h]; decide)]

theorem litJetOf_sol0 {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit sol0Lit = true) :
    litJetOf ctx nd = some (sol0S ctx) := by
  simp only [litJetOf, if_pos h, if_neg (show ¬(jetEqB nd.lit piLit = true) from
        by rw [show nd.lit = sol0Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit s8Lit = true) from
        by rw [show nd.lit = sol0Lit from jetEqB_eq h]; decide)]

theorem litJetOf_const1 {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit c1Lit = true) :
    litJetOf ctx nd = some (c1S ctx) := by
  simp only [litJetOf, if_pos h, if_neg (show ¬(jetEqB nd.lit piLit = true) from
        by rw [show nd.lit = c1Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit s8Lit = true) from
        by rw [show nd.lit = c1Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit sol0Lit = true) from
        by rw [show nd.lit = c1Lit from jetEqB_eq h]; decide)]

theorem litJetOf_mm1 {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit mm1Lit = true) :
    litJetOf ctx nd = some (mm1S ctx) := by
  simp only [litJetOf, if_pos h, if_neg (show ¬(jetEqB nd.lit piLit = true) from
        by rw [show nd.lit = mm1Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit s8Lit = true) from
        by rw [show nd.lit = mm1Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit sol0Lit = true) from
        by rw [show nd.lit = mm1Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit c1Lit = true) from
        by rw [show nd.lit = mm1Lit from jetEqB_eq h]; decide)]

theorem litJetOf_mm2 {cert : NLICert6} {ctx : NLCtx cert} {nd : NNode 6}
    (h : jetEqB nd.lit mm2Lit = true) :
    litJetOf ctx nd = some (mm2S ctx) := by
  simp only [litJetOf, if_pos h, if_neg (show ¬(jetEqB nd.lit piLit = true) from
        by rw [show nd.lit = mm2Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit s8Lit = true) from
        by rw [show nd.lit = mm2Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit sol0Lit = true) from
        by rw [show nd.lit = mm2Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit c1Lit = true) from
        by rw [show nd.lit = mm2Lit from jetEqB_eq h]; decide), if_neg (show ¬(jetEqB nd.lit mm1Lit = true) from
        by rw [show nd.lit = mm2Lit from jetEqB_eq h]; decide)]

/-! ## The semantic step and the node agreement -/

noncomputable def fhbSStep {cert : NLICert6} (ctx : NLCtx cert)
    (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) :
    Option (SJet ctx.D ctx.c ctx.wQ) :=
  if nd.op = 7 then litJetOf ctx nd else stdStep cert ctx prev nd

theorem fhbStepAgree {cert : NLICert6} (ctx : NLCtx cert) :
    ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
    preC nd = true → evalStep cert (prev.map (·.X)) nd = some X →
    ∃ S, fhbSStep ctx prev nd = some S ∧ S.X = X := by
  intro prev nd X hpre h
  obtain ⟨hok, hop⟩ := Bool.and_eq_true_iff.mp hpre
  by_cases h7 : nd.op = 7
  · have hX : X = nd.lit := by
      simp only [evalStep, h7, Option.some.injEq] at h
      exact h.symm
    have hop7 : litOK nd.lit = true := by
      rcases Bool.or_eq_true_iff.mp hop with h6ab | h7c
      · rcases Bool.or_eq_true_iff.mp h6ab with h6 | h10
        · have h6' : nd.op ≤ 6 := of_decide_eq_true h6
          omega
        · have h10' : nd.op = 10 := of_decide_eq_true h10
          omega
      · exact (Bool.and_eq_true_iff.mp h7c).2
    rcases Bool.or_eq_true_iff.mp hop7 with hpi | hr
    · exact ⟨piS ctx, by simp only [fhbSStep, if_pos h7, litJetOf_pi hpi],
        by rw [hX, jetEqB_eq hpi]; rfl⟩
    rcases Bool.or_eq_true_iff.mp hr with hsqrt8 | hr
    · exact ⟨s8S ctx, by simp only [fhbSStep, if_pos h7, litJetOf_sqrt8 hsqrt8],
        by rw [hX, jetEqB_eq hsqrt8]; rfl⟩
    rcases Bool.or_eq_true_iff.mp hr with hsol0 | hr
    · exact ⟨sol0S ctx, by simp only [fhbSStep, if_pos h7, litJetOf_sol0 hsol0],
        by rw [hX, jetEqB_eq hsol0]; rfl⟩
    rcases Bool.or_eq_true_iff.mp hr with hconst1 | hr
    · exact ⟨c1S ctx, by simp only [fhbSStep, if_pos h7, litJetOf_const1 hconst1],
        by rw [hX, jetEqB_eq hconst1]; rfl⟩
    rcases Bool.or_eq_true_iff.mp hr with hmm1 | hr
    · exact ⟨mm1S ctx, by simp only [fhbSStep, if_pos h7, litJetOf_mm1 hmm1],
        by rw [hX, jetEqB_eq hmm1]; rfl⟩
    · exact ⟨mm2S ctx, by simp only [fhbSStep, if_pos h7, litJetOf_mm2 hr],
        by rw [hX, jetEqB_eq hr]; rfl⟩
  · have hs : fhbSStep ctx prev nd = stdStep cert ctx prev nd := by
      simp only [fhbSStep, if_neg h7]
    have hop' : nd.op ≤ 6 ∨ nd.op = 10 := by
      rcases Bool.or_eq_true_iff.mp hop with h6ab | h7c
      · rcases Bool.or_eq_true_iff.mp h6ab with h6 | h10
        · exact Or.inl (of_decide_eq_true h6)
        · exact Or.inr (of_decide_eq_true h10)
      · have h7' : nd.op = 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp h7c).1
        exact absurd h7' h7
    obtain ⟨S, hS, hSX⟩ := stdStep_sound_atan cert ctx prev nd X hok hop' h
    exact ⟨S, by rw [hs]; exact hS, hSX⟩

/-! ## The leaf pass -/

/-- **The leaf pass, `sStep`-generic form.** -/
theorem fhbLeafAux (cert : NLICert6) (ctx : NLCtx cert)
    (hcheck : checkNLI6 preC cert = true)
    (sStep : List (SJet ctx.D ctx.c ctx.wQ) → NNode 6 → Option (SJet ctx.D ctx.c ctx.wQ))
    (hstep : ∀ (prev : List (SJet ctx.D ctx.c ctx.wQ)) (nd : NNode 6) (X : Jet 6),
      preC nd = true → evalStep cert (prev.map (·.X)) nd = some X →
      ∃ S, sStep prev nd = some S ∧ S.X = X) :
    ∀ x ∈ ctx.D, 0 < ((sRoot cert ctx sStep : SJet ctx.D ctx.c ctx.wQ)).f x :=
  checkNLI6_sound preC cert ctx sStep hstep hcheck

/-- **The leaf pass at the concrete step**: one kernel decision over the
certificate DAG closes positivity of the semantic root on the whole box. -/
theorem fhbLeafPos (cert : NLICert6) (ctx : NLCtx cert)
    (hcheck : checkNLI6 preC cert = true) :
    ∀ x ∈ ctx.D, 0 < ((sRoot cert ctx (fhbSStep ctx) : SJet ctx.D ctx.c ctx.wQ)).f x := by
  generalize h : fhbSStep ctx = s
  have hh : ∀ x ∈ ctx.D, 0 < ((sRoot cert ctx s : SJet ctx.D ctx.c ctx.wQ)).f x :=
    checkNLI6_sound preC cert ctx s (h ▸ fhbStepAgree ctx) hcheck
  exact hh

#print axioms fhbStepAgree
#print axioms fhbLeafAux
#print axioms fhbLeafPos

end FhbSeamKit6
end NLI6
end Kepler.Text.TaylorSecond
