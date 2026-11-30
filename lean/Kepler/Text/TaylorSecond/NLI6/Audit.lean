/-
Kepler.Text.TaylorSecond.NLI6.Audit — lane `nli-6d-lift-w1` (2026-11-29).

Single entry point for the orchestrator: `#print axioms` on every public
theorem of the 6D lift (Steps 1–3) plus the signature of `checkNLI6_sound`.
-/
import Kepler.Text.TaylorSecond.NLI6.Probe

/-! ## Signatures -/

#check @Kepler.Text.TaylorSecond.NLI6.checkNLI6_sound
#check @Kepler.Text.TaylorSecond.NLI6.checkNLI_sound
#check @Kepler.Text.TaylorSecond.NLI6.pos_of_slackN
#check @Kepler.Text.TaylorSecond.NLI6.slack_of_checkN
#check @Kepler.Text.TaylorSecond.NLI6.mem_VBqN
#check @Kepler.Text.TaylorSecond.NLI6.mem_PBQN
#check @Kepler.Text.TaylorSecond.NLI6.stepMulN
#check @Kepler.Text.TaylorSecond.NLI6.stepInvN
#check @Kepler.Text.TaylorSecond.NLI6.stepSqrtN
#check @Kepler.Text.TaylorSecond.NLI6.stepMatanBoxN
#check @Kepler.Text.TaylorSecond.NLI6.taylorN_upper
#check @Kepler.Text.TaylorSecond.NLI6.taylorN_lower
#check @Kepler.Text.TaylorSecond.NLI6.taylor2N_upper
#check @Kepler.Text.TaylorSecond.NLI6.taylor2N_lower
#check @Kepler.Text.TaylorSecond.NLI6.NLICert6
#check @Kepler.Text.TaylorSecond.NLI6.checkNLI6
#check @Kepler.Text.TaylorSecond.NLI6.evalStep
#check @Kepler.Text.TaylorSecond.NLI6.stdStep

/-! ## The 6D public theorems — standard three -/

#print axioms Kepler.Text.TaylorSecond.NLI6.checkNLI6_sound
#print axioms Kepler.Text.TaylorSecond.NLI6.checkNLI_sound
#print axioms Kepler.Text.TaylorSecond.NLI6.pos_of_slackN
#print axioms Kepler.Text.TaylorSecond.NLI6.slack_of_checkN
#print axioms Kepler.Text.TaylorSecond.NLI6.mem_VBqN
#print axioms Kepler.Text.TaylorSecond.NLI6.mem_PBQN
#print axioms Kepler.Text.TaylorSecond.NLI6.stepMulN
#print axioms Kepler.Text.TaylorSecond.NLI6.stepInvN
#print axioms Kepler.Text.TaylorSecond.NLI6.stepSqrtN
#print axioms Kepler.Text.TaylorSecond.NLI6.stepMatanBoxN

/-! ## The 6D kernel decides and the end-to-end application -/

#print axioms Kepler.Text.TaylorSecond.NLI6.Probe6.toyCheck
#print axioms Kepler.Text.TaylorSecond.NLI6.Probe6.badCheck
#print axioms Kepler.Text.TaylorSecond.NLI6.Probe6.toyPos

/-! ## The generic Taylor layer (no `set_option`, default heartbeats) -/

#print axioms Kepler.Text.TaylorSecond.NLI6.taylorN_upper
#print axioms Kepler.Text.TaylorSecond.NLI6.taylorN_lower
#print axioms Kepler.Text.TaylorSecond.NLI6.taylor2N_upper
#print axioms Kepler.Text.TaylorSecond.NLI6.taylor2N_lower
