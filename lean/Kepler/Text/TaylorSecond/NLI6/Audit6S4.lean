/-
Single-entry axiom audit, lane `nli-6d-step4-w1` (Steps 4a–4d).
Orchestrator-run: `lean Nli6d/Audit6S4.lean` prints every public theorem's axioms.
-/
import Kepler.Text.TaylorSecond.NLI6.MatanS
import Kepler.Text.TaylorSecond.NLI6.Cell6
import Kepler.Text.TaylorSecond.NLI6.Cert6Leaf

namespace Kepler.Text.TaylorSecond
namespace NLI6

#print axioms dMatanOK_factsN
#print axioms stepMatan_soundN
#print axioms matanSJetN
#print axioms matanSJet6
#print axioms checkBox6_sound
#print axioms checkCell6_sound_exists
#print axioms checkCell6_sound
#print axioms anchorCheck
#print axioms hstep6
#print axioms leafAux

end NLI6
end Kepler.Text.TaylorSecond
