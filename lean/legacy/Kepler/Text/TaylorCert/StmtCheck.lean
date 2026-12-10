import Kepler.Text.TaylorCert.DcT2W1DC15873

namespace Kepler.Text.TaylorCert
namespace StmtCheck

open Kepler.Text.TaylorSecond
open Kepler.Text.TaylorSecond.W1DC15873

-- the landed leaf's statement
#check @W1DC15873.Top_pos
-- the adapter pilot's statement
#check @DcT2W1DC15873.Top_pos_via_T2
-- the pilot's statement *is* the landed statement's type
example : (∀ x ∈ D, 0 < fTop x) := DcT2W1DC15873.Top_pos_via_T2
example : (∀ x ∈ D, 0 < fTop x) := W1DC15873.Top_pos

#print axioms DcT2W1DC15873.Top_pos_via_T2
#print axioms W1DC15873.Top_pos
#print axioms DcT2W1DC15873.runB
#print axioms DcT2W1DC15873.runP

end StmtCheck
end Kepler.Text.TaylorCert
