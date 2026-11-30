import Kepler.Text.TaylorSecond.NLI6.Cert6Defs

/-! Measurement baseline for lane `nli-6d-step4-w1`: imports the certificate
definitions and adds nothing.  The `Measure*` modules differ only in the single
`decide +kernel` theorem they add, so `/usr/bin/time -l` differences against
this module are the decision costs. -/

namespace Kepler.Text.TaylorSecond
namespace NLI6

#check anchorCert
#check ctrlCert
#check termCert
#check trivCert
#check big264Cert
#check pre6
#check pre7

end NLI6
end Kepler.Text.TaylorSecond
