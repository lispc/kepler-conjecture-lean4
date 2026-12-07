/-
  Kepler/Text/LP/LPAllBound — M-05 LP Phase 2 master assembly (lane
  lp-m05-pin-fleet-w1, 2026-12-07).  Aggregates the 173 bound chunk bindings
  (`lpAll<Chunk>Pinned : AllLpTerminalCertifiedPinned lp<Seg>Ids<NN>`) into
  `AllLpTerminalCertifiedPinned lpTerminalBoundIds` (42,889 records), plus the
  frozen bridge to `AllLpTerminalCertified` (old predicate, downstream intact).

  No checker re-expansion: every link is a chunk-level forwarding theorem and
  the assembly is a pure `allPinned_append` chain over the LPIds append trees.
  `lpTerminalBoundIds = lpRootIds ++ lpEasyIds ++ lpHardIds` is defined in
  LPIds (length 42,889, proven there).  `LPLeafInfeas00` (189 infeasible) is
  out of scope.  E1 last-case discipline lives in the chunk bindings.
-/
import Kepler.Text.LP.LPIds
import Kepler.Text.LP.LPSchema
import Kepler.Text.LP.LPLeafRoot00
import Kepler.Text.LP.LPLeafRoot01
import Kepler.Text.LP.LPLeafRoot02
import Kepler.Text.LP.LPLeafRoot03
import Kepler.Text.LP.LPLeafRoot04
import Kepler.Text.LP.LPLeafRoot05
import Kepler.Text.LP.LPLeafRoot06
import Kepler.Text.LP.LPLeafRoot07
import Kepler.Text.LP.LPLeafRoot08
import Kepler.Text.LP.LPLeafRoot09
import Kepler.Text.LP.LPLeafRoot10
import Kepler.Text.LP.LPLeafRoot11
import Kepler.Text.LP.LPLeafRoot12
import Kepler.Text.LP.LPLeafRoot13
import Kepler.Text.LP.LPLeafRoot14
import Kepler.Text.LP.LPLeafRoot15
import Kepler.Text.LP.LPLeafRoot16
import Kepler.Text.LP.LPLeafRoot17
import Kepler.Text.LP.LPLeafRoot18
import Kepler.Text.LP.LPLeafRoot19
import Kepler.Text.LP.LPLeafRoot20
import Kepler.Text.LP.LPLeafRoot21
import Kepler.Text.LP.LPLeafRoot22
import Kepler.Text.LP.LPLeafRoot23
import Kepler.Text.LP.LPLeafRoot24
import Kepler.Text.LP.LPLeafRoot25
import Kepler.Text.LP.LPLeafRoot26
import Kepler.Text.LP.LPLeafRoot27
import Kepler.Text.LP.LPLeafRoot28
import Kepler.Text.LP.LPLeafRoot29
import Kepler.Text.LP.LPLeafRoot30
import Kepler.Text.LP.LPLeafRoot31
import Kepler.Text.LP.LPLeafRoot32
import Kepler.Text.LP.LPLeafRoot33
import Kepler.Text.LP.LPLeafRoot34
import Kepler.Text.LP.LPLeafRoot35
import Kepler.Text.LP.LPLeafRoot36
import Kepler.Text.LP.LPLeafRoot37
import Kepler.Text.LP.LPLeafRoot38
import Kepler.Text.LP.LPLeafRoot39
import Kepler.Text.LP.LPLeafRoot40
import Kepler.Text.LP.LPLeafRoot41
import Kepler.Text.LP.LPLeafRoot42
import Kepler.Text.LP.LPLeafRoot43
import Kepler.Text.LP.LPLeafRoot44
import Kepler.Text.LP.LPLeafRoot45
import Kepler.Text.LP.LPLeafRoot46
import Kepler.Text.LP.LPLeafRoot47
import Kepler.Text.LP.LPLeafRoot48
import Kepler.Text.LP.LPLeafRoot49
import Kepler.Text.LP.LPLeafRoot50
import Kepler.Text.LP.LPLeafRoot51
import Kepler.Text.LP.LPLeafRoot52
import Kepler.Text.LP.LPLeafRoot53
import Kepler.Text.LP.LPLeafRoot54
import Kepler.Text.LP.LPLeafRoot55
import Kepler.Text.LP.LPLeafRoot56
import Kepler.Text.LP.LPLeafRoot57
import Kepler.Text.LP.LPLeafRoot58
import Kepler.Text.LP.LPLeafRoot59
import Kepler.Text.LP.LPLeafRoot60
import Kepler.Text.LP.LPLeafRoot61
import Kepler.Text.LP.LPLeafRoot62
import Kepler.Text.LP.LPLeafRoot63
import Kepler.Text.LP.LPLeafRoot64
import Kepler.Text.LP.LPLeafRoot65
import Kepler.Text.LP.LPLeafRoot66
import Kepler.Text.LP.LPLeafRoot67
import Kepler.Text.LP.LPLeafRoot68
import Kepler.Text.LP.LPLeafRoot69
import Kepler.Text.LP.LPLeafRoot70
import Kepler.Text.LP.LPLeafRoot71
import Kepler.Text.LP.LPLeafRoot72
import Kepler.Text.LP.LPLeafRoot73
import Kepler.Text.LP.LPLeafRoot74
import Kepler.Text.LP.LPLeafRoot75
import Kepler.Text.LP.LPLeafRoot76
import Kepler.Text.LP.LPLeafEasy00
import Kepler.Text.LP.LPLeafEasy01
import Kepler.Text.LP.LPLeafEasy02
import Kepler.Text.LP.LPLeafEasy03
import Kepler.Text.LP.LPLeafEasy04
import Kepler.Text.LP.LPLeafEasy05
import Kepler.Text.LP.LPLeafEasy06
import Kepler.Text.LP.LPLeafEasy07
import Kepler.Text.LP.LPLeafEasy08
import Kepler.Text.LP.LPLeafEasy09
import Kepler.Text.LP.LPLeafEasy10
import Kepler.Text.LP.LPLeafEasy11
import Kepler.Text.LP.LPLeafEasy12
import Kepler.Text.LP.LPLeafEasy13
import Kepler.Text.LP.LPLeafEasy14
import Kepler.Text.LP.LPLeafEasy15
import Kepler.Text.LP.LPLeafEasy16
import Kepler.Text.LP.LPLeafEasy17
import Kepler.Text.LP.LPLeafHard00
import Kepler.Text.LP.LPLeafHard01
import Kepler.Text.LP.LPLeafHard02
import Kepler.Text.LP.LPLeafHard03
import Kepler.Text.LP.LPLeafHard04
import Kepler.Text.LP.LPLeafHard05
import Kepler.Text.LP.LPLeafHard06
import Kepler.Text.LP.LPLeafHard07
import Kepler.Text.LP.LPLeafHard08
import Kepler.Text.LP.LPLeafHard09
import Kepler.Text.LP.LPLeafHard10
import Kepler.Text.LP.LPLeafHard11
import Kepler.Text.LP.LPLeafHard12
import Kepler.Text.LP.LPLeafHard13
import Kepler.Text.LP.LPLeafHard14
import Kepler.Text.LP.LPLeafHard15
import Kepler.Text.LP.LPLeafHard16
import Kepler.Text.LP.LPLeafHard17
import Kepler.Text.LP.LPLeafHard18
import Kepler.Text.LP.LPLeafHard19
import Kepler.Text.LP.LPLeafHard20
import Kepler.Text.LP.LPLeafHard21
import Kepler.Text.LP.LPLeafHard22
import Kepler.Text.LP.LPLeafHard23
import Kepler.Text.LP.LPLeafHard24
import Kepler.Text.LP.LPLeafHard25
import Kepler.Text.LP.LPLeafHard26
import Kepler.Text.LP.LPLeafHard27
import Kepler.Text.LP.LPLeafHard28
import Kepler.Text.LP.LPLeafHard29
import Kepler.Text.LP.LPLeafHard30
import Kepler.Text.LP.LPLeafHard31
import Kepler.Text.LP.LPLeafHard32
import Kepler.Text.LP.LPLeafHard33
import Kepler.Text.LP.LPLeafHard34
import Kepler.Text.LP.LPLeafHard35
import Kepler.Text.LP.LPLeafHard36
import Kepler.Text.LP.LPLeafHard37
import Kepler.Text.LP.LPLeafHard38
import Kepler.Text.LP.LPLeafHard39
import Kepler.Text.LP.LPLeafHard40
import Kepler.Text.LP.LPLeafHard41
import Kepler.Text.LP.LPLeafHard42
import Kepler.Text.LP.LPLeafHard43
import Kepler.Text.LP.LPLeafHard44
import Kepler.Text.LP.LPLeafHard45
import Kepler.Text.LP.LPLeafHard46
import Kepler.Text.LP.LPLeafHard47
import Kepler.Text.LP.LPLeafHard48
import Kepler.Text.LP.LPLeafHard49
import Kepler.Text.LP.LPLeafHard50
import Kepler.Text.LP.LPLeafHard51
import Kepler.Text.LP.LPLeafHard52
import Kepler.Text.LP.LPLeafHard53
import Kepler.Text.LP.LPLeafHard54
import Kepler.Text.LP.LPLeafHard55
import Kepler.Text.LP.LPLeafHard56
import Kepler.Text.LP.LPLeafHard57
import Kepler.Text.LP.LPLeafHard58
import Kepler.Text.LP.LPLeafHard59
import Kepler.Text.LP.LPLeafHard60
import Kepler.Text.LP.LPLeafHard61
import Kepler.Text.LP.LPLeafHard62
import Kepler.Text.LP.LPLeafHard63
import Kepler.Text.LP.LPLeafHard64
import Kepler.Text.LP.LPLeafHard65
import Kepler.Text.LP.LPLeafHard66
import Kepler.Text.LP.LPLeafHard67
import Kepler.Text.LP.LPLeafHard68
import Kepler.Text.LP.LPLeafHard69
import Kepler.Text.LP.LPLeafHard70
import Kepler.Text.LP.LPLeafHard71
import Kepler.Text.LP.LPLeafHard72
import Kepler.Text.LP.LPLeafHard73
import Kepler.Text.LP.LPLeafHard74
import Kepler.Text.LP.LPLeafHard75
import Kepler.Text.LP.LPLeafHard76
import Kepler.Text.LP.LPLeafHard77

set_option maxRecDepth 4096

namespace Kepler.Text.LP

/-- Membership dispatch for the chunk-list append tree (no rcases explosion). -/
theorem allPinned_append {l1 l2 : List String}
    (h1 : AllLpTerminalCertifiedPinned l1) (h2 : AllLpTerminalCertifiedPinned l2) :
    AllLpTerminalCertifiedPinned (l1 ++ l2) := by
  intro id hid
  rcases List.mem_append.mp hid with h | h
  · exact h1 id h
  · exact h2 id h

/-- Root segment (77 chunks). -/
theorem lpAllRootPinned : AllLpTerminalCertifiedPinned lpRootIds :=
  (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append lpAllRoot00Pinned lpAllRoot01Pinned) lpAllRoot02Pinned) lpAllRoot03Pinned) lpAllRoot04Pinned) lpAllRoot05Pinned) lpAllRoot06Pinned) lpAllRoot07Pinned) lpAllRoot08Pinned) lpAllRoot09Pinned) lpAllRoot10Pinned) lpAllRoot11Pinned) lpAllRoot12Pinned) lpAllRoot13Pinned) lpAllRoot14Pinned) lpAllRoot15Pinned) lpAllRoot16Pinned) lpAllRoot17Pinned) lpAllRoot18Pinned) lpAllRoot19Pinned) lpAllRoot20Pinned) lpAllRoot21Pinned) lpAllRoot22Pinned) lpAllRoot23Pinned) lpAllRoot24Pinned) lpAllRoot25Pinned) lpAllRoot26Pinned) lpAllRoot27Pinned) lpAllRoot28Pinned) lpAllRoot29Pinned) lpAllRoot30Pinned) lpAllRoot31Pinned) lpAllRoot32Pinned) lpAllRoot33Pinned) lpAllRoot34Pinned) lpAllRoot35Pinned) lpAllRoot36Pinned) lpAllRoot37Pinned) lpAllRoot38Pinned) lpAllRoot39Pinned) lpAllRoot40Pinned) lpAllRoot41Pinned) lpAllRoot42Pinned) lpAllRoot43Pinned) lpAllRoot44Pinned) lpAllRoot45Pinned) lpAllRoot46Pinned) lpAllRoot47Pinned) lpAllRoot48Pinned) lpAllRoot49Pinned) lpAllRoot50Pinned) lpAllRoot51Pinned) lpAllRoot52Pinned) lpAllRoot53Pinned) lpAllRoot54Pinned) lpAllRoot55Pinned) lpAllRoot56Pinned) lpAllRoot57Pinned) lpAllRoot58Pinned) lpAllRoot59Pinned) lpAllRoot60Pinned) lpAllRoot61Pinned) lpAllRoot62Pinned) lpAllRoot63Pinned) lpAllRoot64Pinned) lpAllRoot65Pinned) lpAllRoot66Pinned) lpAllRoot67Pinned) lpAllRoot68Pinned) lpAllRoot69Pinned) lpAllRoot70Pinned) lpAllRoot71Pinned) lpAllRoot72Pinned) lpAllRoot73Pinned) lpAllRoot74Pinned) lpAllRoot75Pinned) lpAllRoot76Pinned)

/-- Easy segment (18 chunks). -/
theorem lpAllEasyPinned : AllLpTerminalCertifiedPinned lpEasyIds :=
  (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append lpAllEasy00Pinned lpAllEasy01Pinned) lpAllEasy02Pinned) lpAllEasy03Pinned) lpAllEasy04Pinned) lpAllEasy05Pinned) lpAllEasy06Pinned) lpAllEasy07Pinned) lpAllEasy08Pinned) lpAllEasy09Pinned) lpAllEasy10Pinned) lpAllEasy11Pinned) lpAllEasy12Pinned) lpAllEasy13Pinned) lpAllEasy14Pinned) lpAllEasy15Pinned) lpAllEasy16Pinned) lpAllEasy17Pinned)

/-- Hard segment (78 chunks). -/
theorem lpAllHardPinned : AllLpTerminalCertifiedPinned lpHardIds :=
  (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append (allPinned_append lpAllHard00Pinned lpAllHard01Pinned) lpAllHard02Pinned) lpAllHard03Pinned) lpAllHard04Pinned) lpAllHard05Pinned) lpAllHard06Pinned) lpAllHard07Pinned) lpAllHard08Pinned) lpAllHard09Pinned) lpAllHard10Pinned) lpAllHard11Pinned) lpAllHard12Pinned) lpAllHard13Pinned) lpAllHard14Pinned) lpAllHard15Pinned) lpAllHard16Pinned) lpAllHard17Pinned) lpAllHard18Pinned) lpAllHard19Pinned) lpAllHard20Pinned) lpAllHard21Pinned) lpAllHard22Pinned) lpAllHard23Pinned) lpAllHard24Pinned) lpAllHard25Pinned) lpAllHard26Pinned) lpAllHard27Pinned) lpAllHard28Pinned) lpAllHard29Pinned) lpAllHard30Pinned) lpAllHard31Pinned) lpAllHard32Pinned) lpAllHard33Pinned) lpAllHard34Pinned) lpAllHard35Pinned) lpAllHard36Pinned) lpAllHard37Pinned) lpAllHard38Pinned) lpAllHard39Pinned) lpAllHard40Pinned) lpAllHard41Pinned) lpAllHard42Pinned) lpAllHard43Pinned) lpAllHard44Pinned) lpAllHard45Pinned) lpAllHard46Pinned) lpAllHard47Pinned) lpAllHard48Pinned) lpAllHard49Pinned) lpAllHard50Pinned) lpAllHard51Pinned) lpAllHard52Pinned) lpAllHard53Pinned) lpAllHard54Pinned) lpAllHard55Pinned) lpAllHard56Pinned) lpAllHard57Pinned) lpAllHard58Pinned) lpAllHard59Pinned) lpAllHard60Pinned) lpAllHard61Pinned) lpAllHard62Pinned) lpAllHard63Pinned) lpAllHard64Pinned) lpAllHard65Pinned) lpAllHard66Pinned) lpAllHard67Pinned) lpAllHard68Pinned) lpAllHard69Pinned) lpAllHard70Pinned) lpAllHard71Pinned) lpAllHard72Pinned) lpAllHard73Pinned) lpAllHard74Pinned) lpAllHard75Pinned) lpAllHard76Pinned) lpAllHard77Pinned)

/-- 42,889-record bound assembly: one forwarding link per chunk (no re-decide). -/
theorem lpTerminalBoundAllPinned : AllLpTerminalCertifiedPinned lpTerminalBoundIds :=
  allPinned_append (allPinned_append lpAllRootPinned lpAllEasyPinned) lpAllHardPinned

/-- Frozen forwarding to the old predicate (downstream consumers unchanged). -/
theorem lpTerminalBoundAll : AllLpTerminalCertified lpTerminalBoundIds :=
  AllLpTerminalCertifiedPinned.toCertified lpTerminalBoundAllPinned

#print axioms lpAllRootPinned
#print axioms lpAllEasyPinned
#print axioms lpAllHardPinned
#print axioms lpTerminalBoundAllPinned
#print axioms lpTerminalBoundAll

end Kepler.Text.LP
