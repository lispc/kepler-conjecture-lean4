/-
Archive data: the Flyspeck-Tame archive of tame plane graphs.

Source: `reference/afp-flyspeck-tame/Archives/Pent.ML`
(afp-Flyspeck-Tame-current, locked in `reference/LOCK.md`;
byte-identical to `reference/flyspeck/formal_graph/archive/Pent.ML`).

Refactored into 16 `noncomputable` chunk submodules under
`Kepler.Graphs.ArchiveData.PentChunks.Chunk00..15` so `PentData` compiles
under 2 GiB RSS (down from 20.6 GiB) while keeping the exact same
definitionally equal `List (List (List Nat))` value (`16080` fgraphs).
-/
import Kepler.Graphs.ArchiveData.PentChunks.Chunk00
import Kepler.Graphs.ArchiveData.PentChunks.Chunk01
import Kepler.Graphs.ArchiveData.PentChunks.Chunk02
import Kepler.Graphs.ArchiveData.PentChunks.Chunk03
import Kepler.Graphs.ArchiveData.PentChunks.Chunk04
import Kepler.Graphs.ArchiveData.PentChunks.Chunk05
import Kepler.Graphs.ArchiveData.PentChunks.Chunk06
import Kepler.Graphs.ArchiveData.PentChunks.Chunk07
import Kepler.Graphs.ArchiveData.PentChunks.Chunk08
import Kepler.Graphs.ArchiveData.PentChunks.Chunk09
import Kepler.Graphs.ArchiveData.PentChunks.Chunk10
import Kepler.Graphs.ArchiveData.PentChunks.Chunk11
import Kepler.Graphs.ArchiveData.PentChunks.Chunk12
import Kepler.Graphs.ArchiveData.PentChunks.Chunk13
import Kepler.Graphs.ArchiveData.PentChunks.Chunk14
import Kepler.Graphs.ArchiveData.PentChunks.Chunk15

namespace Kepler.Graphs

/-- AFP `Arch.thy: Pent` (16080 fgraphs, right-associated concatenation of 16 noncomputable chunks). -/
noncomputable def PentData : List (List (List Nat)) :=
  PentChunks.chunk00 ++ (PentChunks.chunk01 ++ (PentChunks.chunk02 ++ (PentChunks.chunk03 ++ (PentChunks.chunk04 ++ (PentChunks.chunk05 ++ (PentChunks.chunk06 ++ (PentChunks.chunk07 ++ (PentChunks.chunk08 ++ (PentChunks.chunk09 ++ (PentChunks.chunk10 ++ (PentChunks.chunk11 ++ (PentChunks.chunk12 ++ (PentChunks.chunk13 ++ (PentChunks.chunk14 ++ (PentChunks.chunk15)))))))))))))))

end Kepler.Graphs
