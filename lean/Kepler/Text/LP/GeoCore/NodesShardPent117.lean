/-
  Kepler/Text/LP/GeoCore/NodesShardPent117 — `good_list_nodes` 量产分片
  （CK1d，机器生成）。

  生成器：`gen/gen_nodes_shards.py`（lane lp-u1-geoport-w1）；请勿手改，
  重新生成会覆盖。覆盖 PentData 第 11700 起（第 [11700, 11800) 图）。
  信任模型：kernel `decide +kernel`（无 native_decide）。
-/
import Kepler.Text.LP.GeoCore.LpNodesCheck
import Kepler.Graphs.ArchiveData.Pent

open Kepler.Graphs

namespace Kepler.Text.LP.GeoCore.Nodes

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- 分片闭合：`(PentData.drop 11700).take 100` 上 `nodesB` 全真。 -/
theorem nodesBShardPent117 : ((PentData.drop 11700).take 100).all nodesB = true := by
  decide +kernel

#print axioms nodesBShardPent117

end Kepler.Text.LP.GeoCore.Nodes
