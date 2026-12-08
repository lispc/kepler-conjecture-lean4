/-
  Kepler/Text/LP/GeoCore/NodesShardQuad04 — `good_list_nodes` 量产分片
  （CK1d，机器生成）。

  生成器：`gen/gen_nodes_shards.py`（lane lp-u1-geoport-w1）；请勿手改，
  重新生成会覆盖。覆盖 QuadData 第 400 起（第 [400, 500) 图）。
  信任模型：kernel `decide +kernel`（无 native_decide）。
-/
import Kepler.Text.LP.GeoCore.LpNodesCheck
import Kepler.Graphs.ArchiveData.Quad

open Kepler.Graphs

namespace Kepler.Text.LP.GeoCore.Nodes

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- 分片闭合：`(QuadData.drop 400).take 100` 上 `nodesB` 全真。 -/
theorem nodesBShardQuad04 : ((QuadData.drop 400).take 100).all nodesB = true := by
  decide +kernel

#print axioms nodesBShardQuad04

end Kepler.Text.LP.GeoCore.Nodes
