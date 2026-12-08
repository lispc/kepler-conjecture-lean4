/-
  Kepler/Text/LP/GeoCore/NodesShardHex15 — `good_list_nodes` 量产分片
  （CK1d，机器生成）。

  生成器：`gen/gen_nodes_shards.py`（lane lp-u1-geoport-w1）；请勿手改，
  重新生成会覆盖。覆盖 HexData 第 1500 起（第 [1500, 1600) 图）。
  信任模型：kernel `decide +kernel`（无 native_decide）。
-/
import Kepler.Text.LP.GeoCore.LpNodesCheck
import Kepler.Graphs.ArchiveData.Hex

open Kepler.Graphs

namespace Kepler.Text.LP.GeoCore.Nodes

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- 分片闭合：`(HexData.drop 1500).take 100` 上 `nodesB` 全真。 -/
theorem nodesBShardHex15 : ((HexData.drop 1500).take 100).all nodesB = true := by
  decide +kernel

#print axioms nodesBShardHex15

end Kepler.Text.LP.GeoCore.Nodes
