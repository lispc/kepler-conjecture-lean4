/-
  Kepler/Text/LP/GeoCore/LpNodesAll — the CK1d aggregate: `nodesB` on the
  whole tame archive (`good_list_nodes`), lane `lp-u1-geoport-w1`
  (2026-12-08).

  机器生成（`gen/gen_nodes_all.py`）：分片 import + 逐类链式装配 + 总件。
  信任模型：kernel `decide +kernel` 分片（无 native_decide）+ 纯内核链条。

  链路：分片 `nodesBShard*`（`by decide +kernel`）→ 逐类 `allNodes{Tri,
  Quad,Pent,Hex}`（`all_of_take_drop`/`all_drop_of_split`）→
  `nodesBArchiveAll : tameArchiveLists.all nodesB = true` →
  `goodListNodesArchiveAll`（`nodesB` 的 soundness + `goodListArchiveAll`）。
-/
import Kepler.Text.LP.GeoCore.LpNodesCheck
import Kepler.Assembly.GoodListAll
import Kepler.Assembly.GoodListChain
import Kepler.Text.LP.GeoCore.NodesShardTri00
import Kepler.Text.LP.GeoCore.NodesShardQuad00
import Kepler.Text.LP.GeoCore.NodesShardQuad01
import Kepler.Text.LP.GeoCore.NodesShardQuad02
import Kepler.Text.LP.GeoCore.NodesShardQuad03
import Kepler.Text.LP.GeoCore.NodesShardQuad04
import Kepler.Text.LP.GeoCore.NodesShardQuad05
import Kepler.Text.LP.GeoCore.NodesShardQuad06
import Kepler.Text.LP.GeoCore.NodesShardQuad07
import Kepler.Text.LP.GeoCore.NodesShardQuad08
import Kepler.Text.LP.GeoCore.NodesShardQuad09
import Kepler.Text.LP.GeoCore.NodesShardQuad10
import Kepler.Text.LP.GeoCore.NodesShardQuad11
import Kepler.Text.LP.GeoCore.NodesShardQuad12
import Kepler.Text.LP.GeoCore.NodesShardPent00
import Kepler.Text.LP.GeoCore.NodesShardPent01
import Kepler.Text.LP.GeoCore.NodesShardPent02
import Kepler.Text.LP.GeoCore.NodesShardPent03
import Kepler.Text.LP.GeoCore.NodesShardPent04
import Kepler.Text.LP.GeoCore.NodesShardPent05
import Kepler.Text.LP.GeoCore.NodesShardPent06
import Kepler.Text.LP.GeoCore.NodesShardPent07
import Kepler.Text.LP.GeoCore.NodesShardPent08
import Kepler.Text.LP.GeoCore.NodesShardPent09
import Kepler.Text.LP.GeoCore.NodesShardPent10
import Kepler.Text.LP.GeoCore.NodesShardPent11
import Kepler.Text.LP.GeoCore.NodesShardPent12
import Kepler.Text.LP.GeoCore.NodesShardPent13
import Kepler.Text.LP.GeoCore.NodesShardPent14
import Kepler.Text.LP.GeoCore.NodesShardPent15
import Kepler.Text.LP.GeoCore.NodesShardPent16
import Kepler.Text.LP.GeoCore.NodesShardPent17
import Kepler.Text.LP.GeoCore.NodesShardPent18
import Kepler.Text.LP.GeoCore.NodesShardPent19
import Kepler.Text.LP.GeoCore.NodesShardPent20
import Kepler.Text.LP.GeoCore.NodesShardPent21
import Kepler.Text.LP.GeoCore.NodesShardPent22
import Kepler.Text.LP.GeoCore.NodesShardPent23
import Kepler.Text.LP.GeoCore.NodesShardPent24
import Kepler.Text.LP.GeoCore.NodesShardPent25
import Kepler.Text.LP.GeoCore.NodesShardPent26
import Kepler.Text.LP.GeoCore.NodesShardPent27
import Kepler.Text.LP.GeoCore.NodesShardPent28
import Kepler.Text.LP.GeoCore.NodesShardPent29
import Kepler.Text.LP.GeoCore.NodesShardPent30
import Kepler.Text.LP.GeoCore.NodesShardPent31
import Kepler.Text.LP.GeoCore.NodesShardPent32
import Kepler.Text.LP.GeoCore.NodesShardPent33
import Kepler.Text.LP.GeoCore.NodesShardPent34
import Kepler.Text.LP.GeoCore.NodesShardPent35
import Kepler.Text.LP.GeoCore.NodesShardPent36
import Kepler.Text.LP.GeoCore.NodesShardPent37
import Kepler.Text.LP.GeoCore.NodesShardPent38
import Kepler.Text.LP.GeoCore.NodesShardPent39
import Kepler.Text.LP.GeoCore.NodesShardPent40
import Kepler.Text.LP.GeoCore.NodesShardPent41
import Kepler.Text.LP.GeoCore.NodesShardPent42
import Kepler.Text.LP.GeoCore.NodesShardPent43
import Kepler.Text.LP.GeoCore.NodesShardPent44
import Kepler.Text.LP.GeoCore.NodesShardPent45
import Kepler.Text.LP.GeoCore.NodesShardPent46
import Kepler.Text.LP.GeoCore.NodesShardPent47
import Kepler.Text.LP.GeoCore.NodesShardPent48
import Kepler.Text.LP.GeoCore.NodesShardPent49
import Kepler.Text.LP.GeoCore.NodesShardPent50
import Kepler.Text.LP.GeoCore.NodesShardPent51
import Kepler.Text.LP.GeoCore.NodesShardPent52
import Kepler.Text.LP.GeoCore.NodesShardPent53
import Kepler.Text.LP.GeoCore.NodesShardPent54
import Kepler.Text.LP.GeoCore.NodesShardPent55
import Kepler.Text.LP.GeoCore.NodesShardPent56
import Kepler.Text.LP.GeoCore.NodesShardPent57
import Kepler.Text.LP.GeoCore.NodesShardPent58
import Kepler.Text.LP.GeoCore.NodesShardPent59
import Kepler.Text.LP.GeoCore.NodesShardPent60
import Kepler.Text.LP.GeoCore.NodesShardPent61
import Kepler.Text.LP.GeoCore.NodesShardPent62
import Kepler.Text.LP.GeoCore.NodesShardPent63
import Kepler.Text.LP.GeoCore.NodesShardPent64
import Kepler.Text.LP.GeoCore.NodesShardPent65
import Kepler.Text.LP.GeoCore.NodesShardPent66
import Kepler.Text.LP.GeoCore.NodesShardPent67
import Kepler.Text.LP.GeoCore.NodesShardPent68
import Kepler.Text.LP.GeoCore.NodesShardPent69
import Kepler.Text.LP.GeoCore.NodesShardPent70
import Kepler.Text.LP.GeoCore.NodesShardPent71
import Kepler.Text.LP.GeoCore.NodesShardPent72
import Kepler.Text.LP.GeoCore.NodesShardPent73
import Kepler.Text.LP.GeoCore.NodesShardPent74
import Kepler.Text.LP.GeoCore.NodesShardPent75
import Kepler.Text.LP.GeoCore.NodesShardPent76
import Kepler.Text.LP.GeoCore.NodesShardPent77
import Kepler.Text.LP.GeoCore.NodesShardPent78
import Kepler.Text.LP.GeoCore.NodesShardPent79
import Kepler.Text.LP.GeoCore.NodesShardPent80
import Kepler.Text.LP.GeoCore.NodesShardPent81
import Kepler.Text.LP.GeoCore.NodesShardPent82
import Kepler.Text.LP.GeoCore.NodesShardPent83
import Kepler.Text.LP.GeoCore.NodesShardPent84
import Kepler.Text.LP.GeoCore.NodesShardPent85
import Kepler.Text.LP.GeoCore.NodesShardPent86
import Kepler.Text.LP.GeoCore.NodesShardPent87
import Kepler.Text.LP.GeoCore.NodesShardPent88
import Kepler.Text.LP.GeoCore.NodesShardPent89
import Kepler.Text.LP.GeoCore.NodesShardPent90
import Kepler.Text.LP.GeoCore.NodesShardPent91
import Kepler.Text.LP.GeoCore.NodesShardPent92
import Kepler.Text.LP.GeoCore.NodesShardPent93
import Kepler.Text.LP.GeoCore.NodesShardPent94
import Kepler.Text.LP.GeoCore.NodesShardPent95
import Kepler.Text.LP.GeoCore.NodesShardPent96
import Kepler.Text.LP.GeoCore.NodesShardPent97
import Kepler.Text.LP.GeoCore.NodesShardPent98
import Kepler.Text.LP.GeoCore.NodesShardPent99
import Kepler.Text.LP.GeoCore.NodesShardPent100
import Kepler.Text.LP.GeoCore.NodesShardPent101
import Kepler.Text.LP.GeoCore.NodesShardPent102
import Kepler.Text.LP.GeoCore.NodesShardPent103
import Kepler.Text.LP.GeoCore.NodesShardPent104
import Kepler.Text.LP.GeoCore.NodesShardPent105
import Kepler.Text.LP.GeoCore.NodesShardPent106
import Kepler.Text.LP.GeoCore.NodesShardPent107
import Kepler.Text.LP.GeoCore.NodesShardPent108
import Kepler.Text.LP.GeoCore.NodesShardPent109
import Kepler.Text.LP.GeoCore.NodesShardPent110
import Kepler.Text.LP.GeoCore.NodesShardPent111
import Kepler.Text.LP.GeoCore.NodesShardPent112
import Kepler.Text.LP.GeoCore.NodesShardPent113
import Kepler.Text.LP.GeoCore.NodesShardPent114
import Kepler.Text.LP.GeoCore.NodesShardPent115
import Kepler.Text.LP.GeoCore.NodesShardPent116
import Kepler.Text.LP.GeoCore.NodesShardPent117
import Kepler.Text.LP.GeoCore.NodesShardPent118
import Kepler.Text.LP.GeoCore.NodesShardPent119
import Kepler.Text.LP.GeoCore.NodesShardPent120
import Kepler.Text.LP.GeoCore.NodesShardPent121
import Kepler.Text.LP.GeoCore.NodesShardPent122
import Kepler.Text.LP.GeoCore.NodesShardPent123
import Kepler.Text.LP.GeoCore.NodesShardPent124
import Kepler.Text.LP.GeoCore.NodesShardPent125
import Kepler.Text.LP.GeoCore.NodesShardPent126
import Kepler.Text.LP.GeoCore.NodesShardPent127
import Kepler.Text.LP.GeoCore.NodesShardPent128
import Kepler.Text.LP.GeoCore.NodesShardPent129
import Kepler.Text.LP.GeoCore.NodesShardPent130
import Kepler.Text.LP.GeoCore.NodesShardPent131
import Kepler.Text.LP.GeoCore.NodesShardPent132
import Kepler.Text.LP.GeoCore.NodesShardPent133
import Kepler.Text.LP.GeoCore.NodesShardPent134
import Kepler.Text.LP.GeoCore.NodesShardPent135
import Kepler.Text.LP.GeoCore.NodesShardPent136
import Kepler.Text.LP.GeoCore.NodesShardPent137
import Kepler.Text.LP.GeoCore.NodesShardPent138
import Kepler.Text.LP.GeoCore.NodesShardPent139
import Kepler.Text.LP.GeoCore.NodesShardPent140
import Kepler.Text.LP.GeoCore.NodesShardPent141
import Kepler.Text.LP.GeoCore.NodesShardPent142
import Kepler.Text.LP.GeoCore.NodesShardPent143
import Kepler.Text.LP.GeoCore.NodesShardPent144
import Kepler.Text.LP.GeoCore.NodesShardPent145
import Kepler.Text.LP.GeoCore.NodesShardPent146
import Kepler.Text.LP.GeoCore.NodesShardPent147
import Kepler.Text.LP.GeoCore.NodesShardPent148
import Kepler.Text.LP.GeoCore.NodesShardPent149
import Kepler.Text.LP.GeoCore.NodesShardPent150
import Kepler.Text.LP.GeoCore.NodesShardPent151
import Kepler.Text.LP.GeoCore.NodesShardPent152
import Kepler.Text.LP.GeoCore.NodesShardPent153
import Kepler.Text.LP.GeoCore.NodesShardPent154
import Kepler.Text.LP.GeoCore.NodesShardPent155
import Kepler.Text.LP.GeoCore.NodesShardPent156
import Kepler.Text.LP.GeoCore.NodesShardPent157
import Kepler.Text.LP.GeoCore.NodesShardPent158
import Kepler.Text.LP.GeoCore.NodesShardPent159
import Kepler.Text.LP.GeoCore.NodesShardPent160
import Kepler.Text.LP.GeoCore.NodesShardHex00
import Kepler.Text.LP.GeoCore.NodesShardHex01
import Kepler.Text.LP.GeoCore.NodesShardHex02
import Kepler.Text.LP.GeoCore.NodesShardHex03
import Kepler.Text.LP.GeoCore.NodesShardHex04
import Kepler.Text.LP.GeoCore.NodesShardHex05
import Kepler.Text.LP.GeoCore.NodesShardHex06
import Kepler.Text.LP.GeoCore.NodesShardHex07
import Kepler.Text.LP.GeoCore.NodesShardHex08
import Kepler.Text.LP.GeoCore.NodesShardHex09
import Kepler.Text.LP.GeoCore.NodesShardHex10
import Kepler.Text.LP.GeoCore.NodesShardHex11
import Kepler.Text.LP.GeoCore.NodesShardHex12
import Kepler.Text.LP.GeoCore.NodesShardHex13
import Kepler.Text.LP.GeoCore.NodesShardHex14
import Kepler.Text.LP.GeoCore.NodesShardHex15
import Kepler.Text.LP.GeoCore.NodesShardHex16
import Kepler.Text.LP.GeoCore.NodesShardHex17
import Kepler.Text.LP.GeoCore.NodesShardHex18
import Kepler.Text.LP.GeoCore.NodesShardHex19
import Kepler.Text.LP.GeoCore.NodesShardHex20
import Kepler.Text.LP.GeoCore.NodesShardHex21
import Kepler.Text.LP.GeoCore.NodesShardHex22
import Kepler.Text.LP.GeoCore.NodesShardHex23

open Kepler.Graphs

namespace Kepler.Text.LP.GeoCore.Nodes

private theorem all_of_take_drop {α : Type*} {p : α → Bool} {xs : List α} {n : ℕ}
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]; rfl

private theorem all_drop_of_split {α : Type*} {p : α → Bool} {xs : List α} {m n : ℕ}
    (h1 : ((xs.drop m).take n).all p = true) (h2 : (xs.drop (m + n)).all p = true) :
    (xs.drop m).all p = true := by
  apply all_of_take_drop h1
  rw [List.drop_drop]
  exact h2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Tri 类闭合：9 图，1 分片。 -/
theorem allNodesTri : TriData.all nodesB = true :=
  nodesBShardTri00

#print axioms allNodesTri

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Quad 类闭合：1253 图，13 分片。 -/
theorem allNodesQuad : QuadData.all nodesB = true :=
  all_of_take_drop nodesBShardQuad00
      (all_drop_of_split nodesBShardQuad01
      (all_drop_of_split nodesBShardQuad02
      (all_drop_of_split nodesBShardQuad03
      (all_drop_of_split nodesBShardQuad04
      (all_drop_of_split nodesBShardQuad05
      (all_drop_of_split nodesBShardQuad06
      (all_drop_of_split nodesBShardQuad07
      (all_drop_of_split nodesBShardQuad08
      (all_drop_of_split nodesBShardQuad09
      (all_drop_of_split nodesBShardQuad10
      (all_drop_of_split nodesBShardQuad11
      nodesBShardQuad12)))))))))))

#print axioms allNodesQuad

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Pent 类闭合：16080 图，161 分片。 -/
theorem allNodesPent : PentData.all nodesB = true :=
  all_of_take_drop nodesBShardPent00
      (all_drop_of_split nodesBShardPent01
      (all_drop_of_split nodesBShardPent02
      (all_drop_of_split nodesBShardPent03
      (all_drop_of_split nodesBShardPent04
      (all_drop_of_split nodesBShardPent05
      (all_drop_of_split nodesBShardPent06
      (all_drop_of_split nodesBShardPent07
      (all_drop_of_split nodesBShardPent08
      (all_drop_of_split nodesBShardPent09
      (all_drop_of_split nodesBShardPent10
      (all_drop_of_split nodesBShardPent11
      (all_drop_of_split nodesBShardPent12
      (all_drop_of_split nodesBShardPent13
      (all_drop_of_split nodesBShardPent14
      (all_drop_of_split nodesBShardPent15
      (all_drop_of_split nodesBShardPent16
      (all_drop_of_split nodesBShardPent17
      (all_drop_of_split nodesBShardPent18
      (all_drop_of_split nodesBShardPent19
      (all_drop_of_split nodesBShardPent20
      (all_drop_of_split nodesBShardPent21
      (all_drop_of_split nodesBShardPent22
      (all_drop_of_split nodesBShardPent23
      (all_drop_of_split nodesBShardPent24
      (all_drop_of_split nodesBShardPent25
      (all_drop_of_split nodesBShardPent26
      (all_drop_of_split nodesBShardPent27
      (all_drop_of_split nodesBShardPent28
      (all_drop_of_split nodesBShardPent29
      (all_drop_of_split nodesBShardPent30
      (all_drop_of_split nodesBShardPent31
      (all_drop_of_split nodesBShardPent32
      (all_drop_of_split nodesBShardPent33
      (all_drop_of_split nodesBShardPent34
      (all_drop_of_split nodesBShardPent35
      (all_drop_of_split nodesBShardPent36
      (all_drop_of_split nodesBShardPent37
      (all_drop_of_split nodesBShardPent38
      (all_drop_of_split nodesBShardPent39
      (all_drop_of_split nodesBShardPent40
      (all_drop_of_split nodesBShardPent41
      (all_drop_of_split nodesBShardPent42
      (all_drop_of_split nodesBShardPent43
      (all_drop_of_split nodesBShardPent44
      (all_drop_of_split nodesBShardPent45
      (all_drop_of_split nodesBShardPent46
      (all_drop_of_split nodesBShardPent47
      (all_drop_of_split nodesBShardPent48
      (all_drop_of_split nodesBShardPent49
      (all_drop_of_split nodesBShardPent50
      (all_drop_of_split nodesBShardPent51
      (all_drop_of_split nodesBShardPent52
      (all_drop_of_split nodesBShardPent53
      (all_drop_of_split nodesBShardPent54
      (all_drop_of_split nodesBShardPent55
      (all_drop_of_split nodesBShardPent56
      (all_drop_of_split nodesBShardPent57
      (all_drop_of_split nodesBShardPent58
      (all_drop_of_split nodesBShardPent59
      (all_drop_of_split nodesBShardPent60
      (all_drop_of_split nodesBShardPent61
      (all_drop_of_split nodesBShardPent62
      (all_drop_of_split nodesBShardPent63
      (all_drop_of_split nodesBShardPent64
      (all_drop_of_split nodesBShardPent65
      (all_drop_of_split nodesBShardPent66
      (all_drop_of_split nodesBShardPent67
      (all_drop_of_split nodesBShardPent68
      (all_drop_of_split nodesBShardPent69
      (all_drop_of_split nodesBShardPent70
      (all_drop_of_split nodesBShardPent71
      (all_drop_of_split nodesBShardPent72
      (all_drop_of_split nodesBShardPent73
      (all_drop_of_split nodesBShardPent74
      (all_drop_of_split nodesBShardPent75
      (all_drop_of_split nodesBShardPent76
      (all_drop_of_split nodesBShardPent77
      (all_drop_of_split nodesBShardPent78
      (all_drop_of_split nodesBShardPent79
      (all_drop_of_split nodesBShardPent80
      (all_drop_of_split nodesBShardPent81
      (all_drop_of_split nodesBShardPent82
      (all_drop_of_split nodesBShardPent83
      (all_drop_of_split nodesBShardPent84
      (all_drop_of_split nodesBShardPent85
      (all_drop_of_split nodesBShardPent86
      (all_drop_of_split nodesBShardPent87
      (all_drop_of_split nodesBShardPent88
      (all_drop_of_split nodesBShardPent89
      (all_drop_of_split nodesBShardPent90
      (all_drop_of_split nodesBShardPent91
      (all_drop_of_split nodesBShardPent92
      (all_drop_of_split nodesBShardPent93
      (all_drop_of_split nodesBShardPent94
      (all_drop_of_split nodesBShardPent95
      (all_drop_of_split nodesBShardPent96
      (all_drop_of_split nodesBShardPent97
      (all_drop_of_split nodesBShardPent98
      (all_drop_of_split nodesBShardPent99
      (all_drop_of_split nodesBShardPent100
      (all_drop_of_split nodesBShardPent101
      (all_drop_of_split nodesBShardPent102
      (all_drop_of_split nodesBShardPent103
      (all_drop_of_split nodesBShardPent104
      (all_drop_of_split nodesBShardPent105
      (all_drop_of_split nodesBShardPent106
      (all_drop_of_split nodesBShardPent107
      (all_drop_of_split nodesBShardPent108
      (all_drop_of_split nodesBShardPent109
      (all_drop_of_split nodesBShardPent110
      (all_drop_of_split nodesBShardPent111
      (all_drop_of_split nodesBShardPent112
      (all_drop_of_split nodesBShardPent113
      (all_drop_of_split nodesBShardPent114
      (all_drop_of_split nodesBShardPent115
      (all_drop_of_split nodesBShardPent116
      (all_drop_of_split nodesBShardPent117
      (all_drop_of_split nodesBShardPent118
      (all_drop_of_split nodesBShardPent119
      (all_drop_of_split nodesBShardPent120
      (all_drop_of_split nodesBShardPent121
      (all_drop_of_split nodesBShardPent122
      (all_drop_of_split nodesBShardPent123
      (all_drop_of_split nodesBShardPent124
      (all_drop_of_split nodesBShardPent125
      (all_drop_of_split nodesBShardPent126
      (all_drop_of_split nodesBShardPent127
      (all_drop_of_split nodesBShardPent128
      (all_drop_of_split nodesBShardPent129
      (all_drop_of_split nodesBShardPent130
      (all_drop_of_split nodesBShardPent131
      (all_drop_of_split nodesBShardPent132
      (all_drop_of_split nodesBShardPent133
      (all_drop_of_split nodesBShardPent134
      (all_drop_of_split nodesBShardPent135
      (all_drop_of_split nodesBShardPent136
      (all_drop_of_split nodesBShardPent137
      (all_drop_of_split nodesBShardPent138
      (all_drop_of_split nodesBShardPent139
      (all_drop_of_split nodesBShardPent140
      (all_drop_of_split nodesBShardPent141
      (all_drop_of_split nodesBShardPent142
      (all_drop_of_split nodesBShardPent143
      (all_drop_of_split nodesBShardPent144
      (all_drop_of_split nodesBShardPent145
      (all_drop_of_split nodesBShardPent146
      (all_drop_of_split nodesBShardPent147
      (all_drop_of_split nodesBShardPent148
      (all_drop_of_split nodesBShardPent149
      (all_drop_of_split nodesBShardPent150
      (all_drop_of_split nodesBShardPent151
      (all_drop_of_split nodesBShardPent152
      (all_drop_of_split nodesBShardPent153
      (all_drop_of_split nodesBShardPent154
      (all_drop_of_split nodesBShardPent155
      (all_drop_of_split nodesBShardPent156
      (all_drop_of_split nodesBShardPent157
      (all_drop_of_split nodesBShardPent158
      (all_drop_of_split nodesBShardPent159
      nodesBShardPent160)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms allNodesPent

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Hex 类闭合：2373 图，24 分片。 -/
theorem allNodesHex : HexData.all nodesB = true :=
  all_of_take_drop nodesBShardHex00
      (all_drop_of_split nodesBShardHex01
      (all_drop_of_split nodesBShardHex02
      (all_drop_of_split nodesBShardHex03
      (all_drop_of_split nodesBShardHex04
      (all_drop_of_split nodesBShardHex05
      (all_drop_of_split nodesBShardHex06
      (all_drop_of_split nodesBShardHex07
      (all_drop_of_split nodesBShardHex08
      (all_drop_of_split nodesBShardHex09
      (all_drop_of_split nodesBShardHex10
      (all_drop_of_split nodesBShardHex11
      (all_drop_of_split nodesBShardHex12
      (all_drop_of_split nodesBShardHex13
      (all_drop_of_split nodesBShardHex14
      (all_drop_of_split nodesBShardHex15
      (all_drop_of_split nodesBShardHex16
      (all_drop_of_split nodesBShardHex17
      (all_drop_of_split nodesBShardHex18
      (all_drop_of_split nodesBShardHex19
      (all_drop_of_split nodesBShardHex20
      (all_drop_of_split nodesBShardHex21
      (all_drop_of_split nodesBShardHex22
      nodesBShardHex23))))))))))))))))))))))

#print axioms allNodesHex

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- 全 archive `nodesB` 闭合（`tameArchiveLists = Tri ++ Quad ++ Pent ++ Hex`）。 -/
theorem nodesBArchiveAll : Kepler.Assembly.tameArchiveLists.all nodesB = true := by
  unfold Kepler.Assembly.tameArchiveLists
  rw [List.all_append, List.all_append, List.all_append,
    allNodesTri, allNodesQuad, allNodesPent, allNodesHex]
  rfl

#print axioms nodesBArchiveAll

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **CK1d 总件**：全 archive 的 `good_list_nodes`——对每图给出其
`GoodListNodesTl` 供给（`GoodList` 见证取已落库 `goodListArchiveAll`）。 -/
theorem goodListNodesArchiveAll :
    ∀ (L : fgraph ℕ), L ∈ Kepler.Assembly.tameArchiveLists →
      ∃ hL : Kepler.Assembly.GoodList L,
        Kepler.Text.TameLp.GoodListNodesTl L hL := by
  intro L hLmem
  have hB : nodesB L = true :=
    List.all_eq_true.mp nodesBArchiveAll L hLmem
  exact ⟨Kepler.Assembly.goodListArchiveAll L hLmem,
    goodListNodesTl_of_nodesB
      (Kepler.Assembly.goodListArchiveAll L hLmem) hB⟩

#print axioms goodListNodesArchiveAll

end Kepler.Text.LP.GeoCore.Nodes
