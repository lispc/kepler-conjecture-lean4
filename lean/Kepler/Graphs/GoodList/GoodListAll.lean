/-
  Kepler/Assembly/GoodListAll — 全 archive good_list 组合定理（P6-C，机器生成）。

  生成器：`lean/scripts/gen_goodlist_shards.py`；请勿手改。
  本模块纯内核：把各分片（native 或 kernel 切片）定理经 `all_of_take_drop`
  串成逐类总定理，最终 `goodListArchiveAll : AllGoodList tameArchiveLists`
  （HOL `ALL good_list tame_archive_lists`，the_kepler_conjecture.hl 装配的 good_list 支）。
-/
module

public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.GoodList.GoodListShardTriS00
public import Kepler.Graphs.GoodList.GoodListShardQuadS00
public import Kepler.Graphs.GoodList.GoodListShardQuadS01
public import Kepler.Graphs.GoodList.GoodListShardQuadS02
public import Kepler.Graphs.GoodList.GoodListShardQuadS03
public import Kepler.Graphs.GoodList.GoodListShardQuadS04
public import Kepler.Graphs.GoodList.GoodListShardQuadS05
public import Kepler.Graphs.GoodList.GoodListShardQuadS06
public import Kepler.Graphs.GoodList.GoodListShardQuadS07
public import Kepler.Graphs.GoodList.GoodListShardQuadS08
public import Kepler.Graphs.GoodList.GoodListShardQuadS09
public import Kepler.Graphs.GoodList.GoodListShardQuadS10
public import Kepler.Graphs.GoodList.GoodListShardQuadS11
public import Kepler.Graphs.GoodList.GoodListShardQuadS12
public import Kepler.Graphs.GoodList.GoodListShardPentS00
public import Kepler.Graphs.GoodList.GoodListShardPentS01
public import Kepler.Graphs.GoodList.GoodListShardPentS02
public import Kepler.Graphs.GoodList.GoodListShardPentS03
public import Kepler.Graphs.GoodList.GoodListShardPentS04
public import Kepler.Graphs.GoodList.GoodListShardPentS05
public import Kepler.Graphs.GoodList.GoodListShardPentS06
public import Kepler.Graphs.GoodList.GoodListShardPentS07
public import Kepler.Graphs.GoodList.GoodListShardPentS08
public import Kepler.Graphs.GoodList.GoodListShardPentS09
public import Kepler.Graphs.GoodList.GoodListShardPentS10
public import Kepler.Graphs.GoodList.GoodListShardPentS11
public import Kepler.Graphs.GoodList.GoodListShardPentS12
public import Kepler.Graphs.GoodList.GoodListShardPentS13
public import Kepler.Graphs.GoodList.GoodListShardPentS14
public import Kepler.Graphs.GoodList.GoodListShardPentS15
public import Kepler.Graphs.GoodList.GoodListShardPentS16
public import Kepler.Graphs.GoodList.GoodListShardPentS17
public import Kepler.Graphs.GoodList.GoodListShardPentS18
public import Kepler.Graphs.GoodList.GoodListShardPentS19
public import Kepler.Graphs.GoodList.GoodListShardPentS20
public import Kepler.Graphs.GoodList.GoodListShardPentS21
public import Kepler.Graphs.GoodList.GoodListShardPentS22
public import Kepler.Graphs.GoodList.GoodListShardPentS23
public import Kepler.Graphs.GoodList.GoodListShardPentS24
public import Kepler.Graphs.GoodList.GoodListShardPentS25
public import Kepler.Graphs.GoodList.GoodListShardPentS26
public import Kepler.Graphs.GoodList.GoodListShardPentS27
public import Kepler.Graphs.GoodList.GoodListShardPentS28
public import Kepler.Graphs.GoodList.GoodListShardPentS29
public import Kepler.Graphs.GoodList.GoodListShardPentS30
public import Kepler.Graphs.GoodList.GoodListShardPentS31
public import Kepler.Graphs.GoodList.GoodListShardPentS32
public import Kepler.Graphs.GoodList.GoodListShardPentS33
public import Kepler.Graphs.GoodList.GoodListShardPentS34
public import Kepler.Graphs.GoodList.GoodListShardPentS35
public import Kepler.Graphs.GoodList.GoodListShardPentS36
public import Kepler.Graphs.GoodList.GoodListShardPentS37
public import Kepler.Graphs.GoodList.GoodListShardPentS38
public import Kepler.Graphs.GoodList.GoodListShardPentS39
public import Kepler.Graphs.GoodList.GoodListShardPentS40
public import Kepler.Graphs.GoodList.GoodListShardPentS41
public import Kepler.Graphs.GoodList.GoodListShardPentS42
public import Kepler.Graphs.GoodList.GoodListShardPentS43
public import Kepler.Graphs.GoodList.GoodListShardPentS44
public import Kepler.Graphs.GoodList.GoodListShardPentS45
public import Kepler.Graphs.GoodList.GoodListShardPentS46
public import Kepler.Graphs.GoodList.GoodListShardPentS47
public import Kepler.Graphs.GoodList.GoodListShardPentS48
public import Kepler.Graphs.GoodList.GoodListShardPentS49
public import Kepler.Graphs.GoodList.GoodListShardPentS50
public import Kepler.Graphs.GoodList.GoodListShardPentS51
public import Kepler.Graphs.GoodList.GoodListShardPentS52
public import Kepler.Graphs.GoodList.GoodListShardPentS53
public import Kepler.Graphs.GoodList.GoodListShardPentS54
public import Kepler.Graphs.GoodList.GoodListShardPentS55
public import Kepler.Graphs.GoodList.GoodListShardPentS56
public import Kepler.Graphs.GoodList.GoodListShardPentS57
public import Kepler.Graphs.GoodList.GoodListShardPentS58
public import Kepler.Graphs.GoodList.GoodListShardPentS59
public import Kepler.Graphs.GoodList.GoodListShardPentS60
public import Kepler.Graphs.GoodList.GoodListShardPentS61
public import Kepler.Graphs.GoodList.GoodListShardPentS62
public import Kepler.Graphs.GoodList.GoodListShardPentS63
public import Kepler.Graphs.GoodList.GoodListShardPentS64
public import Kepler.Graphs.GoodList.GoodListShardPentS65
public import Kepler.Graphs.GoodList.GoodListShardPentS66
public import Kepler.Graphs.GoodList.GoodListShardPentS67
public import Kepler.Graphs.GoodList.GoodListShardPentS68
public import Kepler.Graphs.GoodList.GoodListShardPentS69
public import Kepler.Graphs.GoodList.GoodListShardPentS70
public import Kepler.Graphs.GoodList.GoodListShardPentS71
public import Kepler.Graphs.GoodList.GoodListShardPentS72
public import Kepler.Graphs.GoodList.GoodListShardPentS73
public import Kepler.Graphs.GoodList.GoodListShardPentS74
public import Kepler.Graphs.GoodList.GoodListShardPentS75
public import Kepler.Graphs.GoodList.GoodListShardPentS76
public import Kepler.Graphs.GoodList.GoodListShardPentS77
public import Kepler.Graphs.GoodList.GoodListShardPentS78
public import Kepler.Graphs.GoodList.GoodListShardPentS79
public import Kepler.Graphs.GoodList.GoodListShardPentS80
public import Kepler.Graphs.GoodList.GoodListShardPentS81
public import Kepler.Graphs.GoodList.GoodListShardPentS82
public import Kepler.Graphs.GoodList.GoodListShardPentS83
public import Kepler.Graphs.GoodList.GoodListShardPentS84
public import Kepler.Graphs.GoodList.GoodListShardPentS85
public import Kepler.Graphs.GoodList.GoodListShardPentS86
public import Kepler.Graphs.GoodList.GoodListShardPentS87
public import Kepler.Graphs.GoodList.GoodListShardPentS88
public import Kepler.Graphs.GoodList.GoodListShardPentS89
public import Kepler.Graphs.GoodList.GoodListShardPentS90
public import Kepler.Graphs.GoodList.GoodListShardPentS91
public import Kepler.Graphs.GoodList.GoodListShardPentS92
public import Kepler.Graphs.GoodList.GoodListShardPentS93
public import Kepler.Graphs.GoodList.GoodListShardPentS94
public import Kepler.Graphs.GoodList.GoodListShardPentS95
public import Kepler.Graphs.GoodList.GoodListShardPentS96
public import Kepler.Graphs.GoodList.GoodListShardPentS97
public import Kepler.Graphs.GoodList.GoodListShardPentS98
public import Kepler.Graphs.GoodList.GoodListShardPentS99
public import Kepler.Graphs.GoodList.GoodListShardPentS100
public import Kepler.Graphs.GoodList.GoodListShardPentS101
public import Kepler.Graphs.GoodList.GoodListShardPentS102
public import Kepler.Graphs.GoodList.GoodListShardPentS103
public import Kepler.Graphs.GoodList.GoodListShardPentS104
public import Kepler.Graphs.GoodList.GoodListShardPentS105
public import Kepler.Graphs.GoodList.GoodListShardPentS106
public import Kepler.Graphs.GoodList.GoodListShardPentS107
public import Kepler.Graphs.GoodList.GoodListShardPentS108
public import Kepler.Graphs.GoodList.GoodListShardPentS109
public import Kepler.Graphs.GoodList.GoodListShardPentS110
public import Kepler.Graphs.GoodList.GoodListShardPentS111
public import Kepler.Graphs.GoodList.GoodListShardPentS112
public import Kepler.Graphs.GoodList.GoodListShardPentS113
public import Kepler.Graphs.GoodList.GoodListShardPentS114
public import Kepler.Graphs.GoodList.GoodListShardPentS115
public import Kepler.Graphs.GoodList.GoodListShardPentS116
public import Kepler.Graphs.GoodList.GoodListShardPentS117
public import Kepler.Graphs.GoodList.GoodListShardPentS118
public import Kepler.Graphs.GoodList.GoodListShardPentS119
public import Kepler.Graphs.GoodList.GoodListShardPentS120
public import Kepler.Graphs.GoodList.GoodListShardPentS121
public import Kepler.Graphs.GoodList.GoodListShardPentS122
public import Kepler.Graphs.GoodList.GoodListShardPentS123
public import Kepler.Graphs.GoodList.GoodListShardPentS124
public import Kepler.Graphs.GoodList.GoodListShardPentS125
public import Kepler.Graphs.GoodList.GoodListShardPentS126
public import Kepler.Graphs.GoodList.GoodListShardPentS127
public import Kepler.Graphs.GoodList.GoodListShardPentS128
public import Kepler.Graphs.GoodList.GoodListShardPentS129
public import Kepler.Graphs.GoodList.GoodListShardPentS130
public import Kepler.Graphs.GoodList.GoodListShardPentS131
public import Kepler.Graphs.GoodList.GoodListShardPentS132
public import Kepler.Graphs.GoodList.GoodListShardPentS133
public import Kepler.Graphs.GoodList.GoodListShardPentS134
public import Kepler.Graphs.GoodList.GoodListShardPentS135
public import Kepler.Graphs.GoodList.GoodListShardPentS136
public import Kepler.Graphs.GoodList.GoodListShardPentS137
public import Kepler.Graphs.GoodList.GoodListShardPentS138
public import Kepler.Graphs.GoodList.GoodListShardPentS139
public import Kepler.Graphs.GoodList.GoodListShardPentS140
public import Kepler.Graphs.GoodList.GoodListShardPentS141
public import Kepler.Graphs.GoodList.GoodListShardPentS142
public import Kepler.Graphs.GoodList.GoodListShardPentS143
public import Kepler.Graphs.GoodList.GoodListShardPentS144
public import Kepler.Graphs.GoodList.GoodListShardPentS145
public import Kepler.Graphs.GoodList.GoodListShardPentS146
public import Kepler.Graphs.GoodList.GoodListShardPentS147
public import Kepler.Graphs.GoodList.GoodListShardPentS148
public import Kepler.Graphs.GoodList.GoodListShardPentS149
public import Kepler.Graphs.GoodList.GoodListShardPentS150
public import Kepler.Graphs.GoodList.GoodListShardPentS151
public import Kepler.Graphs.GoodList.GoodListShardPentS152
public import Kepler.Graphs.GoodList.GoodListShardPentS153
public import Kepler.Graphs.GoodList.GoodListShardPentS154
public import Kepler.Graphs.GoodList.GoodListShardPentS155
public import Kepler.Graphs.GoodList.GoodListShardPentS156
public import Kepler.Graphs.GoodList.GoodListShardPentS157
public import Kepler.Graphs.GoodList.GoodListShardPentS158
public import Kepler.Graphs.GoodList.GoodListShardPentS159
public import Kepler.Graphs.GoodList.GoodListShardPentS160
public import Kepler.Graphs.GoodList.GoodListShardHexS00
public import Kepler.Graphs.GoodList.GoodListShardHexS01
public import Kepler.Graphs.GoodList.GoodListShardHexS02
public import Kepler.Graphs.GoodList.GoodListShardHexS03
public import Kepler.Graphs.GoodList.GoodListShardHexS04
public import Kepler.Graphs.GoodList.GoodListShardHexS05
public import Kepler.Graphs.GoodList.GoodListShardHexS06
public import Kepler.Graphs.GoodList.GoodListShardHexS07
public import Kepler.Graphs.GoodList.GoodListShardHexS08
public import Kepler.Graphs.GoodList.GoodListShardHexS09
public import Kepler.Graphs.GoodList.GoodListShardHexS10
public import Kepler.Graphs.GoodList.GoodListShardHexS11
public import Kepler.Graphs.GoodList.GoodListShardHexS12
public import Kepler.Graphs.GoodList.GoodListShardHexS13
public import Kepler.Graphs.GoodList.GoodListShardHexS14
public import Kepler.Graphs.GoodList.GoodListShardHexS15
public import Kepler.Graphs.GoodList.GoodListShardHexS16
public import Kepler.Graphs.GoodList.GoodListShardHexS17
public import Kepler.Graphs.GoodList.GoodListShardHexS18
public import Kepler.Graphs.GoodList.GoodListShardHexS19
public import Kepler.Graphs.GoodList.GoodListShardHexS20
public import Kepler.Graphs.GoodList.GoodListShardHexS21
public import Kepler.Graphs.GoodList.GoodListShardHexS22
public import Kepler.Graphs.GoodList.GoodListShardHexS23

@[expose] public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Tri 类闭合：9 图，1 分片。 -/
theorem allGoodTri : TriData.all goodListB = true :=
  goodListTriS00

#print axioms allGoodTri

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Quad 类闭合：1253 图，13 分片。 -/
theorem allGoodQuad : QuadData.all goodListB = true :=
  all_of_take_drop goodListQuadS00
      (all_drop_of_split goodListQuadS01
      (all_drop_of_split goodListQuadS02
      (all_drop_of_split goodListQuadS03
      (all_drop_of_split goodListQuadS04
      (all_drop_of_split goodListQuadS05
      (all_drop_of_split goodListQuadS06
      (all_drop_of_split goodListQuadS07
      (all_drop_of_split goodListQuadS08
      (all_drop_of_split goodListQuadS09
      (all_drop_of_split goodListQuadS10
      (all_drop_of_split goodListQuadS11
      (goodListQuadS12))))))))))))

#print axioms allGoodQuad

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Pent 类闭合：16080 图，161 分片。 -/
theorem allGoodPent : PentData.all goodListB = true :=
  all_of_take_drop goodListPentS00
      (all_drop_of_split goodListPentS01
      (all_drop_of_split goodListPentS02
      (all_drop_of_split goodListPentS03
      (all_drop_of_split goodListPentS04
      (all_drop_of_split goodListPentS05
      (all_drop_of_split goodListPentS06
      (all_drop_of_split goodListPentS07
      (all_drop_of_split goodListPentS08
      (all_drop_of_split goodListPentS09
      (all_drop_of_split goodListPentS10
      (all_drop_of_split goodListPentS11
      (all_drop_of_split goodListPentS12
      (all_drop_of_split goodListPentS13
      (all_drop_of_split goodListPentS14
      (all_drop_of_split goodListPentS15
      (all_drop_of_split goodListPentS16
      (all_drop_of_split goodListPentS17
      (all_drop_of_split goodListPentS18
      (all_drop_of_split goodListPentS19
      (all_drop_of_split goodListPentS20
      (all_drop_of_split goodListPentS21
      (all_drop_of_split goodListPentS22
      (all_drop_of_split goodListPentS23
      (all_drop_of_split goodListPentS24
      (all_drop_of_split goodListPentS25
      (all_drop_of_split goodListPentS26
      (all_drop_of_split goodListPentS27
      (all_drop_of_split goodListPentS28
      (all_drop_of_split goodListPentS29
      (all_drop_of_split goodListPentS30
      (all_drop_of_split goodListPentS31
      (all_drop_of_split goodListPentS32
      (all_drop_of_split goodListPentS33
      (all_drop_of_split goodListPentS34
      (all_drop_of_split goodListPentS35
      (all_drop_of_split goodListPentS36
      (all_drop_of_split goodListPentS37
      (all_drop_of_split goodListPentS38
      (all_drop_of_split goodListPentS39
      (all_drop_of_split goodListPentS40
      (all_drop_of_split goodListPentS41
      (all_drop_of_split goodListPentS42
      (all_drop_of_split goodListPentS43
      (all_drop_of_split goodListPentS44
      (all_drop_of_split goodListPentS45
      (all_drop_of_split goodListPentS46
      (all_drop_of_split goodListPentS47
      (all_drop_of_split goodListPentS48
      (all_drop_of_split goodListPentS49
      (all_drop_of_split goodListPentS50
      (all_drop_of_split goodListPentS51
      (all_drop_of_split goodListPentS52
      (all_drop_of_split goodListPentS53
      (all_drop_of_split goodListPentS54
      (all_drop_of_split goodListPentS55
      (all_drop_of_split goodListPentS56
      (all_drop_of_split goodListPentS57
      (all_drop_of_split goodListPentS58
      (all_drop_of_split goodListPentS59
      (all_drop_of_split goodListPentS60
      (all_drop_of_split goodListPentS61
      (all_drop_of_split goodListPentS62
      (all_drop_of_split goodListPentS63
      (all_drop_of_split goodListPentS64
      (all_drop_of_split goodListPentS65
      (all_drop_of_split goodListPentS66
      (all_drop_of_split goodListPentS67
      (all_drop_of_split goodListPentS68
      (all_drop_of_split goodListPentS69
      (all_drop_of_split goodListPentS70
      (all_drop_of_split goodListPentS71
      (all_drop_of_split goodListPentS72
      (all_drop_of_split goodListPentS73
      (all_drop_of_split goodListPentS74
      (all_drop_of_split goodListPentS75
      (all_drop_of_split goodListPentS76
      (all_drop_of_split goodListPentS77
      (all_drop_of_split goodListPentS78
      (all_drop_of_split goodListPentS79
      (all_drop_of_split goodListPentS80
      (all_drop_of_split goodListPentS81
      (all_drop_of_split goodListPentS82
      (all_drop_of_split goodListPentS83
      (all_drop_of_split goodListPentS84
      (all_drop_of_split goodListPentS85
      (all_drop_of_split goodListPentS86
      (all_drop_of_split goodListPentS87
      (all_drop_of_split goodListPentS88
      (all_drop_of_split goodListPentS89
      (all_drop_of_split goodListPentS90
      (all_drop_of_split goodListPentS91
      (all_drop_of_split goodListPentS92
      (all_drop_of_split goodListPentS93
      (all_drop_of_split goodListPentS94
      (all_drop_of_split goodListPentS95
      (all_drop_of_split goodListPentS96
      (all_drop_of_split goodListPentS97
      (all_drop_of_split goodListPentS98
      (all_drop_of_split goodListPentS99
      (all_drop_of_split goodListPentS100
      (all_drop_of_split goodListPentS101
      (all_drop_of_split goodListPentS102
      (all_drop_of_split goodListPentS103
      (all_drop_of_split goodListPentS104
      (all_drop_of_split goodListPentS105
      (all_drop_of_split goodListPentS106
      (all_drop_of_split goodListPentS107
      (all_drop_of_split goodListPentS108
      (all_drop_of_split goodListPentS109
      (all_drop_of_split goodListPentS110
      (all_drop_of_split goodListPentS111
      (all_drop_of_split goodListPentS112
      (all_drop_of_split goodListPentS113
      (all_drop_of_split goodListPentS114
      (all_drop_of_split goodListPentS115
      (all_drop_of_split goodListPentS116
      (all_drop_of_split goodListPentS117
      (all_drop_of_split goodListPentS118
      (all_drop_of_split goodListPentS119
      (all_drop_of_split goodListPentS120
      (all_drop_of_split goodListPentS121
      (all_drop_of_split goodListPentS122
      (all_drop_of_split goodListPentS123
      (all_drop_of_split goodListPentS124
      (all_drop_of_split goodListPentS125
      (all_drop_of_split goodListPentS126
      (all_drop_of_split goodListPentS127
      (all_drop_of_split goodListPentS128
      (all_drop_of_split goodListPentS129
      (all_drop_of_split goodListPentS130
      (all_drop_of_split goodListPentS131
      (all_drop_of_split goodListPentS132
      (all_drop_of_split goodListPentS133
      (all_drop_of_split goodListPentS134
      (all_drop_of_split goodListPentS135
      (all_drop_of_split goodListPentS136
      (all_drop_of_split goodListPentS137
      (all_drop_of_split goodListPentS138
      (all_drop_of_split goodListPentS139
      (all_drop_of_split goodListPentS140
      (all_drop_of_split goodListPentS141
      (all_drop_of_split goodListPentS142
      (all_drop_of_split goodListPentS143
      (all_drop_of_split goodListPentS144
      (all_drop_of_split goodListPentS145
      (all_drop_of_split goodListPentS146
      (all_drop_of_split goodListPentS147
      (all_drop_of_split goodListPentS148
      (all_drop_of_split goodListPentS149
      (all_drop_of_split goodListPentS150
      (all_drop_of_split goodListPentS151
      (all_drop_of_split goodListPentS152
      (all_drop_of_split goodListPentS153
      (all_drop_of_split goodListPentS154
      (all_drop_of_split goodListPentS155
      (all_drop_of_split goodListPentS156
      (all_drop_of_split goodListPentS157
      (all_drop_of_split goodListPentS158
      (all_drop_of_split goodListPentS159
      (goodListPentS160))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms allGoodPent

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Hex 类闭合：2373 图，24 分片。 -/
theorem allGoodHex : HexData.all goodListB = true :=
  all_of_take_drop goodListHexS00
      (all_drop_of_split goodListHexS01
      (all_drop_of_split goodListHexS02
      (all_drop_of_split goodListHexS03
      (all_drop_of_split goodListHexS04
      (all_drop_of_split goodListHexS05
      (all_drop_of_split goodListHexS06
      (all_drop_of_split goodListHexS07
      (all_drop_of_split goodListHexS08
      (all_drop_of_split goodListHexS09
      (all_drop_of_split goodListHexS10
      (all_drop_of_split goodListHexS11
      (all_drop_of_split goodListHexS12
      (all_drop_of_split goodListHexS13
      (all_drop_of_split goodListHexS14
      (all_drop_of_split goodListHexS15
      (all_drop_of_split goodListHexS16
      (all_drop_of_split goodListHexS17
      (all_drop_of_split goodListHexS18
      (all_drop_of_split goodListHexS19
      (all_drop_of_split goodListHexS20
      (all_drop_of_split goodListHexS21
      (all_drop_of_split goodListHexS22
      (goodListHexS23)))))))))))))))))))))))

#print axioms allGoodHex

/-- HOL `ALL good_list tame_archive_lists`：全 archive 逐图 `good_list`。 -/
theorem goodListArchiveAll : AllGoodList tameArchiveLists := by
  intro L hL
  rw [tameArchiveLists, List.mem_append, List.mem_append, List.mem_append] at hL
  -- 重写后 hL 为左嵌套：((L ∈ TriData ∨ L ∈ QuadData) ∨ L ∈ PentData) ∨ L ∈ HexData
  cases hL with
  | inl hL => cases hL with
    | inl hL => cases hL with
      | inl hT => exact good_of_all allGoodTri L hT
      | inr hQ => exact good_of_all allGoodQuad L hQ
    | inr hP => exact good_of_all allGoodPent L hP
  | inr hH => exact good_of_all allGoodHex L hH

#print axioms goodListArchiveAll

end Kepler.Assembly
