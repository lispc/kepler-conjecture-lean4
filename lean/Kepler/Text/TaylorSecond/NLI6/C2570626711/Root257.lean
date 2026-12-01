/-
Kepler.Text.TaylorSecond.NLI6.C2570626711.Root257 — lane `kc-wave-a-w1` (2026-12-01).

End-to-end assembly for Kc 2570626711 (lp_ineqs #123, `dihY > 1.15`): combines
all 646 kernel-decided NLI6 leaves (`Leaf0..Leaf645`) via
`CoverTree257.coverTree_covers` and `StmtBridge257.bank_bridge_123` into
`hleaf257` (the `StmtBridge257`-input shape) — the wiring point for
`nliLp_2570626711`.

Generated whole-file by `gen_2570626711.py`. Trust: no `axiom` / `sorry` /
`admit` / `native_decide`; no `set_option` beyond `autoImplicit false`.
-/
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf0
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf1
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf2
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf3
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf4
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf5
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf6
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf7
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf8
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf9
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf10
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf11
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf12
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf13
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf14
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf15
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf16
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf17
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf18
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf19
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf20
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf21
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf22
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf23
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf24
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf25
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf26
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf27
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf28
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf29
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf30
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf31
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf32
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf33
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf34
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf35
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf36
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf37
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf38
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf39
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf40
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf41
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf42
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf43
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf44
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf45
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf46
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf47
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf48
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf49
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf50
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf51
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf52
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf53
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf54
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf55
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf56
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf57
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf58
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf59
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf60
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf61
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf62
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf63
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf64
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf65
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf66
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf67
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf68
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf69
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf70
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf71
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf72
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf73
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf74
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf75
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf76
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf77
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf78
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf79
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf80
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf81
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf82
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf83
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf84
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf85
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf86
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf87
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf88
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf89
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf90
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf91
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf92
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf93
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf94
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf95
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf96
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf97
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf98
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf99
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf100
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf101
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf102
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf103
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf104
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf105
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf106
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf107
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf108
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf109
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf110
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf111
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf112
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf113
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf114
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf115
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf116
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf117
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf118
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf119
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf120
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf121
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf122
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf123
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf124
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf125
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf126
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf127
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf128
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf129
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf130
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf131
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf132
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf133
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf134
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf135
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf136
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf137
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf138
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf139
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf140
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf141
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf142
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf143
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf144
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf145
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf146
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf147
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf148
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf149
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf150
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf151
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf152
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf153
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf154
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf155
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf156
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf157
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf158
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf159
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf160
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf161
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf162
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf163
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf164
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf165
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf166
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf167
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf168
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf169
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf170
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf171
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf172
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf173
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf174
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf175
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf176
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf177
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf178
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf179
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf180
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf181
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf182
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf183
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf184
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf185
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf186
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf187
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf188
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf189
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf190
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf191
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf192
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf193
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf194
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf195
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf196
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf197
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf198
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf199
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf200
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf201
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf202
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf203
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf204
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf205
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf206
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf207
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf208
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf209
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf210
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf211
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf212
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf213
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf214
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf215
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf216
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf217
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf218
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf219
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf220
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf221
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf222
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf223
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf224
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf225
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf226
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf227
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf228
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf229
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf230
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf231
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf232
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf233
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf234
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf235
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf236
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf237
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf238
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf239
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf240
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf241
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf242
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf243
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf244
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf245
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf246
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf247
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf248
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf249
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf250
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf251
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf252
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf253
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf254
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf255
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf256
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf257
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf258
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf259
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf260
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf261
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf262
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf263
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf264
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf265
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf266
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf267
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf268
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf269
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf270
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf271
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf272
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf273
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf274
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf275
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf276
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf277
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf278
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf279
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf280
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf281
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf282
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf283
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf284
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf285
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf286
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf287
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf288
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf289
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf290
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf291
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf292
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf293
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf294
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf295
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf296
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf297
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf298
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf299
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf300
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf301
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf302
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf303
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf304
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf305
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf306
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf307
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf308
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf309
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf310
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf311
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf312
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf313
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf314
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf315
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf316
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf317
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf318
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf319
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf320
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf321
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf322
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf323
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf324
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf325
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf326
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf327
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf328
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf329
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf330
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf331
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf332
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf333
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf334
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf335
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf336
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf337
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf338
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf339
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf340
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf341
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf342
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf343
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf344
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf345
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf346
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf347
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf348
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf349
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf350
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf351
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf352
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf353
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf354
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf355
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf356
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf357
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf358
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf359
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf360
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf361
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf362
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf363
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf364
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf365
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf366
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf367
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf368
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf369
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf370
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf371
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf372
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf373
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf374
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf375
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf376
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf377
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf378
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf379
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf380
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf381
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf382
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf383
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf384
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf385
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf386
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf387
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf388
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf389
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf390
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf391
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf392
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf393
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf394
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf395
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf396
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf397
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf398
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf399
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf400
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf401
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf402
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf403
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf404
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf405
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf406
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf407
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf408
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf409
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf410
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf411
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf412
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf413
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf414
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf415
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf416
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf417
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf418
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf419
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf420
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf421
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf422
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf423
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf424
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf425
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf426
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf427
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf428
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf429
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf430
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf431
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf432
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf433
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf434
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf435
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf436
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf437
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf438
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf439
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf440
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf441
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf442
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf443
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf444
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf445
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf446
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf447
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf448
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf449
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf450
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf451
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf452
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf453
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf454
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf455
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf456
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf457
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf458
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf459
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf460
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf461
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf462
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf463
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf464
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf465
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf466
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf467
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf468
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf469
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf470
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf471
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf472
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf473
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf474
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf475
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf476
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf477
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf478
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf479
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf480
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf481
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf482
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf483
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf484
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf485
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf486
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf487
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf488
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf489
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf490
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf491
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf492
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf493
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf494
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf495
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf496
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf497
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf498
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf499
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf500
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf501
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf502
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf503
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf504
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf505
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf506
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf507
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf508
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf509
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf510
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf511
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf512
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf513
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf514
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf515
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf516
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf517
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf518
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf519
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf520
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf521
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf522
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf523
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf524
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf525
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf526
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf527
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf528
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf529
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf530
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf531
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf532
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf533
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf534
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf535
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf536
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf537
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf538
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf539
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf540
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf541
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf542
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf543
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf544
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf545
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf546
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf547
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf548
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf549
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf550
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf551
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf552
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf553
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf554
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf555
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf556
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf557
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf558
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf559
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf560
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf561
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf562
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf563
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf564
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf565
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf566
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf567
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf568
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf569
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf570
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf571
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf572
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf573
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf574
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf575
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf576
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf577
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf578
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf579
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf580
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf581
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf582
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf583
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf584
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf585
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf586
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf587
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf588
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf589
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf590
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf591
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf592
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf593
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf594
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf595
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf596
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf597
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf598
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf599
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf600
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf601
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf602
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf603
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf604
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf605
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf606
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf607
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf608
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf609
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf610
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf611
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf612
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf613
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf614
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf615
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf616
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf617
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf618
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf619
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf620
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf621
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf622
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf623
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf624
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf625
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf626
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf627
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf628
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf629
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf630
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf631
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf632
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf633
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf634
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf635
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf636
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf637
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf638
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf639
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf640
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf641
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf642
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf643
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf644
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Leaf645

namespace Kepler.Text.TaylorSecond
namespace NLI6
namespace C2570626711

set_option autoImplicit false

private theorem chunkPos0 (j : Fin 646) (hlo : 0 ≤ j.val) (hhi : j.val < 16)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h0 : j.val = 0 then
    have hj : j = ⟨0, by decide⟩ := Fin.ext h0
    subst hj; exact Leaf0.target_pos x hx
  else
  if h1 : j.val = 1 then
    have hj : j = ⟨1, by decide⟩ := Fin.ext h1
    subst hj; exact Leaf1.target_pos x hx
  else
  if h2 : j.val = 2 then
    have hj : j = ⟨2, by decide⟩ := Fin.ext h2
    subst hj; exact Leaf2.target_pos x hx
  else
  if h3 : j.val = 3 then
    have hj : j = ⟨3, by decide⟩ := Fin.ext h3
    subst hj; exact Leaf3.target_pos x hx
  else
  if h4 : j.val = 4 then
    have hj : j = ⟨4, by decide⟩ := Fin.ext h4
    subst hj; exact Leaf4.target_pos x hx
  else
  if h5 : j.val = 5 then
    have hj : j = ⟨5, by decide⟩ := Fin.ext h5
    subst hj; exact Leaf5.target_pos x hx
  else
  if h6 : j.val = 6 then
    have hj : j = ⟨6, by decide⟩ := Fin.ext h6
    subst hj; exact Leaf6.target_pos x hx
  else
  if h7 : j.val = 7 then
    have hj : j = ⟨7, by decide⟩ := Fin.ext h7
    subst hj; exact Leaf7.target_pos x hx
  else
  if h8 : j.val = 8 then
    have hj : j = ⟨8, by decide⟩ := Fin.ext h8
    subst hj; exact Leaf8.target_pos x hx
  else
  if h9 : j.val = 9 then
    have hj : j = ⟨9, by decide⟩ := Fin.ext h9
    subst hj; exact Leaf9.target_pos x hx
  else
  if h10 : j.val = 10 then
    have hj : j = ⟨10, by decide⟩ := Fin.ext h10
    subst hj; exact Leaf10.target_pos x hx
  else
  if h11 : j.val = 11 then
    have hj : j = ⟨11, by decide⟩ := Fin.ext h11
    subst hj; exact Leaf11.target_pos x hx
  else
  if h12 : j.val = 12 then
    have hj : j = ⟨12, by decide⟩ := Fin.ext h12
    subst hj; exact Leaf12.target_pos x hx
  else
  if h13 : j.val = 13 then
    have hj : j = ⟨13, by decide⟩ := Fin.ext h13
    subst hj; exact Leaf13.target_pos x hx
  else
  if h14 : j.val = 14 then
    have hj : j = ⟨14, by decide⟩ := Fin.ext h14
    subst hj; exact Leaf14.target_pos x hx
  else
  if h15 : j.val = 15 then
    have hj : j = ⟨15, by decide⟩ := Fin.ext h15
    subst hj; exact Leaf15.target_pos x hx
  else
    omega
private theorem chunkPos1 (j : Fin 646) (hlo : 16 ≤ j.val) (hhi : j.val < 32)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h16 : j.val = 16 then
    have hj : j = ⟨16, by decide⟩ := Fin.ext h16
    subst hj; exact Leaf16.target_pos x hx
  else
  if h17 : j.val = 17 then
    have hj : j = ⟨17, by decide⟩ := Fin.ext h17
    subst hj; exact Leaf17.target_pos x hx
  else
  if h18 : j.val = 18 then
    have hj : j = ⟨18, by decide⟩ := Fin.ext h18
    subst hj; exact Leaf18.target_pos x hx
  else
  if h19 : j.val = 19 then
    have hj : j = ⟨19, by decide⟩ := Fin.ext h19
    subst hj; exact Leaf19.target_pos x hx
  else
  if h20 : j.val = 20 then
    have hj : j = ⟨20, by decide⟩ := Fin.ext h20
    subst hj; exact Leaf20.target_pos x hx
  else
  if h21 : j.val = 21 then
    have hj : j = ⟨21, by decide⟩ := Fin.ext h21
    subst hj; exact Leaf21.target_pos x hx
  else
  if h22 : j.val = 22 then
    have hj : j = ⟨22, by decide⟩ := Fin.ext h22
    subst hj; exact Leaf22.target_pos x hx
  else
  if h23 : j.val = 23 then
    have hj : j = ⟨23, by decide⟩ := Fin.ext h23
    subst hj; exact Leaf23.target_pos x hx
  else
  if h24 : j.val = 24 then
    have hj : j = ⟨24, by decide⟩ := Fin.ext h24
    subst hj; exact Leaf24.target_pos x hx
  else
  if h25 : j.val = 25 then
    have hj : j = ⟨25, by decide⟩ := Fin.ext h25
    subst hj; exact Leaf25.target_pos x hx
  else
  if h26 : j.val = 26 then
    have hj : j = ⟨26, by decide⟩ := Fin.ext h26
    subst hj; exact Leaf26.target_pos x hx
  else
  if h27 : j.val = 27 then
    have hj : j = ⟨27, by decide⟩ := Fin.ext h27
    subst hj; exact Leaf27.target_pos x hx
  else
  if h28 : j.val = 28 then
    have hj : j = ⟨28, by decide⟩ := Fin.ext h28
    subst hj; exact Leaf28.target_pos x hx
  else
  if h29 : j.val = 29 then
    have hj : j = ⟨29, by decide⟩ := Fin.ext h29
    subst hj; exact Leaf29.target_pos x hx
  else
  if h30 : j.val = 30 then
    have hj : j = ⟨30, by decide⟩ := Fin.ext h30
    subst hj; exact Leaf30.target_pos x hx
  else
  if h31 : j.val = 31 then
    have hj : j = ⟨31, by decide⟩ := Fin.ext h31
    subst hj; exact Leaf31.target_pos x hx
  else
    omega
private theorem chunkPos2 (j : Fin 646) (hlo : 32 ≤ j.val) (hhi : j.val < 48)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h32 : j.val = 32 then
    have hj : j = ⟨32, by decide⟩ := Fin.ext h32
    subst hj; exact Leaf32.target_pos x hx
  else
  if h33 : j.val = 33 then
    have hj : j = ⟨33, by decide⟩ := Fin.ext h33
    subst hj; exact Leaf33.target_pos x hx
  else
  if h34 : j.val = 34 then
    have hj : j = ⟨34, by decide⟩ := Fin.ext h34
    subst hj; exact Leaf34.target_pos x hx
  else
  if h35 : j.val = 35 then
    have hj : j = ⟨35, by decide⟩ := Fin.ext h35
    subst hj; exact Leaf35.target_pos x hx
  else
  if h36 : j.val = 36 then
    have hj : j = ⟨36, by decide⟩ := Fin.ext h36
    subst hj; exact Leaf36.target_pos x hx
  else
  if h37 : j.val = 37 then
    have hj : j = ⟨37, by decide⟩ := Fin.ext h37
    subst hj; exact Leaf37.target_pos x hx
  else
  if h38 : j.val = 38 then
    have hj : j = ⟨38, by decide⟩ := Fin.ext h38
    subst hj; exact Leaf38.target_pos x hx
  else
  if h39 : j.val = 39 then
    have hj : j = ⟨39, by decide⟩ := Fin.ext h39
    subst hj; exact Leaf39.target_pos x hx
  else
  if h40 : j.val = 40 then
    have hj : j = ⟨40, by decide⟩ := Fin.ext h40
    subst hj; exact Leaf40.target_pos x hx
  else
  if h41 : j.val = 41 then
    have hj : j = ⟨41, by decide⟩ := Fin.ext h41
    subst hj; exact Leaf41.target_pos x hx
  else
  if h42 : j.val = 42 then
    have hj : j = ⟨42, by decide⟩ := Fin.ext h42
    subst hj; exact Leaf42.target_pos x hx
  else
  if h43 : j.val = 43 then
    have hj : j = ⟨43, by decide⟩ := Fin.ext h43
    subst hj; exact Leaf43.target_pos x hx
  else
  if h44 : j.val = 44 then
    have hj : j = ⟨44, by decide⟩ := Fin.ext h44
    subst hj; exact Leaf44.target_pos x hx
  else
  if h45 : j.val = 45 then
    have hj : j = ⟨45, by decide⟩ := Fin.ext h45
    subst hj; exact Leaf45.target_pos x hx
  else
  if h46 : j.val = 46 then
    have hj : j = ⟨46, by decide⟩ := Fin.ext h46
    subst hj; exact Leaf46.target_pos x hx
  else
  if h47 : j.val = 47 then
    have hj : j = ⟨47, by decide⟩ := Fin.ext h47
    subst hj; exact Leaf47.target_pos x hx
  else
    omega
private theorem chunkPos3 (j : Fin 646) (hlo : 48 ≤ j.val) (hhi : j.val < 64)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h48 : j.val = 48 then
    have hj : j = ⟨48, by decide⟩ := Fin.ext h48
    subst hj; exact Leaf48.target_pos x hx
  else
  if h49 : j.val = 49 then
    have hj : j = ⟨49, by decide⟩ := Fin.ext h49
    subst hj; exact Leaf49.target_pos x hx
  else
  if h50 : j.val = 50 then
    have hj : j = ⟨50, by decide⟩ := Fin.ext h50
    subst hj; exact Leaf50.target_pos x hx
  else
  if h51 : j.val = 51 then
    have hj : j = ⟨51, by decide⟩ := Fin.ext h51
    subst hj; exact Leaf51.target_pos x hx
  else
  if h52 : j.val = 52 then
    have hj : j = ⟨52, by decide⟩ := Fin.ext h52
    subst hj; exact Leaf52.target_pos x hx
  else
  if h53 : j.val = 53 then
    have hj : j = ⟨53, by decide⟩ := Fin.ext h53
    subst hj; exact Leaf53.target_pos x hx
  else
  if h54 : j.val = 54 then
    have hj : j = ⟨54, by decide⟩ := Fin.ext h54
    subst hj; exact Leaf54.target_pos x hx
  else
  if h55 : j.val = 55 then
    have hj : j = ⟨55, by decide⟩ := Fin.ext h55
    subst hj; exact Leaf55.target_pos x hx
  else
  if h56 : j.val = 56 then
    have hj : j = ⟨56, by decide⟩ := Fin.ext h56
    subst hj; exact Leaf56.target_pos x hx
  else
  if h57 : j.val = 57 then
    have hj : j = ⟨57, by decide⟩ := Fin.ext h57
    subst hj; exact Leaf57.target_pos x hx
  else
  if h58 : j.val = 58 then
    have hj : j = ⟨58, by decide⟩ := Fin.ext h58
    subst hj; exact Leaf58.target_pos x hx
  else
  if h59 : j.val = 59 then
    have hj : j = ⟨59, by decide⟩ := Fin.ext h59
    subst hj; exact Leaf59.target_pos x hx
  else
  if h60 : j.val = 60 then
    have hj : j = ⟨60, by decide⟩ := Fin.ext h60
    subst hj; exact Leaf60.target_pos x hx
  else
  if h61 : j.val = 61 then
    have hj : j = ⟨61, by decide⟩ := Fin.ext h61
    subst hj; exact Leaf61.target_pos x hx
  else
  if h62 : j.val = 62 then
    have hj : j = ⟨62, by decide⟩ := Fin.ext h62
    subst hj; exact Leaf62.target_pos x hx
  else
  if h63 : j.val = 63 then
    have hj : j = ⟨63, by decide⟩ := Fin.ext h63
    subst hj; exact Leaf63.target_pos x hx
  else
    omega
private theorem chunkPos4 (j : Fin 646) (hlo : 64 ≤ j.val) (hhi : j.val < 80)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h64 : j.val = 64 then
    have hj : j = ⟨64, by decide⟩ := Fin.ext h64
    subst hj; exact Leaf64.target_pos x hx
  else
  if h65 : j.val = 65 then
    have hj : j = ⟨65, by decide⟩ := Fin.ext h65
    subst hj; exact Leaf65.target_pos x hx
  else
  if h66 : j.val = 66 then
    have hj : j = ⟨66, by decide⟩ := Fin.ext h66
    subst hj; exact Leaf66.target_pos x hx
  else
  if h67 : j.val = 67 then
    have hj : j = ⟨67, by decide⟩ := Fin.ext h67
    subst hj; exact Leaf67.target_pos x hx
  else
  if h68 : j.val = 68 then
    have hj : j = ⟨68, by decide⟩ := Fin.ext h68
    subst hj; exact Leaf68.target_pos x hx
  else
  if h69 : j.val = 69 then
    have hj : j = ⟨69, by decide⟩ := Fin.ext h69
    subst hj; exact Leaf69.target_pos x hx
  else
  if h70 : j.val = 70 then
    have hj : j = ⟨70, by decide⟩ := Fin.ext h70
    subst hj; exact Leaf70.target_pos x hx
  else
  if h71 : j.val = 71 then
    have hj : j = ⟨71, by decide⟩ := Fin.ext h71
    subst hj; exact Leaf71.target_pos x hx
  else
  if h72 : j.val = 72 then
    have hj : j = ⟨72, by decide⟩ := Fin.ext h72
    subst hj; exact Leaf72.target_pos x hx
  else
  if h73 : j.val = 73 then
    have hj : j = ⟨73, by decide⟩ := Fin.ext h73
    subst hj; exact Leaf73.target_pos x hx
  else
  if h74 : j.val = 74 then
    have hj : j = ⟨74, by decide⟩ := Fin.ext h74
    subst hj; exact Leaf74.target_pos x hx
  else
  if h75 : j.val = 75 then
    have hj : j = ⟨75, by decide⟩ := Fin.ext h75
    subst hj; exact Leaf75.target_pos x hx
  else
  if h76 : j.val = 76 then
    have hj : j = ⟨76, by decide⟩ := Fin.ext h76
    subst hj; exact Leaf76.target_pos x hx
  else
  if h77 : j.val = 77 then
    have hj : j = ⟨77, by decide⟩ := Fin.ext h77
    subst hj; exact Leaf77.target_pos x hx
  else
  if h78 : j.val = 78 then
    have hj : j = ⟨78, by decide⟩ := Fin.ext h78
    subst hj; exact Leaf78.target_pos x hx
  else
  if h79 : j.val = 79 then
    have hj : j = ⟨79, by decide⟩ := Fin.ext h79
    subst hj; exact Leaf79.target_pos x hx
  else
    omega
private theorem chunkPos5 (j : Fin 646) (hlo : 80 ≤ j.val) (hhi : j.val < 96)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h80 : j.val = 80 then
    have hj : j = ⟨80, by decide⟩ := Fin.ext h80
    subst hj; exact Leaf80.target_pos x hx
  else
  if h81 : j.val = 81 then
    have hj : j = ⟨81, by decide⟩ := Fin.ext h81
    subst hj; exact Leaf81.target_pos x hx
  else
  if h82 : j.val = 82 then
    have hj : j = ⟨82, by decide⟩ := Fin.ext h82
    subst hj; exact Leaf82.target_pos x hx
  else
  if h83 : j.val = 83 then
    have hj : j = ⟨83, by decide⟩ := Fin.ext h83
    subst hj; exact Leaf83.target_pos x hx
  else
  if h84 : j.val = 84 then
    have hj : j = ⟨84, by decide⟩ := Fin.ext h84
    subst hj; exact Leaf84.target_pos x hx
  else
  if h85 : j.val = 85 then
    have hj : j = ⟨85, by decide⟩ := Fin.ext h85
    subst hj; exact Leaf85.target_pos x hx
  else
  if h86 : j.val = 86 then
    have hj : j = ⟨86, by decide⟩ := Fin.ext h86
    subst hj; exact Leaf86.target_pos x hx
  else
  if h87 : j.val = 87 then
    have hj : j = ⟨87, by decide⟩ := Fin.ext h87
    subst hj; exact Leaf87.target_pos x hx
  else
  if h88 : j.val = 88 then
    have hj : j = ⟨88, by decide⟩ := Fin.ext h88
    subst hj; exact Leaf88.target_pos x hx
  else
  if h89 : j.val = 89 then
    have hj : j = ⟨89, by decide⟩ := Fin.ext h89
    subst hj; exact Leaf89.target_pos x hx
  else
  if h90 : j.val = 90 then
    have hj : j = ⟨90, by decide⟩ := Fin.ext h90
    subst hj; exact Leaf90.target_pos x hx
  else
  if h91 : j.val = 91 then
    have hj : j = ⟨91, by decide⟩ := Fin.ext h91
    subst hj; exact Leaf91.target_pos x hx
  else
  if h92 : j.val = 92 then
    have hj : j = ⟨92, by decide⟩ := Fin.ext h92
    subst hj; exact Leaf92.target_pos x hx
  else
  if h93 : j.val = 93 then
    have hj : j = ⟨93, by decide⟩ := Fin.ext h93
    subst hj; exact Leaf93.target_pos x hx
  else
  if h94 : j.val = 94 then
    have hj : j = ⟨94, by decide⟩ := Fin.ext h94
    subst hj; exact Leaf94.target_pos x hx
  else
  if h95 : j.val = 95 then
    have hj : j = ⟨95, by decide⟩ := Fin.ext h95
    subst hj; exact Leaf95.target_pos x hx
  else
    omega
private theorem chunkPos6 (j : Fin 646) (hlo : 96 ≤ j.val) (hhi : j.val < 112)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h96 : j.val = 96 then
    have hj : j = ⟨96, by decide⟩ := Fin.ext h96
    subst hj; exact Leaf96.target_pos x hx
  else
  if h97 : j.val = 97 then
    have hj : j = ⟨97, by decide⟩ := Fin.ext h97
    subst hj; exact Leaf97.target_pos x hx
  else
  if h98 : j.val = 98 then
    have hj : j = ⟨98, by decide⟩ := Fin.ext h98
    subst hj; exact Leaf98.target_pos x hx
  else
  if h99 : j.val = 99 then
    have hj : j = ⟨99, by decide⟩ := Fin.ext h99
    subst hj; exact Leaf99.target_pos x hx
  else
  if h100 : j.val = 100 then
    have hj : j = ⟨100, by decide⟩ := Fin.ext h100
    subst hj; exact Leaf100.target_pos x hx
  else
  if h101 : j.val = 101 then
    have hj : j = ⟨101, by decide⟩ := Fin.ext h101
    subst hj; exact Leaf101.target_pos x hx
  else
  if h102 : j.val = 102 then
    have hj : j = ⟨102, by decide⟩ := Fin.ext h102
    subst hj; exact Leaf102.target_pos x hx
  else
  if h103 : j.val = 103 then
    have hj : j = ⟨103, by decide⟩ := Fin.ext h103
    subst hj; exact Leaf103.target_pos x hx
  else
  if h104 : j.val = 104 then
    have hj : j = ⟨104, by decide⟩ := Fin.ext h104
    subst hj; exact Leaf104.target_pos x hx
  else
  if h105 : j.val = 105 then
    have hj : j = ⟨105, by decide⟩ := Fin.ext h105
    subst hj; exact Leaf105.target_pos x hx
  else
  if h106 : j.val = 106 then
    have hj : j = ⟨106, by decide⟩ := Fin.ext h106
    subst hj; exact Leaf106.target_pos x hx
  else
  if h107 : j.val = 107 then
    have hj : j = ⟨107, by decide⟩ := Fin.ext h107
    subst hj; exact Leaf107.target_pos x hx
  else
  if h108 : j.val = 108 then
    have hj : j = ⟨108, by decide⟩ := Fin.ext h108
    subst hj; exact Leaf108.target_pos x hx
  else
  if h109 : j.val = 109 then
    have hj : j = ⟨109, by decide⟩ := Fin.ext h109
    subst hj; exact Leaf109.target_pos x hx
  else
  if h110 : j.val = 110 then
    have hj : j = ⟨110, by decide⟩ := Fin.ext h110
    subst hj; exact Leaf110.target_pos x hx
  else
  if h111 : j.val = 111 then
    have hj : j = ⟨111, by decide⟩ := Fin.ext h111
    subst hj; exact Leaf111.target_pos x hx
  else
    omega
private theorem chunkPos7 (j : Fin 646) (hlo : 112 ≤ j.val) (hhi : j.val < 128)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h112 : j.val = 112 then
    have hj : j = ⟨112, by decide⟩ := Fin.ext h112
    subst hj; exact Leaf112.target_pos x hx
  else
  if h113 : j.val = 113 then
    have hj : j = ⟨113, by decide⟩ := Fin.ext h113
    subst hj; exact Leaf113.target_pos x hx
  else
  if h114 : j.val = 114 then
    have hj : j = ⟨114, by decide⟩ := Fin.ext h114
    subst hj; exact Leaf114.target_pos x hx
  else
  if h115 : j.val = 115 then
    have hj : j = ⟨115, by decide⟩ := Fin.ext h115
    subst hj; exact Leaf115.target_pos x hx
  else
  if h116 : j.val = 116 then
    have hj : j = ⟨116, by decide⟩ := Fin.ext h116
    subst hj; exact Leaf116.target_pos x hx
  else
  if h117 : j.val = 117 then
    have hj : j = ⟨117, by decide⟩ := Fin.ext h117
    subst hj; exact Leaf117.target_pos x hx
  else
  if h118 : j.val = 118 then
    have hj : j = ⟨118, by decide⟩ := Fin.ext h118
    subst hj; exact Leaf118.target_pos x hx
  else
  if h119 : j.val = 119 then
    have hj : j = ⟨119, by decide⟩ := Fin.ext h119
    subst hj; exact Leaf119.target_pos x hx
  else
  if h120 : j.val = 120 then
    have hj : j = ⟨120, by decide⟩ := Fin.ext h120
    subst hj; exact Leaf120.target_pos x hx
  else
  if h121 : j.val = 121 then
    have hj : j = ⟨121, by decide⟩ := Fin.ext h121
    subst hj; exact Leaf121.target_pos x hx
  else
  if h122 : j.val = 122 then
    have hj : j = ⟨122, by decide⟩ := Fin.ext h122
    subst hj; exact Leaf122.target_pos x hx
  else
  if h123 : j.val = 123 then
    have hj : j = ⟨123, by decide⟩ := Fin.ext h123
    subst hj; exact Leaf123.target_pos x hx
  else
  if h124 : j.val = 124 then
    have hj : j = ⟨124, by decide⟩ := Fin.ext h124
    subst hj; exact Leaf124.target_pos x hx
  else
  if h125 : j.val = 125 then
    have hj : j = ⟨125, by decide⟩ := Fin.ext h125
    subst hj; exact Leaf125.target_pos x hx
  else
  if h126 : j.val = 126 then
    have hj : j = ⟨126, by decide⟩ := Fin.ext h126
    subst hj; exact Leaf126.target_pos x hx
  else
  if h127 : j.val = 127 then
    have hj : j = ⟨127, by decide⟩ := Fin.ext h127
    subst hj; exact Leaf127.target_pos x hx
  else
    omega
private theorem chunkPos8 (j : Fin 646) (hlo : 128 ≤ j.val) (hhi : j.val < 144)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h128 : j.val = 128 then
    have hj : j = ⟨128, by decide⟩ := Fin.ext h128
    subst hj; exact Leaf128.target_pos x hx
  else
  if h129 : j.val = 129 then
    have hj : j = ⟨129, by decide⟩ := Fin.ext h129
    subst hj; exact Leaf129.target_pos x hx
  else
  if h130 : j.val = 130 then
    have hj : j = ⟨130, by decide⟩ := Fin.ext h130
    subst hj; exact Leaf130.target_pos x hx
  else
  if h131 : j.val = 131 then
    have hj : j = ⟨131, by decide⟩ := Fin.ext h131
    subst hj; exact Leaf131.target_pos x hx
  else
  if h132 : j.val = 132 then
    have hj : j = ⟨132, by decide⟩ := Fin.ext h132
    subst hj; exact Leaf132.target_pos x hx
  else
  if h133 : j.val = 133 then
    have hj : j = ⟨133, by decide⟩ := Fin.ext h133
    subst hj; exact Leaf133.target_pos x hx
  else
  if h134 : j.val = 134 then
    have hj : j = ⟨134, by decide⟩ := Fin.ext h134
    subst hj; exact Leaf134.target_pos x hx
  else
  if h135 : j.val = 135 then
    have hj : j = ⟨135, by decide⟩ := Fin.ext h135
    subst hj; exact Leaf135.target_pos x hx
  else
  if h136 : j.val = 136 then
    have hj : j = ⟨136, by decide⟩ := Fin.ext h136
    subst hj; exact Leaf136.target_pos x hx
  else
  if h137 : j.val = 137 then
    have hj : j = ⟨137, by decide⟩ := Fin.ext h137
    subst hj; exact Leaf137.target_pos x hx
  else
  if h138 : j.val = 138 then
    have hj : j = ⟨138, by decide⟩ := Fin.ext h138
    subst hj; exact Leaf138.target_pos x hx
  else
  if h139 : j.val = 139 then
    have hj : j = ⟨139, by decide⟩ := Fin.ext h139
    subst hj; exact Leaf139.target_pos x hx
  else
  if h140 : j.val = 140 then
    have hj : j = ⟨140, by decide⟩ := Fin.ext h140
    subst hj; exact Leaf140.target_pos x hx
  else
  if h141 : j.val = 141 then
    have hj : j = ⟨141, by decide⟩ := Fin.ext h141
    subst hj; exact Leaf141.target_pos x hx
  else
  if h142 : j.val = 142 then
    have hj : j = ⟨142, by decide⟩ := Fin.ext h142
    subst hj; exact Leaf142.target_pos x hx
  else
  if h143 : j.val = 143 then
    have hj : j = ⟨143, by decide⟩ := Fin.ext h143
    subst hj; exact Leaf143.target_pos x hx
  else
    omega
private theorem chunkPos9 (j : Fin 646) (hlo : 144 ≤ j.val) (hhi : j.val < 160)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h144 : j.val = 144 then
    have hj : j = ⟨144, by decide⟩ := Fin.ext h144
    subst hj; exact Leaf144.target_pos x hx
  else
  if h145 : j.val = 145 then
    have hj : j = ⟨145, by decide⟩ := Fin.ext h145
    subst hj; exact Leaf145.target_pos x hx
  else
  if h146 : j.val = 146 then
    have hj : j = ⟨146, by decide⟩ := Fin.ext h146
    subst hj; exact Leaf146.target_pos x hx
  else
  if h147 : j.val = 147 then
    have hj : j = ⟨147, by decide⟩ := Fin.ext h147
    subst hj; exact Leaf147.target_pos x hx
  else
  if h148 : j.val = 148 then
    have hj : j = ⟨148, by decide⟩ := Fin.ext h148
    subst hj; exact Leaf148.target_pos x hx
  else
  if h149 : j.val = 149 then
    have hj : j = ⟨149, by decide⟩ := Fin.ext h149
    subst hj; exact Leaf149.target_pos x hx
  else
  if h150 : j.val = 150 then
    have hj : j = ⟨150, by decide⟩ := Fin.ext h150
    subst hj; exact Leaf150.target_pos x hx
  else
  if h151 : j.val = 151 then
    have hj : j = ⟨151, by decide⟩ := Fin.ext h151
    subst hj; exact Leaf151.target_pos x hx
  else
  if h152 : j.val = 152 then
    have hj : j = ⟨152, by decide⟩ := Fin.ext h152
    subst hj; exact Leaf152.target_pos x hx
  else
  if h153 : j.val = 153 then
    have hj : j = ⟨153, by decide⟩ := Fin.ext h153
    subst hj; exact Leaf153.target_pos x hx
  else
  if h154 : j.val = 154 then
    have hj : j = ⟨154, by decide⟩ := Fin.ext h154
    subst hj; exact Leaf154.target_pos x hx
  else
  if h155 : j.val = 155 then
    have hj : j = ⟨155, by decide⟩ := Fin.ext h155
    subst hj; exact Leaf155.target_pos x hx
  else
  if h156 : j.val = 156 then
    have hj : j = ⟨156, by decide⟩ := Fin.ext h156
    subst hj; exact Leaf156.target_pos x hx
  else
  if h157 : j.val = 157 then
    have hj : j = ⟨157, by decide⟩ := Fin.ext h157
    subst hj; exact Leaf157.target_pos x hx
  else
  if h158 : j.val = 158 then
    have hj : j = ⟨158, by decide⟩ := Fin.ext h158
    subst hj; exact Leaf158.target_pos x hx
  else
  if h159 : j.val = 159 then
    have hj : j = ⟨159, by decide⟩ := Fin.ext h159
    subst hj; exact Leaf159.target_pos x hx
  else
    omega
private theorem chunkPos10 (j : Fin 646) (hlo : 160 ≤ j.val) (hhi : j.val < 176)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h160 : j.val = 160 then
    have hj : j = ⟨160, by decide⟩ := Fin.ext h160
    subst hj; exact Leaf160.target_pos x hx
  else
  if h161 : j.val = 161 then
    have hj : j = ⟨161, by decide⟩ := Fin.ext h161
    subst hj; exact Leaf161.target_pos x hx
  else
  if h162 : j.val = 162 then
    have hj : j = ⟨162, by decide⟩ := Fin.ext h162
    subst hj; exact Leaf162.target_pos x hx
  else
  if h163 : j.val = 163 then
    have hj : j = ⟨163, by decide⟩ := Fin.ext h163
    subst hj; exact Leaf163.target_pos x hx
  else
  if h164 : j.val = 164 then
    have hj : j = ⟨164, by decide⟩ := Fin.ext h164
    subst hj; exact Leaf164.target_pos x hx
  else
  if h165 : j.val = 165 then
    have hj : j = ⟨165, by decide⟩ := Fin.ext h165
    subst hj; exact Leaf165.target_pos x hx
  else
  if h166 : j.val = 166 then
    have hj : j = ⟨166, by decide⟩ := Fin.ext h166
    subst hj; exact Leaf166.target_pos x hx
  else
  if h167 : j.val = 167 then
    have hj : j = ⟨167, by decide⟩ := Fin.ext h167
    subst hj; exact Leaf167.target_pos x hx
  else
  if h168 : j.val = 168 then
    have hj : j = ⟨168, by decide⟩ := Fin.ext h168
    subst hj; exact Leaf168.target_pos x hx
  else
  if h169 : j.val = 169 then
    have hj : j = ⟨169, by decide⟩ := Fin.ext h169
    subst hj; exact Leaf169.target_pos x hx
  else
  if h170 : j.val = 170 then
    have hj : j = ⟨170, by decide⟩ := Fin.ext h170
    subst hj; exact Leaf170.target_pos x hx
  else
  if h171 : j.val = 171 then
    have hj : j = ⟨171, by decide⟩ := Fin.ext h171
    subst hj; exact Leaf171.target_pos x hx
  else
  if h172 : j.val = 172 then
    have hj : j = ⟨172, by decide⟩ := Fin.ext h172
    subst hj; exact Leaf172.target_pos x hx
  else
  if h173 : j.val = 173 then
    have hj : j = ⟨173, by decide⟩ := Fin.ext h173
    subst hj; exact Leaf173.target_pos x hx
  else
  if h174 : j.val = 174 then
    have hj : j = ⟨174, by decide⟩ := Fin.ext h174
    subst hj; exact Leaf174.target_pos x hx
  else
  if h175 : j.val = 175 then
    have hj : j = ⟨175, by decide⟩ := Fin.ext h175
    subst hj; exact Leaf175.target_pos x hx
  else
    omega
private theorem chunkPos11 (j : Fin 646) (hlo : 176 ≤ j.val) (hhi : j.val < 192)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h176 : j.val = 176 then
    have hj : j = ⟨176, by decide⟩ := Fin.ext h176
    subst hj; exact Leaf176.target_pos x hx
  else
  if h177 : j.val = 177 then
    have hj : j = ⟨177, by decide⟩ := Fin.ext h177
    subst hj; exact Leaf177.target_pos x hx
  else
  if h178 : j.val = 178 then
    have hj : j = ⟨178, by decide⟩ := Fin.ext h178
    subst hj; exact Leaf178.target_pos x hx
  else
  if h179 : j.val = 179 then
    have hj : j = ⟨179, by decide⟩ := Fin.ext h179
    subst hj; exact Leaf179.target_pos x hx
  else
  if h180 : j.val = 180 then
    have hj : j = ⟨180, by decide⟩ := Fin.ext h180
    subst hj; exact Leaf180.target_pos x hx
  else
  if h181 : j.val = 181 then
    have hj : j = ⟨181, by decide⟩ := Fin.ext h181
    subst hj; exact Leaf181.target_pos x hx
  else
  if h182 : j.val = 182 then
    have hj : j = ⟨182, by decide⟩ := Fin.ext h182
    subst hj; exact Leaf182.target_pos x hx
  else
  if h183 : j.val = 183 then
    have hj : j = ⟨183, by decide⟩ := Fin.ext h183
    subst hj; exact Leaf183.target_pos x hx
  else
  if h184 : j.val = 184 then
    have hj : j = ⟨184, by decide⟩ := Fin.ext h184
    subst hj; exact Leaf184.target_pos x hx
  else
  if h185 : j.val = 185 then
    have hj : j = ⟨185, by decide⟩ := Fin.ext h185
    subst hj; exact Leaf185.target_pos x hx
  else
  if h186 : j.val = 186 then
    have hj : j = ⟨186, by decide⟩ := Fin.ext h186
    subst hj; exact Leaf186.target_pos x hx
  else
  if h187 : j.val = 187 then
    have hj : j = ⟨187, by decide⟩ := Fin.ext h187
    subst hj; exact Leaf187.target_pos x hx
  else
  if h188 : j.val = 188 then
    have hj : j = ⟨188, by decide⟩ := Fin.ext h188
    subst hj; exact Leaf188.target_pos x hx
  else
  if h189 : j.val = 189 then
    have hj : j = ⟨189, by decide⟩ := Fin.ext h189
    subst hj; exact Leaf189.target_pos x hx
  else
  if h190 : j.val = 190 then
    have hj : j = ⟨190, by decide⟩ := Fin.ext h190
    subst hj; exact Leaf190.target_pos x hx
  else
  if h191 : j.val = 191 then
    have hj : j = ⟨191, by decide⟩ := Fin.ext h191
    subst hj; exact Leaf191.target_pos x hx
  else
    omega
private theorem chunkPos12 (j : Fin 646) (hlo : 192 ≤ j.val) (hhi : j.val < 208)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h192 : j.val = 192 then
    have hj : j = ⟨192, by decide⟩ := Fin.ext h192
    subst hj; exact Leaf192.target_pos x hx
  else
  if h193 : j.val = 193 then
    have hj : j = ⟨193, by decide⟩ := Fin.ext h193
    subst hj; exact Leaf193.target_pos x hx
  else
  if h194 : j.val = 194 then
    have hj : j = ⟨194, by decide⟩ := Fin.ext h194
    subst hj; exact Leaf194.target_pos x hx
  else
  if h195 : j.val = 195 then
    have hj : j = ⟨195, by decide⟩ := Fin.ext h195
    subst hj; exact Leaf195.target_pos x hx
  else
  if h196 : j.val = 196 then
    have hj : j = ⟨196, by decide⟩ := Fin.ext h196
    subst hj; exact Leaf196.target_pos x hx
  else
  if h197 : j.val = 197 then
    have hj : j = ⟨197, by decide⟩ := Fin.ext h197
    subst hj; exact Leaf197.target_pos x hx
  else
  if h198 : j.val = 198 then
    have hj : j = ⟨198, by decide⟩ := Fin.ext h198
    subst hj; exact Leaf198.target_pos x hx
  else
  if h199 : j.val = 199 then
    have hj : j = ⟨199, by decide⟩ := Fin.ext h199
    subst hj; exact Leaf199.target_pos x hx
  else
  if h200 : j.val = 200 then
    have hj : j = ⟨200, by decide⟩ := Fin.ext h200
    subst hj; exact Leaf200.target_pos x hx
  else
  if h201 : j.val = 201 then
    have hj : j = ⟨201, by decide⟩ := Fin.ext h201
    subst hj; exact Leaf201.target_pos x hx
  else
  if h202 : j.val = 202 then
    have hj : j = ⟨202, by decide⟩ := Fin.ext h202
    subst hj; exact Leaf202.target_pos x hx
  else
  if h203 : j.val = 203 then
    have hj : j = ⟨203, by decide⟩ := Fin.ext h203
    subst hj; exact Leaf203.target_pos x hx
  else
  if h204 : j.val = 204 then
    have hj : j = ⟨204, by decide⟩ := Fin.ext h204
    subst hj; exact Leaf204.target_pos x hx
  else
  if h205 : j.val = 205 then
    have hj : j = ⟨205, by decide⟩ := Fin.ext h205
    subst hj; exact Leaf205.target_pos x hx
  else
  if h206 : j.val = 206 then
    have hj : j = ⟨206, by decide⟩ := Fin.ext h206
    subst hj; exact Leaf206.target_pos x hx
  else
  if h207 : j.val = 207 then
    have hj : j = ⟨207, by decide⟩ := Fin.ext h207
    subst hj; exact Leaf207.target_pos x hx
  else
    omega
private theorem chunkPos13 (j : Fin 646) (hlo : 208 ≤ j.val) (hhi : j.val < 224)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h208 : j.val = 208 then
    have hj : j = ⟨208, by decide⟩ := Fin.ext h208
    subst hj; exact Leaf208.target_pos x hx
  else
  if h209 : j.val = 209 then
    have hj : j = ⟨209, by decide⟩ := Fin.ext h209
    subst hj; exact Leaf209.target_pos x hx
  else
  if h210 : j.val = 210 then
    have hj : j = ⟨210, by decide⟩ := Fin.ext h210
    subst hj; exact Leaf210.target_pos x hx
  else
  if h211 : j.val = 211 then
    have hj : j = ⟨211, by decide⟩ := Fin.ext h211
    subst hj; exact Leaf211.target_pos x hx
  else
  if h212 : j.val = 212 then
    have hj : j = ⟨212, by decide⟩ := Fin.ext h212
    subst hj; exact Leaf212.target_pos x hx
  else
  if h213 : j.val = 213 then
    have hj : j = ⟨213, by decide⟩ := Fin.ext h213
    subst hj; exact Leaf213.target_pos x hx
  else
  if h214 : j.val = 214 then
    have hj : j = ⟨214, by decide⟩ := Fin.ext h214
    subst hj; exact Leaf214.target_pos x hx
  else
  if h215 : j.val = 215 then
    have hj : j = ⟨215, by decide⟩ := Fin.ext h215
    subst hj; exact Leaf215.target_pos x hx
  else
  if h216 : j.val = 216 then
    have hj : j = ⟨216, by decide⟩ := Fin.ext h216
    subst hj; exact Leaf216.target_pos x hx
  else
  if h217 : j.val = 217 then
    have hj : j = ⟨217, by decide⟩ := Fin.ext h217
    subst hj; exact Leaf217.target_pos x hx
  else
  if h218 : j.val = 218 then
    have hj : j = ⟨218, by decide⟩ := Fin.ext h218
    subst hj; exact Leaf218.target_pos x hx
  else
  if h219 : j.val = 219 then
    have hj : j = ⟨219, by decide⟩ := Fin.ext h219
    subst hj; exact Leaf219.target_pos x hx
  else
  if h220 : j.val = 220 then
    have hj : j = ⟨220, by decide⟩ := Fin.ext h220
    subst hj; exact Leaf220.target_pos x hx
  else
  if h221 : j.val = 221 then
    have hj : j = ⟨221, by decide⟩ := Fin.ext h221
    subst hj; exact Leaf221.target_pos x hx
  else
  if h222 : j.val = 222 then
    have hj : j = ⟨222, by decide⟩ := Fin.ext h222
    subst hj; exact Leaf222.target_pos x hx
  else
  if h223 : j.val = 223 then
    have hj : j = ⟨223, by decide⟩ := Fin.ext h223
    subst hj; exact Leaf223.target_pos x hx
  else
    omega
private theorem chunkPos14 (j : Fin 646) (hlo : 224 ≤ j.val) (hhi : j.val < 240)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h224 : j.val = 224 then
    have hj : j = ⟨224, by decide⟩ := Fin.ext h224
    subst hj; exact Leaf224.target_pos x hx
  else
  if h225 : j.val = 225 then
    have hj : j = ⟨225, by decide⟩ := Fin.ext h225
    subst hj; exact Leaf225.target_pos x hx
  else
  if h226 : j.val = 226 then
    have hj : j = ⟨226, by decide⟩ := Fin.ext h226
    subst hj; exact Leaf226.target_pos x hx
  else
  if h227 : j.val = 227 then
    have hj : j = ⟨227, by decide⟩ := Fin.ext h227
    subst hj; exact Leaf227.target_pos x hx
  else
  if h228 : j.val = 228 then
    have hj : j = ⟨228, by decide⟩ := Fin.ext h228
    subst hj; exact Leaf228.target_pos x hx
  else
  if h229 : j.val = 229 then
    have hj : j = ⟨229, by decide⟩ := Fin.ext h229
    subst hj; exact Leaf229.target_pos x hx
  else
  if h230 : j.val = 230 then
    have hj : j = ⟨230, by decide⟩ := Fin.ext h230
    subst hj; exact Leaf230.target_pos x hx
  else
  if h231 : j.val = 231 then
    have hj : j = ⟨231, by decide⟩ := Fin.ext h231
    subst hj; exact Leaf231.target_pos x hx
  else
  if h232 : j.val = 232 then
    have hj : j = ⟨232, by decide⟩ := Fin.ext h232
    subst hj; exact Leaf232.target_pos x hx
  else
  if h233 : j.val = 233 then
    have hj : j = ⟨233, by decide⟩ := Fin.ext h233
    subst hj; exact Leaf233.target_pos x hx
  else
  if h234 : j.val = 234 then
    have hj : j = ⟨234, by decide⟩ := Fin.ext h234
    subst hj; exact Leaf234.target_pos x hx
  else
  if h235 : j.val = 235 then
    have hj : j = ⟨235, by decide⟩ := Fin.ext h235
    subst hj; exact Leaf235.target_pos x hx
  else
  if h236 : j.val = 236 then
    have hj : j = ⟨236, by decide⟩ := Fin.ext h236
    subst hj; exact Leaf236.target_pos x hx
  else
  if h237 : j.val = 237 then
    have hj : j = ⟨237, by decide⟩ := Fin.ext h237
    subst hj; exact Leaf237.target_pos x hx
  else
  if h238 : j.val = 238 then
    have hj : j = ⟨238, by decide⟩ := Fin.ext h238
    subst hj; exact Leaf238.target_pos x hx
  else
  if h239 : j.val = 239 then
    have hj : j = ⟨239, by decide⟩ := Fin.ext h239
    subst hj; exact Leaf239.target_pos x hx
  else
    omega
private theorem chunkPos15 (j : Fin 646) (hlo : 240 ≤ j.val) (hhi : j.val < 256)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h240 : j.val = 240 then
    have hj : j = ⟨240, by decide⟩ := Fin.ext h240
    subst hj; exact Leaf240.target_pos x hx
  else
  if h241 : j.val = 241 then
    have hj : j = ⟨241, by decide⟩ := Fin.ext h241
    subst hj; exact Leaf241.target_pos x hx
  else
  if h242 : j.val = 242 then
    have hj : j = ⟨242, by decide⟩ := Fin.ext h242
    subst hj; exact Leaf242.target_pos x hx
  else
  if h243 : j.val = 243 then
    have hj : j = ⟨243, by decide⟩ := Fin.ext h243
    subst hj; exact Leaf243.target_pos x hx
  else
  if h244 : j.val = 244 then
    have hj : j = ⟨244, by decide⟩ := Fin.ext h244
    subst hj; exact Leaf244.target_pos x hx
  else
  if h245 : j.val = 245 then
    have hj : j = ⟨245, by decide⟩ := Fin.ext h245
    subst hj; exact Leaf245.target_pos x hx
  else
  if h246 : j.val = 246 then
    have hj : j = ⟨246, by decide⟩ := Fin.ext h246
    subst hj; exact Leaf246.target_pos x hx
  else
  if h247 : j.val = 247 then
    have hj : j = ⟨247, by decide⟩ := Fin.ext h247
    subst hj; exact Leaf247.target_pos x hx
  else
  if h248 : j.val = 248 then
    have hj : j = ⟨248, by decide⟩ := Fin.ext h248
    subst hj; exact Leaf248.target_pos x hx
  else
  if h249 : j.val = 249 then
    have hj : j = ⟨249, by decide⟩ := Fin.ext h249
    subst hj; exact Leaf249.target_pos x hx
  else
  if h250 : j.val = 250 then
    have hj : j = ⟨250, by decide⟩ := Fin.ext h250
    subst hj; exact Leaf250.target_pos x hx
  else
  if h251 : j.val = 251 then
    have hj : j = ⟨251, by decide⟩ := Fin.ext h251
    subst hj; exact Leaf251.target_pos x hx
  else
  if h252 : j.val = 252 then
    have hj : j = ⟨252, by decide⟩ := Fin.ext h252
    subst hj; exact Leaf252.target_pos x hx
  else
  if h253 : j.val = 253 then
    have hj : j = ⟨253, by decide⟩ := Fin.ext h253
    subst hj; exact Leaf253.target_pos x hx
  else
  if h254 : j.val = 254 then
    have hj : j = ⟨254, by decide⟩ := Fin.ext h254
    subst hj; exact Leaf254.target_pos x hx
  else
  if h255 : j.val = 255 then
    have hj : j = ⟨255, by decide⟩ := Fin.ext h255
    subst hj; exact Leaf255.target_pos x hx
  else
    omega
private theorem chunkPos16 (j : Fin 646) (hlo : 256 ≤ j.val) (hhi : j.val < 272)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h256 : j.val = 256 then
    have hj : j = ⟨256, by decide⟩ := Fin.ext h256
    subst hj; exact Leaf256.target_pos x hx
  else
  if h257 : j.val = 257 then
    have hj : j = ⟨257, by decide⟩ := Fin.ext h257
    subst hj; exact Leaf257.target_pos x hx
  else
  if h258 : j.val = 258 then
    have hj : j = ⟨258, by decide⟩ := Fin.ext h258
    subst hj; exact Leaf258.target_pos x hx
  else
  if h259 : j.val = 259 then
    have hj : j = ⟨259, by decide⟩ := Fin.ext h259
    subst hj; exact Leaf259.target_pos x hx
  else
  if h260 : j.val = 260 then
    have hj : j = ⟨260, by decide⟩ := Fin.ext h260
    subst hj; exact Leaf260.target_pos x hx
  else
  if h261 : j.val = 261 then
    have hj : j = ⟨261, by decide⟩ := Fin.ext h261
    subst hj; exact Leaf261.target_pos x hx
  else
  if h262 : j.val = 262 then
    have hj : j = ⟨262, by decide⟩ := Fin.ext h262
    subst hj; exact Leaf262.target_pos x hx
  else
  if h263 : j.val = 263 then
    have hj : j = ⟨263, by decide⟩ := Fin.ext h263
    subst hj; exact Leaf263.target_pos x hx
  else
  if h264 : j.val = 264 then
    have hj : j = ⟨264, by decide⟩ := Fin.ext h264
    subst hj; exact Leaf264.target_pos x hx
  else
  if h265 : j.val = 265 then
    have hj : j = ⟨265, by decide⟩ := Fin.ext h265
    subst hj; exact Leaf265.target_pos x hx
  else
  if h266 : j.val = 266 then
    have hj : j = ⟨266, by decide⟩ := Fin.ext h266
    subst hj; exact Leaf266.target_pos x hx
  else
  if h267 : j.val = 267 then
    have hj : j = ⟨267, by decide⟩ := Fin.ext h267
    subst hj; exact Leaf267.target_pos x hx
  else
  if h268 : j.val = 268 then
    have hj : j = ⟨268, by decide⟩ := Fin.ext h268
    subst hj; exact Leaf268.target_pos x hx
  else
  if h269 : j.val = 269 then
    have hj : j = ⟨269, by decide⟩ := Fin.ext h269
    subst hj; exact Leaf269.target_pos x hx
  else
  if h270 : j.val = 270 then
    have hj : j = ⟨270, by decide⟩ := Fin.ext h270
    subst hj; exact Leaf270.target_pos x hx
  else
  if h271 : j.val = 271 then
    have hj : j = ⟨271, by decide⟩ := Fin.ext h271
    subst hj; exact Leaf271.target_pos x hx
  else
    omega
private theorem chunkPos17 (j : Fin 646) (hlo : 272 ≤ j.val) (hhi : j.val < 288)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h272 : j.val = 272 then
    have hj : j = ⟨272, by decide⟩ := Fin.ext h272
    subst hj; exact Leaf272.target_pos x hx
  else
  if h273 : j.val = 273 then
    have hj : j = ⟨273, by decide⟩ := Fin.ext h273
    subst hj; exact Leaf273.target_pos x hx
  else
  if h274 : j.val = 274 then
    have hj : j = ⟨274, by decide⟩ := Fin.ext h274
    subst hj; exact Leaf274.target_pos x hx
  else
  if h275 : j.val = 275 then
    have hj : j = ⟨275, by decide⟩ := Fin.ext h275
    subst hj; exact Leaf275.target_pos x hx
  else
  if h276 : j.val = 276 then
    have hj : j = ⟨276, by decide⟩ := Fin.ext h276
    subst hj; exact Leaf276.target_pos x hx
  else
  if h277 : j.val = 277 then
    have hj : j = ⟨277, by decide⟩ := Fin.ext h277
    subst hj; exact Leaf277.target_pos x hx
  else
  if h278 : j.val = 278 then
    have hj : j = ⟨278, by decide⟩ := Fin.ext h278
    subst hj; exact Leaf278.target_pos x hx
  else
  if h279 : j.val = 279 then
    have hj : j = ⟨279, by decide⟩ := Fin.ext h279
    subst hj; exact Leaf279.target_pos x hx
  else
  if h280 : j.val = 280 then
    have hj : j = ⟨280, by decide⟩ := Fin.ext h280
    subst hj; exact Leaf280.target_pos x hx
  else
  if h281 : j.val = 281 then
    have hj : j = ⟨281, by decide⟩ := Fin.ext h281
    subst hj; exact Leaf281.target_pos x hx
  else
  if h282 : j.val = 282 then
    have hj : j = ⟨282, by decide⟩ := Fin.ext h282
    subst hj; exact Leaf282.target_pos x hx
  else
  if h283 : j.val = 283 then
    have hj : j = ⟨283, by decide⟩ := Fin.ext h283
    subst hj; exact Leaf283.target_pos x hx
  else
  if h284 : j.val = 284 then
    have hj : j = ⟨284, by decide⟩ := Fin.ext h284
    subst hj; exact Leaf284.target_pos x hx
  else
  if h285 : j.val = 285 then
    have hj : j = ⟨285, by decide⟩ := Fin.ext h285
    subst hj; exact Leaf285.target_pos x hx
  else
  if h286 : j.val = 286 then
    have hj : j = ⟨286, by decide⟩ := Fin.ext h286
    subst hj; exact Leaf286.target_pos x hx
  else
  if h287 : j.val = 287 then
    have hj : j = ⟨287, by decide⟩ := Fin.ext h287
    subst hj; exact Leaf287.target_pos x hx
  else
    omega
private theorem chunkPos18 (j : Fin 646) (hlo : 288 ≤ j.val) (hhi : j.val < 304)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h288 : j.val = 288 then
    have hj : j = ⟨288, by decide⟩ := Fin.ext h288
    subst hj; exact Leaf288.target_pos x hx
  else
  if h289 : j.val = 289 then
    have hj : j = ⟨289, by decide⟩ := Fin.ext h289
    subst hj; exact Leaf289.target_pos x hx
  else
  if h290 : j.val = 290 then
    have hj : j = ⟨290, by decide⟩ := Fin.ext h290
    subst hj; exact Leaf290.target_pos x hx
  else
  if h291 : j.val = 291 then
    have hj : j = ⟨291, by decide⟩ := Fin.ext h291
    subst hj; exact Leaf291.target_pos x hx
  else
  if h292 : j.val = 292 then
    have hj : j = ⟨292, by decide⟩ := Fin.ext h292
    subst hj; exact Leaf292.target_pos x hx
  else
  if h293 : j.val = 293 then
    have hj : j = ⟨293, by decide⟩ := Fin.ext h293
    subst hj; exact Leaf293.target_pos x hx
  else
  if h294 : j.val = 294 then
    have hj : j = ⟨294, by decide⟩ := Fin.ext h294
    subst hj; exact Leaf294.target_pos x hx
  else
  if h295 : j.val = 295 then
    have hj : j = ⟨295, by decide⟩ := Fin.ext h295
    subst hj; exact Leaf295.target_pos x hx
  else
  if h296 : j.val = 296 then
    have hj : j = ⟨296, by decide⟩ := Fin.ext h296
    subst hj; exact Leaf296.target_pos x hx
  else
  if h297 : j.val = 297 then
    have hj : j = ⟨297, by decide⟩ := Fin.ext h297
    subst hj; exact Leaf297.target_pos x hx
  else
  if h298 : j.val = 298 then
    have hj : j = ⟨298, by decide⟩ := Fin.ext h298
    subst hj; exact Leaf298.target_pos x hx
  else
  if h299 : j.val = 299 then
    have hj : j = ⟨299, by decide⟩ := Fin.ext h299
    subst hj; exact Leaf299.target_pos x hx
  else
  if h300 : j.val = 300 then
    have hj : j = ⟨300, by decide⟩ := Fin.ext h300
    subst hj; exact Leaf300.target_pos x hx
  else
  if h301 : j.val = 301 then
    have hj : j = ⟨301, by decide⟩ := Fin.ext h301
    subst hj; exact Leaf301.target_pos x hx
  else
  if h302 : j.val = 302 then
    have hj : j = ⟨302, by decide⟩ := Fin.ext h302
    subst hj; exact Leaf302.target_pos x hx
  else
  if h303 : j.val = 303 then
    have hj : j = ⟨303, by decide⟩ := Fin.ext h303
    subst hj; exact Leaf303.target_pos x hx
  else
    omega
private theorem chunkPos19 (j : Fin 646) (hlo : 304 ≤ j.val) (hhi : j.val < 320)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h304 : j.val = 304 then
    have hj : j = ⟨304, by decide⟩ := Fin.ext h304
    subst hj; exact Leaf304.target_pos x hx
  else
  if h305 : j.val = 305 then
    have hj : j = ⟨305, by decide⟩ := Fin.ext h305
    subst hj; exact Leaf305.target_pos x hx
  else
  if h306 : j.val = 306 then
    have hj : j = ⟨306, by decide⟩ := Fin.ext h306
    subst hj; exact Leaf306.target_pos x hx
  else
  if h307 : j.val = 307 then
    have hj : j = ⟨307, by decide⟩ := Fin.ext h307
    subst hj; exact Leaf307.target_pos x hx
  else
  if h308 : j.val = 308 then
    have hj : j = ⟨308, by decide⟩ := Fin.ext h308
    subst hj; exact Leaf308.target_pos x hx
  else
  if h309 : j.val = 309 then
    have hj : j = ⟨309, by decide⟩ := Fin.ext h309
    subst hj; exact Leaf309.target_pos x hx
  else
  if h310 : j.val = 310 then
    have hj : j = ⟨310, by decide⟩ := Fin.ext h310
    subst hj; exact Leaf310.target_pos x hx
  else
  if h311 : j.val = 311 then
    have hj : j = ⟨311, by decide⟩ := Fin.ext h311
    subst hj; exact Leaf311.target_pos x hx
  else
  if h312 : j.val = 312 then
    have hj : j = ⟨312, by decide⟩ := Fin.ext h312
    subst hj; exact Leaf312.target_pos x hx
  else
  if h313 : j.val = 313 then
    have hj : j = ⟨313, by decide⟩ := Fin.ext h313
    subst hj; exact Leaf313.target_pos x hx
  else
  if h314 : j.val = 314 then
    have hj : j = ⟨314, by decide⟩ := Fin.ext h314
    subst hj; exact Leaf314.target_pos x hx
  else
  if h315 : j.val = 315 then
    have hj : j = ⟨315, by decide⟩ := Fin.ext h315
    subst hj; exact Leaf315.target_pos x hx
  else
  if h316 : j.val = 316 then
    have hj : j = ⟨316, by decide⟩ := Fin.ext h316
    subst hj; exact Leaf316.target_pos x hx
  else
  if h317 : j.val = 317 then
    have hj : j = ⟨317, by decide⟩ := Fin.ext h317
    subst hj; exact Leaf317.target_pos x hx
  else
  if h318 : j.val = 318 then
    have hj : j = ⟨318, by decide⟩ := Fin.ext h318
    subst hj; exact Leaf318.target_pos x hx
  else
  if h319 : j.val = 319 then
    have hj : j = ⟨319, by decide⟩ := Fin.ext h319
    subst hj; exact Leaf319.target_pos x hx
  else
    omega
private theorem chunkPos20 (j : Fin 646) (hlo : 320 ≤ j.val) (hhi : j.val < 336)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h320 : j.val = 320 then
    have hj : j = ⟨320, by decide⟩ := Fin.ext h320
    subst hj; exact Leaf320.target_pos x hx
  else
  if h321 : j.val = 321 then
    have hj : j = ⟨321, by decide⟩ := Fin.ext h321
    subst hj; exact Leaf321.target_pos x hx
  else
  if h322 : j.val = 322 then
    have hj : j = ⟨322, by decide⟩ := Fin.ext h322
    subst hj; exact Leaf322.target_pos x hx
  else
  if h323 : j.val = 323 then
    have hj : j = ⟨323, by decide⟩ := Fin.ext h323
    subst hj; exact Leaf323.target_pos x hx
  else
  if h324 : j.val = 324 then
    have hj : j = ⟨324, by decide⟩ := Fin.ext h324
    subst hj; exact Leaf324.target_pos x hx
  else
  if h325 : j.val = 325 then
    have hj : j = ⟨325, by decide⟩ := Fin.ext h325
    subst hj; exact Leaf325.target_pos x hx
  else
  if h326 : j.val = 326 then
    have hj : j = ⟨326, by decide⟩ := Fin.ext h326
    subst hj; exact Leaf326.target_pos x hx
  else
  if h327 : j.val = 327 then
    have hj : j = ⟨327, by decide⟩ := Fin.ext h327
    subst hj; exact Leaf327.target_pos x hx
  else
  if h328 : j.val = 328 then
    have hj : j = ⟨328, by decide⟩ := Fin.ext h328
    subst hj; exact Leaf328.target_pos x hx
  else
  if h329 : j.val = 329 then
    have hj : j = ⟨329, by decide⟩ := Fin.ext h329
    subst hj; exact Leaf329.target_pos x hx
  else
  if h330 : j.val = 330 then
    have hj : j = ⟨330, by decide⟩ := Fin.ext h330
    subst hj; exact Leaf330.target_pos x hx
  else
  if h331 : j.val = 331 then
    have hj : j = ⟨331, by decide⟩ := Fin.ext h331
    subst hj; exact Leaf331.target_pos x hx
  else
  if h332 : j.val = 332 then
    have hj : j = ⟨332, by decide⟩ := Fin.ext h332
    subst hj; exact Leaf332.target_pos x hx
  else
  if h333 : j.val = 333 then
    have hj : j = ⟨333, by decide⟩ := Fin.ext h333
    subst hj; exact Leaf333.target_pos x hx
  else
  if h334 : j.val = 334 then
    have hj : j = ⟨334, by decide⟩ := Fin.ext h334
    subst hj; exact Leaf334.target_pos x hx
  else
  if h335 : j.val = 335 then
    have hj : j = ⟨335, by decide⟩ := Fin.ext h335
    subst hj; exact Leaf335.target_pos x hx
  else
    omega
private theorem chunkPos21 (j : Fin 646) (hlo : 336 ≤ j.val) (hhi : j.val < 352)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h336 : j.val = 336 then
    have hj : j = ⟨336, by decide⟩ := Fin.ext h336
    subst hj; exact Leaf336.target_pos x hx
  else
  if h337 : j.val = 337 then
    have hj : j = ⟨337, by decide⟩ := Fin.ext h337
    subst hj; exact Leaf337.target_pos x hx
  else
  if h338 : j.val = 338 then
    have hj : j = ⟨338, by decide⟩ := Fin.ext h338
    subst hj; exact Leaf338.target_pos x hx
  else
  if h339 : j.val = 339 then
    have hj : j = ⟨339, by decide⟩ := Fin.ext h339
    subst hj; exact Leaf339.target_pos x hx
  else
  if h340 : j.val = 340 then
    have hj : j = ⟨340, by decide⟩ := Fin.ext h340
    subst hj; exact Leaf340.target_pos x hx
  else
  if h341 : j.val = 341 then
    have hj : j = ⟨341, by decide⟩ := Fin.ext h341
    subst hj; exact Leaf341.target_pos x hx
  else
  if h342 : j.val = 342 then
    have hj : j = ⟨342, by decide⟩ := Fin.ext h342
    subst hj; exact Leaf342.target_pos x hx
  else
  if h343 : j.val = 343 then
    have hj : j = ⟨343, by decide⟩ := Fin.ext h343
    subst hj; exact Leaf343.target_pos x hx
  else
  if h344 : j.val = 344 then
    have hj : j = ⟨344, by decide⟩ := Fin.ext h344
    subst hj; exact Leaf344.target_pos x hx
  else
  if h345 : j.val = 345 then
    have hj : j = ⟨345, by decide⟩ := Fin.ext h345
    subst hj; exact Leaf345.target_pos x hx
  else
  if h346 : j.val = 346 then
    have hj : j = ⟨346, by decide⟩ := Fin.ext h346
    subst hj; exact Leaf346.target_pos x hx
  else
  if h347 : j.val = 347 then
    have hj : j = ⟨347, by decide⟩ := Fin.ext h347
    subst hj; exact Leaf347.target_pos x hx
  else
  if h348 : j.val = 348 then
    have hj : j = ⟨348, by decide⟩ := Fin.ext h348
    subst hj; exact Leaf348.target_pos x hx
  else
  if h349 : j.val = 349 then
    have hj : j = ⟨349, by decide⟩ := Fin.ext h349
    subst hj; exact Leaf349.target_pos x hx
  else
  if h350 : j.val = 350 then
    have hj : j = ⟨350, by decide⟩ := Fin.ext h350
    subst hj; exact Leaf350.target_pos x hx
  else
  if h351 : j.val = 351 then
    have hj : j = ⟨351, by decide⟩ := Fin.ext h351
    subst hj; exact Leaf351.target_pos x hx
  else
    omega
private theorem chunkPos22 (j : Fin 646) (hlo : 352 ≤ j.val) (hhi : j.val < 368)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h352 : j.val = 352 then
    have hj : j = ⟨352, by decide⟩ := Fin.ext h352
    subst hj; exact Leaf352.target_pos x hx
  else
  if h353 : j.val = 353 then
    have hj : j = ⟨353, by decide⟩ := Fin.ext h353
    subst hj; exact Leaf353.target_pos x hx
  else
  if h354 : j.val = 354 then
    have hj : j = ⟨354, by decide⟩ := Fin.ext h354
    subst hj; exact Leaf354.target_pos x hx
  else
  if h355 : j.val = 355 then
    have hj : j = ⟨355, by decide⟩ := Fin.ext h355
    subst hj; exact Leaf355.target_pos x hx
  else
  if h356 : j.val = 356 then
    have hj : j = ⟨356, by decide⟩ := Fin.ext h356
    subst hj; exact Leaf356.target_pos x hx
  else
  if h357 : j.val = 357 then
    have hj : j = ⟨357, by decide⟩ := Fin.ext h357
    subst hj; exact Leaf357.target_pos x hx
  else
  if h358 : j.val = 358 then
    have hj : j = ⟨358, by decide⟩ := Fin.ext h358
    subst hj; exact Leaf358.target_pos x hx
  else
  if h359 : j.val = 359 then
    have hj : j = ⟨359, by decide⟩ := Fin.ext h359
    subst hj; exact Leaf359.target_pos x hx
  else
  if h360 : j.val = 360 then
    have hj : j = ⟨360, by decide⟩ := Fin.ext h360
    subst hj; exact Leaf360.target_pos x hx
  else
  if h361 : j.val = 361 then
    have hj : j = ⟨361, by decide⟩ := Fin.ext h361
    subst hj; exact Leaf361.target_pos x hx
  else
  if h362 : j.val = 362 then
    have hj : j = ⟨362, by decide⟩ := Fin.ext h362
    subst hj; exact Leaf362.target_pos x hx
  else
  if h363 : j.val = 363 then
    have hj : j = ⟨363, by decide⟩ := Fin.ext h363
    subst hj; exact Leaf363.target_pos x hx
  else
  if h364 : j.val = 364 then
    have hj : j = ⟨364, by decide⟩ := Fin.ext h364
    subst hj; exact Leaf364.target_pos x hx
  else
  if h365 : j.val = 365 then
    have hj : j = ⟨365, by decide⟩ := Fin.ext h365
    subst hj; exact Leaf365.target_pos x hx
  else
  if h366 : j.val = 366 then
    have hj : j = ⟨366, by decide⟩ := Fin.ext h366
    subst hj; exact Leaf366.target_pos x hx
  else
  if h367 : j.val = 367 then
    have hj : j = ⟨367, by decide⟩ := Fin.ext h367
    subst hj; exact Leaf367.target_pos x hx
  else
    omega
private theorem chunkPos23 (j : Fin 646) (hlo : 368 ≤ j.val) (hhi : j.val < 384)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h368 : j.val = 368 then
    have hj : j = ⟨368, by decide⟩ := Fin.ext h368
    subst hj; exact Leaf368.target_pos x hx
  else
  if h369 : j.val = 369 then
    have hj : j = ⟨369, by decide⟩ := Fin.ext h369
    subst hj; exact Leaf369.target_pos x hx
  else
  if h370 : j.val = 370 then
    have hj : j = ⟨370, by decide⟩ := Fin.ext h370
    subst hj; exact Leaf370.target_pos x hx
  else
  if h371 : j.val = 371 then
    have hj : j = ⟨371, by decide⟩ := Fin.ext h371
    subst hj; exact Leaf371.target_pos x hx
  else
  if h372 : j.val = 372 then
    have hj : j = ⟨372, by decide⟩ := Fin.ext h372
    subst hj; exact Leaf372.target_pos x hx
  else
  if h373 : j.val = 373 then
    have hj : j = ⟨373, by decide⟩ := Fin.ext h373
    subst hj; exact Leaf373.target_pos x hx
  else
  if h374 : j.val = 374 then
    have hj : j = ⟨374, by decide⟩ := Fin.ext h374
    subst hj; exact Leaf374.target_pos x hx
  else
  if h375 : j.val = 375 then
    have hj : j = ⟨375, by decide⟩ := Fin.ext h375
    subst hj; exact Leaf375.target_pos x hx
  else
  if h376 : j.val = 376 then
    have hj : j = ⟨376, by decide⟩ := Fin.ext h376
    subst hj; exact Leaf376.target_pos x hx
  else
  if h377 : j.val = 377 then
    have hj : j = ⟨377, by decide⟩ := Fin.ext h377
    subst hj; exact Leaf377.target_pos x hx
  else
  if h378 : j.val = 378 then
    have hj : j = ⟨378, by decide⟩ := Fin.ext h378
    subst hj; exact Leaf378.target_pos x hx
  else
  if h379 : j.val = 379 then
    have hj : j = ⟨379, by decide⟩ := Fin.ext h379
    subst hj; exact Leaf379.target_pos x hx
  else
  if h380 : j.val = 380 then
    have hj : j = ⟨380, by decide⟩ := Fin.ext h380
    subst hj; exact Leaf380.target_pos x hx
  else
  if h381 : j.val = 381 then
    have hj : j = ⟨381, by decide⟩ := Fin.ext h381
    subst hj; exact Leaf381.target_pos x hx
  else
  if h382 : j.val = 382 then
    have hj : j = ⟨382, by decide⟩ := Fin.ext h382
    subst hj; exact Leaf382.target_pos x hx
  else
  if h383 : j.val = 383 then
    have hj : j = ⟨383, by decide⟩ := Fin.ext h383
    subst hj; exact Leaf383.target_pos x hx
  else
    omega
private theorem chunkPos24 (j : Fin 646) (hlo : 384 ≤ j.val) (hhi : j.val < 400)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h384 : j.val = 384 then
    have hj : j = ⟨384, by decide⟩ := Fin.ext h384
    subst hj; exact Leaf384.target_pos x hx
  else
  if h385 : j.val = 385 then
    have hj : j = ⟨385, by decide⟩ := Fin.ext h385
    subst hj; exact Leaf385.target_pos x hx
  else
  if h386 : j.val = 386 then
    have hj : j = ⟨386, by decide⟩ := Fin.ext h386
    subst hj; exact Leaf386.target_pos x hx
  else
  if h387 : j.val = 387 then
    have hj : j = ⟨387, by decide⟩ := Fin.ext h387
    subst hj; exact Leaf387.target_pos x hx
  else
  if h388 : j.val = 388 then
    have hj : j = ⟨388, by decide⟩ := Fin.ext h388
    subst hj; exact Leaf388.target_pos x hx
  else
  if h389 : j.val = 389 then
    have hj : j = ⟨389, by decide⟩ := Fin.ext h389
    subst hj; exact Leaf389.target_pos x hx
  else
  if h390 : j.val = 390 then
    have hj : j = ⟨390, by decide⟩ := Fin.ext h390
    subst hj; exact Leaf390.target_pos x hx
  else
  if h391 : j.val = 391 then
    have hj : j = ⟨391, by decide⟩ := Fin.ext h391
    subst hj; exact Leaf391.target_pos x hx
  else
  if h392 : j.val = 392 then
    have hj : j = ⟨392, by decide⟩ := Fin.ext h392
    subst hj; exact Leaf392.target_pos x hx
  else
  if h393 : j.val = 393 then
    have hj : j = ⟨393, by decide⟩ := Fin.ext h393
    subst hj; exact Leaf393.target_pos x hx
  else
  if h394 : j.val = 394 then
    have hj : j = ⟨394, by decide⟩ := Fin.ext h394
    subst hj; exact Leaf394.target_pos x hx
  else
  if h395 : j.val = 395 then
    have hj : j = ⟨395, by decide⟩ := Fin.ext h395
    subst hj; exact Leaf395.target_pos x hx
  else
  if h396 : j.val = 396 then
    have hj : j = ⟨396, by decide⟩ := Fin.ext h396
    subst hj; exact Leaf396.target_pos x hx
  else
  if h397 : j.val = 397 then
    have hj : j = ⟨397, by decide⟩ := Fin.ext h397
    subst hj; exact Leaf397.target_pos x hx
  else
  if h398 : j.val = 398 then
    have hj : j = ⟨398, by decide⟩ := Fin.ext h398
    subst hj; exact Leaf398.target_pos x hx
  else
  if h399 : j.val = 399 then
    have hj : j = ⟨399, by decide⟩ := Fin.ext h399
    subst hj; exact Leaf399.target_pos x hx
  else
    omega
private theorem chunkPos25 (j : Fin 646) (hlo : 400 ≤ j.val) (hhi : j.val < 416)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h400 : j.val = 400 then
    have hj : j = ⟨400, by decide⟩ := Fin.ext h400
    subst hj; exact Leaf400.target_pos x hx
  else
  if h401 : j.val = 401 then
    have hj : j = ⟨401, by decide⟩ := Fin.ext h401
    subst hj; exact Leaf401.target_pos x hx
  else
  if h402 : j.val = 402 then
    have hj : j = ⟨402, by decide⟩ := Fin.ext h402
    subst hj; exact Leaf402.target_pos x hx
  else
  if h403 : j.val = 403 then
    have hj : j = ⟨403, by decide⟩ := Fin.ext h403
    subst hj; exact Leaf403.target_pos x hx
  else
  if h404 : j.val = 404 then
    have hj : j = ⟨404, by decide⟩ := Fin.ext h404
    subst hj; exact Leaf404.target_pos x hx
  else
  if h405 : j.val = 405 then
    have hj : j = ⟨405, by decide⟩ := Fin.ext h405
    subst hj; exact Leaf405.target_pos x hx
  else
  if h406 : j.val = 406 then
    have hj : j = ⟨406, by decide⟩ := Fin.ext h406
    subst hj; exact Leaf406.target_pos x hx
  else
  if h407 : j.val = 407 then
    have hj : j = ⟨407, by decide⟩ := Fin.ext h407
    subst hj; exact Leaf407.target_pos x hx
  else
  if h408 : j.val = 408 then
    have hj : j = ⟨408, by decide⟩ := Fin.ext h408
    subst hj; exact Leaf408.target_pos x hx
  else
  if h409 : j.val = 409 then
    have hj : j = ⟨409, by decide⟩ := Fin.ext h409
    subst hj; exact Leaf409.target_pos x hx
  else
  if h410 : j.val = 410 then
    have hj : j = ⟨410, by decide⟩ := Fin.ext h410
    subst hj; exact Leaf410.target_pos x hx
  else
  if h411 : j.val = 411 then
    have hj : j = ⟨411, by decide⟩ := Fin.ext h411
    subst hj; exact Leaf411.target_pos x hx
  else
  if h412 : j.val = 412 then
    have hj : j = ⟨412, by decide⟩ := Fin.ext h412
    subst hj; exact Leaf412.target_pos x hx
  else
  if h413 : j.val = 413 then
    have hj : j = ⟨413, by decide⟩ := Fin.ext h413
    subst hj; exact Leaf413.target_pos x hx
  else
  if h414 : j.val = 414 then
    have hj : j = ⟨414, by decide⟩ := Fin.ext h414
    subst hj; exact Leaf414.target_pos x hx
  else
  if h415 : j.val = 415 then
    have hj : j = ⟨415, by decide⟩ := Fin.ext h415
    subst hj; exact Leaf415.target_pos x hx
  else
    omega
private theorem chunkPos26 (j : Fin 646) (hlo : 416 ≤ j.val) (hhi : j.val < 432)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h416 : j.val = 416 then
    have hj : j = ⟨416, by decide⟩ := Fin.ext h416
    subst hj; exact Leaf416.target_pos x hx
  else
  if h417 : j.val = 417 then
    have hj : j = ⟨417, by decide⟩ := Fin.ext h417
    subst hj; exact Leaf417.target_pos x hx
  else
  if h418 : j.val = 418 then
    have hj : j = ⟨418, by decide⟩ := Fin.ext h418
    subst hj; exact Leaf418.target_pos x hx
  else
  if h419 : j.val = 419 then
    have hj : j = ⟨419, by decide⟩ := Fin.ext h419
    subst hj; exact Leaf419.target_pos x hx
  else
  if h420 : j.val = 420 then
    have hj : j = ⟨420, by decide⟩ := Fin.ext h420
    subst hj; exact Leaf420.target_pos x hx
  else
  if h421 : j.val = 421 then
    have hj : j = ⟨421, by decide⟩ := Fin.ext h421
    subst hj; exact Leaf421.target_pos x hx
  else
  if h422 : j.val = 422 then
    have hj : j = ⟨422, by decide⟩ := Fin.ext h422
    subst hj; exact Leaf422.target_pos x hx
  else
  if h423 : j.val = 423 then
    have hj : j = ⟨423, by decide⟩ := Fin.ext h423
    subst hj; exact Leaf423.target_pos x hx
  else
  if h424 : j.val = 424 then
    have hj : j = ⟨424, by decide⟩ := Fin.ext h424
    subst hj; exact Leaf424.target_pos x hx
  else
  if h425 : j.val = 425 then
    have hj : j = ⟨425, by decide⟩ := Fin.ext h425
    subst hj; exact Leaf425.target_pos x hx
  else
  if h426 : j.val = 426 then
    have hj : j = ⟨426, by decide⟩ := Fin.ext h426
    subst hj; exact Leaf426.target_pos x hx
  else
  if h427 : j.val = 427 then
    have hj : j = ⟨427, by decide⟩ := Fin.ext h427
    subst hj; exact Leaf427.target_pos x hx
  else
  if h428 : j.val = 428 then
    have hj : j = ⟨428, by decide⟩ := Fin.ext h428
    subst hj; exact Leaf428.target_pos x hx
  else
  if h429 : j.val = 429 then
    have hj : j = ⟨429, by decide⟩ := Fin.ext h429
    subst hj; exact Leaf429.target_pos x hx
  else
  if h430 : j.val = 430 then
    have hj : j = ⟨430, by decide⟩ := Fin.ext h430
    subst hj; exact Leaf430.target_pos x hx
  else
  if h431 : j.val = 431 then
    have hj : j = ⟨431, by decide⟩ := Fin.ext h431
    subst hj; exact Leaf431.target_pos x hx
  else
    omega
private theorem chunkPos27 (j : Fin 646) (hlo : 432 ≤ j.val) (hhi : j.val < 448)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h432 : j.val = 432 then
    have hj : j = ⟨432, by decide⟩ := Fin.ext h432
    subst hj; exact Leaf432.target_pos x hx
  else
  if h433 : j.val = 433 then
    have hj : j = ⟨433, by decide⟩ := Fin.ext h433
    subst hj; exact Leaf433.target_pos x hx
  else
  if h434 : j.val = 434 then
    have hj : j = ⟨434, by decide⟩ := Fin.ext h434
    subst hj; exact Leaf434.target_pos x hx
  else
  if h435 : j.val = 435 then
    have hj : j = ⟨435, by decide⟩ := Fin.ext h435
    subst hj; exact Leaf435.target_pos x hx
  else
  if h436 : j.val = 436 then
    have hj : j = ⟨436, by decide⟩ := Fin.ext h436
    subst hj; exact Leaf436.target_pos x hx
  else
  if h437 : j.val = 437 then
    have hj : j = ⟨437, by decide⟩ := Fin.ext h437
    subst hj; exact Leaf437.target_pos x hx
  else
  if h438 : j.val = 438 then
    have hj : j = ⟨438, by decide⟩ := Fin.ext h438
    subst hj; exact Leaf438.target_pos x hx
  else
  if h439 : j.val = 439 then
    have hj : j = ⟨439, by decide⟩ := Fin.ext h439
    subst hj; exact Leaf439.target_pos x hx
  else
  if h440 : j.val = 440 then
    have hj : j = ⟨440, by decide⟩ := Fin.ext h440
    subst hj; exact Leaf440.target_pos x hx
  else
  if h441 : j.val = 441 then
    have hj : j = ⟨441, by decide⟩ := Fin.ext h441
    subst hj; exact Leaf441.target_pos x hx
  else
  if h442 : j.val = 442 then
    have hj : j = ⟨442, by decide⟩ := Fin.ext h442
    subst hj; exact Leaf442.target_pos x hx
  else
  if h443 : j.val = 443 then
    have hj : j = ⟨443, by decide⟩ := Fin.ext h443
    subst hj; exact Leaf443.target_pos x hx
  else
  if h444 : j.val = 444 then
    have hj : j = ⟨444, by decide⟩ := Fin.ext h444
    subst hj; exact Leaf444.target_pos x hx
  else
  if h445 : j.val = 445 then
    have hj : j = ⟨445, by decide⟩ := Fin.ext h445
    subst hj; exact Leaf445.target_pos x hx
  else
  if h446 : j.val = 446 then
    have hj : j = ⟨446, by decide⟩ := Fin.ext h446
    subst hj; exact Leaf446.target_pos x hx
  else
  if h447 : j.val = 447 then
    have hj : j = ⟨447, by decide⟩ := Fin.ext h447
    subst hj; exact Leaf447.target_pos x hx
  else
    omega
private theorem chunkPos28 (j : Fin 646) (hlo : 448 ≤ j.val) (hhi : j.val < 464)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h448 : j.val = 448 then
    have hj : j = ⟨448, by decide⟩ := Fin.ext h448
    subst hj; exact Leaf448.target_pos x hx
  else
  if h449 : j.val = 449 then
    have hj : j = ⟨449, by decide⟩ := Fin.ext h449
    subst hj; exact Leaf449.target_pos x hx
  else
  if h450 : j.val = 450 then
    have hj : j = ⟨450, by decide⟩ := Fin.ext h450
    subst hj; exact Leaf450.target_pos x hx
  else
  if h451 : j.val = 451 then
    have hj : j = ⟨451, by decide⟩ := Fin.ext h451
    subst hj; exact Leaf451.target_pos x hx
  else
  if h452 : j.val = 452 then
    have hj : j = ⟨452, by decide⟩ := Fin.ext h452
    subst hj; exact Leaf452.target_pos x hx
  else
  if h453 : j.val = 453 then
    have hj : j = ⟨453, by decide⟩ := Fin.ext h453
    subst hj; exact Leaf453.target_pos x hx
  else
  if h454 : j.val = 454 then
    have hj : j = ⟨454, by decide⟩ := Fin.ext h454
    subst hj; exact Leaf454.target_pos x hx
  else
  if h455 : j.val = 455 then
    have hj : j = ⟨455, by decide⟩ := Fin.ext h455
    subst hj; exact Leaf455.target_pos x hx
  else
  if h456 : j.val = 456 then
    have hj : j = ⟨456, by decide⟩ := Fin.ext h456
    subst hj; exact Leaf456.target_pos x hx
  else
  if h457 : j.val = 457 then
    have hj : j = ⟨457, by decide⟩ := Fin.ext h457
    subst hj; exact Leaf457.target_pos x hx
  else
  if h458 : j.val = 458 then
    have hj : j = ⟨458, by decide⟩ := Fin.ext h458
    subst hj; exact Leaf458.target_pos x hx
  else
  if h459 : j.val = 459 then
    have hj : j = ⟨459, by decide⟩ := Fin.ext h459
    subst hj; exact Leaf459.target_pos x hx
  else
  if h460 : j.val = 460 then
    have hj : j = ⟨460, by decide⟩ := Fin.ext h460
    subst hj; exact Leaf460.target_pos x hx
  else
  if h461 : j.val = 461 then
    have hj : j = ⟨461, by decide⟩ := Fin.ext h461
    subst hj; exact Leaf461.target_pos x hx
  else
  if h462 : j.val = 462 then
    have hj : j = ⟨462, by decide⟩ := Fin.ext h462
    subst hj; exact Leaf462.target_pos x hx
  else
  if h463 : j.val = 463 then
    have hj : j = ⟨463, by decide⟩ := Fin.ext h463
    subst hj; exact Leaf463.target_pos x hx
  else
    omega
private theorem chunkPos29 (j : Fin 646) (hlo : 464 ≤ j.val) (hhi : j.val < 480)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h464 : j.val = 464 then
    have hj : j = ⟨464, by decide⟩ := Fin.ext h464
    subst hj; exact Leaf464.target_pos x hx
  else
  if h465 : j.val = 465 then
    have hj : j = ⟨465, by decide⟩ := Fin.ext h465
    subst hj; exact Leaf465.target_pos x hx
  else
  if h466 : j.val = 466 then
    have hj : j = ⟨466, by decide⟩ := Fin.ext h466
    subst hj; exact Leaf466.target_pos x hx
  else
  if h467 : j.val = 467 then
    have hj : j = ⟨467, by decide⟩ := Fin.ext h467
    subst hj; exact Leaf467.target_pos x hx
  else
  if h468 : j.val = 468 then
    have hj : j = ⟨468, by decide⟩ := Fin.ext h468
    subst hj; exact Leaf468.target_pos x hx
  else
  if h469 : j.val = 469 then
    have hj : j = ⟨469, by decide⟩ := Fin.ext h469
    subst hj; exact Leaf469.target_pos x hx
  else
  if h470 : j.val = 470 then
    have hj : j = ⟨470, by decide⟩ := Fin.ext h470
    subst hj; exact Leaf470.target_pos x hx
  else
  if h471 : j.val = 471 then
    have hj : j = ⟨471, by decide⟩ := Fin.ext h471
    subst hj; exact Leaf471.target_pos x hx
  else
  if h472 : j.val = 472 then
    have hj : j = ⟨472, by decide⟩ := Fin.ext h472
    subst hj; exact Leaf472.target_pos x hx
  else
  if h473 : j.val = 473 then
    have hj : j = ⟨473, by decide⟩ := Fin.ext h473
    subst hj; exact Leaf473.target_pos x hx
  else
  if h474 : j.val = 474 then
    have hj : j = ⟨474, by decide⟩ := Fin.ext h474
    subst hj; exact Leaf474.target_pos x hx
  else
  if h475 : j.val = 475 then
    have hj : j = ⟨475, by decide⟩ := Fin.ext h475
    subst hj; exact Leaf475.target_pos x hx
  else
  if h476 : j.val = 476 then
    have hj : j = ⟨476, by decide⟩ := Fin.ext h476
    subst hj; exact Leaf476.target_pos x hx
  else
  if h477 : j.val = 477 then
    have hj : j = ⟨477, by decide⟩ := Fin.ext h477
    subst hj; exact Leaf477.target_pos x hx
  else
  if h478 : j.val = 478 then
    have hj : j = ⟨478, by decide⟩ := Fin.ext h478
    subst hj; exact Leaf478.target_pos x hx
  else
  if h479 : j.val = 479 then
    have hj : j = ⟨479, by decide⟩ := Fin.ext h479
    subst hj; exact Leaf479.target_pos x hx
  else
    omega
private theorem chunkPos30 (j : Fin 646) (hlo : 480 ≤ j.val) (hhi : j.val < 496)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h480 : j.val = 480 then
    have hj : j = ⟨480, by decide⟩ := Fin.ext h480
    subst hj; exact Leaf480.target_pos x hx
  else
  if h481 : j.val = 481 then
    have hj : j = ⟨481, by decide⟩ := Fin.ext h481
    subst hj; exact Leaf481.target_pos x hx
  else
  if h482 : j.val = 482 then
    have hj : j = ⟨482, by decide⟩ := Fin.ext h482
    subst hj; exact Leaf482.target_pos x hx
  else
  if h483 : j.val = 483 then
    have hj : j = ⟨483, by decide⟩ := Fin.ext h483
    subst hj; exact Leaf483.target_pos x hx
  else
  if h484 : j.val = 484 then
    have hj : j = ⟨484, by decide⟩ := Fin.ext h484
    subst hj; exact Leaf484.target_pos x hx
  else
  if h485 : j.val = 485 then
    have hj : j = ⟨485, by decide⟩ := Fin.ext h485
    subst hj; exact Leaf485.target_pos x hx
  else
  if h486 : j.val = 486 then
    have hj : j = ⟨486, by decide⟩ := Fin.ext h486
    subst hj; exact Leaf486.target_pos x hx
  else
  if h487 : j.val = 487 then
    have hj : j = ⟨487, by decide⟩ := Fin.ext h487
    subst hj; exact Leaf487.target_pos x hx
  else
  if h488 : j.val = 488 then
    have hj : j = ⟨488, by decide⟩ := Fin.ext h488
    subst hj; exact Leaf488.target_pos x hx
  else
  if h489 : j.val = 489 then
    have hj : j = ⟨489, by decide⟩ := Fin.ext h489
    subst hj; exact Leaf489.target_pos x hx
  else
  if h490 : j.val = 490 then
    have hj : j = ⟨490, by decide⟩ := Fin.ext h490
    subst hj; exact Leaf490.target_pos x hx
  else
  if h491 : j.val = 491 then
    have hj : j = ⟨491, by decide⟩ := Fin.ext h491
    subst hj; exact Leaf491.target_pos x hx
  else
  if h492 : j.val = 492 then
    have hj : j = ⟨492, by decide⟩ := Fin.ext h492
    subst hj; exact Leaf492.target_pos x hx
  else
  if h493 : j.val = 493 then
    have hj : j = ⟨493, by decide⟩ := Fin.ext h493
    subst hj; exact Leaf493.target_pos x hx
  else
  if h494 : j.val = 494 then
    have hj : j = ⟨494, by decide⟩ := Fin.ext h494
    subst hj; exact Leaf494.target_pos x hx
  else
  if h495 : j.val = 495 then
    have hj : j = ⟨495, by decide⟩ := Fin.ext h495
    subst hj; exact Leaf495.target_pos x hx
  else
    omega
private theorem chunkPos31 (j : Fin 646) (hlo : 496 ≤ j.val) (hhi : j.val < 512)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h496 : j.val = 496 then
    have hj : j = ⟨496, by decide⟩ := Fin.ext h496
    subst hj; exact Leaf496.target_pos x hx
  else
  if h497 : j.val = 497 then
    have hj : j = ⟨497, by decide⟩ := Fin.ext h497
    subst hj; exact Leaf497.target_pos x hx
  else
  if h498 : j.val = 498 then
    have hj : j = ⟨498, by decide⟩ := Fin.ext h498
    subst hj; exact Leaf498.target_pos x hx
  else
  if h499 : j.val = 499 then
    have hj : j = ⟨499, by decide⟩ := Fin.ext h499
    subst hj; exact Leaf499.target_pos x hx
  else
  if h500 : j.val = 500 then
    have hj : j = ⟨500, by decide⟩ := Fin.ext h500
    subst hj; exact Leaf500.target_pos x hx
  else
  if h501 : j.val = 501 then
    have hj : j = ⟨501, by decide⟩ := Fin.ext h501
    subst hj; exact Leaf501.target_pos x hx
  else
  if h502 : j.val = 502 then
    have hj : j = ⟨502, by decide⟩ := Fin.ext h502
    subst hj; exact Leaf502.target_pos x hx
  else
  if h503 : j.val = 503 then
    have hj : j = ⟨503, by decide⟩ := Fin.ext h503
    subst hj; exact Leaf503.target_pos x hx
  else
  if h504 : j.val = 504 then
    have hj : j = ⟨504, by decide⟩ := Fin.ext h504
    subst hj; exact Leaf504.target_pos x hx
  else
  if h505 : j.val = 505 then
    have hj : j = ⟨505, by decide⟩ := Fin.ext h505
    subst hj; exact Leaf505.target_pos x hx
  else
  if h506 : j.val = 506 then
    have hj : j = ⟨506, by decide⟩ := Fin.ext h506
    subst hj; exact Leaf506.target_pos x hx
  else
  if h507 : j.val = 507 then
    have hj : j = ⟨507, by decide⟩ := Fin.ext h507
    subst hj; exact Leaf507.target_pos x hx
  else
  if h508 : j.val = 508 then
    have hj : j = ⟨508, by decide⟩ := Fin.ext h508
    subst hj; exact Leaf508.target_pos x hx
  else
  if h509 : j.val = 509 then
    have hj : j = ⟨509, by decide⟩ := Fin.ext h509
    subst hj; exact Leaf509.target_pos x hx
  else
  if h510 : j.val = 510 then
    have hj : j = ⟨510, by decide⟩ := Fin.ext h510
    subst hj; exact Leaf510.target_pos x hx
  else
  if h511 : j.val = 511 then
    have hj : j = ⟨511, by decide⟩ := Fin.ext h511
    subst hj; exact Leaf511.target_pos x hx
  else
    omega
private theorem chunkPos32 (j : Fin 646) (hlo : 512 ≤ j.val) (hhi : j.val < 528)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h512 : j.val = 512 then
    have hj : j = ⟨512, by decide⟩ := Fin.ext h512
    subst hj; exact Leaf512.target_pos x hx
  else
  if h513 : j.val = 513 then
    have hj : j = ⟨513, by decide⟩ := Fin.ext h513
    subst hj; exact Leaf513.target_pos x hx
  else
  if h514 : j.val = 514 then
    have hj : j = ⟨514, by decide⟩ := Fin.ext h514
    subst hj; exact Leaf514.target_pos x hx
  else
  if h515 : j.val = 515 then
    have hj : j = ⟨515, by decide⟩ := Fin.ext h515
    subst hj; exact Leaf515.target_pos x hx
  else
  if h516 : j.val = 516 then
    have hj : j = ⟨516, by decide⟩ := Fin.ext h516
    subst hj; exact Leaf516.target_pos x hx
  else
  if h517 : j.val = 517 then
    have hj : j = ⟨517, by decide⟩ := Fin.ext h517
    subst hj; exact Leaf517.target_pos x hx
  else
  if h518 : j.val = 518 then
    have hj : j = ⟨518, by decide⟩ := Fin.ext h518
    subst hj; exact Leaf518.target_pos x hx
  else
  if h519 : j.val = 519 then
    have hj : j = ⟨519, by decide⟩ := Fin.ext h519
    subst hj; exact Leaf519.target_pos x hx
  else
  if h520 : j.val = 520 then
    have hj : j = ⟨520, by decide⟩ := Fin.ext h520
    subst hj; exact Leaf520.target_pos x hx
  else
  if h521 : j.val = 521 then
    have hj : j = ⟨521, by decide⟩ := Fin.ext h521
    subst hj; exact Leaf521.target_pos x hx
  else
  if h522 : j.val = 522 then
    have hj : j = ⟨522, by decide⟩ := Fin.ext h522
    subst hj; exact Leaf522.target_pos x hx
  else
  if h523 : j.val = 523 then
    have hj : j = ⟨523, by decide⟩ := Fin.ext h523
    subst hj; exact Leaf523.target_pos x hx
  else
  if h524 : j.val = 524 then
    have hj : j = ⟨524, by decide⟩ := Fin.ext h524
    subst hj; exact Leaf524.target_pos x hx
  else
  if h525 : j.val = 525 then
    have hj : j = ⟨525, by decide⟩ := Fin.ext h525
    subst hj; exact Leaf525.target_pos x hx
  else
  if h526 : j.val = 526 then
    have hj : j = ⟨526, by decide⟩ := Fin.ext h526
    subst hj; exact Leaf526.target_pos x hx
  else
  if h527 : j.val = 527 then
    have hj : j = ⟨527, by decide⟩ := Fin.ext h527
    subst hj; exact Leaf527.target_pos x hx
  else
    omega
private theorem chunkPos33 (j : Fin 646) (hlo : 528 ≤ j.val) (hhi : j.val < 544)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h528 : j.val = 528 then
    have hj : j = ⟨528, by decide⟩ := Fin.ext h528
    subst hj; exact Leaf528.target_pos x hx
  else
  if h529 : j.val = 529 then
    have hj : j = ⟨529, by decide⟩ := Fin.ext h529
    subst hj; exact Leaf529.target_pos x hx
  else
  if h530 : j.val = 530 then
    have hj : j = ⟨530, by decide⟩ := Fin.ext h530
    subst hj; exact Leaf530.target_pos x hx
  else
  if h531 : j.val = 531 then
    have hj : j = ⟨531, by decide⟩ := Fin.ext h531
    subst hj; exact Leaf531.target_pos x hx
  else
  if h532 : j.val = 532 then
    have hj : j = ⟨532, by decide⟩ := Fin.ext h532
    subst hj; exact Leaf532.target_pos x hx
  else
  if h533 : j.val = 533 then
    have hj : j = ⟨533, by decide⟩ := Fin.ext h533
    subst hj; exact Leaf533.target_pos x hx
  else
  if h534 : j.val = 534 then
    have hj : j = ⟨534, by decide⟩ := Fin.ext h534
    subst hj; exact Leaf534.target_pos x hx
  else
  if h535 : j.val = 535 then
    have hj : j = ⟨535, by decide⟩ := Fin.ext h535
    subst hj; exact Leaf535.target_pos x hx
  else
  if h536 : j.val = 536 then
    have hj : j = ⟨536, by decide⟩ := Fin.ext h536
    subst hj; exact Leaf536.target_pos x hx
  else
  if h537 : j.val = 537 then
    have hj : j = ⟨537, by decide⟩ := Fin.ext h537
    subst hj; exact Leaf537.target_pos x hx
  else
  if h538 : j.val = 538 then
    have hj : j = ⟨538, by decide⟩ := Fin.ext h538
    subst hj; exact Leaf538.target_pos x hx
  else
  if h539 : j.val = 539 then
    have hj : j = ⟨539, by decide⟩ := Fin.ext h539
    subst hj; exact Leaf539.target_pos x hx
  else
  if h540 : j.val = 540 then
    have hj : j = ⟨540, by decide⟩ := Fin.ext h540
    subst hj; exact Leaf540.target_pos x hx
  else
  if h541 : j.val = 541 then
    have hj : j = ⟨541, by decide⟩ := Fin.ext h541
    subst hj; exact Leaf541.target_pos x hx
  else
  if h542 : j.val = 542 then
    have hj : j = ⟨542, by decide⟩ := Fin.ext h542
    subst hj; exact Leaf542.target_pos x hx
  else
  if h543 : j.val = 543 then
    have hj : j = ⟨543, by decide⟩ := Fin.ext h543
    subst hj; exact Leaf543.target_pos x hx
  else
    omega
private theorem chunkPos34 (j : Fin 646) (hlo : 544 ≤ j.val) (hhi : j.val < 560)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h544 : j.val = 544 then
    have hj : j = ⟨544, by decide⟩ := Fin.ext h544
    subst hj; exact Leaf544.target_pos x hx
  else
  if h545 : j.val = 545 then
    have hj : j = ⟨545, by decide⟩ := Fin.ext h545
    subst hj; exact Leaf545.target_pos x hx
  else
  if h546 : j.val = 546 then
    have hj : j = ⟨546, by decide⟩ := Fin.ext h546
    subst hj; exact Leaf546.target_pos x hx
  else
  if h547 : j.val = 547 then
    have hj : j = ⟨547, by decide⟩ := Fin.ext h547
    subst hj; exact Leaf547.target_pos x hx
  else
  if h548 : j.val = 548 then
    have hj : j = ⟨548, by decide⟩ := Fin.ext h548
    subst hj; exact Leaf548.target_pos x hx
  else
  if h549 : j.val = 549 then
    have hj : j = ⟨549, by decide⟩ := Fin.ext h549
    subst hj; exact Leaf549.target_pos x hx
  else
  if h550 : j.val = 550 then
    have hj : j = ⟨550, by decide⟩ := Fin.ext h550
    subst hj; exact Leaf550.target_pos x hx
  else
  if h551 : j.val = 551 then
    have hj : j = ⟨551, by decide⟩ := Fin.ext h551
    subst hj; exact Leaf551.target_pos x hx
  else
  if h552 : j.val = 552 then
    have hj : j = ⟨552, by decide⟩ := Fin.ext h552
    subst hj; exact Leaf552.target_pos x hx
  else
  if h553 : j.val = 553 then
    have hj : j = ⟨553, by decide⟩ := Fin.ext h553
    subst hj; exact Leaf553.target_pos x hx
  else
  if h554 : j.val = 554 then
    have hj : j = ⟨554, by decide⟩ := Fin.ext h554
    subst hj; exact Leaf554.target_pos x hx
  else
  if h555 : j.val = 555 then
    have hj : j = ⟨555, by decide⟩ := Fin.ext h555
    subst hj; exact Leaf555.target_pos x hx
  else
  if h556 : j.val = 556 then
    have hj : j = ⟨556, by decide⟩ := Fin.ext h556
    subst hj; exact Leaf556.target_pos x hx
  else
  if h557 : j.val = 557 then
    have hj : j = ⟨557, by decide⟩ := Fin.ext h557
    subst hj; exact Leaf557.target_pos x hx
  else
  if h558 : j.val = 558 then
    have hj : j = ⟨558, by decide⟩ := Fin.ext h558
    subst hj; exact Leaf558.target_pos x hx
  else
  if h559 : j.val = 559 then
    have hj : j = ⟨559, by decide⟩ := Fin.ext h559
    subst hj; exact Leaf559.target_pos x hx
  else
    omega
private theorem chunkPos35 (j : Fin 646) (hlo : 560 ≤ j.val) (hhi : j.val < 576)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h560 : j.val = 560 then
    have hj : j = ⟨560, by decide⟩ := Fin.ext h560
    subst hj; exact Leaf560.target_pos x hx
  else
  if h561 : j.val = 561 then
    have hj : j = ⟨561, by decide⟩ := Fin.ext h561
    subst hj; exact Leaf561.target_pos x hx
  else
  if h562 : j.val = 562 then
    have hj : j = ⟨562, by decide⟩ := Fin.ext h562
    subst hj; exact Leaf562.target_pos x hx
  else
  if h563 : j.val = 563 then
    have hj : j = ⟨563, by decide⟩ := Fin.ext h563
    subst hj; exact Leaf563.target_pos x hx
  else
  if h564 : j.val = 564 then
    have hj : j = ⟨564, by decide⟩ := Fin.ext h564
    subst hj; exact Leaf564.target_pos x hx
  else
  if h565 : j.val = 565 then
    have hj : j = ⟨565, by decide⟩ := Fin.ext h565
    subst hj; exact Leaf565.target_pos x hx
  else
  if h566 : j.val = 566 then
    have hj : j = ⟨566, by decide⟩ := Fin.ext h566
    subst hj; exact Leaf566.target_pos x hx
  else
  if h567 : j.val = 567 then
    have hj : j = ⟨567, by decide⟩ := Fin.ext h567
    subst hj; exact Leaf567.target_pos x hx
  else
  if h568 : j.val = 568 then
    have hj : j = ⟨568, by decide⟩ := Fin.ext h568
    subst hj; exact Leaf568.target_pos x hx
  else
  if h569 : j.val = 569 then
    have hj : j = ⟨569, by decide⟩ := Fin.ext h569
    subst hj; exact Leaf569.target_pos x hx
  else
  if h570 : j.val = 570 then
    have hj : j = ⟨570, by decide⟩ := Fin.ext h570
    subst hj; exact Leaf570.target_pos x hx
  else
  if h571 : j.val = 571 then
    have hj : j = ⟨571, by decide⟩ := Fin.ext h571
    subst hj; exact Leaf571.target_pos x hx
  else
  if h572 : j.val = 572 then
    have hj : j = ⟨572, by decide⟩ := Fin.ext h572
    subst hj; exact Leaf572.target_pos x hx
  else
  if h573 : j.val = 573 then
    have hj : j = ⟨573, by decide⟩ := Fin.ext h573
    subst hj; exact Leaf573.target_pos x hx
  else
  if h574 : j.val = 574 then
    have hj : j = ⟨574, by decide⟩ := Fin.ext h574
    subst hj; exact Leaf574.target_pos x hx
  else
  if h575 : j.val = 575 then
    have hj : j = ⟨575, by decide⟩ := Fin.ext h575
    subst hj; exact Leaf575.target_pos x hx
  else
    omega
private theorem chunkPos36 (j : Fin 646) (hlo : 576 ≤ j.val) (hhi : j.val < 592)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h576 : j.val = 576 then
    have hj : j = ⟨576, by decide⟩ := Fin.ext h576
    subst hj; exact Leaf576.target_pos x hx
  else
  if h577 : j.val = 577 then
    have hj : j = ⟨577, by decide⟩ := Fin.ext h577
    subst hj; exact Leaf577.target_pos x hx
  else
  if h578 : j.val = 578 then
    have hj : j = ⟨578, by decide⟩ := Fin.ext h578
    subst hj; exact Leaf578.target_pos x hx
  else
  if h579 : j.val = 579 then
    have hj : j = ⟨579, by decide⟩ := Fin.ext h579
    subst hj; exact Leaf579.target_pos x hx
  else
  if h580 : j.val = 580 then
    have hj : j = ⟨580, by decide⟩ := Fin.ext h580
    subst hj; exact Leaf580.target_pos x hx
  else
  if h581 : j.val = 581 then
    have hj : j = ⟨581, by decide⟩ := Fin.ext h581
    subst hj; exact Leaf581.target_pos x hx
  else
  if h582 : j.val = 582 then
    have hj : j = ⟨582, by decide⟩ := Fin.ext h582
    subst hj; exact Leaf582.target_pos x hx
  else
  if h583 : j.val = 583 then
    have hj : j = ⟨583, by decide⟩ := Fin.ext h583
    subst hj; exact Leaf583.target_pos x hx
  else
  if h584 : j.val = 584 then
    have hj : j = ⟨584, by decide⟩ := Fin.ext h584
    subst hj; exact Leaf584.target_pos x hx
  else
  if h585 : j.val = 585 then
    have hj : j = ⟨585, by decide⟩ := Fin.ext h585
    subst hj; exact Leaf585.target_pos x hx
  else
  if h586 : j.val = 586 then
    have hj : j = ⟨586, by decide⟩ := Fin.ext h586
    subst hj; exact Leaf586.target_pos x hx
  else
  if h587 : j.val = 587 then
    have hj : j = ⟨587, by decide⟩ := Fin.ext h587
    subst hj; exact Leaf587.target_pos x hx
  else
  if h588 : j.val = 588 then
    have hj : j = ⟨588, by decide⟩ := Fin.ext h588
    subst hj; exact Leaf588.target_pos x hx
  else
  if h589 : j.val = 589 then
    have hj : j = ⟨589, by decide⟩ := Fin.ext h589
    subst hj; exact Leaf589.target_pos x hx
  else
  if h590 : j.val = 590 then
    have hj : j = ⟨590, by decide⟩ := Fin.ext h590
    subst hj; exact Leaf590.target_pos x hx
  else
  if h591 : j.val = 591 then
    have hj : j = ⟨591, by decide⟩ := Fin.ext h591
    subst hj; exact Leaf591.target_pos x hx
  else
    omega
private theorem chunkPos37 (j : Fin 646) (hlo : 592 ≤ j.val) (hhi : j.val < 608)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h592 : j.val = 592 then
    have hj : j = ⟨592, by decide⟩ := Fin.ext h592
    subst hj; exact Leaf592.target_pos x hx
  else
  if h593 : j.val = 593 then
    have hj : j = ⟨593, by decide⟩ := Fin.ext h593
    subst hj; exact Leaf593.target_pos x hx
  else
  if h594 : j.val = 594 then
    have hj : j = ⟨594, by decide⟩ := Fin.ext h594
    subst hj; exact Leaf594.target_pos x hx
  else
  if h595 : j.val = 595 then
    have hj : j = ⟨595, by decide⟩ := Fin.ext h595
    subst hj; exact Leaf595.target_pos x hx
  else
  if h596 : j.val = 596 then
    have hj : j = ⟨596, by decide⟩ := Fin.ext h596
    subst hj; exact Leaf596.target_pos x hx
  else
  if h597 : j.val = 597 then
    have hj : j = ⟨597, by decide⟩ := Fin.ext h597
    subst hj; exact Leaf597.target_pos x hx
  else
  if h598 : j.val = 598 then
    have hj : j = ⟨598, by decide⟩ := Fin.ext h598
    subst hj; exact Leaf598.target_pos x hx
  else
  if h599 : j.val = 599 then
    have hj : j = ⟨599, by decide⟩ := Fin.ext h599
    subst hj; exact Leaf599.target_pos x hx
  else
  if h600 : j.val = 600 then
    have hj : j = ⟨600, by decide⟩ := Fin.ext h600
    subst hj; exact Leaf600.target_pos x hx
  else
  if h601 : j.val = 601 then
    have hj : j = ⟨601, by decide⟩ := Fin.ext h601
    subst hj; exact Leaf601.target_pos x hx
  else
  if h602 : j.val = 602 then
    have hj : j = ⟨602, by decide⟩ := Fin.ext h602
    subst hj; exact Leaf602.target_pos x hx
  else
  if h603 : j.val = 603 then
    have hj : j = ⟨603, by decide⟩ := Fin.ext h603
    subst hj; exact Leaf603.target_pos x hx
  else
  if h604 : j.val = 604 then
    have hj : j = ⟨604, by decide⟩ := Fin.ext h604
    subst hj; exact Leaf604.target_pos x hx
  else
  if h605 : j.val = 605 then
    have hj : j = ⟨605, by decide⟩ := Fin.ext h605
    subst hj; exact Leaf605.target_pos x hx
  else
  if h606 : j.val = 606 then
    have hj : j = ⟨606, by decide⟩ := Fin.ext h606
    subst hj; exact Leaf606.target_pos x hx
  else
  if h607 : j.val = 607 then
    have hj : j = ⟨607, by decide⟩ := Fin.ext h607
    subst hj; exact Leaf607.target_pos x hx
  else
    omega
private theorem chunkPos38 (j : Fin 646) (hlo : 608 ≤ j.val) (hhi : j.val < 624)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h608 : j.val = 608 then
    have hj : j = ⟨608, by decide⟩ := Fin.ext h608
    subst hj; exact Leaf608.target_pos x hx
  else
  if h609 : j.val = 609 then
    have hj : j = ⟨609, by decide⟩ := Fin.ext h609
    subst hj; exact Leaf609.target_pos x hx
  else
  if h610 : j.val = 610 then
    have hj : j = ⟨610, by decide⟩ := Fin.ext h610
    subst hj; exact Leaf610.target_pos x hx
  else
  if h611 : j.val = 611 then
    have hj : j = ⟨611, by decide⟩ := Fin.ext h611
    subst hj; exact Leaf611.target_pos x hx
  else
  if h612 : j.val = 612 then
    have hj : j = ⟨612, by decide⟩ := Fin.ext h612
    subst hj; exact Leaf612.target_pos x hx
  else
  if h613 : j.val = 613 then
    have hj : j = ⟨613, by decide⟩ := Fin.ext h613
    subst hj; exact Leaf613.target_pos x hx
  else
  if h614 : j.val = 614 then
    have hj : j = ⟨614, by decide⟩ := Fin.ext h614
    subst hj; exact Leaf614.target_pos x hx
  else
  if h615 : j.val = 615 then
    have hj : j = ⟨615, by decide⟩ := Fin.ext h615
    subst hj; exact Leaf615.target_pos x hx
  else
  if h616 : j.val = 616 then
    have hj : j = ⟨616, by decide⟩ := Fin.ext h616
    subst hj; exact Leaf616.target_pos x hx
  else
  if h617 : j.val = 617 then
    have hj : j = ⟨617, by decide⟩ := Fin.ext h617
    subst hj; exact Leaf617.target_pos x hx
  else
  if h618 : j.val = 618 then
    have hj : j = ⟨618, by decide⟩ := Fin.ext h618
    subst hj; exact Leaf618.target_pos x hx
  else
  if h619 : j.val = 619 then
    have hj : j = ⟨619, by decide⟩ := Fin.ext h619
    subst hj; exact Leaf619.target_pos x hx
  else
  if h620 : j.val = 620 then
    have hj : j = ⟨620, by decide⟩ := Fin.ext h620
    subst hj; exact Leaf620.target_pos x hx
  else
  if h621 : j.val = 621 then
    have hj : j = ⟨621, by decide⟩ := Fin.ext h621
    subst hj; exact Leaf621.target_pos x hx
  else
  if h622 : j.val = 622 then
    have hj : j = ⟨622, by decide⟩ := Fin.ext h622
    subst hj; exact Leaf622.target_pos x hx
  else
  if h623 : j.val = 623 then
    have hj : j = ⟨623, by decide⟩ := Fin.ext h623
    subst hj; exact Leaf623.target_pos x hx
  else
    omega
private theorem chunkPos39 (j : Fin 646) (hlo : 624 ≤ j.val) (hhi : j.val < 640)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h624 : j.val = 624 then
    have hj : j = ⟨624, by decide⟩ := Fin.ext h624
    subst hj; exact Leaf624.target_pos x hx
  else
  if h625 : j.val = 625 then
    have hj : j = ⟨625, by decide⟩ := Fin.ext h625
    subst hj; exact Leaf625.target_pos x hx
  else
  if h626 : j.val = 626 then
    have hj : j = ⟨626, by decide⟩ := Fin.ext h626
    subst hj; exact Leaf626.target_pos x hx
  else
  if h627 : j.val = 627 then
    have hj : j = ⟨627, by decide⟩ := Fin.ext h627
    subst hj; exact Leaf627.target_pos x hx
  else
  if h628 : j.val = 628 then
    have hj : j = ⟨628, by decide⟩ := Fin.ext h628
    subst hj; exact Leaf628.target_pos x hx
  else
  if h629 : j.val = 629 then
    have hj : j = ⟨629, by decide⟩ := Fin.ext h629
    subst hj; exact Leaf629.target_pos x hx
  else
  if h630 : j.val = 630 then
    have hj : j = ⟨630, by decide⟩ := Fin.ext h630
    subst hj; exact Leaf630.target_pos x hx
  else
  if h631 : j.val = 631 then
    have hj : j = ⟨631, by decide⟩ := Fin.ext h631
    subst hj; exact Leaf631.target_pos x hx
  else
  if h632 : j.val = 632 then
    have hj : j = ⟨632, by decide⟩ := Fin.ext h632
    subst hj; exact Leaf632.target_pos x hx
  else
  if h633 : j.val = 633 then
    have hj : j = ⟨633, by decide⟩ := Fin.ext h633
    subst hj; exact Leaf633.target_pos x hx
  else
  if h634 : j.val = 634 then
    have hj : j = ⟨634, by decide⟩ := Fin.ext h634
    subst hj; exact Leaf634.target_pos x hx
  else
  if h635 : j.val = 635 then
    have hj : j = ⟨635, by decide⟩ := Fin.ext h635
    subst hj; exact Leaf635.target_pos x hx
  else
  if h636 : j.val = 636 then
    have hj : j = ⟨636, by decide⟩ := Fin.ext h636
    subst hj; exact Leaf636.target_pos x hx
  else
  if h637 : j.val = 637 then
    have hj : j = ⟨637, by decide⟩ := Fin.ext h637
    subst hj; exact Leaf637.target_pos x hx
  else
  if h638 : j.val = 638 then
    have hj : j = ⟨638, by decide⟩ := Fin.ext h638
    subst hj; exact Leaf638.target_pos x hx
  else
  if h639 : j.val = 639 then
    have hj : j = ⟨639, by decide⟩ := Fin.ext h639
    subst hj; exact Leaf639.target_pos x hx
  else
    omega
private theorem chunkPos40 (j : Fin 646) (hlo : 640 ≤ j.val) (hhi : j.val < 646)
    (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h640 : j.val = 640 then
    have hj : j = ⟨640, by decide⟩ := Fin.ext h640
    subst hj; exact Leaf640.target_pos x hx
  else
  if h641 : j.val = 641 then
    have hj : j = ⟨641, by decide⟩ := Fin.ext h641
    subst hj; exact Leaf641.target_pos x hx
  else
  if h642 : j.val = 642 then
    have hj : j = ⟨642, by decide⟩ := Fin.ext h642
    subst hj; exact Leaf642.target_pos x hx
  else
  if h643 : j.val = 643 then
    have hj : j = ⟨643, by decide⟩ := Fin.ext h643
    subst hj; exact Leaf643.target_pos x hx
  else
  if h644 : j.val = 644 then
    have hj : j = ⟨644, by decide⟩ := Fin.ext h644
    subst hj; exact Leaf644.target_pos x hx
  else
  if h645 : j.val = 645 then
    have hj : j = ⟨645, by decide⟩ := Fin.ext h645
    subst hj; exact Leaf645.target_pos x hx
  else
    omega

theorem all_leaves_pos (j : Fin 646) (x : Fin 6 → ℝ) (hx : (leafB j).mem x) : 0 < targetFun257 x := by
  if h0 : j.val < 16 then exact chunkPos0 j (by omega) h0 x hx else
  if h1 : j.val < 32 then exact chunkPos1 j (by omega) h1 x hx else
  if h2 : j.val < 48 then exact chunkPos2 j (by omega) h2 x hx else
  if h3 : j.val < 64 then exact chunkPos3 j (by omega) h3 x hx else
  if h4 : j.val < 80 then exact chunkPos4 j (by omega) h4 x hx else
  if h5 : j.val < 96 then exact chunkPos5 j (by omega) h5 x hx else
  if h6 : j.val < 112 then exact chunkPos6 j (by omega) h6 x hx else
  if h7 : j.val < 128 then exact chunkPos7 j (by omega) h7 x hx else
  if h8 : j.val < 144 then exact chunkPos8 j (by omega) h8 x hx else
  if h9 : j.val < 160 then exact chunkPos9 j (by omega) h9 x hx else
  if h10 : j.val < 176 then exact chunkPos10 j (by omega) h10 x hx else
  if h11 : j.val < 192 then exact chunkPos11 j (by omega) h11 x hx else
  if h12 : j.val < 208 then exact chunkPos12 j (by omega) h12 x hx else
  if h13 : j.val < 224 then exact chunkPos13 j (by omega) h13 x hx else
  if h14 : j.val < 240 then exact chunkPos14 j (by omega) h14 x hx else
  if h15 : j.val < 256 then exact chunkPos15 j (by omega) h15 x hx else
  if h16 : j.val < 272 then exact chunkPos16 j (by omega) h16 x hx else
  if h17 : j.val < 288 then exact chunkPos17 j (by omega) h17 x hx else
  if h18 : j.val < 304 then exact chunkPos18 j (by omega) h18 x hx else
  if h19 : j.val < 320 then exact chunkPos19 j (by omega) h19 x hx else
  if h20 : j.val < 336 then exact chunkPos20 j (by omega) h20 x hx else
  if h21 : j.val < 352 then exact chunkPos21 j (by omega) h21 x hx else
  if h22 : j.val < 368 then exact chunkPos22 j (by omega) h22 x hx else
  if h23 : j.val < 384 then exact chunkPos23 j (by omega) h23 x hx else
  if h24 : j.val < 400 then exact chunkPos24 j (by omega) h24 x hx else
  if h25 : j.val < 416 then exact chunkPos25 j (by omega) h25 x hx else
  if h26 : j.val < 432 then exact chunkPos26 j (by omega) h26 x hx else
  if h27 : j.val < 448 then exact chunkPos27 j (by omega) h27 x hx else
  if h28 : j.val < 464 then exact chunkPos28 j (by omega) h28 x hx else
  if h29 : j.val < 480 then exact chunkPos29 j (by omega) h29 x hx else
  if h30 : j.val < 496 then exact chunkPos30 j (by omega) h30 x hx else
  if h31 : j.val < 512 then exact chunkPos31 j (by omega) h31 x hx else
  if h32 : j.val < 528 then exact chunkPos32 j (by omega) h32 x hx else
  if h33 : j.val < 544 then exact chunkPos33 j (by omega) h33 x hx else
  if h34 : j.val < 560 then exact chunkPos34 j (by omega) h34 x hx else
  if h35 : j.val < 576 then exact chunkPos35 j (by omega) h35 x hx else
  if h36 : j.val < 592 then exact chunkPos36 j (by omega) h36 x hx else
  if h37 : j.val < 608 then exact chunkPos37 j (by omega) h37 x hx else
  if h38 : j.val < 624 then exact chunkPos38 j (by omega) h38 x hx else
  if h39 : j.val < 640 then exact chunkPos39 j (by omega) h39 x hx else
  exact chunkPos40 j (by omega) j.isLt x hx

/-- The `StmtBridge257`-input leaf theorem for Kc 2570626711. -/
theorem hleaf257 (x : Fin 6 → ℝ) (hx : rootBox257.mem x) : 0 < targetFun257 x :=
  coverTree_covers all_leaves_pos x hx

#print axioms hleaf257

end C2570626711
end NLI6
end Kepler.Text.TaylorSecond
