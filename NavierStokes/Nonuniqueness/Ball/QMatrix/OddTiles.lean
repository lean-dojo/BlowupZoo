/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part0
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part1
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part2
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part3
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part4
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part5
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part6
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part7
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part8
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part9
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part10
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part11
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part12
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part13
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part14
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part15
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part16
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part17
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part18
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part19
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part20
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part21
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part22
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part23
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part24
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part25
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part26
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part27
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part0
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part1
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part2
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part3
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part4
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part5
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part6
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part7
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part8
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part9
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part10
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part11
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part12
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part13
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part14
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part15
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part16
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part17
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part18
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part19
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part20
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part21
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part22
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part23
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part24
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part25
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part26
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles.Part27

/-!
# The certified compensation pairing of the odd modes

The 319 tiles of the odd sector hold the blocks of all pairs of the 95 mode groups, each
block once, with its row group the larger. `oddTileLit n` is the literal of tile `n` and
`oddTileLit_eq` its equation; the parameters of the tiles are packed in
`oddTileMetaTable`, and `oddLocTable` locates the block of every pair of groups. The checks
`oddLoc_spec`, `oddTile_shape` and `oddTile_flags` show that the table locates the right
blocks, that the strides fit, and that every block certificate passed. `oddQEntry a b` is the
certified entry of the pairing of the modes `a`, `b` on the grid `2 ^ (-35)`, and
`oddQEntry_spec`: it lies within `1/2` of `blockExact / 2 ^ 109` for the block of the two
groups.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The literal of tile `n`. -/
def oddTileLit (n : ℕ) : ℕ :=
  match n with
  | 0 => oddTile0
  | 1 => oddTile1
  | 2 => oddTile2
  | 3 => oddTile3
  | 4 => oddTile4
  | 5 => oddTile5
  | 6 => oddTile6
  | 7 => oddTile7
  | 8 => oddTile8
  | 9 => oddTile9
  | 10 => oddTile10
  | 11 => oddTile11
  | 12 => oddTile12
  | 13 => oddTile13
  | 14 => oddTile14
  | 15 => oddTile15
  | 16 => oddTile16
  | 17 => oddTile17
  | 18 => oddTile18
  | 19 => oddTile19
  | 20 => oddTile20
  | 21 => oddTile21
  | 22 => oddTile22
  | 23 => oddTile23
  | 24 => oddTile24
  | 25 => oddTile25
  | 26 => oddTile26
  | 27 => oddTile27
  | 28 => oddTile28
  | 29 => oddTile29
  | 30 => oddTile30
  | 31 => oddTile31
  | 32 => oddTile32
  | 33 => oddTile33
  | 34 => oddTile34
  | 35 => oddTile35
  | 36 => oddTile36
  | 37 => oddTile37
  | 38 => oddTile38
  | 39 => oddTile39
  | 40 => oddTile40
  | 41 => oddTile41
  | 42 => oddTile42
  | 43 => oddTile43
  | 44 => oddTile44
  | 45 => oddTile45
  | 46 => oddTile46
  | 47 => oddTile47
  | 48 => oddTile48
  | 49 => oddTile49
  | 50 => oddTile50
  | 51 => oddTile51
  | 52 => oddTile52
  | 53 => oddTile53
  | 54 => oddTile54
  | 55 => oddTile55
  | 56 => oddTile56
  | 57 => oddTile57
  | 58 => oddTile58
  | 59 => oddTile59
  | 60 => oddTile60
  | 61 => oddTile61
  | 62 => oddTile62
  | 63 => oddTile63
  | 64 => oddTile64
  | 65 => oddTile65
  | 66 => oddTile66
  | 67 => oddTile67
  | 68 => oddTile68
  | 69 => oddTile69
  | 70 => oddTile70
  | 71 => oddTile71
  | 72 => oddTile72
  | 73 => oddTile73
  | 74 => oddTile74
  | 75 => oddTile75
  | 76 => oddTile76
  | 77 => oddTile77
  | 78 => oddTile78
  | 79 => oddTile79
  | 80 => oddTile80
  | 81 => oddTile81
  | 82 => oddTile82
  | 83 => oddTile83
  | 84 => oddTile84
  | 85 => oddTile85
  | 86 => oddTile86
  | 87 => oddTile87
  | 88 => oddTile88
  | 89 => oddTile89
  | 90 => oddTile90
  | 91 => oddTile91
  | 92 => oddTile92
  | 93 => oddTile93
  | 94 => oddTile94
  | 95 => oddTile95
  | 96 => oddTile96
  | 97 => oddTile97
  | 98 => oddTile98
  | 99 => oddTile99
  | 100 => oddTile100
  | 101 => oddTile101
  | 102 => oddTile102
  | 103 => oddTile103
  | 104 => oddTile104
  | 105 => oddTile105
  | 106 => oddTile106
  | 107 => oddTile107
  | 108 => oddTile108
  | 109 => oddTile109
  | 110 => oddTile110
  | 111 => oddTile111
  | 112 => oddTile112
  | 113 => oddTile113
  | 114 => oddTile114
  | 115 => oddTile115
  | 116 => oddTile116
  | 117 => oddTile117
  | 118 => oddTile118
  | 119 => oddTile119
  | 120 => oddTile120
  | 121 => oddTile121
  | 122 => oddTile122
  | 123 => oddTile123
  | 124 => oddTile124
  | 125 => oddTile125
  | 126 => oddTile126
  | 127 => oddTile127
  | 128 => oddTile128
  | 129 => oddTile129
  | 130 => oddTile130
  | 131 => oddTile131
  | 132 => oddTile132
  | 133 => oddTile133
  | 134 => oddTile134
  | 135 => oddTile135
  | 136 => oddTile136
  | 137 => oddTile137
  | 138 => oddTile138
  | 139 => oddTile139
  | 140 => oddTile140
  | 141 => oddTile141
  | 142 => oddTile142
  | 143 => oddTile143
  | 144 => oddTile144
  | 145 => oddTile145
  | 146 => oddTile146
  | 147 => oddTile147
  | 148 => oddTile148
  | 149 => oddTile149
  | 150 => oddTile150
  | 151 => oddTile151
  | 152 => oddTile152
  | 153 => oddTile153
  | 154 => oddTile154
  | 155 => oddTile155
  | 156 => oddTile156
  | 157 => oddTile157
  | 158 => oddTile158
  | 159 => oddTile159
  | 160 => oddTile160
  | 161 => oddTile161
  | 162 => oddTile162
  | 163 => oddTile163
  | 164 => oddTile164
  | 165 => oddTile165
  | 166 => oddTile166
  | 167 => oddTile167
  | 168 => oddTile168
  | 169 => oddTile169
  | 170 => oddTile170
  | 171 => oddTile171
  | 172 => oddTile172
  | 173 => oddTile173
  | 174 => oddTile174
  | 175 => oddTile175
  | 176 => oddTile176
  | 177 => oddTile177
  | 178 => oddTile178
  | 179 => oddTile179
  | 180 => oddTile180
  | 181 => oddTile181
  | 182 => oddTile182
  | 183 => oddTile183
  | 184 => oddTile184
  | 185 => oddTile185
  | 186 => oddTile186
  | 187 => oddTile187
  | 188 => oddTile188
  | 189 => oddTile189
  | 190 => oddTile190
  | 191 => oddTile191
  | 192 => oddTile192
  | 193 => oddTile193
  | 194 => oddTile194
  | 195 => oddTile195
  | 196 => oddTile196
  | 197 => oddTile197
  | 198 => oddTile198
  | 199 => oddTile199
  | 200 => oddTile200
  | 201 => oddTile201
  | 202 => oddTile202
  | 203 => oddTile203
  | 204 => oddTile204
  | 205 => oddTile205
  | 206 => oddTile206
  | 207 => oddTile207
  | 208 => oddTile208
  | 209 => oddTile209
  | 210 => oddTile210
  | 211 => oddTile211
  | 212 => oddTile212
  | 213 => oddTile213
  | 214 => oddTile214
  | 215 => oddTile215
  | 216 => oddTile216
  | 217 => oddTile217
  | 218 => oddTile218
  | 219 => oddTile219
  | 220 => oddTile220
  | 221 => oddTile221
  | 222 => oddTile222
  | 223 => oddTile223
  | 224 => oddTile224
  | 225 => oddTile225
  | 226 => oddTile226
  | 227 => oddTile227
  | 228 => oddTile228
  | 229 => oddTile229
  | 230 => oddTile230
  | 231 => oddTile231
  | 232 => oddTile232
  | 233 => oddTile233
  | 234 => oddTile234
  | 235 => oddTile235
  | 236 => oddTile236
  | 237 => oddTile237
  | 238 => oddTile238
  | 239 => oddTile239
  | 240 => oddTile240
  | 241 => oddTile241
  | 242 => oddTile242
  | 243 => oddTile243
  | 244 => oddTile244
  | 245 => oddTile245
  | 246 => oddTile246
  | 247 => oddTile247
  | 248 => oddTile248
  | 249 => oddTile249
  | 250 => oddTile250
  | 251 => oddTile251
  | 252 => oddTile252
  | 253 => oddTile253
  | 254 => oddTile254
  | 255 => oddTile255
  | 256 => oddTile256
  | 257 => oddTile257
  | 258 => oddTile258
  | 259 => oddTile259
  | 260 => oddTile260
  | 261 => oddTile261
  | 262 => oddTile262
  | 263 => oddTile263
  | 264 => oddTile264
  | 265 => oddTile265
  | 266 => oddTile266
  | 267 => oddTile267
  | 268 => oddTile268
  | 269 => oddTile269
  | 270 => oddTile270
  | 271 => oddTile271
  | 272 => oddTile272
  | 273 => oddTile273
  | 274 => oddTile274
  | 275 => oddTile275
  | 276 => oddTile276
  | 277 => oddTile277
  | 278 => oddTile278
  | 279 => oddTile279
  | 280 => oddTile280
  | 281 => oddTile281
  | 282 => oddTile282
  | 283 => oddTile283
  | 284 => oddTile284
  | 285 => oddTile285
  | 286 => oddTile286
  | 287 => oddTile287
  | 288 => oddTile288
  | 289 => oddTile289
  | 290 => oddTile290
  | 291 => oddTile291
  | 292 => oddTile292
  | 293 => oddTile293
  | 294 => oddTile294
  | 295 => oddTile295
  | 296 => oddTile296
  | 297 => oddTile297
  | 298 => oddTile298
  | 299 => oddTile299
  | 300 => oddTile300
  | 301 => oddTile301
  | 302 => oddTile302
  | 303 => oddTile303
  | 304 => oddTile304
  | 305 => oddTile305
  | 306 => oddTile306
  | 307 => oddTile307
  | 308 => oddTile308
  | 309 => oddTile309
  | 310 => oddTile310
  | 311 => oddTile311
  | 312 => oddTile312
  | 313 => oddTile313
  | 314 => oddTile314
  | 315 => oddTile315
  | 316 => oddTile316
  | 317 => oddTile317
  | 318 => oddTile318
  | _ => 0

/-- The column group indices of tile `n`. -/
def oddTileIdx (n : ℕ) : ℕ :=
  match n with
  | 0 => oddTile0Idx
  | 1 => oddTile1Idx
  | 2 => oddTile2Idx
  | 3 => oddTile3Idx
  | 4 => oddTile4Idx
  | 5 => oddTile5Idx
  | 6 => oddTile6Idx
  | 7 => oddTile7Idx
  | 8 => oddTile8Idx
  | 9 => oddTile9Idx
  | 10 => oddTile10Idx
  | 11 => oddTile11Idx
  | 12 => oddTile12Idx
  | 13 => oddTile13Idx
  | 14 => oddTile14Idx
  | 15 => oddTile15Idx
  | 16 => oddTile16Idx
  | 17 => oddTile17Idx
  | 18 => oddTile18Idx
  | 19 => oddTile19Idx
  | 20 => oddTile20Idx
  | 21 => oddTile21Idx
  | 22 => oddTile22Idx
  | 23 => oddTile23Idx
  | 24 => oddTile24Idx
  | 25 => oddTile25Idx
  | 26 => oddTile26Idx
  | 27 => oddTile27Idx
  | 28 => oddTile28Idx
  | 29 => oddTile29Idx
  | 30 => oddTile30Idx
  | 31 => oddTile31Idx
  | 32 => oddTile32Idx
  | 33 => oddTile33Idx
  | 34 => oddTile34Idx
  | 35 => oddTile35Idx
  | 36 => oddTile36Idx
  | 37 => oddTile37Idx
  | 38 => oddTile38Idx
  | 39 => oddTile39Idx
  | 40 => oddTile40Idx
  | 41 => oddTile41Idx
  | 42 => oddTile42Idx
  | 43 => oddTile43Idx
  | 44 => oddTile44Idx
  | 45 => oddTile45Idx
  | 46 => oddTile46Idx
  | 47 => oddTile47Idx
  | 48 => oddTile48Idx
  | 49 => oddTile49Idx
  | 50 => oddTile50Idx
  | 51 => oddTile51Idx
  | 52 => oddTile52Idx
  | 53 => oddTile53Idx
  | 54 => oddTile54Idx
  | 55 => oddTile55Idx
  | 56 => oddTile56Idx
  | 57 => oddTile57Idx
  | 58 => oddTile58Idx
  | 59 => oddTile59Idx
  | 60 => oddTile60Idx
  | 61 => oddTile61Idx
  | 62 => oddTile62Idx
  | 63 => oddTile63Idx
  | 64 => oddTile64Idx
  | 65 => oddTile65Idx
  | 66 => oddTile66Idx
  | 67 => oddTile67Idx
  | 68 => oddTile68Idx
  | 69 => oddTile69Idx
  | 70 => oddTile70Idx
  | 71 => oddTile71Idx
  | 72 => oddTile72Idx
  | 73 => oddTile73Idx
  | 74 => oddTile74Idx
  | 75 => oddTile75Idx
  | 76 => oddTile76Idx
  | 77 => oddTile77Idx
  | 78 => oddTile78Idx
  | 79 => oddTile79Idx
  | 80 => oddTile80Idx
  | 81 => oddTile81Idx
  | 82 => oddTile82Idx
  | 83 => oddTile83Idx
  | 84 => oddTile84Idx
  | 85 => oddTile85Idx
  | 86 => oddTile86Idx
  | 87 => oddTile87Idx
  | 88 => oddTile88Idx
  | 89 => oddTile89Idx
  | 90 => oddTile90Idx
  | 91 => oddTile91Idx
  | 92 => oddTile92Idx
  | 93 => oddTile93Idx
  | 94 => oddTile94Idx
  | 95 => oddTile95Idx
  | 96 => oddTile96Idx
  | 97 => oddTile97Idx
  | 98 => oddTile98Idx
  | 99 => oddTile99Idx
  | 100 => oddTile100Idx
  | 101 => oddTile101Idx
  | 102 => oddTile102Idx
  | 103 => oddTile103Idx
  | 104 => oddTile104Idx
  | 105 => oddTile105Idx
  | 106 => oddTile106Idx
  | 107 => oddTile107Idx
  | 108 => oddTile108Idx
  | 109 => oddTile109Idx
  | 110 => oddTile110Idx
  | 111 => oddTile111Idx
  | 112 => oddTile112Idx
  | 113 => oddTile113Idx
  | 114 => oddTile114Idx
  | 115 => oddTile115Idx
  | 116 => oddTile116Idx
  | 117 => oddTile117Idx
  | 118 => oddTile118Idx
  | 119 => oddTile119Idx
  | 120 => oddTile120Idx
  | 121 => oddTile121Idx
  | 122 => oddTile122Idx
  | 123 => oddTile123Idx
  | 124 => oddTile124Idx
  | 125 => oddTile125Idx
  | 126 => oddTile126Idx
  | 127 => oddTile127Idx
  | 128 => oddTile128Idx
  | 129 => oddTile129Idx
  | 130 => oddTile130Idx
  | 131 => oddTile131Idx
  | 132 => oddTile132Idx
  | 133 => oddTile133Idx
  | 134 => oddTile134Idx
  | 135 => oddTile135Idx
  | 136 => oddTile136Idx
  | 137 => oddTile137Idx
  | 138 => oddTile138Idx
  | 139 => oddTile139Idx
  | 140 => oddTile140Idx
  | 141 => oddTile141Idx
  | 142 => oddTile142Idx
  | 143 => oddTile143Idx
  | 144 => oddTile144Idx
  | 145 => oddTile145Idx
  | 146 => oddTile146Idx
  | 147 => oddTile147Idx
  | 148 => oddTile148Idx
  | 149 => oddTile149Idx
  | 150 => oddTile150Idx
  | 151 => oddTile151Idx
  | 152 => oddTile152Idx
  | 153 => oddTile153Idx
  | 154 => oddTile154Idx
  | 155 => oddTile155Idx
  | 156 => oddTile156Idx
  | 157 => oddTile157Idx
  | 158 => oddTile158Idx
  | 159 => oddTile159Idx
  | 160 => oddTile160Idx
  | 161 => oddTile161Idx
  | 162 => oddTile162Idx
  | 163 => oddTile163Idx
  | 164 => oddTile164Idx
  | 165 => oddTile165Idx
  | 166 => oddTile166Idx
  | 167 => oddTile167Idx
  | 168 => oddTile168Idx
  | 169 => oddTile169Idx
  | 170 => oddTile170Idx
  | 171 => oddTile171Idx
  | 172 => oddTile172Idx
  | 173 => oddTile173Idx
  | 174 => oddTile174Idx
  | 175 => oddTile175Idx
  | 176 => oddTile176Idx
  | 177 => oddTile177Idx
  | 178 => oddTile178Idx
  | 179 => oddTile179Idx
  | 180 => oddTile180Idx
  | 181 => oddTile181Idx
  | 182 => oddTile182Idx
  | 183 => oddTile183Idx
  | 184 => oddTile184Idx
  | 185 => oddTile185Idx
  | 186 => oddTile186Idx
  | 187 => oddTile187Idx
  | 188 => oddTile188Idx
  | 189 => oddTile189Idx
  | 190 => oddTile190Idx
  | 191 => oddTile191Idx
  | 192 => oddTile192Idx
  | 193 => oddTile193Idx
  | 194 => oddTile194Idx
  | 195 => oddTile195Idx
  | 196 => oddTile196Idx
  | 197 => oddTile197Idx
  | 198 => oddTile198Idx
  | 199 => oddTile199Idx
  | 200 => oddTile200Idx
  | 201 => oddTile201Idx
  | 202 => oddTile202Idx
  | 203 => oddTile203Idx
  | 204 => oddTile204Idx
  | 205 => oddTile205Idx
  | 206 => oddTile206Idx
  | 207 => oddTile207Idx
  | 208 => oddTile208Idx
  | 209 => oddTile209Idx
  | 210 => oddTile210Idx
  | 211 => oddTile211Idx
  | 212 => oddTile212Idx
  | 213 => oddTile213Idx
  | 214 => oddTile214Idx
  | 215 => oddTile215Idx
  | 216 => oddTile216Idx
  | 217 => oddTile217Idx
  | 218 => oddTile218Idx
  | 219 => oddTile219Idx
  | 220 => oddTile220Idx
  | 221 => oddTile221Idx
  | 222 => oddTile222Idx
  | 223 => oddTile223Idx
  | 224 => oddTile224Idx
  | 225 => oddTile225Idx
  | 226 => oddTile226Idx
  | 227 => oddTile227Idx
  | 228 => oddTile228Idx
  | 229 => oddTile229Idx
  | 230 => oddTile230Idx
  | 231 => oddTile231Idx
  | 232 => oddTile232Idx
  | 233 => oddTile233Idx
  | 234 => oddTile234Idx
  | 235 => oddTile235Idx
  | 236 => oddTile236Idx
  | 237 => oddTile237Idx
  | 238 => oddTile238Idx
  | 239 => oddTile239Idx
  | 240 => oddTile240Idx
  | 241 => oddTile241Idx
  | 242 => oddTile242Idx
  | 243 => oddTile243Idx
  | 244 => oddTile244Idx
  | 245 => oddTile245Idx
  | 246 => oddTile246Idx
  | 247 => oddTile247Idx
  | 248 => oddTile248Idx
  | 249 => oddTile249Idx
  | 250 => oddTile250Idx
  | 251 => oddTile251Idx
  | 252 => oddTile252Idx
  | 253 => oddTile253Idx
  | 254 => oddTile254Idx
  | 255 => oddTile255Idx
  | 256 => oddTile256Idx
  | 257 => oddTile257Idx
  | 258 => oddTile258Idx
  | 259 => oddTile259Idx
  | 260 => oddTile260Idx
  | 261 => oddTile261Idx
  | 262 => oddTile262Idx
  | 263 => oddTile263Idx
  | 264 => oddTile264Idx
  | 265 => oddTile265Idx
  | 266 => oddTile266Idx
  | 267 => oddTile267Idx
  | 268 => oddTile268Idx
  | 269 => oddTile269Idx
  | 270 => oddTile270Idx
  | 271 => oddTile271Idx
  | 272 => oddTile272Idx
  | 273 => oddTile273Idx
  | 274 => oddTile274Idx
  | 275 => oddTile275Idx
  | 276 => oddTile276Idx
  | 277 => oddTile277Idx
  | 278 => oddTile278Idx
  | 279 => oddTile279Idx
  | 280 => oddTile280Idx
  | 281 => oddTile281Idx
  | 282 => oddTile282Idx
  | 283 => oddTile283Idx
  | 284 => oddTile284Idx
  | 285 => oddTile285Idx
  | 286 => oddTile286Idx
  | 287 => oddTile287Idx
  | 288 => oddTile288Idx
  | 289 => oddTile289Idx
  | 290 => oddTile290Idx
  | 291 => oddTile291Idx
  | 292 => oddTile292Idx
  | 293 => oddTile293Idx
  | 294 => oddTile294Idx
  | 295 => oddTile295Idx
  | 296 => oddTile296Idx
  | 297 => oddTile297Idx
  | 298 => oddTile298Idx
  | 299 => oddTile299Idx
  | 300 => oddTile300Idx
  | 301 => oddTile301Idx
  | 302 => oddTile302Idx
  | 303 => oddTile303Idx
  | 304 => oddTile304Idx
  | 305 => oddTile305Idx
  | 306 => oddTile306Idx
  | 307 => oddTile307Idx
  | 308 => oddTile308Idx
  | 309 => oddTile309Idx
  | 310 => oddTile310Idx
  | 311 => oddTile311Idx
  | 312 => oddTile312Idx
  | 313 => oddTile313Idx
  | 314 => oddTile314Idx
  | 315 => oddTile315Idx
  | 316 => oddTile316Idx
  | 317 => oddTile317Idx
  | 318 => oddTile318Idx
  | _ => 0

/-- The parameters of the tiles: stride (bits `0`-`7`), rounding depth (`8`-`15`), slot width
(`16`-`39`), row group (`40`-`47`) and number of blocks (`48`-`55`). -/
def oddTileMetaTable : ℕ := precomputed% 2233 0xd2b5ba17ae35c5bf
  computed_nat% (listPack 56 [
    1125904482831138, 1125903912405538, 1407378318690850, 1407377748265506, 1688852154550818,
    2251801537546530, 2814750777935906, 2814754200488738, 2814753630063138, 3659177276738082,
    5629500830255394, 1127003721828897, 1127003168180769, 1408477591243297, 1689952014305825,
    1971426437368097, 2252900722018593, 3097324960090145, 2534378605382177, 3097327589919265,
    4223226251053345, 3941750028634145, 1128102969215520, 1409577409055264, 1409576872184352,
    1691051312024096, 1972525617645856, 2535475034196256, 3098427806190112, 2535477718551072,
    3379901574941216, 5350225203956000, 1409574187828768, 1129202224990751, 1410676681607711,
    1410676161514015, 1692150618130975, 2255099921434911, 2818049224738847, 3099527061965343,
    3099526541871647, 4225425278503199, 4225423978268703, 1411776465865246, 1411775836719646,
    1693250310113822, 1974724783507742, 2537674107783454, 3382098408769566, 2819151349418526,
    3945050123799070, 5633898725771550, 1412875738417693, 1412875251878429, 1694349620415005,
    2257299087296797, 2820248432544029, 3101725598681629, 3101725355411997, 4509099144251677,
    3946147974481949, 1413975019358748, 1695449526307356, 1976923915815196, 2258398305323292,
    3102822648252444, 3102824879622684, 3947249222552092, 5917572767680796, 288072176502044,
    1415074308688411, 1696548832414235, 1978023242893595, 2540972630083867, 3103922017273883,
    3385399145663003, 4511298259781915, 4511297014073371, 1697648583117338, 1979123014568218,
    2260597446019354, 2823546854180890, 3386498443381274, 3949448178698778, 5919771816102170,
    571746168079642, 1698747889224217, 1980222341646617, 2261696794069273, 2824646223202329,
    3387597749488153, 4232022365047065, 5639396095166489, 1699847400851993, 1981321853274393,
    2544271177550105, 3107220606683161, 3670172237826585, 4796071515523353, 3951645431957529,
    1700946715347480, 1982421188741400, 2545370638846232, 3108319988287512, 3952746529032728,
    5360120607279384, 2263894756165400, 1983521014941975, 2264995412838679, 2827944883914775,
    3390895898495255, 4516795708868887, 5361219481372695, 1984620346214678, 2266094861551894,
    2829044261324822, 3673470206478614, 5080844905482518, 3954943891343382, 1985719685875989,
    2548669198895381, 3111618623834133, 3956044522850581, 5644893942712597, 1985718188508693,
    2268294010636564, 2549768484030484, 3394192994732052, 4520093824321812, 5927468036786196,
    2269393522264340, 2832342972368916, 3395292422473492, 4802668312660244, 5084142450509844,
    2270492878702867, 2833442353973267, 3396391829243667, 5366717622520083, 3677866805954323,
    2553067220240658, 3116016720676882, 3960442103793938, 6212241690986514, 1145691204224274,
    2554166593456145, 3117116119058449, 4243016453720081, 6494815982192657, 2555266105083921,
    3118215630686225, 4525590942058513, 5932965469095953, 2837840463398928, 3400789947057936,
    5089640277084176, 4245214810081040, 2838939853391887, 3401889429325583, 5653689620498447,
    2838939287160335, 3121514228484110, 3684463829583630, 6499213949011982, 869713768875022,
    3122613740111886, 3685563282491150, 6781788437350414, 307863327081486, 3123713146882061,
    3968138077014029, 5938462859462669, 3406287538751244, 4532187445593868, 4532187294598924,
    3407387050379020, 4814761933932300, 3970336802473740, 3408486473926411, 5378811310901003,
    2564061266970123, 3409585985554187, 5661385799239435, 2002210779038987, 3692160394200842,
    6225435184596746, 595935356781578, 3693259834525193, 5945059648210441, 3694359346152969,
    5664684183127561, 3976933771576840, 4539883724998152, 3978033283204616, 4259508259915272,
    4260607717017095, 3134707780814087, 4543182205355527, 2572857309660423, 4825756647556358,
    1448056876696582, 5389806112605446, 604731433026310, 5109430609773573, 4829055144690693,
    3985729696826116, 3705354231743236, 3424978766660356, 2300178350473731, 2019802885390851,
    1739427420307971, 1459051955225091, 2586055513475617, 3430479336311329, 5119327812454689,
    5963755372415521, 9341453293586977, 2587154765056544, 3431578621446688, 5401902250461472,
    5964854619802144, 8498127531149600, 2869729001736735, 3714152761657887, 5965951405132063,
    6528903828998687, 6247426381842719, 3152303246805534, 4278202021186078, 6248528116451870,
    8500327300991518, 2589350273484574, 3153402523552285, 4279301335681309, 6249627389004317,
    9345851524647453, 1183074645706013, 3435976785398300, 4843350494546204, 6813676623366684,
    8502525309225244, 3437076078922267, 5125924919970075, 7096250889407003, 7377724507162907,
    3719650357545498, 5408499127290138, 7941775117257242, 5408498582030362, 4002224644557337,
    5972548328098073, 9068774330206745, 2594847768708889, 4003324156185113, 5973647839725849,
    9351348818545177, 2032997222057497, 4285898451585304, 6537698365934104, 9915397885135128,
    4568472755374359, 6820272665528599, 8790597116627223, 4851047067552022, 7384321950222614,
    7384321304299798, 4852146411407637, 7666896266594581, 6540995655108629, 5416195717073172,
    9075370498197780, 3727344850175764, 5417295228700948, 9076470009825556, 3446969385092884,
    5699869566044435, 10203469273106707, 1477743799698963, 5982443911776530, 10767518591355154,
    6265018265896977, 9642718057728017, 6547592628406288, 8799392509200400, 6548692140034064,
    8519017044117520, 6831266510931983, 7675691503978511, 7395315925649422, 6269415901366286,
    7396415437277198, 5989040436283406, 7960464797468685, 4864239835547405, 8805989142759180,
    3176489306555916, 8807088654386956, 2896113841473036, 9934087984776971, 926888360936459,
    10216662393423626, 9936286928340746, 9092961438533129, 8812585973450249, 7969260492031496,
    7688885026948616, 6845559553918471, 6565184088835591, 5721858624193798, 5441483159110918,
    4598157702857733, 4317782237774853, 3192981813199620, 2912606348116740, 2632230883033860,
    1225955490136579, 945580025053699, 665204559970819, 384829094887939])

/-- The stride of tile `n`. -/
def oddTileS (n : ℕ) : ℕ := slot 8 0 (slot 56 n oddTileMetaTable)

/-- The rounding depth of tile `n`. -/
def oddTileD (n : ℕ) : ℕ := slot 8 1 (slot 56 n oddTileMetaTable)

/-- The slot width of the blocks of tile `n`. -/
def oddTileW (n : ℕ) : ℕ := slot 24 0 (slot 56 n oddTileMetaTable / 2 ^ 16)

/-- The row group of tile `n`. -/
def oddTileRow (n : ℕ) : ℕ := slot 8 5 (slot 56 n oddTileMetaTable)

/-- The number of blocks of tile `n`. -/
def oddTileL (n : ℕ) : ℕ := slot 8 6 (slot 56 n oddTileMetaTable)

/-- The column index literals of the tiles in slots of `512` bits. -/
def oddTileIdxTable : ℕ := precomputed% 20353 0x53b93ca9fc1caf6c
  computed_nat% (packSlots 512 319 oddTileIdx)

/-- For each odd tile `n < 319`, its `512`-bit slot in the index table is exactly
`oddTileIdx n`, the packed `7`-bit column-group indices. -/
theorem oddTileIdxTable_spec : ∀ n : Fin 319, slot 512 n oddTileIdxTable = oddTileIdx n := by
  cega [fast, batch := 319]

/-- The equation of tile `n`. -/
theorem oddTileLit_eq : ∀ n < 319, oddTileLit n =
    tileCert (oddTileS n) (oddTileD n) (oddTileW n) oddNodeRowE
      (oddGroup (oddTileRow n)) (tileInput oddGroup (oddTileRow n) (oddTileL n)
        (oddTileIdx n)) := fun n hn ↦
  match n, hn with
  | 0, _ => oddTile0_eq
  | 1, _ => oddTile1_eq
  | 2, _ => oddTile2_eq
  | 3, _ => oddTile3_eq
  | 4, _ => oddTile4_eq
  | 5, _ => oddTile5_eq
  | 6, _ => oddTile6_eq
  | 7, _ => oddTile7_eq
  | 8, _ => oddTile8_eq
  | 9, _ => oddTile9_eq
  | 10, _ => oddTile10_eq
  | 11, _ => oddTile11_eq
  | 12, _ => oddTile12_eq
  | 13, _ => oddTile13_eq
  | 14, _ => oddTile14_eq
  | 15, _ => oddTile15_eq
  | 16, _ => oddTile16_eq
  | 17, _ => oddTile17_eq
  | 18, _ => oddTile18_eq
  | 19, _ => oddTile19_eq
  | 20, _ => oddTile20_eq
  | 21, _ => oddTile21_eq
  | 22, _ => oddTile22_eq
  | 23, _ => oddTile23_eq
  | 24, _ => oddTile24_eq
  | 25, _ => oddTile25_eq
  | 26, _ => oddTile26_eq
  | 27, _ => oddTile27_eq
  | 28, _ => oddTile28_eq
  | 29, _ => oddTile29_eq
  | 30, _ => oddTile30_eq
  | 31, _ => oddTile31_eq
  | 32, _ => oddTile32_eq
  | 33, _ => oddTile33_eq
  | 34, _ => oddTile34_eq
  | 35, _ => oddTile35_eq
  | 36, _ => oddTile36_eq
  | 37, _ => oddTile37_eq
  | 38, _ => oddTile38_eq
  | 39, _ => oddTile39_eq
  | 40, _ => oddTile40_eq
  | 41, _ => oddTile41_eq
  | 42, _ => oddTile42_eq
  | 43, _ => oddTile43_eq
  | 44, _ => oddTile44_eq
  | 45, _ => oddTile45_eq
  | 46, _ => oddTile46_eq
  | 47, _ => oddTile47_eq
  | 48, _ => oddTile48_eq
  | 49, _ => oddTile49_eq
  | 50, _ => oddTile50_eq
  | 51, _ => oddTile51_eq
  | 52, _ => oddTile52_eq
  | 53, _ => oddTile53_eq
  | 54, _ => oddTile54_eq
  | 55, _ => oddTile55_eq
  | 56, _ => oddTile56_eq
  | 57, _ => oddTile57_eq
  | 58, _ => oddTile58_eq
  | 59, _ => oddTile59_eq
  | 60, _ => oddTile60_eq
  | 61, _ => oddTile61_eq
  | 62, _ => oddTile62_eq
  | 63, _ => oddTile63_eq
  | 64, _ => oddTile64_eq
  | 65, _ => oddTile65_eq
  | 66, _ => oddTile66_eq
  | 67, _ => oddTile67_eq
  | 68, _ => oddTile68_eq
  | 69, _ => oddTile69_eq
  | 70, _ => oddTile70_eq
  | 71, _ => oddTile71_eq
  | 72, _ => oddTile72_eq
  | 73, _ => oddTile73_eq
  | 74, _ => oddTile74_eq
  | 75, _ => oddTile75_eq
  | 76, _ => oddTile76_eq
  | 77, _ => oddTile77_eq
  | 78, _ => oddTile78_eq
  | 79, _ => oddTile79_eq
  | 80, _ => oddTile80_eq
  | 81, _ => oddTile81_eq
  | 82, _ => oddTile82_eq
  | 83, _ => oddTile83_eq
  | 84, _ => oddTile84_eq
  | 85, _ => oddTile85_eq
  | 86, _ => oddTile86_eq
  | 87, _ => oddTile87_eq
  | 88, _ => oddTile88_eq
  | 89, _ => oddTile89_eq
  | 90, _ => oddTile90_eq
  | 91, _ => oddTile91_eq
  | 92, _ => oddTile92_eq
  | 93, _ => oddTile93_eq
  | 94, _ => oddTile94_eq
  | 95, _ => oddTile95_eq
  | 96, _ => oddTile96_eq
  | 97, _ => oddTile97_eq
  | 98, _ => oddTile98_eq
  | 99, _ => oddTile99_eq
  | 100, _ => oddTile100_eq
  | 101, _ => oddTile101_eq
  | 102, _ => oddTile102_eq
  | 103, _ => oddTile103_eq
  | 104, _ => oddTile104_eq
  | 105, _ => oddTile105_eq
  | 106, _ => oddTile106_eq
  | 107, _ => oddTile107_eq
  | 108, _ => oddTile108_eq
  | 109, _ => oddTile109_eq
  | 110, _ => oddTile110_eq
  | 111, _ => oddTile111_eq
  | 112, _ => oddTile112_eq
  | 113, _ => oddTile113_eq
  | 114, _ => oddTile114_eq
  | 115, _ => oddTile115_eq
  | 116, _ => oddTile116_eq
  | 117, _ => oddTile117_eq
  | 118, _ => oddTile118_eq
  | 119, _ => oddTile119_eq
  | 120, _ => oddTile120_eq
  | 121, _ => oddTile121_eq
  | 122, _ => oddTile122_eq
  | 123, _ => oddTile123_eq
  | 124, _ => oddTile124_eq
  | 125, _ => oddTile125_eq
  | 126, _ => oddTile126_eq
  | 127, _ => oddTile127_eq
  | 128, _ => oddTile128_eq
  | 129, _ => oddTile129_eq
  | 130, _ => oddTile130_eq
  | 131, _ => oddTile131_eq
  | 132, _ => oddTile132_eq
  | 133, _ => oddTile133_eq
  | 134, _ => oddTile134_eq
  | 135, _ => oddTile135_eq
  | 136, _ => oddTile136_eq
  | 137, _ => oddTile137_eq
  | 138, _ => oddTile138_eq
  | 139, _ => oddTile139_eq
  | 140, _ => oddTile140_eq
  | 141, _ => oddTile141_eq
  | 142, _ => oddTile142_eq
  | 143, _ => oddTile143_eq
  | 144, _ => oddTile144_eq
  | 145, _ => oddTile145_eq
  | 146, _ => oddTile146_eq
  | 147, _ => oddTile147_eq
  | 148, _ => oddTile148_eq
  | 149, _ => oddTile149_eq
  | 150, _ => oddTile150_eq
  | 151, _ => oddTile151_eq
  | 152, _ => oddTile152_eq
  | 153, _ => oddTile153_eq
  | 154, _ => oddTile154_eq
  | 155, _ => oddTile155_eq
  | 156, _ => oddTile156_eq
  | 157, _ => oddTile157_eq
  | 158, _ => oddTile158_eq
  | 159, _ => oddTile159_eq
  | 160, _ => oddTile160_eq
  | 161, _ => oddTile161_eq
  | 162, _ => oddTile162_eq
  | 163, _ => oddTile163_eq
  | 164, _ => oddTile164_eq
  | 165, _ => oddTile165_eq
  | 166, _ => oddTile166_eq
  | 167, _ => oddTile167_eq
  | 168, _ => oddTile168_eq
  | 169, _ => oddTile169_eq
  | 170, _ => oddTile170_eq
  | 171, _ => oddTile171_eq
  | 172, _ => oddTile172_eq
  | 173, _ => oddTile173_eq
  | 174, _ => oddTile174_eq
  | 175, _ => oddTile175_eq
  | 176, _ => oddTile176_eq
  | 177, _ => oddTile177_eq
  | 178, _ => oddTile178_eq
  | 179, _ => oddTile179_eq
  | 180, _ => oddTile180_eq
  | 181, _ => oddTile181_eq
  | 182, _ => oddTile182_eq
  | 183, _ => oddTile183_eq
  | 184, _ => oddTile184_eq
  | 185, _ => oddTile185_eq
  | 186, _ => oddTile186_eq
  | 187, _ => oddTile187_eq
  | 188, _ => oddTile188_eq
  | 189, _ => oddTile189_eq
  | 190, _ => oddTile190_eq
  | 191, _ => oddTile191_eq
  | 192, _ => oddTile192_eq
  | 193, _ => oddTile193_eq
  | 194, _ => oddTile194_eq
  | 195, _ => oddTile195_eq
  | 196, _ => oddTile196_eq
  | 197, _ => oddTile197_eq
  | 198, _ => oddTile198_eq
  | 199, _ => oddTile199_eq
  | 200, _ => oddTile200_eq
  | 201, _ => oddTile201_eq
  | 202, _ => oddTile202_eq
  | 203, _ => oddTile203_eq
  | 204, _ => oddTile204_eq
  | 205, _ => oddTile205_eq
  | 206, _ => oddTile206_eq
  | 207, _ => oddTile207_eq
  | 208, _ => oddTile208_eq
  | 209, _ => oddTile209_eq
  | 210, _ => oddTile210_eq
  | 211, _ => oddTile211_eq
  | 212, _ => oddTile212_eq
  | 213, _ => oddTile213_eq
  | 214, _ => oddTile214_eq
  | 215, _ => oddTile215_eq
  | 216, _ => oddTile216_eq
  | 217, _ => oddTile217_eq
  | 218, _ => oddTile218_eq
  | 219, _ => oddTile219_eq
  | 220, _ => oddTile220_eq
  | 221, _ => oddTile221_eq
  | 222, _ => oddTile222_eq
  | 223, _ => oddTile223_eq
  | 224, _ => oddTile224_eq
  | 225, _ => oddTile225_eq
  | 226, _ => oddTile226_eq
  | 227, _ => oddTile227_eq
  | 228, _ => oddTile228_eq
  | 229, _ => oddTile229_eq
  | 230, _ => oddTile230_eq
  | 231, _ => oddTile231_eq
  | 232, _ => oddTile232_eq
  | 233, _ => oddTile233_eq
  | 234, _ => oddTile234_eq
  | 235, _ => oddTile235_eq
  | 236, _ => oddTile236_eq
  | 237, _ => oddTile237_eq
  | 238, _ => oddTile238_eq
  | 239, _ => oddTile239_eq
  | 240, _ => oddTile240_eq
  | 241, _ => oddTile241_eq
  | 242, _ => oddTile242_eq
  | 243, _ => oddTile243_eq
  | 244, _ => oddTile244_eq
  | 245, _ => oddTile245_eq
  | 246, _ => oddTile246_eq
  | 247, _ => oddTile247_eq
  | 248, _ => oddTile248_eq
  | 249, _ => oddTile249_eq
  | 250, _ => oddTile250_eq
  | 251, _ => oddTile251_eq
  | 252, _ => oddTile252_eq
  | 253, _ => oddTile253_eq
  | 254, _ => oddTile254_eq
  | 255, _ => oddTile255_eq
  | 256, _ => oddTile256_eq
  | 257, _ => oddTile257_eq
  | 258, _ => oddTile258_eq
  | 259, _ => oddTile259_eq
  | 260, _ => oddTile260_eq
  | 261, _ => oddTile261_eq
  | 262, _ => oddTile262_eq
  | 263, _ => oddTile263_eq
  | 264, _ => oddTile264_eq
  | 265, _ => oddTile265_eq
  | 266, _ => oddTile266_eq
  | 267, _ => oddTile267_eq
  | 268, _ => oddTile268_eq
  | 269, _ => oddTile269_eq
  | 270, _ => oddTile270_eq
  | 271, _ => oddTile271_eq
  | 272, _ => oddTile272_eq
  | 273, _ => oddTile273_eq
  | 274, _ => oddTile274_eq
  | 275, _ => oddTile275_eq
  | 276, _ => oddTile276_eq
  | 277, _ => oddTile277_eq
  | 278, _ => oddTile278_eq
  | 279, _ => oddTile279_eq
  | 280, _ => oddTile280_eq
  | 281, _ => oddTile281_eq
  | 282, _ => oddTile282_eq
  | 283, _ => oddTile283_eq
  | 284, _ => oddTile284_eq
  | 285, _ => oddTile285_eq
  | 286, _ => oddTile286_eq
  | 287, _ => oddTile287_eq
  | 288, _ => oddTile288_eq
  | 289, _ => oddTile289_eq
  | 290, _ => oddTile290_eq
  | 291, _ => oddTile291_eq
  | 292, _ => oddTile292_eq
  | 293, _ => oddTile293_eq
  | 294, _ => oddTile294_eq
  | 295, _ => oddTile295_eq
  | 296, _ => oddTile296_eq
  | 297, _ => oddTile297_eq
  | 298, _ => oddTile298_eq
  | 299, _ => oddTile299_eq
  | 300, _ => oddTile300_eq
  | 301, _ => oddTile301_eq
  | 302, _ => oddTile302_eq
  | 303, _ => oddTile303_eq
  | 304, _ => oddTile304_eq
  | 305, _ => oddTile305_eq
  | 306, _ => oddTile306_eq
  | 307, _ => oddTile307_eq
  | 308, _ => oddTile308_eq
  | 309, _ => oddTile309_eq
  | 310, _ => oddTile310_eq
  | 311, _ => oddTile311_eq
  | 312, _ => oddTile312_eq
  | 313, _ => oddTile313_eq
  | 314, _ => oddTile314_eq
  | 315, _ => oddTile315_eq
  | 316, _ => oddTile316_eq
  | 317, _ => oddTile317_eq
  | 318, _ => oddTile318_eq
  | _ + 319, h => absurd h (by omega)

/-- The location table of the blocks. -/
def oddLocTable : ℕ := precomputed% 36098 0x806e3b905200e04b
  computed_nat% (buildLoc 95 319 oddTileRow oddTileL fun n ↦ slot 512 n oddTileIdxTable)

/-- The tile of the block of the groups `(gA, gB)`. -/
def oddLocTile (gA gB : ℕ) : ℕ := slot 16 0 (slot 32 (gA * 95 + gB) oddLocTable)

/-- The position of the block of the groups `(gA, gB)` in its tile. -/
def oddLocPos (gA gB : ℕ) : ℕ := slot 8 2 (slot 32 (gA * 95 + gB) oddLocTable)

/-- Whether the block of the groups `(gA, gB)` is stored as `(gB, gA)`. -/
def oddLocSwap (gA gB : ℕ) : ℕ := slot 1 24 (slot 32 (gA * 95 + gB) oddLocTable)

/-- The location table points every pair of groups to a block of the right groups. -/
theorem oddLoc_spec : ∀ gA gB : Fin 95, oddLocTile gA gB < 319 ∧
    oddLocPos gA gB < oddTileL (oddLocTile gA gB) ∧
    (oddLocSwap gA gB = 0 → oddTileRow (oddLocTile gA gB) = gA ∧
      slot 7 (oddLocPos gA gB) (slot 512 (oddLocTile gA gB) oddTileIdxTable) = gB) ∧
    (oddLocSwap gA gB ≠ 0 → oddTileRow (oddLocTile gA gB) = gB ∧
      slot 7 (oddLocPos gA gB) (slot 512 (oddLocTile gA gB) oddTileIdxTable) = gA) := by
  cega [fast, batch := 512]

/-- The strides and slot widths of the tiles fit their blocks. -/
theorem oddTile_shape : ∀ n : Fin 319,
    oddTileS n = (oddGroup (oddTileRow n)).size + 2 ∧
      natAll (oddTileL n) (fun j ↦
        Nat.ble (oddGroup (slot 7 j (oddTileIdx n))).size (oddGroup (oddTileRow n)).size &&
        Nat.ble (64 * (3 + oddTileS n * (oddGroup (slot 7 j (oddTileIdx n))).size))
          (oddTileW n)) = true := by
  cega [fast, batch := 319]

/-- Every block certificate of every tile passed its checks. -/
theorem oddTile_flags : ∀ n : Fin 319,
    natAll (oddTileL n) (fun j ↦ Nat.beq (slot 64 0 (slot (oddTileW n) j (oddTileLit n))) 1) =
      true := by
  cega [fast, batch := 8]

/-- The certified entry of the pairing of the odd modes `a`, `b`: the rounded integer
`∑ c a b / 2 ^ 109` of their block (on the grid `2 ^ (-35)` of the reduced pairing). -/
def oddQEntry (a b : Fin 1260) : ℤ :=
  let gA := oddGroupOf a
  let gB := oddGroupOf b
  let n := oddLocTile gA gB
  let q := if oddLocSwap gA gB = 0 then (oddMode a).column + oddTileS n * (oddMode b).column
    else (oddMode b).column + oddTileS n * (oddMode a).column
  (slot 64 (3 + q) (slot (oddTileW n) (oddLocPos gA gB) (oddTileLit n)) : ℤ) - 2 ^ 63

/-- The exact integer `∑ c a b` behind `oddQEntry a b`, from the block in its stored
orientation. -/
def oddQExact (a b : Fin 1260) : ℤ :=
  let gA := oddGroupOf a
  let gB := oddGroupOf b
  if oddLocSwap gA gB = 0 then
    blockExact oddNodeRowE (oddGroup gA) (oddGroup gB)
      (blockAngularRows (oddGroup gA) (oddGroup gB)) (oddMode a).column (oddMode b).column
  else
    blockExact oddNodeRowE (oddGroup gB) (oddGroup gA)
      (blockAngularRows (oddGroup gB) (oddGroup gA)) (oddMode b).column (oddMode a).column

/-- For `n < 319` and `j < oddTileL n`, block slot `j` of the stored odd tile is the
`blockCert` for its row group and the column group in `7`-bit index slot `j`, using the tile's
stored stride, halving depth and block width. -/
theorem oddTile_block {n j : ℕ} (hn : n < 319) (hj : j < oddTileL n) :
    slot (oddTileW n) j (oddTileLit n) =
      blockCert (oddTileS n) (oddGroup (oddTileRow n)).size
        (oddGroup (slot 7 j (oddTileIdx n))).size (oddTileD n)
        (blockAccOf (oddTileS n) oddNodeRowE (oddGroup (oddTileRow n))
          (oddGroup (slot 7 j (oddTileIdx n)))
          (blockAngularRows (oddGroup (oddTileRow n)) (oddGroup (slot 7 j (oddTileIdx n)))))
    := by
  have hshape := (oddTile_shape ⟨n, hn⟩).2
  rw [natAll_eq_true] at hshape
  rw [oddTileLit_eq n hn, slot_tileCert]
  · simp [tileInput, tileCols, List.getElem_map, List.getElem_range]
  · intro c hc
    simp only [tileInput, tileCols, List.map_map, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have := hshape i hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this.2
  · simpa [tileInput, tileCols] using hj

/-- For odd mode indices `a, b < 1260`, the stored entry differs by at most `1/2` from
`oddQExact a b / 2^109`, with the exact block sum read in its stored orientation. -/
theorem oddQEntry_spec (a b : Fin 1260) :
    |(oddQEntry a b : ℝ) - (oddQExact a b : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  obtain ⟨hgA, -, -, -, hxA⟩ := oddGroupOf_spec a
  obtain ⟨hgB, -, -, -, hxB⟩ := oddGroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := oddLoc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  unfold oddQEntry oddQExact
  simp only
  generalize oddGroupOf a = gA at *
  generalize oddGroupOf b = gB at *
  generalize hnn : oddLocTile gA gB = n at *
  generalize hjj : oddLocPos gA gB = j at *
  have hS : oddTileS n = (oddGroup (oddTileRow n)).size + 2 := (oddTile_shape ⟨n, hn⟩).1
  have hshape := (oddTile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := oddTile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hidx : slot 512 n oddTileIdxTable = oddTileIdx n := oddTileIdxTable_spec ⟨n, hn⟩
  have hblock := oddTile_block hn hj
  have hne : slot (oddTileW n) j (oddTileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  by_cases hsw : oddLocSwap gA gB = 0
  · obtain ⟨hr, hc⟩ := h0 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) oddNodeRowE_slot_lt hne hxA hxB
    push_cast at hE ⊢
    convert hE using 4
    norm_num
  · obtain ⟨hr, hc⟩ := h1 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) oddNodeRowE_slot_lt hne hxB hxA
    push_cast at hE ⊢
    convert hE using 4
    norm_num

end NavierStokes.Nonuniqueness.Ball
