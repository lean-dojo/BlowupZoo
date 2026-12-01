/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part0
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part1
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part2
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part3
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part4
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part5
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part6
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part7
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part8
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part9
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part10
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part11
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part12
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part13
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part14
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part15
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part16
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part17
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part18
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part19
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part20
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part21
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part22
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part23
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part24
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part25
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part26
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part27
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.AssemblySound
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part0
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part1
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part2
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part3
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part4
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part5
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part6
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part7
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part8
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part9
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part10
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part11
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part12
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part13
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part14
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part15
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part16
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part17
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part18
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part19
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part20
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part21
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part22
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part23
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part24
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part25
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part26
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles.Part27

/-!
# The certified compensation pairing of the even modes

The 319 tiles of the even sector hold the blocks of all pairs of the 96 mode groups, each
block once, with its row group the larger. `evenTileLit n` is the literal of tile `n` and
`evenTileLit_eq` its equation; the parameters of the tiles are packed in
`evenTileMetaTable`, and `evenLocTable` locates the block of every pair of groups. The checks
`evenLoc_spec`, `evenTile_shape` and `evenTile_flags` show that the table locates the right
blocks, that the strides fit, and that every block certificate passed. `evenQEntry a b` is the
certified entry of the pairing of the modes `a`, `b` on the grid `2 ^ (-35)`, and
`evenQEntry_spec`: it lies within `1/2` of `blockExact / 2 ^ 109` for the block of the two
groups.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The literal of tile `n`. -/
def evenTileLit (n : ℕ) : ℕ :=
  match n with
  | 0 => evenTile0
  | 1 => evenTile1
  | 2 => evenTile2
  | 3 => evenTile3
  | 4 => evenTile4
  | 5 => evenTile5
  | 6 => evenTile6
  | 7 => evenTile7
  | 8 => evenTile8
  | 9 => evenTile9
  | 10 => evenTile10
  | 11 => evenTile11
  | 12 => evenTile12
  | 13 => evenTile13
  | 14 => evenTile14
  | 15 => evenTile15
  | 16 => evenTile16
  | 17 => evenTile17
  | 18 => evenTile18
  | 19 => evenTile19
  | 20 => evenTile20
  | 21 => evenTile21
  | 22 => evenTile22
  | 23 => evenTile23
  | 24 => evenTile24
  | 25 => evenTile25
  | 26 => evenTile26
  | 27 => evenTile27
  | 28 => evenTile28
  | 29 => evenTile29
  | 30 => evenTile30
  | 31 => evenTile31
  | 32 => evenTile32
  | 33 => evenTile33
  | 34 => evenTile34
  | 35 => evenTile35
  | 36 => evenTile36
  | 37 => evenTile37
  | 38 => evenTile38
  | 39 => evenTile39
  | 40 => evenTile40
  | 41 => evenTile41
  | 42 => evenTile42
  | 43 => evenTile43
  | 44 => evenTile44
  | 45 => evenTile45
  | 46 => evenTile46
  | 47 => evenTile47
  | 48 => evenTile48
  | 49 => evenTile49
  | 50 => evenTile50
  | 51 => evenTile51
  | 52 => evenTile52
  | 53 => evenTile53
  | 54 => evenTile54
  | 55 => evenTile55
  | 56 => evenTile56
  | 57 => evenTile57
  | 58 => evenTile58
  | 59 => evenTile59
  | 60 => evenTile60
  | 61 => evenTile61
  | 62 => evenTile62
  | 63 => evenTile63
  | 64 => evenTile64
  | 65 => evenTile65
  | 66 => evenTile66
  | 67 => evenTile67
  | 68 => evenTile68
  | 69 => evenTile69
  | 70 => evenTile70
  | 71 => evenTile71
  | 72 => evenTile72
  | 73 => evenTile73
  | 74 => evenTile74
  | 75 => evenTile75
  | 76 => evenTile76
  | 77 => evenTile77
  | 78 => evenTile78
  | 79 => evenTile79
  | 80 => evenTile80
  | 81 => evenTile81
  | 82 => evenTile82
  | 83 => evenTile83
  | 84 => evenTile84
  | 85 => evenTile85
  | 86 => evenTile86
  | 87 => evenTile87
  | 88 => evenTile88
  | 89 => evenTile89
  | 90 => evenTile90
  | 91 => evenTile91
  | 92 => evenTile92
  | 93 => evenTile93
  | 94 => evenTile94
  | 95 => evenTile95
  | 96 => evenTile96
  | 97 => evenTile97
  | 98 => evenTile98
  | 99 => evenTile99
  | 100 => evenTile100
  | 101 => evenTile101
  | 102 => evenTile102
  | 103 => evenTile103
  | 104 => evenTile104
  | 105 => evenTile105
  | 106 => evenTile106
  | 107 => evenTile107
  | 108 => evenTile108
  | 109 => evenTile109
  | 110 => evenTile110
  | 111 => evenTile111
  | 112 => evenTile112
  | 113 => evenTile113
  | 114 => evenTile114
  | 115 => evenTile115
  | 116 => evenTile116
  | 117 => evenTile117
  | 118 => evenTile118
  | 119 => evenTile119
  | 120 => evenTile120
  | 121 => evenTile121
  | 122 => evenTile122
  | 123 => evenTile123
  | 124 => evenTile124
  | 125 => evenTile125
  | 126 => evenTile126
  | 127 => evenTile127
  | 128 => evenTile128
  | 129 => evenTile129
  | 130 => evenTile130
  | 131 => evenTile131
  | 132 => evenTile132
  | 133 => evenTile133
  | 134 => evenTile134
  | 135 => evenTile135
  | 136 => evenTile136
  | 137 => evenTile137
  | 138 => evenTile138
  | 139 => evenTile139
  | 140 => evenTile140
  | 141 => evenTile141
  | 142 => evenTile142
  | 143 => evenTile143
  | 144 => evenTile144
  | 145 => evenTile145
  | 146 => evenTile146
  | 147 => evenTile147
  | 148 => evenTile148
  | 149 => evenTile149
  | 150 => evenTile150
  | 151 => evenTile151
  | 152 => evenTile152
  | 153 => evenTile153
  | 154 => evenTile154
  | 155 => evenTile155
  | 156 => evenTile156
  | 157 => evenTile157
  | 158 => evenTile158
  | 159 => evenTile159
  | 160 => evenTile160
  | 161 => evenTile161
  | 162 => evenTile162
  | 163 => evenTile163
  | 164 => evenTile164
  | 165 => evenTile165
  | 166 => evenTile166
  | 167 => evenTile167
  | 168 => evenTile168
  | 169 => evenTile169
  | 170 => evenTile170
  | 171 => evenTile171
  | 172 => evenTile172
  | 173 => evenTile173
  | 174 => evenTile174
  | 175 => evenTile175
  | 176 => evenTile176
  | 177 => evenTile177
  | 178 => evenTile178
  | 179 => evenTile179
  | 180 => evenTile180
  | 181 => evenTile181
  | 182 => evenTile182
  | 183 => evenTile183
  | 184 => evenTile184
  | 185 => evenTile185
  | 186 => evenTile186
  | 187 => evenTile187
  | 188 => evenTile188
  | 189 => evenTile189
  | 190 => evenTile190
  | 191 => evenTile191
  | 192 => evenTile192
  | 193 => evenTile193
  | 194 => evenTile194
  | 195 => evenTile195
  | 196 => evenTile196
  | 197 => evenTile197
  | 198 => evenTile198
  | 199 => evenTile199
  | 200 => evenTile200
  | 201 => evenTile201
  | 202 => evenTile202
  | 203 => evenTile203
  | 204 => evenTile204
  | 205 => evenTile205
  | 206 => evenTile206
  | 207 => evenTile207
  | 208 => evenTile208
  | 209 => evenTile209
  | 210 => evenTile210
  | 211 => evenTile211
  | 212 => evenTile212
  | 213 => evenTile213
  | 214 => evenTile214
  | 215 => evenTile215
  | 216 => evenTile216
  | 217 => evenTile217
  | 218 => evenTile218
  | 219 => evenTile219
  | 220 => evenTile220
  | 221 => evenTile221
  | 222 => evenTile222
  | 223 => evenTile223
  | 224 => evenTile224
  | 225 => evenTile225
  | 226 => evenTile226
  | 227 => evenTile227
  | 228 => evenTile228
  | 229 => evenTile229
  | 230 => evenTile230
  | 231 => evenTile231
  | 232 => evenTile232
  | 233 => evenTile233
  | 234 => evenTile234
  | 235 => evenTile235
  | 236 => evenTile236
  | 237 => evenTile237
  | 238 => evenTile238
  | 239 => evenTile239
  | 240 => evenTile240
  | 241 => evenTile241
  | 242 => evenTile242
  | 243 => evenTile243
  | 244 => evenTile244
  | 245 => evenTile245
  | 246 => evenTile246
  | 247 => evenTile247
  | 248 => evenTile248
  | 249 => evenTile249
  | 250 => evenTile250
  | 251 => evenTile251
  | 252 => evenTile252
  | 253 => evenTile253
  | 254 => evenTile254
  | 255 => evenTile255
  | 256 => evenTile256
  | 257 => evenTile257
  | 258 => evenTile258
  | 259 => evenTile259
  | 260 => evenTile260
  | 261 => evenTile261
  | 262 => evenTile262
  | 263 => evenTile263
  | 264 => evenTile264
  | 265 => evenTile265
  | 266 => evenTile266
  | 267 => evenTile267
  | 268 => evenTile268
  | 269 => evenTile269
  | 270 => evenTile270
  | 271 => evenTile271
  | 272 => evenTile272
  | 273 => evenTile273
  | 274 => evenTile274
  | 275 => evenTile275
  | 276 => evenTile276
  | 277 => evenTile277
  | 278 => evenTile278
  | 279 => evenTile279
  | 280 => evenTile280
  | 281 => evenTile281
  | 282 => evenTile282
  | 283 => evenTile283
  | 284 => evenTile284
  | 285 => evenTile285
  | 286 => evenTile286
  | 287 => evenTile287
  | 288 => evenTile288
  | 289 => evenTile289
  | 290 => evenTile290
  | 291 => evenTile291
  | 292 => evenTile292
  | 293 => evenTile293
  | 294 => evenTile294
  | 295 => evenTile295
  | 296 => evenTile296
  | 297 => evenTile297
  | 298 => evenTile298
  | 299 => evenTile299
  | 300 => evenTile300
  | 301 => evenTile301
  | 302 => evenTile302
  | 303 => evenTile303
  | 304 => evenTile304
  | 305 => evenTile305
  | 306 => evenTile306
  | 307 => evenTile307
  | 308 => evenTile308
  | 309 => evenTile309
  | 310 => evenTile310
  | 311 => evenTile311
  | 312 => evenTile312
  | 313 => evenTile313
  | 314 => evenTile314
  | 315 => evenTile315
  | 316 => evenTile316
  | 317 => evenTile317
  | 318 => evenTile318
  | _ => 0

/-- The column group indices of tile `n`. -/
def evenTileIdx (n : ℕ) : ℕ :=
  match n with
  | 0 => evenTile0Idx
  | 1 => evenTile1Idx
  | 2 => evenTile2Idx
  | 3 => evenTile3Idx
  | 4 => evenTile4Idx
  | 5 => evenTile5Idx
  | 6 => evenTile6Idx
  | 7 => evenTile7Idx
  | 8 => evenTile8Idx
  | 9 => evenTile9Idx
  | 10 => evenTile10Idx
  | 11 => evenTile11Idx
  | 12 => evenTile12Idx
  | 13 => evenTile13Idx
  | 14 => evenTile14Idx
  | 15 => evenTile15Idx
  | 16 => evenTile16Idx
  | 17 => evenTile17Idx
  | 18 => evenTile18Idx
  | 19 => evenTile19Idx
  | 20 => evenTile20Idx
  | 21 => evenTile21Idx
  | 22 => evenTile22Idx
  | 23 => evenTile23Idx
  | 24 => evenTile24Idx
  | 25 => evenTile25Idx
  | 26 => evenTile26Idx
  | 27 => evenTile27Idx
  | 28 => evenTile28Idx
  | 29 => evenTile29Idx
  | 30 => evenTile30Idx
  | 31 => evenTile31Idx
  | 32 => evenTile32Idx
  | 33 => evenTile33Idx
  | 34 => evenTile34Idx
  | 35 => evenTile35Idx
  | 36 => evenTile36Idx
  | 37 => evenTile37Idx
  | 38 => evenTile38Idx
  | 39 => evenTile39Idx
  | 40 => evenTile40Idx
  | 41 => evenTile41Idx
  | 42 => evenTile42Idx
  | 43 => evenTile43Idx
  | 44 => evenTile44Idx
  | 45 => evenTile45Idx
  | 46 => evenTile46Idx
  | 47 => evenTile47Idx
  | 48 => evenTile48Idx
  | 49 => evenTile49Idx
  | 50 => evenTile50Idx
  | 51 => evenTile51Idx
  | 52 => evenTile52Idx
  | 53 => evenTile53Idx
  | 54 => evenTile54Idx
  | 55 => evenTile55Idx
  | 56 => evenTile56Idx
  | 57 => evenTile57Idx
  | 58 => evenTile58Idx
  | 59 => evenTile59Idx
  | 60 => evenTile60Idx
  | 61 => evenTile61Idx
  | 62 => evenTile62Idx
  | 63 => evenTile63Idx
  | 64 => evenTile64Idx
  | 65 => evenTile65Idx
  | 66 => evenTile66Idx
  | 67 => evenTile67Idx
  | 68 => evenTile68Idx
  | 69 => evenTile69Idx
  | 70 => evenTile70Idx
  | 71 => evenTile71Idx
  | 72 => evenTile72Idx
  | 73 => evenTile73Idx
  | 74 => evenTile74Idx
  | 75 => evenTile75Idx
  | 76 => evenTile76Idx
  | 77 => evenTile77Idx
  | 78 => evenTile78Idx
  | 79 => evenTile79Idx
  | 80 => evenTile80Idx
  | 81 => evenTile81Idx
  | 82 => evenTile82Idx
  | 83 => evenTile83Idx
  | 84 => evenTile84Idx
  | 85 => evenTile85Idx
  | 86 => evenTile86Idx
  | 87 => evenTile87Idx
  | 88 => evenTile88Idx
  | 89 => evenTile89Idx
  | 90 => evenTile90Idx
  | 91 => evenTile91Idx
  | 92 => evenTile92Idx
  | 93 => evenTile93Idx
  | 94 => evenTile94Idx
  | 95 => evenTile95Idx
  | 96 => evenTile96Idx
  | 97 => evenTile97Idx
  | 98 => evenTile98Idx
  | 99 => evenTile99Idx
  | 100 => evenTile100Idx
  | 101 => evenTile101Idx
  | 102 => evenTile102Idx
  | 103 => evenTile103Idx
  | 104 => evenTile104Idx
  | 105 => evenTile105Idx
  | 106 => evenTile106Idx
  | 107 => evenTile107Idx
  | 108 => evenTile108Idx
  | 109 => evenTile109Idx
  | 110 => evenTile110Idx
  | 111 => evenTile111Idx
  | 112 => evenTile112Idx
  | 113 => evenTile113Idx
  | 114 => evenTile114Idx
  | 115 => evenTile115Idx
  | 116 => evenTile116Idx
  | 117 => evenTile117Idx
  | 118 => evenTile118Idx
  | 119 => evenTile119Idx
  | 120 => evenTile120Idx
  | 121 => evenTile121Idx
  | 122 => evenTile122Idx
  | 123 => evenTile123Idx
  | 124 => evenTile124Idx
  | 125 => evenTile125Idx
  | 126 => evenTile126Idx
  | 127 => evenTile127Idx
  | 128 => evenTile128Idx
  | 129 => evenTile129Idx
  | 130 => evenTile130Idx
  | 131 => evenTile131Idx
  | 132 => evenTile132Idx
  | 133 => evenTile133Idx
  | 134 => evenTile134Idx
  | 135 => evenTile135Idx
  | 136 => evenTile136Idx
  | 137 => evenTile137Idx
  | 138 => evenTile138Idx
  | 139 => evenTile139Idx
  | 140 => evenTile140Idx
  | 141 => evenTile141Idx
  | 142 => evenTile142Idx
  | 143 => evenTile143Idx
  | 144 => evenTile144Idx
  | 145 => evenTile145Idx
  | 146 => evenTile146Idx
  | 147 => evenTile147Idx
  | 148 => evenTile148Idx
  | 149 => evenTile149Idx
  | 150 => evenTile150Idx
  | 151 => evenTile151Idx
  | 152 => evenTile152Idx
  | 153 => evenTile153Idx
  | 154 => evenTile154Idx
  | 155 => evenTile155Idx
  | 156 => evenTile156Idx
  | 157 => evenTile157Idx
  | 158 => evenTile158Idx
  | 159 => evenTile159Idx
  | 160 => evenTile160Idx
  | 161 => evenTile161Idx
  | 162 => evenTile162Idx
  | 163 => evenTile163Idx
  | 164 => evenTile164Idx
  | 165 => evenTile165Idx
  | 166 => evenTile166Idx
  | 167 => evenTile167Idx
  | 168 => evenTile168Idx
  | 169 => evenTile169Idx
  | 170 => evenTile170Idx
  | 171 => evenTile171Idx
  | 172 => evenTile172Idx
  | 173 => evenTile173Idx
  | 174 => evenTile174Idx
  | 175 => evenTile175Idx
  | 176 => evenTile176Idx
  | 177 => evenTile177Idx
  | 178 => evenTile178Idx
  | 179 => evenTile179Idx
  | 180 => evenTile180Idx
  | 181 => evenTile181Idx
  | 182 => evenTile182Idx
  | 183 => evenTile183Idx
  | 184 => evenTile184Idx
  | 185 => evenTile185Idx
  | 186 => evenTile186Idx
  | 187 => evenTile187Idx
  | 188 => evenTile188Idx
  | 189 => evenTile189Idx
  | 190 => evenTile190Idx
  | 191 => evenTile191Idx
  | 192 => evenTile192Idx
  | 193 => evenTile193Idx
  | 194 => evenTile194Idx
  | 195 => evenTile195Idx
  | 196 => evenTile196Idx
  | 197 => evenTile197Idx
  | 198 => evenTile198Idx
  | 199 => evenTile199Idx
  | 200 => evenTile200Idx
  | 201 => evenTile201Idx
  | 202 => evenTile202Idx
  | 203 => evenTile203Idx
  | 204 => evenTile204Idx
  | 205 => evenTile205Idx
  | 206 => evenTile206Idx
  | 207 => evenTile207Idx
  | 208 => evenTile208Idx
  | 209 => evenTile209Idx
  | 210 => evenTile210Idx
  | 211 => evenTile211Idx
  | 212 => evenTile212Idx
  | 213 => evenTile213Idx
  | 214 => evenTile214Idx
  | 215 => evenTile215Idx
  | 216 => evenTile216Idx
  | 217 => evenTile217Idx
  | 218 => evenTile218Idx
  | 219 => evenTile219Idx
  | 220 => evenTile220Idx
  | 221 => evenTile221Idx
  | 222 => evenTile222Idx
  | 223 => evenTile223Idx
  | 224 => evenTile224Idx
  | 225 => evenTile225Idx
  | 226 => evenTile226Idx
  | 227 => evenTile227Idx
  | 228 => evenTile228Idx
  | 229 => evenTile229Idx
  | 230 => evenTile230Idx
  | 231 => evenTile231Idx
  | 232 => evenTile232Idx
  | 233 => evenTile233Idx
  | 234 => evenTile234Idx
  | 235 => evenTile235Idx
  | 236 => evenTile236Idx
  | 237 => evenTile237Idx
  | 238 => evenTile238Idx
  | 239 => evenTile239Idx
  | 240 => evenTile240Idx
  | 241 => evenTile241Idx
  | 242 => evenTile242Idx
  | 243 => evenTile243Idx
  | 244 => evenTile244Idx
  | 245 => evenTile245Idx
  | 246 => evenTile246Idx
  | 247 => evenTile247Idx
  | 248 => evenTile248Idx
  | 249 => evenTile249Idx
  | 250 => evenTile250Idx
  | 251 => evenTile251Idx
  | 252 => evenTile252Idx
  | 253 => evenTile253Idx
  | 254 => evenTile254Idx
  | 255 => evenTile255Idx
  | 256 => evenTile256Idx
  | 257 => evenTile257Idx
  | 258 => evenTile258Idx
  | 259 => evenTile259Idx
  | 260 => evenTile260Idx
  | 261 => evenTile261Idx
  | 262 => evenTile262Idx
  | 263 => evenTile263Idx
  | 264 => evenTile264Idx
  | 265 => evenTile265Idx
  | 266 => evenTile266Idx
  | 267 => evenTile267Idx
  | 268 => evenTile268Idx
  | 269 => evenTile269Idx
  | 270 => evenTile270Idx
  | 271 => evenTile271Idx
  | 272 => evenTile272Idx
  | 273 => evenTile273Idx
  | 274 => evenTile274Idx
  | 275 => evenTile275Idx
  | 276 => evenTile276Idx
  | 277 => evenTile277Idx
  | 278 => evenTile278Idx
  | 279 => evenTile279Idx
  | 280 => evenTile280Idx
  | 281 => evenTile281Idx
  | 282 => evenTile282Idx
  | 283 => evenTile283Idx
  | 284 => evenTile284Idx
  | 285 => evenTile285Idx
  | 286 => evenTile286Idx
  | 287 => evenTile287Idx
  | 288 => evenTile288Idx
  | 289 => evenTile289Idx
  | 290 => evenTile290Idx
  | 291 => evenTile291Idx
  | 292 => evenTile292Idx
  | 293 => evenTile293Idx
  | 294 => evenTile294Idx
  | 295 => evenTile295Idx
  | 296 => evenTile296Idx
  | 297 => evenTile297Idx
  | 298 => evenTile298Idx
  | 299 => evenTile299Idx
  | 300 => evenTile300Idx
  | 301 => evenTile301Idx
  | 302 => evenTile302Idx
  | 303 => evenTile303Idx
  | 304 => evenTile304Idx
  | 305 => evenTile305Idx
  | 306 => evenTile306Idx
  | 307 => evenTile307Idx
  | 308 => evenTile308Idx
  | 309 => evenTile309Idx
  | 310 => evenTile310Idx
  | 311 => evenTile311Idx
  | 312 => evenTile312Idx
  | 313 => evenTile313Idx
  | 314 => evenTile314Idx
  | 315 => evenTile315Idx
  | 316 => evenTile316Idx
  | 317 => evenTile317Idx
  | 318 => evenTile318Idx
  | _ => 0

/-- The parameters of the tiles: stride (bits `0`-`7`), rounding depth (`8`-`15`), slot width
(`16`-`39`), row group (`40`-`47`) and number of blocks (`48`-`55`). -/
def evenTileMetaTable : ℕ := precomputed% 2233 0x36fb246f02c76693
  computed_nat% (listPack 56 [
    1125904210201121, 1125903794965025, 1407378218027553, 1407377664379425, 1688852087441953,
    2251801348802849, 2814750610163745, 2814754070465057, 2814753516816929, 3659177339652641,
    5910975769217313, 1127003457587744, 1127003054934560, 1408477494774304, 1689951934614048,
    1971426240235808, 2534375522568480, 3378799781611296, 2534378341141024, 3378802197531168,
    5067650849835296, 2252899740550944, 1128102713362975, 1409577300003359, 1409576649886239,
    1691051106503199, 2254000539830559, 2816949843134495, 3098427550337567, 2816952313580063,
    3942851050211871, 5350224633530399, 1129201977526814, 1410676576750110, 1692150924315166,
    1973625397709086, 2255099745274142, 3099524046260254, 3099526814501406, 3381001036237342,
    5069849764038942, 2255098738640670, 1411776465865246, 1411775836719646, 1693250310113822,
    1974724657678622, 2537673981954334, 3382098282940190, 2819151349418526, 3945050249628190,
    5915373702482206, 1412875738417693, 1694350106954269, 1975824475490589, 2257298844027165,
    2820248189274141, 3101725598681629, 3383200210487837, 4790573877692701, 3101722801080093,
    1413975019358748, 1695449408866844, 1976923798374684, 2539873164593436, 3102822530811932,
    3384299856333340, 4228723964381724, 5354622579378204, 1415074308688411, 1696548719168027,
    1978023242893595, 2540972630083867, 3385396880738331, 3385399145663003, 4511298033289499,
    4229821924116507, 1697648583117338, 1979123014568218, 2260597446019354, 2823546745128986,
    3386498443381274, 3949448069646874, 5919771816102170, 571746168079642, 1698747889224217,
    1980222341646617, 2261696794069273, 3106121199912985, 3669072726198809, 4513497132042521,
    4794970955319321, 1699847203719704, 1981321677113624, 2544271127218456, 3107220476659736,
    3670172040694296, 5077546320267544, 3388695252043544, 1982421503314199, 2263895997679895,
    2826845372286999, 3389794746894103, 4234221316999447, 6204545092814871, 1983520834586902,
    2264995349924118, 2827944749697046, 3672370694850838, 4798270509418774, 4798269402122262,
    1984620346214678, 2547569745987862, 3110519145760790, 3673470206478614, 5080844720933142,
    3673468822357782, 2267194662586645, 2548669110814997, 3111618535753749, 4237519499561237,
    6207843719972885, 859818193585429, 2268294010636564, 2831243460741140, 3394192910845716,
    4520093824321812, 5645992976189460, 2269393367075091, 2832342842345491, 3395292317615891,
    5084143134181651, 4521192304150291, 2551967708612882, 3114917209049106, 3959342592166162,
    5929667278145554, 1989016698226194, 2553067220240658, 3116016645179410, 3960442103793938,
    6212241690986514, 1427166256432658, 2554166593456145, 3117116119058449, 4243016453720081,
    6494815982192657, 2836740951771152, 3399690502539024, 4807065788745744, 4807065318983440,
    2837840463398928, 3400789947057936, 5089640277084176, 4245214810081040, 2838939853391887,
    3683364343121679, 5653689620498447, 2838939224245775, 3121514228484110, 3684463770863374,
    6499213949011982, 869713768875022, 3122613635254285, 3967038565386253, 6500313355782157,
    3123713146882061, 3968138077014029, 6219937836173325, 3406287538751244, 4532187445593868,
    4532187244267276, 3407386962298635, 5096236822562571, 3407386731611659, 3408486473926411,
    5378811310901003, 2845536243680779, 3691060882573066, 5942860696258314, 1157785798575114,
    3692160394200842, 6225435184596746, 595935356781578, 3693259834525193, 5945059648210441,
    3975834259949064, 5101734166791688, 3976933771576840, 4821358701708808, 3978033228678663,
    3978033228678663, 4260607717017095, 3416182757524743, 4543182159217926, 2291382320366854,
    5107231624267014, 1448056876696582, 5389806074856453, 323256452121349, 5390905586484229,
    5110530121401349, 3985729696826116, 3705354231743236, 2580553815556611, 2300178350473731,
    2019802885390851, 1739427420307971, 1459051955225091, 2586055513475617, 3149004359600673,
    4837853112568097, 5963755372415521, 8778503755401761, 1741626707805985, 2587154765056544,
    3431578621446688, 5120427273750816, 5964854619802144, 9342552729717280, 2869729001736735,
    3714152891681311, 5965951405132063, 6528903828998687, 6810376465287455, 3152303246805534,
    4278201895356702, 6248528116451870, 8218852450109982, 3152300352735006, 3153402523552285,
    4560776190757149, 6249627389004317, 9627326379723293, 901599668995357, 3154502035180061,
    4561875702384925, 6532201877342749, 9909900746426909, 3437076297026076, 4844450006173980,
    6814776134994460, 8503624820853020, 3719650567260699, 5408499295062299, 7378825377745435,
    6534398862166299, 3720749869173274, 5691073615628570, 7942874628885018, 5128123116947482,
    4003324156185113, 5973647839725849, 9069873841834521, 2877422257047321, 4285898451585304,
    6256222181263384, 10478348039883288, 345246764369176, 4286997778663703, 6538797688817943,
    9916497312876823, 4851047067552022, 7384321950222614, 7665796281010454, 4852146579179798,
    7385421461850390, 7385420815927574, 5134720899746069, 7949470754933013, 5979145037154325,
    5417295228700948, 8794995033114900, 4291394399110932, 5699869566044435, 9640519319685395,
    2603643786233363, 5982443911776530, 11048993568065810, 5983543423404306, 10768618102982930,
    6266117777524753, 9925292546066449, 6548692140034064, 8800492020828176, 6831266510931983,
    7957166480689167, 6832366022559759, 7676791015606287, 7114940460566542, 6833465425135630,
    7960464797468685, 5145714866784013, 7961564309096461, 4865339347175181, 8525613677676300,
    3740538821936652, 9652613008066315, 1771313337206027, 9653712519694091, 1490937872123147,
    10217761905051402, 9937386439968522, 9375535926871561, 8532210445452808, 8251834980369928,
    7408509507339783, 7128134042256903, 6284808577615110, 6004433112532230, 4879632679568389,
    4599257214485509, 4318881749402629, 3475556301538052, 3195180836455172, 2914805371372292,
    1227055001764355, 946679536681475, 666304071598595, 385928606515715])

/-- The stride of tile `n`. -/
def evenTileS (n : ℕ) : ℕ := slot 8 0 (slot 56 n evenTileMetaTable)

/-- The rounding depth of tile `n`. -/
def evenTileD (n : ℕ) : ℕ := slot 8 1 (slot 56 n evenTileMetaTable)

/-- The slot width of the blocks of tile `n`. -/
def evenTileW (n : ℕ) : ℕ := slot 24 0 (slot 56 n evenTileMetaTable / 2 ^ 16)

/-- The row group of tile `n`. -/
def evenTileRow (n : ℕ) : ℕ := slot 8 5 (slot 56 n evenTileMetaTable)

/-- The number of blocks of tile `n`. -/
def evenTileL (n : ℕ) : ℕ := slot 8 6 (slot 56 n evenTileMetaTable)

/-- The column index literals of the tiles in slots of `512` bits. -/
def evenTileIdxTable : ℕ := precomputed% 20353 0x871edf54587de522
  computed_nat% (packSlots 512 319 evenTileIdx)

/-- For each even tile `n < 319`, its `512`-bit slot in the index table is exactly
`evenTileIdx n`, the packed `7`-bit column-group indices. -/
theorem evenTileIdxTable_spec : ∀ n : Fin 319, slot 512 n evenTileIdxTable = evenTileIdx n := by
  cega [fast, batch := 319]

/-- The equation of tile `n`. -/
theorem evenTileLit_eq : ∀ n < 319, evenTileLit n =
    tileCert (evenTileS n) (evenTileD n) (evenTileW n) evenNodeRowE
      (evenGroup (evenTileRow n)) (tileInput evenGroup (evenTileRow n) (evenTileL n)
        (evenTileIdx n)) := fun n hn ↦
  match n, hn with
  | 0, _ => evenTile0_eq
  | 1, _ => evenTile1_eq
  | 2, _ => evenTile2_eq
  | 3, _ => evenTile3_eq
  | 4, _ => evenTile4_eq
  | 5, _ => evenTile5_eq
  | 6, _ => evenTile6_eq
  | 7, _ => evenTile7_eq
  | 8, _ => evenTile8_eq
  | 9, _ => evenTile9_eq
  | 10, _ => evenTile10_eq
  | 11, _ => evenTile11_eq
  | 12, _ => evenTile12_eq
  | 13, _ => evenTile13_eq
  | 14, _ => evenTile14_eq
  | 15, _ => evenTile15_eq
  | 16, _ => evenTile16_eq
  | 17, _ => evenTile17_eq
  | 18, _ => evenTile18_eq
  | 19, _ => evenTile19_eq
  | 20, _ => evenTile20_eq
  | 21, _ => evenTile21_eq
  | 22, _ => evenTile22_eq
  | 23, _ => evenTile23_eq
  | 24, _ => evenTile24_eq
  | 25, _ => evenTile25_eq
  | 26, _ => evenTile26_eq
  | 27, _ => evenTile27_eq
  | 28, _ => evenTile28_eq
  | 29, _ => evenTile29_eq
  | 30, _ => evenTile30_eq
  | 31, _ => evenTile31_eq
  | 32, _ => evenTile32_eq
  | 33, _ => evenTile33_eq
  | 34, _ => evenTile34_eq
  | 35, _ => evenTile35_eq
  | 36, _ => evenTile36_eq
  | 37, _ => evenTile37_eq
  | 38, _ => evenTile38_eq
  | 39, _ => evenTile39_eq
  | 40, _ => evenTile40_eq
  | 41, _ => evenTile41_eq
  | 42, _ => evenTile42_eq
  | 43, _ => evenTile43_eq
  | 44, _ => evenTile44_eq
  | 45, _ => evenTile45_eq
  | 46, _ => evenTile46_eq
  | 47, _ => evenTile47_eq
  | 48, _ => evenTile48_eq
  | 49, _ => evenTile49_eq
  | 50, _ => evenTile50_eq
  | 51, _ => evenTile51_eq
  | 52, _ => evenTile52_eq
  | 53, _ => evenTile53_eq
  | 54, _ => evenTile54_eq
  | 55, _ => evenTile55_eq
  | 56, _ => evenTile56_eq
  | 57, _ => evenTile57_eq
  | 58, _ => evenTile58_eq
  | 59, _ => evenTile59_eq
  | 60, _ => evenTile60_eq
  | 61, _ => evenTile61_eq
  | 62, _ => evenTile62_eq
  | 63, _ => evenTile63_eq
  | 64, _ => evenTile64_eq
  | 65, _ => evenTile65_eq
  | 66, _ => evenTile66_eq
  | 67, _ => evenTile67_eq
  | 68, _ => evenTile68_eq
  | 69, _ => evenTile69_eq
  | 70, _ => evenTile70_eq
  | 71, _ => evenTile71_eq
  | 72, _ => evenTile72_eq
  | 73, _ => evenTile73_eq
  | 74, _ => evenTile74_eq
  | 75, _ => evenTile75_eq
  | 76, _ => evenTile76_eq
  | 77, _ => evenTile77_eq
  | 78, _ => evenTile78_eq
  | 79, _ => evenTile79_eq
  | 80, _ => evenTile80_eq
  | 81, _ => evenTile81_eq
  | 82, _ => evenTile82_eq
  | 83, _ => evenTile83_eq
  | 84, _ => evenTile84_eq
  | 85, _ => evenTile85_eq
  | 86, _ => evenTile86_eq
  | 87, _ => evenTile87_eq
  | 88, _ => evenTile88_eq
  | 89, _ => evenTile89_eq
  | 90, _ => evenTile90_eq
  | 91, _ => evenTile91_eq
  | 92, _ => evenTile92_eq
  | 93, _ => evenTile93_eq
  | 94, _ => evenTile94_eq
  | 95, _ => evenTile95_eq
  | 96, _ => evenTile96_eq
  | 97, _ => evenTile97_eq
  | 98, _ => evenTile98_eq
  | 99, _ => evenTile99_eq
  | 100, _ => evenTile100_eq
  | 101, _ => evenTile101_eq
  | 102, _ => evenTile102_eq
  | 103, _ => evenTile103_eq
  | 104, _ => evenTile104_eq
  | 105, _ => evenTile105_eq
  | 106, _ => evenTile106_eq
  | 107, _ => evenTile107_eq
  | 108, _ => evenTile108_eq
  | 109, _ => evenTile109_eq
  | 110, _ => evenTile110_eq
  | 111, _ => evenTile111_eq
  | 112, _ => evenTile112_eq
  | 113, _ => evenTile113_eq
  | 114, _ => evenTile114_eq
  | 115, _ => evenTile115_eq
  | 116, _ => evenTile116_eq
  | 117, _ => evenTile117_eq
  | 118, _ => evenTile118_eq
  | 119, _ => evenTile119_eq
  | 120, _ => evenTile120_eq
  | 121, _ => evenTile121_eq
  | 122, _ => evenTile122_eq
  | 123, _ => evenTile123_eq
  | 124, _ => evenTile124_eq
  | 125, _ => evenTile125_eq
  | 126, _ => evenTile126_eq
  | 127, _ => evenTile127_eq
  | 128, _ => evenTile128_eq
  | 129, _ => evenTile129_eq
  | 130, _ => evenTile130_eq
  | 131, _ => evenTile131_eq
  | 132, _ => evenTile132_eq
  | 133, _ => evenTile133_eq
  | 134, _ => evenTile134_eq
  | 135, _ => evenTile135_eq
  | 136, _ => evenTile136_eq
  | 137, _ => evenTile137_eq
  | 138, _ => evenTile138_eq
  | 139, _ => evenTile139_eq
  | 140, _ => evenTile140_eq
  | 141, _ => evenTile141_eq
  | 142, _ => evenTile142_eq
  | 143, _ => evenTile143_eq
  | 144, _ => evenTile144_eq
  | 145, _ => evenTile145_eq
  | 146, _ => evenTile146_eq
  | 147, _ => evenTile147_eq
  | 148, _ => evenTile148_eq
  | 149, _ => evenTile149_eq
  | 150, _ => evenTile150_eq
  | 151, _ => evenTile151_eq
  | 152, _ => evenTile152_eq
  | 153, _ => evenTile153_eq
  | 154, _ => evenTile154_eq
  | 155, _ => evenTile155_eq
  | 156, _ => evenTile156_eq
  | 157, _ => evenTile157_eq
  | 158, _ => evenTile158_eq
  | 159, _ => evenTile159_eq
  | 160, _ => evenTile160_eq
  | 161, _ => evenTile161_eq
  | 162, _ => evenTile162_eq
  | 163, _ => evenTile163_eq
  | 164, _ => evenTile164_eq
  | 165, _ => evenTile165_eq
  | 166, _ => evenTile166_eq
  | 167, _ => evenTile167_eq
  | 168, _ => evenTile168_eq
  | 169, _ => evenTile169_eq
  | 170, _ => evenTile170_eq
  | 171, _ => evenTile171_eq
  | 172, _ => evenTile172_eq
  | 173, _ => evenTile173_eq
  | 174, _ => evenTile174_eq
  | 175, _ => evenTile175_eq
  | 176, _ => evenTile176_eq
  | 177, _ => evenTile177_eq
  | 178, _ => evenTile178_eq
  | 179, _ => evenTile179_eq
  | 180, _ => evenTile180_eq
  | 181, _ => evenTile181_eq
  | 182, _ => evenTile182_eq
  | 183, _ => evenTile183_eq
  | 184, _ => evenTile184_eq
  | 185, _ => evenTile185_eq
  | 186, _ => evenTile186_eq
  | 187, _ => evenTile187_eq
  | 188, _ => evenTile188_eq
  | 189, _ => evenTile189_eq
  | 190, _ => evenTile190_eq
  | 191, _ => evenTile191_eq
  | 192, _ => evenTile192_eq
  | 193, _ => evenTile193_eq
  | 194, _ => evenTile194_eq
  | 195, _ => evenTile195_eq
  | 196, _ => evenTile196_eq
  | 197, _ => evenTile197_eq
  | 198, _ => evenTile198_eq
  | 199, _ => evenTile199_eq
  | 200, _ => evenTile200_eq
  | 201, _ => evenTile201_eq
  | 202, _ => evenTile202_eq
  | 203, _ => evenTile203_eq
  | 204, _ => evenTile204_eq
  | 205, _ => evenTile205_eq
  | 206, _ => evenTile206_eq
  | 207, _ => evenTile207_eq
  | 208, _ => evenTile208_eq
  | 209, _ => evenTile209_eq
  | 210, _ => evenTile210_eq
  | 211, _ => evenTile211_eq
  | 212, _ => evenTile212_eq
  | 213, _ => evenTile213_eq
  | 214, _ => evenTile214_eq
  | 215, _ => evenTile215_eq
  | 216, _ => evenTile216_eq
  | 217, _ => evenTile217_eq
  | 218, _ => evenTile218_eq
  | 219, _ => evenTile219_eq
  | 220, _ => evenTile220_eq
  | 221, _ => evenTile221_eq
  | 222, _ => evenTile222_eq
  | 223, _ => evenTile223_eq
  | 224, _ => evenTile224_eq
  | 225, _ => evenTile225_eq
  | 226, _ => evenTile226_eq
  | 227, _ => evenTile227_eq
  | 228, _ => evenTile228_eq
  | 229, _ => evenTile229_eq
  | 230, _ => evenTile230_eq
  | 231, _ => evenTile231_eq
  | 232, _ => evenTile232_eq
  | 233, _ => evenTile233_eq
  | 234, _ => evenTile234_eq
  | 235, _ => evenTile235_eq
  | 236, _ => evenTile236_eq
  | 237, _ => evenTile237_eq
  | 238, _ => evenTile238_eq
  | 239, _ => evenTile239_eq
  | 240, _ => evenTile240_eq
  | 241, _ => evenTile241_eq
  | 242, _ => evenTile242_eq
  | 243, _ => evenTile243_eq
  | 244, _ => evenTile244_eq
  | 245, _ => evenTile245_eq
  | 246, _ => evenTile246_eq
  | 247, _ => evenTile247_eq
  | 248, _ => evenTile248_eq
  | 249, _ => evenTile249_eq
  | 250, _ => evenTile250_eq
  | 251, _ => evenTile251_eq
  | 252, _ => evenTile252_eq
  | 253, _ => evenTile253_eq
  | 254, _ => evenTile254_eq
  | 255, _ => evenTile255_eq
  | 256, _ => evenTile256_eq
  | 257, _ => evenTile257_eq
  | 258, _ => evenTile258_eq
  | 259, _ => evenTile259_eq
  | 260, _ => evenTile260_eq
  | 261, _ => evenTile261_eq
  | 262, _ => evenTile262_eq
  | 263, _ => evenTile263_eq
  | 264, _ => evenTile264_eq
  | 265, _ => evenTile265_eq
  | 266, _ => evenTile266_eq
  | 267, _ => evenTile267_eq
  | 268, _ => evenTile268_eq
  | 269, _ => evenTile269_eq
  | 270, _ => evenTile270_eq
  | 271, _ => evenTile271_eq
  | 272, _ => evenTile272_eq
  | 273, _ => evenTile273_eq
  | 274, _ => evenTile274_eq
  | 275, _ => evenTile275_eq
  | 276, _ => evenTile276_eq
  | 277, _ => evenTile277_eq
  | 278, _ => evenTile278_eq
  | 279, _ => evenTile279_eq
  | 280, _ => evenTile280_eq
  | 281, _ => evenTile281_eq
  | 282, _ => evenTile282_eq
  | 283, _ => evenTile283_eq
  | 284, _ => evenTile284_eq
  | 285, _ => evenTile285_eq
  | 286, _ => evenTile286_eq
  | 287, _ => evenTile287_eq
  | 288, _ => evenTile288_eq
  | 289, _ => evenTile289_eq
  | 290, _ => evenTile290_eq
  | 291, _ => evenTile291_eq
  | 292, _ => evenTile292_eq
  | 293, _ => evenTile293_eq
  | 294, _ => evenTile294_eq
  | 295, _ => evenTile295_eq
  | 296, _ => evenTile296_eq
  | 297, _ => evenTile297_eq
  | 298, _ => evenTile298_eq
  | 299, _ => evenTile299_eq
  | 300, _ => evenTile300_eq
  | 301, _ => evenTile301_eq
  | 302, _ => evenTile302_eq
  | 303, _ => evenTile303_eq
  | 304, _ => evenTile304_eq
  | 305, _ => evenTile305_eq
  | 306, _ => evenTile306_eq
  | 307, _ => evenTile307_eq
  | 308, _ => evenTile308_eq
  | 309, _ => evenTile309_eq
  | 310, _ => evenTile310_eq
  | 311, _ => evenTile311_eq
  | 312, _ => evenTile312_eq
  | 313, _ => evenTile313_eq
  | 314, _ => evenTile314_eq
  | 315, _ => evenTile315_eq
  | 316, _ => evenTile316_eq
  | 317, _ => evenTile317_eq
  | 318, _ => evenTile318_eq
  | _ + 319, h => absurd h (by omega)

/-- The location table of the blocks. -/
def evenLocTable : ℕ := precomputed% 36862 0xb066dce8691f3fa1
  computed_nat% (buildLoc 96 319 evenTileRow evenTileL fun n ↦ slot 512 n evenTileIdxTable)

/-- The tile of the block of the groups `(gA, gB)`. -/
def evenLocTile (gA gB : ℕ) : ℕ := slot 16 0 (slot 32 (gA * 96 + gB) evenLocTable)

/-- The position of the block of the groups `(gA, gB)` in its tile. -/
def evenLocPos (gA gB : ℕ) : ℕ := slot 8 2 (slot 32 (gA * 96 + gB) evenLocTable)

/-- Whether the block of the groups `(gA, gB)` is stored as `(gB, gA)`. -/
def evenLocSwap (gA gB : ℕ) : ℕ := slot 1 24 (slot 32 (gA * 96 + gB) evenLocTable)

/-- The location table points every pair of groups to a block of the right groups. -/
theorem evenLoc_spec : ∀ gA gB : Fin 96, evenLocTile gA gB < 319 ∧
    evenLocPos gA gB < evenTileL (evenLocTile gA gB) ∧
    (evenLocSwap gA gB = 0 → evenTileRow (evenLocTile gA gB) = gA ∧
      slot 7 (evenLocPos gA gB) (slot 512 (evenLocTile gA gB) evenTileIdxTable) = gB) ∧
    (evenLocSwap gA gB ≠ 0 → evenTileRow (evenLocTile gA gB) = gB ∧
      slot 7 (evenLocPos gA gB) (slot 512 (evenLocTile gA gB) evenTileIdxTable) = gA) := by
  cega [fast, batch := 512]

/-- The strides and slot widths of the tiles fit their blocks. -/
theorem evenTile_shape : ∀ n : Fin 319,
    evenTileS n = (evenGroup (evenTileRow n)).size + 2 ∧
      natAll (evenTileL n) (fun j ↦
        Nat.ble (evenGroup (slot 7 j (evenTileIdx n))).size (evenGroup (evenTileRow n)).size &&
        Nat.ble (64 * (3 + evenTileS n * (evenGroup (slot 7 j (evenTileIdx n))).size))
          (evenTileW n)) = true := by
  cega [fast, batch := 319]

/-- Every block certificate of every tile passed its checks. -/
theorem evenTile_flags : ∀ n : Fin 319,
    natAll (evenTileL n) (fun j ↦ Nat.beq (slot 64 0 (slot (evenTileW n) j (evenTileLit n))) 1) =
      true := by
  cega [fast, batch := 8]

/-- The certified entry of the pairing of the even modes `a`, `b`: the rounded integer
`∑ c a b / 2 ^ 109` of their block (on the grid `2 ^ (-35)` of the reduced pairing). -/
def evenQEntry (a b : Fin 1257) : ℤ :=
  let gA := evenGroupOf a
  let gB := evenGroupOf b
  let n := evenLocTile gA gB
  let q := if evenLocSwap gA gB = 0 then (evenMode a).column + evenTileS n * (evenMode b).column
    else (evenMode b).column + evenTileS n * (evenMode a).column
  (slot 64 (3 + q) (slot (evenTileW n) (evenLocPos gA gB) (evenTileLit n)) : ℤ) - 2 ^ 63

/-- The exact integer `∑ c a b` behind `evenQEntry a b`, from the block in its stored
orientation. -/
def evenQExact (a b : Fin 1257) : ℤ :=
  let gA := evenGroupOf a
  let gB := evenGroupOf b
  if evenLocSwap gA gB = 0 then
    blockExact evenNodeRowE (evenGroup gA) (evenGroup gB)
      (blockAngularRows (evenGroup gA) (evenGroup gB)) (evenMode a).column (evenMode b).column
  else
    blockExact evenNodeRowE (evenGroup gB) (evenGroup gA)
      (blockAngularRows (evenGroup gB) (evenGroup gA)) (evenMode b).column (evenMode a).column

/-- For `n < 319` and `j < evenTileL n`, block slot `j` of the stored even tile is the
`blockCert` for its row group and the column group in `7`-bit index slot `j`, using the tile's
stored stride, halving depth and block width. -/
theorem evenTile_block {n j : ℕ} (hn : n < 319) (hj : j < evenTileL n) :
    slot (evenTileW n) j (evenTileLit n) =
      blockCert (evenTileS n) (evenGroup (evenTileRow n)).size
        (evenGroup (slot 7 j (evenTileIdx n))).size (evenTileD n)
        (blockAccOf (evenTileS n) evenNodeRowE (evenGroup (evenTileRow n))
          (evenGroup (slot 7 j (evenTileIdx n)))
          (blockAngularRows (evenGroup (evenTileRow n)) (evenGroup (slot 7 j (evenTileIdx n)))))
    := by
  have hshape := (evenTile_shape ⟨n, hn⟩).2
  rw [natAll_eq_true] at hshape
  rw [evenTileLit_eq n hn, slot_tileCert]
  · simp [tileInput, tileCols, List.getElem_map, List.getElem_range]
  · intro c hc
    simp only [tileInput, tileCols, List.map_map, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have := hshape i hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this.2
  · simpa [tileInput, tileCols] using hj

/-- For even mode indices `a, b < 1257`, the stored entry differs by at most `1/2` from
`evenQExact a b / 2^109`, with the exact block sum read in its stored orientation. -/
theorem evenQEntry_spec (a b : Fin 1257) :
    |(evenQEntry a b : ℝ) - (evenQExact a b : ℝ) / 2 ^ 109| ≤ 1 / 2 := by
  obtain ⟨hgA, -, -, -, hxA⟩ := evenGroupOf_spec a
  obtain ⟨hgB, -, -, -, hxB⟩ := evenGroupOf_spec b
  obtain ⟨hn, hj, h0, h1⟩ := evenLoc_spec ⟨_, hgA⟩ ⟨_, hgB⟩
  simp only at hn hj h0 h1
  unfold evenQEntry evenQExact
  simp only
  generalize evenGroupOf a = gA at *
  generalize evenGroupOf b = gB at *
  generalize hnn : evenLocTile gA gB = n at *
  generalize hjj : evenLocPos gA gB = j at *
  have hS : evenTileS n = (evenGroup (evenTileRow n)).size + 2 := (evenTile_shape ⟨n, hn⟩).1
  have hshape := (evenTile_shape ⟨n, hn⟩).2
  simp only at hshape
  rw [natAll_eq_true] at hshape
  have hsz := hshape j hj
  simp only [Bool.and_eq_true, Nat.ble_eq] at hsz
  have hflag := evenTile_flags ⟨n, hn⟩
  simp only at hflag
  rw [natAll_eq_true] at hflag
  have hf := hflag j hj
  simp only [Nat.beq_eq] at hf
  have hidx : slot 512 n evenTileIdxTable = evenTileIdx n := evenTileIdxTable_spec ⟨n, hn⟩
  have hblock := evenTile_block hn hj
  have hne : slot (evenTileW n) j (evenTileLit n) ≠ 0 := by
    intro h0'
    rw [h0'] at hf
    simp [slot_eq] at hf
  by_cases hsw : evenLocSwap gA gB = 0
  · obtain ⟨hr, hc⟩ := h0 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) evenNodeRowE_slot_lt hne hxA hxB
    push_cast at hE ⊢
    convert hE using 4
    norm_num
  · obtain ⟨hr, hc⟩ := h1 hsw
    rw [hidx] at hc
    rw [hr] at hS
    rw [hr, hc] at hblock hsz
    simp only [hsw, ↓reduceIte]
    rw [hblock] at hne ⊢
    have hE := blockCert_entry (by omega) (by omega) evenNodeRowE_slot_lt hne hxB hxA
    push_cast at hE ⊢
    convert hE using 4
    norm_num

end NavierStokes.Nonuniqueness.Ball
