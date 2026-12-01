/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part3
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part4
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part5
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part6
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part7
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part8
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part9
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part10
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part11
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part12
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part13
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part14
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part15
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part16
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part17
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part18
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part19
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part20
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part21
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part22
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part23
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part24
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part25
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part26
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part27

/-!
# The tile literals of the even sector for the November compensation matrix

## Motivation

The entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) for
the even modes are stored in `319` tile literals, each in its own module. Which function gives
the literal of a tile by its number?

## The idea

One definition by cases on the number of the tile. This module has the definition only, so that
a certificate that reads the stored entries depends on the tiles and not on the proofs about
them.

## Main results

* `evenTileLit` (a definition; one example, the November `Q`).

## Relations

The tiles are `EvenTiles/Part0.lean` to `Part27.lean`. `EvenTiles.lean` proves that the
literals are a certificate of the sector; the certificate of (4.74) in `ExactCert/Capture/`
reads the entries from them. Level 8's function for its March matrix has the same name in
the namespace `NavierStokes.Nonuniqueness.Ball`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The literal of tile `n` of the even sector for the November `Q`. -/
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

end NavierStokes.Nonuniqueness.Exact.November
