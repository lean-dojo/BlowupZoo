/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part0
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part1
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part2
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part3
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part4
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part5
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part6
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part7
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part8
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part9
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part10
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part11
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part12
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part13
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part14
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part15
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part16
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part17
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part18
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part19
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part20
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part21
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part22
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part23
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part24
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part25
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part26
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part27

/-!
# The tile literals of the odd sector for the November compensation matrix

## Motivation

The entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) for
the odd modes are stored in `319` tile literals, each in its own module. Which function gives
the literal of a tile by its number?

## The idea

One definition by cases on the number of the tile. This module has the definition only, so that
a certificate that reads the stored entries depends on the tiles and not on the proofs about
them.

## Main results

* `oddTileLit` (a definition; one example, the November `Q`).

## Relations

The tiles are `OddTiles/Part0.lean` to `Part27.lean`. `OddTiles.lean` proves that the
literals are a certificate of the sector; the certificate of (4.75) in `ExactCert/Capture/`
reads the entries from them. Level 8's function for its March matrix has the same name in
the namespace `NavierStokes.Nonuniqueness.Ball`.

## What stays open

Nothing here. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The literal of tile `n` of the odd sector for the November `Q`. -/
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

end NavierStokes.Nonuniqueness.Exact.November
