/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows0Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows0Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows0Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows0Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows1Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows1Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows1Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows1Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows2Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows2Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows2Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows2Part3

/-!
# The table `Q` of the lower family

The lookup `qRowAt k m` of the 301 rows of each component of the tables `Q` of the lower family
(`QRows*`) by a balanced tree of comparisons. Written by `Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- Row `m` of the component `0` of `Q`. -/
def qRow0At (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  qRow0_0
                else
                  qRow0_1
              else
                if m < 3 then
                  qRow0_2
                else
                  qRow0_3
            else
              if m < 6 then
                if m < 5 then
                  qRow0_4
                else
                  qRow0_5
              else
                if m < 7 then
                  qRow0_6
                else
                  if m < 8 then
                    qRow0_7
                  else
                    qRow0_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  qRow0_9
                else
                  qRow0_10
              else
                if m < 12 then
                  qRow0_11
                else
                  qRow0_12
            else
              if m < 15 then
                if m < 14 then
                  qRow0_13
                else
                  qRow0_14
              else
                if m < 16 then
                  qRow0_15
                else
                  if m < 17 then
                    qRow0_16
                  else
                    qRow0_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  qRow0_18
                else
                  qRow0_19
              else
                if m < 21 then
                  qRow0_20
                else
                  qRow0_21
            else
              if m < 24 then
                if m < 23 then
                  qRow0_22
                else
                  qRow0_23
              else
                if m < 25 then
                  qRow0_24
                else
                  if m < 26 then
                    qRow0_25
                  else
                    qRow0_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  qRow0_27
                else
                  qRow0_28
              else
                if m < 30 then
                  qRow0_29
                else
                  if m < 31 then
                    qRow0_30
                  else
                    qRow0_31
            else
              if m < 34 then
                if m < 33 then
                  qRow0_32
                else
                  qRow0_33
              else
                if m < 35 then
                  qRow0_34
                else
                  if m < 36 then
                    qRow0_35
                  else
                    qRow0_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  qRow0_37
                else
                  qRow0_38
              else
                if m < 40 then
                  qRow0_39
                else
                  qRow0_40
            else
              if m < 43 then
                if m < 42 then
                  qRow0_41
                else
                  qRow0_42
              else
                if m < 44 then
                  qRow0_43
                else
                  if m < 45 then
                    qRow0_44
                  else
                    qRow0_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  qRow0_46
                else
                  qRow0_47
              else
                if m < 49 then
                  qRow0_48
                else
                  if m < 50 then
                    qRow0_49
                  else
                    qRow0_50
            else
              if m < 53 then
                if m < 52 then
                  qRow0_51
                else
                  qRow0_52
              else
                if m < 54 then
                  qRow0_53
                else
                  if m < 55 then
                    qRow0_54
                  else
                    qRow0_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  qRow0_56
                else
                  qRow0_57
              else
                if m < 59 then
                  qRow0_58
                else
                  qRow0_59
            else
              if m < 62 then
                if m < 61 then
                  qRow0_60
                else
                  qRow0_61
              else
                if m < 63 then
                  qRow0_62
                else
                  if m < 64 then
                    qRow0_63
                  else
                    qRow0_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  qRow0_65
                else
                  qRow0_66
              else
                if m < 68 then
                  qRow0_67
                else
                  if m < 69 then
                    qRow0_68
                  else
                    qRow0_69
            else
              if m < 72 then
                if m < 71 then
                  qRow0_70
                else
                  qRow0_71
              else
                if m < 73 then
                  qRow0_72
                else
                  if m < 74 then
                    qRow0_73
                  else
                    qRow0_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  qRow0_75
                else
                  qRow0_76
              else
                if m < 78 then
                  qRow0_77
                else
                  qRow0_78
            else
              if m < 81 then
                if m < 80 then
                  qRow0_79
                else
                  qRow0_80
              else
                if m < 82 then
                  qRow0_81
                else
                  if m < 83 then
                    qRow0_82
                  else
                    qRow0_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  qRow0_84
                else
                  qRow0_85
              else
                if m < 87 then
                  qRow0_86
                else
                  qRow0_87
            else
              if m < 90 then
                if m < 89 then
                  qRow0_88
                else
                  qRow0_89
              else
                if m < 91 then
                  qRow0_90
                else
                  if m < 92 then
                    qRow0_91
                  else
                    qRow0_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  qRow0_93
                else
                  qRow0_94
              else
                if m < 96 then
                  qRow0_95
                else
                  qRow0_96
            else
              if m < 99 then
                if m < 98 then
                  qRow0_97
                else
                  qRow0_98
              else
                if m < 100 then
                  qRow0_99
                else
                  if m < 101 then
                    qRow0_100
                  else
                    qRow0_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  qRow0_102
                else
                  qRow0_103
              else
                if m < 105 then
                  qRow0_104
                else
                  if m < 106 then
                    qRow0_105
                  else
                    qRow0_106
            else
              if m < 109 then
                if m < 108 then
                  qRow0_107
                else
                  qRow0_108
              else
                if m < 110 then
                  qRow0_109
                else
                  if m < 111 then
                    qRow0_110
                  else
                    qRow0_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  qRow0_112
                else
                  qRow0_113
              else
                if m < 115 then
                  qRow0_114
                else
                  qRow0_115
            else
              if m < 118 then
                if m < 117 then
                  qRow0_116
                else
                  qRow0_117
              else
                if m < 119 then
                  qRow0_118
                else
                  if m < 120 then
                    qRow0_119
                  else
                    qRow0_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  qRow0_121
                else
                  qRow0_122
              else
                if m < 124 then
                  qRow0_123
                else
                  if m < 125 then
                    qRow0_124
                  else
                    qRow0_125
            else
              if m < 128 then
                if m < 127 then
                  qRow0_126
                else
                  qRow0_127
              else
                if m < 129 then
                  qRow0_128
                else
                  if m < 130 then
                    qRow0_129
                  else
                    qRow0_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  qRow0_131
                else
                  qRow0_132
              else
                if m < 134 then
                  qRow0_133
                else
                  qRow0_134
            else
              if m < 137 then
                if m < 136 then
                  qRow0_135
                else
                  qRow0_136
              else
                if m < 138 then
                  qRow0_137
                else
                  if m < 139 then
                    qRow0_138
                  else
                    qRow0_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  qRow0_140
                else
                  qRow0_141
              else
                if m < 143 then
                  qRow0_142
                else
                  if m < 144 then
                    qRow0_143
                  else
                    qRow0_144
            else
              if m < 147 then
                if m < 146 then
                  qRow0_145
                else
                  qRow0_146
              else
                if m < 148 then
                  qRow0_147
                else
                  if m < 149 then
                    qRow0_148
                  else
                    qRow0_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  qRow0_150
                else
                  qRow0_151
              else
                if m < 153 then
                  qRow0_152
                else
                  qRow0_153
            else
              if m < 156 then
                if m < 155 then
                  qRow0_154
                else
                  qRow0_155
              else
                if m < 157 then
                  qRow0_156
                else
                  if m < 158 then
                    qRow0_157
                  else
                    qRow0_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  qRow0_159
                else
                  qRow0_160
              else
                if m < 162 then
                  qRow0_161
                else
                  qRow0_162
            else
              if m < 165 then
                if m < 164 then
                  qRow0_163
                else
                  qRow0_164
              else
                if m < 166 then
                  qRow0_165
                else
                  if m < 167 then
                    qRow0_166
                  else
                    qRow0_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  qRow0_168
                else
                  qRow0_169
              else
                if m < 171 then
                  qRow0_170
                else
                  qRow0_171
            else
              if m < 174 then
                if m < 173 then
                  qRow0_172
                else
                  qRow0_173
              else
                if m < 175 then
                  qRow0_174
                else
                  if m < 176 then
                    qRow0_175
                  else
                    qRow0_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  qRow0_177
                else
                  qRow0_178
              else
                if m < 180 then
                  qRow0_179
                else
                  if m < 181 then
                    qRow0_180
                  else
                    qRow0_181
            else
              if m < 184 then
                if m < 183 then
                  qRow0_182
                else
                  qRow0_183
              else
                if m < 185 then
                  qRow0_184
                else
                  if m < 186 then
                    qRow0_185
                  else
                    qRow0_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  qRow0_187
                else
                  qRow0_188
              else
                if m < 190 then
                  qRow0_189
                else
                  qRow0_190
            else
              if m < 193 then
                if m < 192 then
                  qRow0_191
                else
                  qRow0_192
              else
                if m < 194 then
                  qRow0_193
                else
                  if m < 195 then
                    qRow0_194
                  else
                    qRow0_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  qRow0_196
                else
                  qRow0_197
              else
                if m < 199 then
                  qRow0_198
                else
                  if m < 200 then
                    qRow0_199
                  else
                    qRow0_200
            else
              if m < 203 then
                if m < 202 then
                  qRow0_201
                else
                  qRow0_202
              else
                if m < 204 then
                  qRow0_203
                else
                  if m < 205 then
                    qRow0_204
                  else
                    qRow0_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  qRow0_206
                else
                  qRow0_207
              else
                if m < 209 then
                  qRow0_208
                else
                  qRow0_209
            else
              if m < 212 then
                if m < 211 then
                  qRow0_210
                else
                  qRow0_211
              else
                if m < 213 then
                  qRow0_212
                else
                  if m < 214 then
                    qRow0_213
                  else
                    qRow0_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  qRow0_215
                else
                  qRow0_216
              else
                if m < 218 then
                  qRow0_217
                else
                  if m < 219 then
                    qRow0_218
                  else
                    qRow0_219
            else
              if m < 222 then
                if m < 221 then
                  qRow0_220
                else
                  qRow0_221
              else
                if m < 223 then
                  qRow0_222
                else
                  if m < 224 then
                    qRow0_223
                  else
                    qRow0_224
    else
      if m < 263 then
        if m < 244 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  qRow0_225
                else
                  qRow0_226
              else
                if m < 228 then
                  qRow0_227
                else
                  qRow0_228
            else
              if m < 231 then
                if m < 230 then
                  qRow0_229
                else
                  qRow0_230
              else
                if m < 232 then
                  qRow0_231
                else
                  if m < 233 then
                    qRow0_232
                  else
                    qRow0_233
          else
            if m < 239 then
              if m < 236 then
                if m < 235 then
                  qRow0_234
                else
                  qRow0_235
              else
                if m < 237 then
                  qRow0_236
                else
                  if m < 238 then
                    qRow0_237
                  else
                    qRow0_238
            else
              if m < 241 then
                if m < 240 then
                  qRow0_239
                else
                  qRow0_240
              else
                if m < 242 then
                  qRow0_241
                else
                  if m < 243 then
                    qRow0_242
                  else
                    qRow0_243
        else
          if m < 253 then
            if m < 248 then
              if m < 246 then
                if m < 245 then
                  qRow0_244
                else
                  qRow0_245
              else
                if m < 247 then
                  qRow0_246
                else
                  qRow0_247
            else
              if m < 250 then
                if m < 249 then
                  qRow0_248
                else
                  qRow0_249
              else
                if m < 251 then
                  qRow0_250
                else
                  if m < 252 then
                    qRow0_251
                  else
                    qRow0_252
          else
            if m < 258 then
              if m < 255 then
                if m < 254 then
                  qRow0_253
                else
                  qRow0_254
              else
                if m < 256 then
                  qRow0_255
                else
                  if m < 257 then
                    qRow0_256
                  else
                    qRow0_257
            else
              if m < 260 then
                if m < 259 then
                  qRow0_258
                else
                  qRow0_259
              else
                if m < 261 then
                  qRow0_260
                else
                  if m < 262 then
                    qRow0_261
                  else
                    qRow0_262
      else
        if m < 282 then
          if m < 272 then
            if m < 267 then
              if m < 265 then
                if m < 264 then
                  qRow0_263
                else
                  qRow0_264
              else
                if m < 266 then
                  qRow0_265
                else
                  qRow0_266
            else
              if m < 269 then
                if m < 268 then
                  qRow0_267
                else
                  qRow0_268
              else
                if m < 270 then
                  qRow0_269
                else
                  if m < 271 then
                    qRow0_270
                  else
                    qRow0_271
          else
            if m < 277 then
              if m < 274 then
                if m < 273 then
                  qRow0_272
                else
                  qRow0_273
              else
                if m < 275 then
                  qRow0_274
                else
                  if m < 276 then
                    qRow0_275
                  else
                    qRow0_276
            else
              if m < 279 then
                if m < 278 then
                  qRow0_277
                else
                  qRow0_278
              else
                if m < 280 then
                  qRow0_279
                else
                  if m < 281 then
                    qRow0_280
                  else
                    qRow0_281
        else
          if m < 291 then
            if m < 286 then
              if m < 284 then
                if m < 283 then
                  qRow0_282
                else
                  qRow0_283
              else
                if m < 285 then
                  qRow0_284
                else
                  qRow0_285
            else
              if m < 288 then
                if m < 287 then
                  qRow0_286
                else
                  qRow0_287
              else
                if m < 289 then
                  qRow0_288
                else
                  if m < 290 then
                    qRow0_289
                  else
                    qRow0_290
          else
            if m < 296 then
              if m < 293 then
                if m < 292 then
                  qRow0_291
                else
                  qRow0_292
              else
                if m < 294 then
                  qRow0_293
                else
                  if m < 295 then
                    qRow0_294
                  else
                    qRow0_295
            else
              if m < 298 then
                if m < 297 then
                  qRow0_296
                else
                  qRow0_297
              else
                if m < 299 then
                  qRow0_298
                else
                  if m < 300 then
                    qRow0_299
                  else
                    qRow0_300

/-- Row `m` of the component `1` of `Q`. -/
def qRow1At (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  qRow1_0
                else
                  qRow1_1
              else
                if m < 3 then
                  qRow1_2
                else
                  qRow1_3
            else
              if m < 6 then
                if m < 5 then
                  qRow1_4
                else
                  qRow1_5
              else
                if m < 7 then
                  qRow1_6
                else
                  if m < 8 then
                    qRow1_7
                  else
                    qRow1_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  qRow1_9
                else
                  qRow1_10
              else
                if m < 12 then
                  qRow1_11
                else
                  qRow1_12
            else
              if m < 15 then
                if m < 14 then
                  qRow1_13
                else
                  qRow1_14
              else
                if m < 16 then
                  qRow1_15
                else
                  if m < 17 then
                    qRow1_16
                  else
                    qRow1_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  qRow1_18
                else
                  qRow1_19
              else
                if m < 21 then
                  qRow1_20
                else
                  qRow1_21
            else
              if m < 24 then
                if m < 23 then
                  qRow1_22
                else
                  qRow1_23
              else
                if m < 25 then
                  qRow1_24
                else
                  if m < 26 then
                    qRow1_25
                  else
                    qRow1_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  qRow1_27
                else
                  qRow1_28
              else
                if m < 30 then
                  qRow1_29
                else
                  if m < 31 then
                    qRow1_30
                  else
                    qRow1_31
            else
              if m < 34 then
                if m < 33 then
                  qRow1_32
                else
                  qRow1_33
              else
                if m < 35 then
                  qRow1_34
                else
                  if m < 36 then
                    qRow1_35
                  else
                    qRow1_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  qRow1_37
                else
                  qRow1_38
              else
                if m < 40 then
                  qRow1_39
                else
                  qRow1_40
            else
              if m < 43 then
                if m < 42 then
                  qRow1_41
                else
                  qRow1_42
              else
                if m < 44 then
                  qRow1_43
                else
                  if m < 45 then
                    qRow1_44
                  else
                    qRow1_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  qRow1_46
                else
                  qRow1_47
              else
                if m < 49 then
                  qRow1_48
                else
                  if m < 50 then
                    qRow1_49
                  else
                    qRow1_50
            else
              if m < 53 then
                if m < 52 then
                  qRow1_51
                else
                  qRow1_52
              else
                if m < 54 then
                  qRow1_53
                else
                  if m < 55 then
                    qRow1_54
                  else
                    qRow1_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  qRow1_56
                else
                  qRow1_57
              else
                if m < 59 then
                  qRow1_58
                else
                  qRow1_59
            else
              if m < 62 then
                if m < 61 then
                  qRow1_60
                else
                  qRow1_61
              else
                if m < 63 then
                  qRow1_62
                else
                  if m < 64 then
                    qRow1_63
                  else
                    qRow1_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  qRow1_65
                else
                  qRow1_66
              else
                if m < 68 then
                  qRow1_67
                else
                  if m < 69 then
                    qRow1_68
                  else
                    qRow1_69
            else
              if m < 72 then
                if m < 71 then
                  qRow1_70
                else
                  qRow1_71
              else
                if m < 73 then
                  qRow1_72
                else
                  if m < 74 then
                    qRow1_73
                  else
                    qRow1_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  qRow1_75
                else
                  qRow1_76
              else
                if m < 78 then
                  qRow1_77
                else
                  qRow1_78
            else
              if m < 81 then
                if m < 80 then
                  qRow1_79
                else
                  qRow1_80
              else
                if m < 82 then
                  qRow1_81
                else
                  if m < 83 then
                    qRow1_82
                  else
                    qRow1_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  qRow1_84
                else
                  qRow1_85
              else
                if m < 87 then
                  qRow1_86
                else
                  qRow1_87
            else
              if m < 90 then
                if m < 89 then
                  qRow1_88
                else
                  qRow1_89
              else
                if m < 91 then
                  qRow1_90
                else
                  if m < 92 then
                    qRow1_91
                  else
                    qRow1_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  qRow1_93
                else
                  qRow1_94
              else
                if m < 96 then
                  qRow1_95
                else
                  qRow1_96
            else
              if m < 99 then
                if m < 98 then
                  qRow1_97
                else
                  qRow1_98
              else
                if m < 100 then
                  qRow1_99
                else
                  if m < 101 then
                    qRow1_100
                  else
                    qRow1_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  qRow1_102
                else
                  qRow1_103
              else
                if m < 105 then
                  qRow1_104
                else
                  if m < 106 then
                    qRow1_105
                  else
                    qRow1_106
            else
              if m < 109 then
                if m < 108 then
                  qRow1_107
                else
                  qRow1_108
              else
                if m < 110 then
                  qRow1_109
                else
                  if m < 111 then
                    qRow1_110
                  else
                    qRow1_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  qRow1_112
                else
                  qRow1_113
              else
                if m < 115 then
                  qRow1_114
                else
                  qRow1_115
            else
              if m < 118 then
                if m < 117 then
                  qRow1_116
                else
                  qRow1_117
              else
                if m < 119 then
                  qRow1_118
                else
                  if m < 120 then
                    qRow1_119
                  else
                    qRow1_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  qRow1_121
                else
                  qRow1_122
              else
                if m < 124 then
                  qRow1_123
                else
                  if m < 125 then
                    qRow1_124
                  else
                    qRow1_125
            else
              if m < 128 then
                if m < 127 then
                  qRow1_126
                else
                  qRow1_127
              else
                if m < 129 then
                  qRow1_128
                else
                  if m < 130 then
                    qRow1_129
                  else
                    qRow1_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  qRow1_131
                else
                  qRow1_132
              else
                if m < 134 then
                  qRow1_133
                else
                  qRow1_134
            else
              if m < 137 then
                if m < 136 then
                  qRow1_135
                else
                  qRow1_136
              else
                if m < 138 then
                  qRow1_137
                else
                  if m < 139 then
                    qRow1_138
                  else
                    qRow1_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  qRow1_140
                else
                  qRow1_141
              else
                if m < 143 then
                  qRow1_142
                else
                  if m < 144 then
                    qRow1_143
                  else
                    qRow1_144
            else
              if m < 147 then
                if m < 146 then
                  qRow1_145
                else
                  qRow1_146
              else
                if m < 148 then
                  qRow1_147
                else
                  if m < 149 then
                    qRow1_148
                  else
                    qRow1_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  qRow1_150
                else
                  qRow1_151
              else
                if m < 153 then
                  qRow1_152
                else
                  qRow1_153
            else
              if m < 156 then
                if m < 155 then
                  qRow1_154
                else
                  qRow1_155
              else
                if m < 157 then
                  qRow1_156
                else
                  if m < 158 then
                    qRow1_157
                  else
                    qRow1_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  qRow1_159
                else
                  qRow1_160
              else
                if m < 162 then
                  qRow1_161
                else
                  qRow1_162
            else
              if m < 165 then
                if m < 164 then
                  qRow1_163
                else
                  qRow1_164
              else
                if m < 166 then
                  qRow1_165
                else
                  if m < 167 then
                    qRow1_166
                  else
                    qRow1_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  qRow1_168
                else
                  qRow1_169
              else
                if m < 171 then
                  qRow1_170
                else
                  qRow1_171
            else
              if m < 174 then
                if m < 173 then
                  qRow1_172
                else
                  qRow1_173
              else
                if m < 175 then
                  qRow1_174
                else
                  if m < 176 then
                    qRow1_175
                  else
                    qRow1_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  qRow1_177
                else
                  qRow1_178
              else
                if m < 180 then
                  qRow1_179
                else
                  if m < 181 then
                    qRow1_180
                  else
                    qRow1_181
            else
              if m < 184 then
                if m < 183 then
                  qRow1_182
                else
                  qRow1_183
              else
                if m < 185 then
                  qRow1_184
                else
                  if m < 186 then
                    qRow1_185
                  else
                    qRow1_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  qRow1_187
                else
                  qRow1_188
              else
                if m < 190 then
                  qRow1_189
                else
                  qRow1_190
            else
              if m < 193 then
                if m < 192 then
                  qRow1_191
                else
                  qRow1_192
              else
                if m < 194 then
                  qRow1_193
                else
                  if m < 195 then
                    qRow1_194
                  else
                    qRow1_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  qRow1_196
                else
                  qRow1_197
              else
                if m < 199 then
                  qRow1_198
                else
                  if m < 200 then
                    qRow1_199
                  else
                    qRow1_200
            else
              if m < 203 then
                if m < 202 then
                  qRow1_201
                else
                  qRow1_202
              else
                if m < 204 then
                  qRow1_203
                else
                  if m < 205 then
                    qRow1_204
                  else
                    qRow1_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  qRow1_206
                else
                  qRow1_207
              else
                if m < 209 then
                  qRow1_208
                else
                  qRow1_209
            else
              if m < 212 then
                if m < 211 then
                  qRow1_210
                else
                  qRow1_211
              else
                if m < 213 then
                  qRow1_212
                else
                  if m < 214 then
                    qRow1_213
                  else
                    qRow1_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  qRow1_215
                else
                  qRow1_216
              else
                if m < 218 then
                  qRow1_217
                else
                  if m < 219 then
                    qRow1_218
                  else
                    qRow1_219
            else
              if m < 222 then
                if m < 221 then
                  qRow1_220
                else
                  qRow1_221
              else
                if m < 223 then
                  qRow1_222
                else
                  if m < 224 then
                    qRow1_223
                  else
                    qRow1_224
    else
      if m < 263 then
        if m < 244 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  qRow1_225
                else
                  qRow1_226
              else
                if m < 228 then
                  qRow1_227
                else
                  qRow1_228
            else
              if m < 231 then
                if m < 230 then
                  qRow1_229
                else
                  qRow1_230
              else
                if m < 232 then
                  qRow1_231
                else
                  if m < 233 then
                    qRow1_232
                  else
                    qRow1_233
          else
            if m < 239 then
              if m < 236 then
                if m < 235 then
                  qRow1_234
                else
                  qRow1_235
              else
                if m < 237 then
                  qRow1_236
                else
                  if m < 238 then
                    qRow1_237
                  else
                    qRow1_238
            else
              if m < 241 then
                if m < 240 then
                  qRow1_239
                else
                  qRow1_240
              else
                if m < 242 then
                  qRow1_241
                else
                  if m < 243 then
                    qRow1_242
                  else
                    qRow1_243
        else
          if m < 253 then
            if m < 248 then
              if m < 246 then
                if m < 245 then
                  qRow1_244
                else
                  qRow1_245
              else
                if m < 247 then
                  qRow1_246
                else
                  qRow1_247
            else
              if m < 250 then
                if m < 249 then
                  qRow1_248
                else
                  qRow1_249
              else
                if m < 251 then
                  qRow1_250
                else
                  if m < 252 then
                    qRow1_251
                  else
                    qRow1_252
          else
            if m < 258 then
              if m < 255 then
                if m < 254 then
                  qRow1_253
                else
                  qRow1_254
              else
                if m < 256 then
                  qRow1_255
                else
                  if m < 257 then
                    qRow1_256
                  else
                    qRow1_257
            else
              if m < 260 then
                if m < 259 then
                  qRow1_258
                else
                  qRow1_259
              else
                if m < 261 then
                  qRow1_260
                else
                  if m < 262 then
                    qRow1_261
                  else
                    qRow1_262
      else
        if m < 282 then
          if m < 272 then
            if m < 267 then
              if m < 265 then
                if m < 264 then
                  qRow1_263
                else
                  qRow1_264
              else
                if m < 266 then
                  qRow1_265
                else
                  qRow1_266
            else
              if m < 269 then
                if m < 268 then
                  qRow1_267
                else
                  qRow1_268
              else
                if m < 270 then
                  qRow1_269
                else
                  if m < 271 then
                    qRow1_270
                  else
                    qRow1_271
          else
            if m < 277 then
              if m < 274 then
                if m < 273 then
                  qRow1_272
                else
                  qRow1_273
              else
                if m < 275 then
                  qRow1_274
                else
                  if m < 276 then
                    qRow1_275
                  else
                    qRow1_276
            else
              if m < 279 then
                if m < 278 then
                  qRow1_277
                else
                  qRow1_278
              else
                if m < 280 then
                  qRow1_279
                else
                  if m < 281 then
                    qRow1_280
                  else
                    qRow1_281
        else
          if m < 291 then
            if m < 286 then
              if m < 284 then
                if m < 283 then
                  qRow1_282
                else
                  qRow1_283
              else
                if m < 285 then
                  qRow1_284
                else
                  qRow1_285
            else
              if m < 288 then
                if m < 287 then
                  qRow1_286
                else
                  qRow1_287
              else
                if m < 289 then
                  qRow1_288
                else
                  if m < 290 then
                    qRow1_289
                  else
                    qRow1_290
          else
            if m < 296 then
              if m < 293 then
                if m < 292 then
                  qRow1_291
                else
                  qRow1_292
              else
                if m < 294 then
                  qRow1_293
                else
                  if m < 295 then
                    qRow1_294
                  else
                    qRow1_295
            else
              if m < 298 then
                if m < 297 then
                  qRow1_296
                else
                  qRow1_297
              else
                if m < 299 then
                  qRow1_298
                else
                  if m < 300 then
                    qRow1_299
                  else
                    qRow1_300

/-- Row `m` of the component `2` of `Q`. -/
def qRow2At (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  qRow2_0
                else
                  qRow2_1
              else
                if m < 3 then
                  qRow2_2
                else
                  qRow2_3
            else
              if m < 6 then
                if m < 5 then
                  qRow2_4
                else
                  qRow2_5
              else
                if m < 7 then
                  qRow2_6
                else
                  if m < 8 then
                    qRow2_7
                  else
                    qRow2_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  qRow2_9
                else
                  qRow2_10
              else
                if m < 12 then
                  qRow2_11
                else
                  qRow2_12
            else
              if m < 15 then
                if m < 14 then
                  qRow2_13
                else
                  qRow2_14
              else
                if m < 16 then
                  qRow2_15
                else
                  if m < 17 then
                    qRow2_16
                  else
                    qRow2_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  qRow2_18
                else
                  qRow2_19
              else
                if m < 21 then
                  qRow2_20
                else
                  qRow2_21
            else
              if m < 24 then
                if m < 23 then
                  qRow2_22
                else
                  qRow2_23
              else
                if m < 25 then
                  qRow2_24
                else
                  if m < 26 then
                    qRow2_25
                  else
                    qRow2_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  qRow2_27
                else
                  qRow2_28
              else
                if m < 30 then
                  qRow2_29
                else
                  if m < 31 then
                    qRow2_30
                  else
                    qRow2_31
            else
              if m < 34 then
                if m < 33 then
                  qRow2_32
                else
                  qRow2_33
              else
                if m < 35 then
                  qRow2_34
                else
                  if m < 36 then
                    qRow2_35
                  else
                    qRow2_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  qRow2_37
                else
                  qRow2_38
              else
                if m < 40 then
                  qRow2_39
                else
                  qRow2_40
            else
              if m < 43 then
                if m < 42 then
                  qRow2_41
                else
                  qRow2_42
              else
                if m < 44 then
                  qRow2_43
                else
                  if m < 45 then
                    qRow2_44
                  else
                    qRow2_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  qRow2_46
                else
                  qRow2_47
              else
                if m < 49 then
                  qRow2_48
                else
                  if m < 50 then
                    qRow2_49
                  else
                    qRow2_50
            else
              if m < 53 then
                if m < 52 then
                  qRow2_51
                else
                  qRow2_52
              else
                if m < 54 then
                  qRow2_53
                else
                  if m < 55 then
                    qRow2_54
                  else
                    qRow2_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  qRow2_56
                else
                  qRow2_57
              else
                if m < 59 then
                  qRow2_58
                else
                  qRow2_59
            else
              if m < 62 then
                if m < 61 then
                  qRow2_60
                else
                  qRow2_61
              else
                if m < 63 then
                  qRow2_62
                else
                  if m < 64 then
                    qRow2_63
                  else
                    qRow2_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  qRow2_65
                else
                  qRow2_66
              else
                if m < 68 then
                  qRow2_67
                else
                  if m < 69 then
                    qRow2_68
                  else
                    qRow2_69
            else
              if m < 72 then
                if m < 71 then
                  qRow2_70
                else
                  qRow2_71
              else
                if m < 73 then
                  qRow2_72
                else
                  if m < 74 then
                    qRow2_73
                  else
                    qRow2_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  qRow2_75
                else
                  qRow2_76
              else
                if m < 78 then
                  qRow2_77
                else
                  qRow2_78
            else
              if m < 81 then
                if m < 80 then
                  qRow2_79
                else
                  qRow2_80
              else
                if m < 82 then
                  qRow2_81
                else
                  if m < 83 then
                    qRow2_82
                  else
                    qRow2_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  qRow2_84
                else
                  qRow2_85
              else
                if m < 87 then
                  qRow2_86
                else
                  qRow2_87
            else
              if m < 90 then
                if m < 89 then
                  qRow2_88
                else
                  qRow2_89
              else
                if m < 91 then
                  qRow2_90
                else
                  if m < 92 then
                    qRow2_91
                  else
                    qRow2_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  qRow2_93
                else
                  qRow2_94
              else
                if m < 96 then
                  qRow2_95
                else
                  qRow2_96
            else
              if m < 99 then
                if m < 98 then
                  qRow2_97
                else
                  qRow2_98
              else
                if m < 100 then
                  qRow2_99
                else
                  if m < 101 then
                    qRow2_100
                  else
                    qRow2_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  qRow2_102
                else
                  qRow2_103
              else
                if m < 105 then
                  qRow2_104
                else
                  if m < 106 then
                    qRow2_105
                  else
                    qRow2_106
            else
              if m < 109 then
                if m < 108 then
                  qRow2_107
                else
                  qRow2_108
              else
                if m < 110 then
                  qRow2_109
                else
                  if m < 111 then
                    qRow2_110
                  else
                    qRow2_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  qRow2_112
                else
                  qRow2_113
              else
                if m < 115 then
                  qRow2_114
                else
                  qRow2_115
            else
              if m < 118 then
                if m < 117 then
                  qRow2_116
                else
                  qRow2_117
              else
                if m < 119 then
                  qRow2_118
                else
                  if m < 120 then
                    qRow2_119
                  else
                    qRow2_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  qRow2_121
                else
                  qRow2_122
              else
                if m < 124 then
                  qRow2_123
                else
                  if m < 125 then
                    qRow2_124
                  else
                    qRow2_125
            else
              if m < 128 then
                if m < 127 then
                  qRow2_126
                else
                  qRow2_127
              else
                if m < 129 then
                  qRow2_128
                else
                  if m < 130 then
                    qRow2_129
                  else
                    qRow2_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  qRow2_131
                else
                  qRow2_132
              else
                if m < 134 then
                  qRow2_133
                else
                  qRow2_134
            else
              if m < 137 then
                if m < 136 then
                  qRow2_135
                else
                  qRow2_136
              else
                if m < 138 then
                  qRow2_137
                else
                  if m < 139 then
                    qRow2_138
                  else
                    qRow2_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  qRow2_140
                else
                  qRow2_141
              else
                if m < 143 then
                  qRow2_142
                else
                  if m < 144 then
                    qRow2_143
                  else
                    qRow2_144
            else
              if m < 147 then
                if m < 146 then
                  qRow2_145
                else
                  qRow2_146
              else
                if m < 148 then
                  qRow2_147
                else
                  if m < 149 then
                    qRow2_148
                  else
                    qRow2_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  qRow2_150
                else
                  qRow2_151
              else
                if m < 153 then
                  qRow2_152
                else
                  qRow2_153
            else
              if m < 156 then
                if m < 155 then
                  qRow2_154
                else
                  qRow2_155
              else
                if m < 157 then
                  qRow2_156
                else
                  if m < 158 then
                    qRow2_157
                  else
                    qRow2_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  qRow2_159
                else
                  qRow2_160
              else
                if m < 162 then
                  qRow2_161
                else
                  qRow2_162
            else
              if m < 165 then
                if m < 164 then
                  qRow2_163
                else
                  qRow2_164
              else
                if m < 166 then
                  qRow2_165
                else
                  if m < 167 then
                    qRow2_166
                  else
                    qRow2_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  qRow2_168
                else
                  qRow2_169
              else
                if m < 171 then
                  qRow2_170
                else
                  qRow2_171
            else
              if m < 174 then
                if m < 173 then
                  qRow2_172
                else
                  qRow2_173
              else
                if m < 175 then
                  qRow2_174
                else
                  if m < 176 then
                    qRow2_175
                  else
                    qRow2_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  qRow2_177
                else
                  qRow2_178
              else
                if m < 180 then
                  qRow2_179
                else
                  if m < 181 then
                    qRow2_180
                  else
                    qRow2_181
            else
              if m < 184 then
                if m < 183 then
                  qRow2_182
                else
                  qRow2_183
              else
                if m < 185 then
                  qRow2_184
                else
                  if m < 186 then
                    qRow2_185
                  else
                    qRow2_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  qRow2_187
                else
                  qRow2_188
              else
                if m < 190 then
                  qRow2_189
                else
                  qRow2_190
            else
              if m < 193 then
                if m < 192 then
                  qRow2_191
                else
                  qRow2_192
              else
                if m < 194 then
                  qRow2_193
                else
                  if m < 195 then
                    qRow2_194
                  else
                    qRow2_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  qRow2_196
                else
                  qRow2_197
              else
                if m < 199 then
                  qRow2_198
                else
                  if m < 200 then
                    qRow2_199
                  else
                    qRow2_200
            else
              if m < 203 then
                if m < 202 then
                  qRow2_201
                else
                  qRow2_202
              else
                if m < 204 then
                  qRow2_203
                else
                  if m < 205 then
                    qRow2_204
                  else
                    qRow2_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  qRow2_206
                else
                  qRow2_207
              else
                if m < 209 then
                  qRow2_208
                else
                  qRow2_209
            else
              if m < 212 then
                if m < 211 then
                  qRow2_210
                else
                  qRow2_211
              else
                if m < 213 then
                  qRow2_212
                else
                  if m < 214 then
                    qRow2_213
                  else
                    qRow2_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  qRow2_215
                else
                  qRow2_216
              else
                if m < 218 then
                  qRow2_217
                else
                  if m < 219 then
                    qRow2_218
                  else
                    qRow2_219
            else
              if m < 222 then
                if m < 221 then
                  qRow2_220
                else
                  qRow2_221
              else
                if m < 223 then
                  qRow2_222
                else
                  if m < 224 then
                    qRow2_223
                  else
                    qRow2_224
    else
      if m < 263 then
        if m < 244 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  qRow2_225
                else
                  qRow2_226
              else
                if m < 228 then
                  qRow2_227
                else
                  qRow2_228
            else
              if m < 231 then
                if m < 230 then
                  qRow2_229
                else
                  qRow2_230
              else
                if m < 232 then
                  qRow2_231
                else
                  if m < 233 then
                    qRow2_232
                  else
                    qRow2_233
          else
            if m < 239 then
              if m < 236 then
                if m < 235 then
                  qRow2_234
                else
                  qRow2_235
              else
                if m < 237 then
                  qRow2_236
                else
                  if m < 238 then
                    qRow2_237
                  else
                    qRow2_238
            else
              if m < 241 then
                if m < 240 then
                  qRow2_239
                else
                  qRow2_240
              else
                if m < 242 then
                  qRow2_241
                else
                  if m < 243 then
                    qRow2_242
                  else
                    qRow2_243
        else
          if m < 253 then
            if m < 248 then
              if m < 246 then
                if m < 245 then
                  qRow2_244
                else
                  qRow2_245
              else
                if m < 247 then
                  qRow2_246
                else
                  qRow2_247
            else
              if m < 250 then
                if m < 249 then
                  qRow2_248
                else
                  qRow2_249
              else
                if m < 251 then
                  qRow2_250
                else
                  if m < 252 then
                    qRow2_251
                  else
                    qRow2_252
          else
            if m < 258 then
              if m < 255 then
                if m < 254 then
                  qRow2_253
                else
                  qRow2_254
              else
                if m < 256 then
                  qRow2_255
                else
                  if m < 257 then
                    qRow2_256
                  else
                    qRow2_257
            else
              if m < 260 then
                if m < 259 then
                  qRow2_258
                else
                  qRow2_259
              else
                if m < 261 then
                  qRow2_260
                else
                  if m < 262 then
                    qRow2_261
                  else
                    qRow2_262
      else
        if m < 282 then
          if m < 272 then
            if m < 267 then
              if m < 265 then
                if m < 264 then
                  qRow2_263
                else
                  qRow2_264
              else
                if m < 266 then
                  qRow2_265
                else
                  qRow2_266
            else
              if m < 269 then
                if m < 268 then
                  qRow2_267
                else
                  qRow2_268
              else
                if m < 270 then
                  qRow2_269
                else
                  if m < 271 then
                    qRow2_270
                  else
                    qRow2_271
          else
            if m < 277 then
              if m < 274 then
                if m < 273 then
                  qRow2_272
                else
                  qRow2_273
              else
                if m < 275 then
                  qRow2_274
                else
                  if m < 276 then
                    qRow2_275
                  else
                    qRow2_276
            else
              if m < 279 then
                if m < 278 then
                  qRow2_277
                else
                  qRow2_278
              else
                if m < 280 then
                  qRow2_279
                else
                  if m < 281 then
                    qRow2_280
                  else
                    qRow2_281
        else
          if m < 291 then
            if m < 286 then
              if m < 284 then
                if m < 283 then
                  qRow2_282
                else
                  qRow2_283
              else
                if m < 285 then
                  qRow2_284
                else
                  qRow2_285
            else
              if m < 288 then
                if m < 287 then
                  qRow2_286
                else
                  qRow2_287
              else
                if m < 289 then
                  qRow2_288
                else
                  if m < 290 then
                    qRow2_289
                  else
                    qRow2_290
          else
            if m < 296 then
              if m < 293 then
                if m < 292 then
                  qRow2_291
                else
                  qRow2_292
              else
                if m < 294 then
                  qRow2_293
                else
                  if m < 295 then
                    qRow2_294
                  else
                    qRow2_295
            else
              if m < 298 then
                if m < 297 then
                  qRow2_296
                else
                  qRow2_297
              else
                if m < 299 then
                  qRow2_298
                else
                  if m < 300 then
                    qRow2_299
                  else
                    qRow2_300

/-- Row `m` of the component `k` of `Q`, the last component past `2`. -/
def qRowAt (k m : ℕ) : ℕ :=
  cond (Nat.beq k 0) (qRow0At m) (cond (Nat.beq k 1) (qRow1At m) (qRow2At m))

end NavierStokes.Nonuniqueness.Shifted.Lower
