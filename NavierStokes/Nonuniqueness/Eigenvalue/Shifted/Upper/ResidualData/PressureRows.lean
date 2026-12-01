/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Pressure0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Pressure1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Pressure2

/-!
# Pressure rows of the upper family

The lookup `pressureRowAt` of the 300 packed pressure rows `pressFast family m`
(`ResidualData.Pressure*`) by a balanced tree of comparisons. `ResidualData.PressureCheck*` compare
them with their definition. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The pressure row `m`. -/
def pressureRowAt (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  pressureRow_0
                else
                  pressureRow_1
              else
                if m < 3 then
                  pressureRow_2
                else
                  pressureRow_3
            else
              if m < 6 then
                if m < 5 then
                  pressureRow_4
                else
                  pressureRow_5
              else
                if m < 7 then
                  pressureRow_6
                else
                  if m < 8 then
                    pressureRow_7
                  else
                    pressureRow_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  pressureRow_9
                else
                  pressureRow_10
              else
                if m < 12 then
                  pressureRow_11
                else
                  pressureRow_12
            else
              if m < 15 then
                if m < 14 then
                  pressureRow_13
                else
                  pressureRow_14
              else
                if m < 16 then
                  pressureRow_15
                else
                  if m < 17 then
                    pressureRow_16
                  else
                    pressureRow_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  pressureRow_18
                else
                  pressureRow_19
              else
                if m < 21 then
                  pressureRow_20
                else
                  pressureRow_21
            else
              if m < 24 then
                if m < 23 then
                  pressureRow_22
                else
                  pressureRow_23
              else
                if m < 25 then
                  pressureRow_24
                else
                  if m < 26 then
                    pressureRow_25
                  else
                    pressureRow_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  pressureRow_27
                else
                  pressureRow_28
              else
                if m < 30 then
                  pressureRow_29
                else
                  if m < 31 then
                    pressureRow_30
                  else
                    pressureRow_31
            else
              if m < 34 then
                if m < 33 then
                  pressureRow_32
                else
                  pressureRow_33
              else
                if m < 35 then
                  pressureRow_34
                else
                  if m < 36 then
                    pressureRow_35
                  else
                    pressureRow_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  pressureRow_37
                else
                  pressureRow_38
              else
                if m < 40 then
                  pressureRow_39
                else
                  pressureRow_40
            else
              if m < 43 then
                if m < 42 then
                  pressureRow_41
                else
                  pressureRow_42
              else
                if m < 44 then
                  pressureRow_43
                else
                  if m < 45 then
                    pressureRow_44
                  else
                    pressureRow_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  pressureRow_46
                else
                  pressureRow_47
              else
                if m < 49 then
                  pressureRow_48
                else
                  if m < 50 then
                    pressureRow_49
                  else
                    pressureRow_50
            else
              if m < 53 then
                if m < 52 then
                  pressureRow_51
                else
                  pressureRow_52
              else
                if m < 54 then
                  pressureRow_53
                else
                  if m < 55 then
                    pressureRow_54
                  else
                    pressureRow_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  pressureRow_56
                else
                  pressureRow_57
              else
                if m < 59 then
                  pressureRow_58
                else
                  pressureRow_59
            else
              if m < 62 then
                if m < 61 then
                  pressureRow_60
                else
                  pressureRow_61
              else
                if m < 63 then
                  pressureRow_62
                else
                  if m < 64 then
                    pressureRow_63
                  else
                    pressureRow_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  pressureRow_65
                else
                  pressureRow_66
              else
                if m < 68 then
                  pressureRow_67
                else
                  if m < 69 then
                    pressureRow_68
                  else
                    pressureRow_69
            else
              if m < 72 then
                if m < 71 then
                  pressureRow_70
                else
                  pressureRow_71
              else
                if m < 73 then
                  pressureRow_72
                else
                  if m < 74 then
                    pressureRow_73
                  else
                    pressureRow_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  pressureRow_75
                else
                  pressureRow_76
              else
                if m < 78 then
                  pressureRow_77
                else
                  pressureRow_78
            else
              if m < 81 then
                if m < 80 then
                  pressureRow_79
                else
                  pressureRow_80
              else
                if m < 82 then
                  pressureRow_81
                else
                  if m < 83 then
                    pressureRow_82
                  else
                    pressureRow_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  pressureRow_84
                else
                  pressureRow_85
              else
                if m < 87 then
                  pressureRow_86
                else
                  pressureRow_87
            else
              if m < 90 then
                if m < 89 then
                  pressureRow_88
                else
                  pressureRow_89
              else
                if m < 91 then
                  pressureRow_90
                else
                  if m < 92 then
                    pressureRow_91
                  else
                    pressureRow_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  pressureRow_93
                else
                  pressureRow_94
              else
                if m < 96 then
                  pressureRow_95
                else
                  pressureRow_96
            else
              if m < 99 then
                if m < 98 then
                  pressureRow_97
                else
                  pressureRow_98
              else
                if m < 100 then
                  pressureRow_99
                else
                  if m < 101 then
                    pressureRow_100
                  else
                    pressureRow_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  pressureRow_102
                else
                  pressureRow_103
              else
                if m < 105 then
                  pressureRow_104
                else
                  if m < 106 then
                    pressureRow_105
                  else
                    pressureRow_106
            else
              if m < 109 then
                if m < 108 then
                  pressureRow_107
                else
                  pressureRow_108
              else
                if m < 110 then
                  pressureRow_109
                else
                  if m < 111 then
                    pressureRow_110
                  else
                    pressureRow_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  pressureRow_112
                else
                  pressureRow_113
              else
                if m < 115 then
                  pressureRow_114
                else
                  pressureRow_115
            else
              if m < 118 then
                if m < 117 then
                  pressureRow_116
                else
                  pressureRow_117
              else
                if m < 119 then
                  pressureRow_118
                else
                  if m < 120 then
                    pressureRow_119
                  else
                    pressureRow_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  pressureRow_121
                else
                  pressureRow_122
              else
                if m < 124 then
                  pressureRow_123
                else
                  if m < 125 then
                    pressureRow_124
                  else
                    pressureRow_125
            else
              if m < 128 then
                if m < 127 then
                  pressureRow_126
                else
                  pressureRow_127
              else
                if m < 129 then
                  pressureRow_128
                else
                  if m < 130 then
                    pressureRow_129
                  else
                    pressureRow_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  pressureRow_131
                else
                  pressureRow_132
              else
                if m < 134 then
                  pressureRow_133
                else
                  pressureRow_134
            else
              if m < 137 then
                if m < 136 then
                  pressureRow_135
                else
                  pressureRow_136
              else
                if m < 138 then
                  pressureRow_137
                else
                  if m < 139 then
                    pressureRow_138
                  else
                    pressureRow_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  pressureRow_140
                else
                  pressureRow_141
              else
                if m < 143 then
                  pressureRow_142
                else
                  if m < 144 then
                    pressureRow_143
                  else
                    pressureRow_144
            else
              if m < 147 then
                if m < 146 then
                  pressureRow_145
                else
                  pressureRow_146
              else
                if m < 148 then
                  pressureRow_147
                else
                  if m < 149 then
                    pressureRow_148
                  else
                    pressureRow_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  pressureRow_150
                else
                  pressureRow_151
              else
                if m < 153 then
                  pressureRow_152
                else
                  pressureRow_153
            else
              if m < 156 then
                if m < 155 then
                  pressureRow_154
                else
                  pressureRow_155
              else
                if m < 157 then
                  pressureRow_156
                else
                  if m < 158 then
                    pressureRow_157
                  else
                    pressureRow_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  pressureRow_159
                else
                  pressureRow_160
              else
                if m < 162 then
                  pressureRow_161
                else
                  pressureRow_162
            else
              if m < 165 then
                if m < 164 then
                  pressureRow_163
                else
                  pressureRow_164
              else
                if m < 166 then
                  pressureRow_165
                else
                  if m < 167 then
                    pressureRow_166
                  else
                    pressureRow_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  pressureRow_168
                else
                  pressureRow_169
              else
                if m < 171 then
                  pressureRow_170
                else
                  pressureRow_171
            else
              if m < 174 then
                if m < 173 then
                  pressureRow_172
                else
                  pressureRow_173
              else
                if m < 175 then
                  pressureRow_174
                else
                  if m < 176 then
                    pressureRow_175
                  else
                    pressureRow_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  pressureRow_177
                else
                  pressureRow_178
              else
                if m < 180 then
                  pressureRow_179
                else
                  if m < 181 then
                    pressureRow_180
                  else
                    pressureRow_181
            else
              if m < 184 then
                if m < 183 then
                  pressureRow_182
                else
                  pressureRow_183
              else
                if m < 185 then
                  pressureRow_184
                else
                  if m < 186 then
                    pressureRow_185
                  else
                    pressureRow_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  pressureRow_187
                else
                  pressureRow_188
              else
                if m < 190 then
                  pressureRow_189
                else
                  pressureRow_190
            else
              if m < 193 then
                if m < 192 then
                  pressureRow_191
                else
                  pressureRow_192
              else
                if m < 194 then
                  pressureRow_193
                else
                  if m < 195 then
                    pressureRow_194
                  else
                    pressureRow_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  pressureRow_196
                else
                  pressureRow_197
              else
                if m < 199 then
                  pressureRow_198
                else
                  if m < 200 then
                    pressureRow_199
                  else
                    pressureRow_200
            else
              if m < 203 then
                if m < 202 then
                  pressureRow_201
                else
                  pressureRow_202
              else
                if m < 204 then
                  pressureRow_203
                else
                  if m < 205 then
                    pressureRow_204
                  else
                    pressureRow_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  pressureRow_206
                else
                  pressureRow_207
              else
                if m < 209 then
                  pressureRow_208
                else
                  pressureRow_209
            else
              if m < 212 then
                if m < 211 then
                  pressureRow_210
                else
                  pressureRow_211
              else
                if m < 213 then
                  pressureRow_212
                else
                  if m < 214 then
                    pressureRow_213
                  else
                    pressureRow_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  pressureRow_215
                else
                  pressureRow_216
              else
                if m < 218 then
                  pressureRow_217
                else
                  if m < 219 then
                    pressureRow_218
                  else
                    pressureRow_219
            else
              if m < 222 then
                if m < 221 then
                  pressureRow_220
                else
                  pressureRow_221
              else
                if m < 223 then
                  pressureRow_222
                else
                  if m < 224 then
                    pressureRow_223
                  else
                    pressureRow_224
    else
      if m < 262 then
        if m < 243 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  pressureRow_225
                else
                  pressureRow_226
              else
                if m < 228 then
                  pressureRow_227
                else
                  pressureRow_228
            else
              if m < 231 then
                if m < 230 then
                  pressureRow_229
                else
                  pressureRow_230
              else
                if m < 232 then
                  pressureRow_231
                else
                  if m < 233 then
                    pressureRow_232
                  else
                    pressureRow_233
          else
            if m < 238 then
              if m < 236 then
                if m < 235 then
                  pressureRow_234
                else
                  pressureRow_235
              else
                if m < 237 then
                  pressureRow_236
                else
                  pressureRow_237
            else
              if m < 240 then
                if m < 239 then
                  pressureRow_238
                else
                  pressureRow_239
              else
                if m < 241 then
                  pressureRow_240
                else
                  if m < 242 then
                    pressureRow_241
                  else
                    pressureRow_242
        else
          if m < 252 then
            if m < 247 then
              if m < 245 then
                if m < 244 then
                  pressureRow_243
                else
                  pressureRow_244
              else
                if m < 246 then
                  pressureRow_245
                else
                  pressureRow_246
            else
              if m < 249 then
                if m < 248 then
                  pressureRow_247
                else
                  pressureRow_248
              else
                if m < 250 then
                  pressureRow_249
                else
                  if m < 251 then
                    pressureRow_250
                  else
                    pressureRow_251
          else
            if m < 257 then
              if m < 254 then
                if m < 253 then
                  pressureRow_252
                else
                  pressureRow_253
              else
                if m < 255 then
                  pressureRow_254
                else
                  if m < 256 then
                    pressureRow_255
                  else
                    pressureRow_256
            else
              if m < 259 then
                if m < 258 then
                  pressureRow_257
                else
                  pressureRow_258
              else
                if m < 260 then
                  pressureRow_259
                else
                  if m < 261 then
                    pressureRow_260
                  else
                    pressureRow_261
      else
        if m < 281 then
          if m < 271 then
            if m < 266 then
              if m < 264 then
                if m < 263 then
                  pressureRow_262
                else
                  pressureRow_263
              else
                if m < 265 then
                  pressureRow_264
                else
                  pressureRow_265
            else
              if m < 268 then
                if m < 267 then
                  pressureRow_266
                else
                  pressureRow_267
              else
                if m < 269 then
                  pressureRow_268
                else
                  if m < 270 then
                    pressureRow_269
                  else
                    pressureRow_270
          else
            if m < 276 then
              if m < 273 then
                if m < 272 then
                  pressureRow_271
                else
                  pressureRow_272
              else
                if m < 274 then
                  pressureRow_273
                else
                  if m < 275 then
                    pressureRow_274
                  else
                    pressureRow_275
            else
              if m < 278 then
                if m < 277 then
                  pressureRow_276
                else
                  pressureRow_277
              else
                if m < 279 then
                  pressureRow_278
                else
                  if m < 280 then
                    pressureRow_279
                  else
                    pressureRow_280
        else
          if m < 290 then
            if m < 285 then
              if m < 283 then
                if m < 282 then
                  pressureRow_281
                else
                  pressureRow_282
              else
                if m < 284 then
                  pressureRow_283
                else
                  pressureRow_284
            else
              if m < 287 then
                if m < 286 then
                  pressureRow_285
                else
                  pressureRow_286
              else
                if m < 288 then
                  pressureRow_287
                else
                  if m < 289 then
                    pressureRow_288
                  else
                    pressureRow_289
          else
            if m < 295 then
              if m < 292 then
                if m < 291 then
                  pressureRow_290
                else
                  pressureRow_291
              else
                if m < 293 then
                  pressureRow_292
                else
                  if m < 294 then
                    pressureRow_293
                  else
                    pressureRow_294
            else
              if m < 297 then
                if m < 296 then
                  pressureRow_295
                else
                  pressureRow_296
              else
                if m < 298 then
                  pressureRow_297
                else
                  if m < 299 then
                    pressureRow_298
                  else
                    pressureRow_299

end NavierStokes.Nonuniqueness.Shifted.Upper
