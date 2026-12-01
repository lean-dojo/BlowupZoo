/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData0Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData0Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData0Part2

/-!
# Stored data rows of the energy kernel, source 0

The lookup `energyData0At` of the 301 packed rows `Shifted.dataFast Shifted.Zero.family 0 m`,
`m < 301`, of the source `0` (`Data.EnergyData0Part*`) by a balanced tree of comparisons.
`Certificates.EnergyData0Part*` compare them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored data row `m` of source `0`. -/
def energyData0At (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  energyData0_0
                else
                  energyData0_1
              else
                if m < 3 then
                  energyData0_2
                else
                  energyData0_3
            else
              if m < 6 then
                if m < 5 then
                  energyData0_4
                else
                  energyData0_5
              else
                if m < 7 then
                  energyData0_6
                else
                  if m < 8 then
                    energyData0_7
                  else
                    energyData0_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  energyData0_9
                else
                  energyData0_10
              else
                if m < 12 then
                  energyData0_11
                else
                  energyData0_12
            else
              if m < 15 then
                if m < 14 then
                  energyData0_13
                else
                  energyData0_14
              else
                if m < 16 then
                  energyData0_15
                else
                  if m < 17 then
                    energyData0_16
                  else
                    energyData0_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  energyData0_18
                else
                  energyData0_19
              else
                if m < 21 then
                  energyData0_20
                else
                  energyData0_21
            else
              if m < 24 then
                if m < 23 then
                  energyData0_22
                else
                  energyData0_23
              else
                if m < 25 then
                  energyData0_24
                else
                  if m < 26 then
                    energyData0_25
                  else
                    energyData0_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  energyData0_27
                else
                  energyData0_28
              else
                if m < 30 then
                  energyData0_29
                else
                  if m < 31 then
                    energyData0_30
                  else
                    energyData0_31
            else
              if m < 34 then
                if m < 33 then
                  energyData0_32
                else
                  energyData0_33
              else
                if m < 35 then
                  energyData0_34
                else
                  if m < 36 then
                    energyData0_35
                  else
                    energyData0_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  energyData0_37
                else
                  energyData0_38
              else
                if m < 40 then
                  energyData0_39
                else
                  energyData0_40
            else
              if m < 43 then
                if m < 42 then
                  energyData0_41
                else
                  energyData0_42
              else
                if m < 44 then
                  energyData0_43
                else
                  if m < 45 then
                    energyData0_44
                  else
                    energyData0_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  energyData0_46
                else
                  energyData0_47
              else
                if m < 49 then
                  energyData0_48
                else
                  if m < 50 then
                    energyData0_49
                  else
                    energyData0_50
            else
              if m < 53 then
                if m < 52 then
                  energyData0_51
                else
                  energyData0_52
              else
                if m < 54 then
                  energyData0_53
                else
                  if m < 55 then
                    energyData0_54
                  else
                    energyData0_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  energyData0_56
                else
                  energyData0_57
              else
                if m < 59 then
                  energyData0_58
                else
                  energyData0_59
            else
              if m < 62 then
                if m < 61 then
                  energyData0_60
                else
                  energyData0_61
              else
                if m < 63 then
                  energyData0_62
                else
                  if m < 64 then
                    energyData0_63
                  else
                    energyData0_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  energyData0_65
                else
                  energyData0_66
              else
                if m < 68 then
                  energyData0_67
                else
                  if m < 69 then
                    energyData0_68
                  else
                    energyData0_69
            else
              if m < 72 then
                if m < 71 then
                  energyData0_70
                else
                  energyData0_71
              else
                if m < 73 then
                  energyData0_72
                else
                  if m < 74 then
                    energyData0_73
                  else
                    energyData0_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  energyData0_75
                else
                  energyData0_76
              else
                if m < 78 then
                  energyData0_77
                else
                  energyData0_78
            else
              if m < 81 then
                if m < 80 then
                  energyData0_79
                else
                  energyData0_80
              else
                if m < 82 then
                  energyData0_81
                else
                  if m < 83 then
                    energyData0_82
                  else
                    energyData0_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  energyData0_84
                else
                  energyData0_85
              else
                if m < 87 then
                  energyData0_86
                else
                  energyData0_87
            else
              if m < 90 then
                if m < 89 then
                  energyData0_88
                else
                  energyData0_89
              else
                if m < 91 then
                  energyData0_90
                else
                  if m < 92 then
                    energyData0_91
                  else
                    energyData0_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  energyData0_93
                else
                  energyData0_94
              else
                if m < 96 then
                  energyData0_95
                else
                  energyData0_96
            else
              if m < 99 then
                if m < 98 then
                  energyData0_97
                else
                  energyData0_98
              else
                if m < 100 then
                  energyData0_99
                else
                  if m < 101 then
                    energyData0_100
                  else
                    energyData0_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  energyData0_102
                else
                  energyData0_103
              else
                if m < 105 then
                  energyData0_104
                else
                  if m < 106 then
                    energyData0_105
                  else
                    energyData0_106
            else
              if m < 109 then
                if m < 108 then
                  energyData0_107
                else
                  energyData0_108
              else
                if m < 110 then
                  energyData0_109
                else
                  if m < 111 then
                    energyData0_110
                  else
                    energyData0_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  energyData0_112
                else
                  energyData0_113
              else
                if m < 115 then
                  energyData0_114
                else
                  energyData0_115
            else
              if m < 118 then
                if m < 117 then
                  energyData0_116
                else
                  energyData0_117
              else
                if m < 119 then
                  energyData0_118
                else
                  if m < 120 then
                    energyData0_119
                  else
                    energyData0_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  energyData0_121
                else
                  energyData0_122
              else
                if m < 124 then
                  energyData0_123
                else
                  if m < 125 then
                    energyData0_124
                  else
                    energyData0_125
            else
              if m < 128 then
                if m < 127 then
                  energyData0_126
                else
                  energyData0_127
              else
                if m < 129 then
                  energyData0_128
                else
                  if m < 130 then
                    energyData0_129
                  else
                    energyData0_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  energyData0_131
                else
                  energyData0_132
              else
                if m < 134 then
                  energyData0_133
                else
                  energyData0_134
            else
              if m < 137 then
                if m < 136 then
                  energyData0_135
                else
                  energyData0_136
              else
                if m < 138 then
                  energyData0_137
                else
                  if m < 139 then
                    energyData0_138
                  else
                    energyData0_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  energyData0_140
                else
                  energyData0_141
              else
                if m < 143 then
                  energyData0_142
                else
                  if m < 144 then
                    energyData0_143
                  else
                    energyData0_144
            else
              if m < 147 then
                if m < 146 then
                  energyData0_145
                else
                  energyData0_146
              else
                if m < 148 then
                  energyData0_147
                else
                  if m < 149 then
                    energyData0_148
                  else
                    energyData0_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  energyData0_150
                else
                  energyData0_151
              else
                if m < 153 then
                  energyData0_152
                else
                  energyData0_153
            else
              if m < 156 then
                if m < 155 then
                  energyData0_154
                else
                  energyData0_155
              else
                if m < 157 then
                  energyData0_156
                else
                  if m < 158 then
                    energyData0_157
                  else
                    energyData0_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  energyData0_159
                else
                  energyData0_160
              else
                if m < 162 then
                  energyData0_161
                else
                  energyData0_162
            else
              if m < 165 then
                if m < 164 then
                  energyData0_163
                else
                  energyData0_164
              else
                if m < 166 then
                  energyData0_165
                else
                  if m < 167 then
                    energyData0_166
                  else
                    energyData0_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  energyData0_168
                else
                  energyData0_169
              else
                if m < 171 then
                  energyData0_170
                else
                  energyData0_171
            else
              if m < 174 then
                if m < 173 then
                  energyData0_172
                else
                  energyData0_173
              else
                if m < 175 then
                  energyData0_174
                else
                  if m < 176 then
                    energyData0_175
                  else
                    energyData0_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  energyData0_177
                else
                  energyData0_178
              else
                if m < 180 then
                  energyData0_179
                else
                  if m < 181 then
                    energyData0_180
                  else
                    energyData0_181
            else
              if m < 184 then
                if m < 183 then
                  energyData0_182
                else
                  energyData0_183
              else
                if m < 185 then
                  energyData0_184
                else
                  if m < 186 then
                    energyData0_185
                  else
                    energyData0_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  energyData0_187
                else
                  energyData0_188
              else
                if m < 190 then
                  energyData0_189
                else
                  energyData0_190
            else
              if m < 193 then
                if m < 192 then
                  energyData0_191
                else
                  energyData0_192
              else
                if m < 194 then
                  energyData0_193
                else
                  if m < 195 then
                    energyData0_194
                  else
                    energyData0_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  energyData0_196
                else
                  energyData0_197
              else
                if m < 199 then
                  energyData0_198
                else
                  if m < 200 then
                    energyData0_199
                  else
                    energyData0_200
            else
              if m < 203 then
                if m < 202 then
                  energyData0_201
                else
                  energyData0_202
              else
                if m < 204 then
                  energyData0_203
                else
                  if m < 205 then
                    energyData0_204
                  else
                    energyData0_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  energyData0_206
                else
                  energyData0_207
              else
                if m < 209 then
                  energyData0_208
                else
                  energyData0_209
            else
              if m < 212 then
                if m < 211 then
                  energyData0_210
                else
                  energyData0_211
              else
                if m < 213 then
                  energyData0_212
                else
                  if m < 214 then
                    energyData0_213
                  else
                    energyData0_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  energyData0_215
                else
                  energyData0_216
              else
                if m < 218 then
                  energyData0_217
                else
                  if m < 219 then
                    energyData0_218
                  else
                    energyData0_219
            else
              if m < 222 then
                if m < 221 then
                  energyData0_220
                else
                  energyData0_221
              else
                if m < 223 then
                  energyData0_222
                else
                  if m < 224 then
                    energyData0_223
                  else
                    energyData0_224
    else
      if m < 263 then
        if m < 244 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  energyData0_225
                else
                  energyData0_226
              else
                if m < 228 then
                  energyData0_227
                else
                  energyData0_228
            else
              if m < 231 then
                if m < 230 then
                  energyData0_229
                else
                  energyData0_230
              else
                if m < 232 then
                  energyData0_231
                else
                  if m < 233 then
                    energyData0_232
                  else
                    energyData0_233
          else
            if m < 239 then
              if m < 236 then
                if m < 235 then
                  energyData0_234
                else
                  energyData0_235
              else
                if m < 237 then
                  energyData0_236
                else
                  if m < 238 then
                    energyData0_237
                  else
                    energyData0_238
            else
              if m < 241 then
                if m < 240 then
                  energyData0_239
                else
                  energyData0_240
              else
                if m < 242 then
                  energyData0_241
                else
                  if m < 243 then
                    energyData0_242
                  else
                    energyData0_243
        else
          if m < 253 then
            if m < 248 then
              if m < 246 then
                if m < 245 then
                  energyData0_244
                else
                  energyData0_245
              else
                if m < 247 then
                  energyData0_246
                else
                  energyData0_247
            else
              if m < 250 then
                if m < 249 then
                  energyData0_248
                else
                  energyData0_249
              else
                if m < 251 then
                  energyData0_250
                else
                  if m < 252 then
                    energyData0_251
                  else
                    energyData0_252
          else
            if m < 258 then
              if m < 255 then
                if m < 254 then
                  energyData0_253
                else
                  energyData0_254
              else
                if m < 256 then
                  energyData0_255
                else
                  if m < 257 then
                    energyData0_256
                  else
                    energyData0_257
            else
              if m < 260 then
                if m < 259 then
                  energyData0_258
                else
                  energyData0_259
              else
                if m < 261 then
                  energyData0_260
                else
                  if m < 262 then
                    energyData0_261
                  else
                    energyData0_262
      else
        if m < 282 then
          if m < 272 then
            if m < 267 then
              if m < 265 then
                if m < 264 then
                  energyData0_263
                else
                  energyData0_264
              else
                if m < 266 then
                  energyData0_265
                else
                  energyData0_266
            else
              if m < 269 then
                if m < 268 then
                  energyData0_267
                else
                  energyData0_268
              else
                if m < 270 then
                  energyData0_269
                else
                  if m < 271 then
                    energyData0_270
                  else
                    energyData0_271
          else
            if m < 277 then
              if m < 274 then
                if m < 273 then
                  energyData0_272
                else
                  energyData0_273
              else
                if m < 275 then
                  energyData0_274
                else
                  if m < 276 then
                    energyData0_275
                  else
                    energyData0_276
            else
              if m < 279 then
                if m < 278 then
                  energyData0_277
                else
                  energyData0_278
              else
                if m < 280 then
                  energyData0_279
                else
                  if m < 281 then
                    energyData0_280
                  else
                    energyData0_281
        else
          if m < 291 then
            if m < 286 then
              if m < 284 then
                if m < 283 then
                  energyData0_282
                else
                  energyData0_283
              else
                if m < 285 then
                  energyData0_284
                else
                  energyData0_285
            else
              if m < 288 then
                if m < 287 then
                  energyData0_286
                else
                  energyData0_287
              else
                if m < 289 then
                  energyData0_288
                else
                  if m < 290 then
                    energyData0_289
                  else
                    energyData0_290
          else
            if m < 296 then
              if m < 293 then
                if m < 292 then
                  energyData0_291
                else
                  energyData0_292
              else
                if m < 294 then
                  energyData0_293
                else
                  if m < 295 then
                    energyData0_294
                  else
                    energyData0_295
            else
              if m < 298 then
                if m < 297 then
                  energyData0_296
                else
                  energyData0_297
              else
                if m < 299 then
                  energyData0_298
                else
                  if m < 300 then
                    energyData0_299
                  else
                    energyData0_300

end NavierStokes.Nonuniqueness.Determinant
