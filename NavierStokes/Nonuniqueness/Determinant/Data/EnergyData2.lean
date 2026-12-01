/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData2Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData2Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData2Part2

/-!
# Stored data rows of the energy kernel, source 2

The lookup `energyData2At` of the 301 packed rows `Shifted.dataFast Shifted.Zero.family 2 m`,
`m < 301`, of the source `2` (`Data.EnergyData2Part*`) by a balanced tree of comparisons.
`Certificates.EnergyData2Part*` compare them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored data row `m` of source `2`. -/
def energyData2At (m : ℕ) : ℕ :=
  if m < 150 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  energyData2_0
                else
                  energyData2_1
              else
                if m < 3 then
                  energyData2_2
                else
                  energyData2_3
            else
              if m < 6 then
                if m < 5 then
                  energyData2_4
                else
                  energyData2_5
              else
                if m < 7 then
                  energyData2_6
                else
                  if m < 8 then
                    energyData2_7
                  else
                    energyData2_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  energyData2_9
                else
                  energyData2_10
              else
                if m < 12 then
                  energyData2_11
                else
                  energyData2_12
            else
              if m < 15 then
                if m < 14 then
                  energyData2_13
                else
                  energyData2_14
              else
                if m < 16 then
                  energyData2_15
                else
                  if m < 17 then
                    energyData2_16
                  else
                    energyData2_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  energyData2_18
                else
                  energyData2_19
              else
                if m < 21 then
                  energyData2_20
                else
                  energyData2_21
            else
              if m < 24 then
                if m < 23 then
                  energyData2_22
                else
                  energyData2_23
              else
                if m < 25 then
                  energyData2_24
                else
                  if m < 26 then
                    energyData2_25
                  else
                    energyData2_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  energyData2_27
                else
                  energyData2_28
              else
                if m < 30 then
                  energyData2_29
                else
                  if m < 31 then
                    energyData2_30
                  else
                    energyData2_31
            else
              if m < 34 then
                if m < 33 then
                  energyData2_32
                else
                  energyData2_33
              else
                if m < 35 then
                  energyData2_34
                else
                  if m < 36 then
                    energyData2_35
                  else
                    energyData2_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  energyData2_37
                else
                  energyData2_38
              else
                if m < 40 then
                  energyData2_39
                else
                  energyData2_40
            else
              if m < 43 then
                if m < 42 then
                  energyData2_41
                else
                  energyData2_42
              else
                if m < 44 then
                  energyData2_43
                else
                  if m < 45 then
                    energyData2_44
                  else
                    energyData2_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  energyData2_46
                else
                  energyData2_47
              else
                if m < 49 then
                  energyData2_48
                else
                  if m < 50 then
                    energyData2_49
                  else
                    energyData2_50
            else
              if m < 53 then
                if m < 52 then
                  energyData2_51
                else
                  energyData2_52
              else
                if m < 54 then
                  energyData2_53
                else
                  if m < 55 then
                    energyData2_54
                  else
                    energyData2_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  energyData2_56
                else
                  energyData2_57
              else
                if m < 59 then
                  energyData2_58
                else
                  energyData2_59
            else
              if m < 62 then
                if m < 61 then
                  energyData2_60
                else
                  energyData2_61
              else
                if m < 63 then
                  energyData2_62
                else
                  if m < 64 then
                    energyData2_63
                  else
                    energyData2_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  energyData2_65
                else
                  energyData2_66
              else
                if m < 68 then
                  energyData2_67
                else
                  if m < 69 then
                    energyData2_68
                  else
                    energyData2_69
            else
              if m < 72 then
                if m < 71 then
                  energyData2_70
                else
                  energyData2_71
              else
                if m < 73 then
                  energyData2_72
                else
                  if m < 74 then
                    energyData2_73
                  else
                    energyData2_74
    else
      if m < 112 then
        if m < 93 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  energyData2_75
                else
                  energyData2_76
              else
                if m < 78 then
                  energyData2_77
                else
                  energyData2_78
            else
              if m < 81 then
                if m < 80 then
                  energyData2_79
                else
                  energyData2_80
              else
                if m < 82 then
                  energyData2_81
                else
                  if m < 83 then
                    energyData2_82
                  else
                    energyData2_83
          else
            if m < 88 then
              if m < 86 then
                if m < 85 then
                  energyData2_84
                else
                  energyData2_85
              else
                if m < 87 then
                  energyData2_86
                else
                  energyData2_87
            else
              if m < 90 then
                if m < 89 then
                  energyData2_88
                else
                  energyData2_89
              else
                if m < 91 then
                  energyData2_90
                else
                  if m < 92 then
                    energyData2_91
                  else
                    energyData2_92
        else
          if m < 102 then
            if m < 97 then
              if m < 95 then
                if m < 94 then
                  energyData2_93
                else
                  energyData2_94
              else
                if m < 96 then
                  energyData2_95
                else
                  energyData2_96
            else
              if m < 99 then
                if m < 98 then
                  energyData2_97
                else
                  energyData2_98
              else
                if m < 100 then
                  energyData2_99
                else
                  if m < 101 then
                    energyData2_100
                  else
                    energyData2_101
          else
            if m < 107 then
              if m < 104 then
                if m < 103 then
                  energyData2_102
                else
                  energyData2_103
              else
                if m < 105 then
                  energyData2_104
                else
                  if m < 106 then
                    energyData2_105
                  else
                    energyData2_106
            else
              if m < 109 then
                if m < 108 then
                  energyData2_107
                else
                  energyData2_108
              else
                if m < 110 then
                  energyData2_109
                else
                  if m < 111 then
                    energyData2_110
                  else
                    energyData2_111
      else
        if m < 131 then
          if m < 121 then
            if m < 116 then
              if m < 114 then
                if m < 113 then
                  energyData2_112
                else
                  energyData2_113
              else
                if m < 115 then
                  energyData2_114
                else
                  energyData2_115
            else
              if m < 118 then
                if m < 117 then
                  energyData2_116
                else
                  energyData2_117
              else
                if m < 119 then
                  energyData2_118
                else
                  if m < 120 then
                    energyData2_119
                  else
                    energyData2_120
          else
            if m < 126 then
              if m < 123 then
                if m < 122 then
                  energyData2_121
                else
                  energyData2_122
              else
                if m < 124 then
                  energyData2_123
                else
                  if m < 125 then
                    energyData2_124
                  else
                    energyData2_125
            else
              if m < 128 then
                if m < 127 then
                  energyData2_126
                else
                  energyData2_127
              else
                if m < 129 then
                  energyData2_128
                else
                  if m < 130 then
                    energyData2_129
                  else
                    energyData2_130
        else
          if m < 140 then
            if m < 135 then
              if m < 133 then
                if m < 132 then
                  energyData2_131
                else
                  energyData2_132
              else
                if m < 134 then
                  energyData2_133
                else
                  energyData2_134
            else
              if m < 137 then
                if m < 136 then
                  energyData2_135
                else
                  energyData2_136
              else
                if m < 138 then
                  energyData2_137
                else
                  if m < 139 then
                    energyData2_138
                  else
                    energyData2_139
          else
            if m < 145 then
              if m < 142 then
                if m < 141 then
                  energyData2_140
                else
                  energyData2_141
              else
                if m < 143 then
                  energyData2_142
                else
                  if m < 144 then
                    energyData2_143
                  else
                    energyData2_144
            else
              if m < 147 then
                if m < 146 then
                  energyData2_145
                else
                  energyData2_146
              else
                if m < 148 then
                  energyData2_147
                else
                  if m < 149 then
                    energyData2_148
                  else
                    energyData2_149
  else
    if m < 225 then
      if m < 187 then
        if m < 168 then
          if m < 159 then
            if m < 154 then
              if m < 152 then
                if m < 151 then
                  energyData2_150
                else
                  energyData2_151
              else
                if m < 153 then
                  energyData2_152
                else
                  energyData2_153
            else
              if m < 156 then
                if m < 155 then
                  energyData2_154
                else
                  energyData2_155
              else
                if m < 157 then
                  energyData2_156
                else
                  if m < 158 then
                    energyData2_157
                  else
                    energyData2_158
          else
            if m < 163 then
              if m < 161 then
                if m < 160 then
                  energyData2_159
                else
                  energyData2_160
              else
                if m < 162 then
                  energyData2_161
                else
                  energyData2_162
            else
              if m < 165 then
                if m < 164 then
                  energyData2_163
                else
                  energyData2_164
              else
                if m < 166 then
                  energyData2_165
                else
                  if m < 167 then
                    energyData2_166
                  else
                    energyData2_167
        else
          if m < 177 then
            if m < 172 then
              if m < 170 then
                if m < 169 then
                  energyData2_168
                else
                  energyData2_169
              else
                if m < 171 then
                  energyData2_170
                else
                  energyData2_171
            else
              if m < 174 then
                if m < 173 then
                  energyData2_172
                else
                  energyData2_173
              else
                if m < 175 then
                  energyData2_174
                else
                  if m < 176 then
                    energyData2_175
                  else
                    energyData2_176
          else
            if m < 182 then
              if m < 179 then
                if m < 178 then
                  energyData2_177
                else
                  energyData2_178
              else
                if m < 180 then
                  energyData2_179
                else
                  if m < 181 then
                    energyData2_180
                  else
                    energyData2_181
            else
              if m < 184 then
                if m < 183 then
                  energyData2_182
                else
                  energyData2_183
              else
                if m < 185 then
                  energyData2_184
                else
                  if m < 186 then
                    energyData2_185
                  else
                    energyData2_186
      else
        if m < 206 then
          if m < 196 then
            if m < 191 then
              if m < 189 then
                if m < 188 then
                  energyData2_187
                else
                  energyData2_188
              else
                if m < 190 then
                  energyData2_189
                else
                  energyData2_190
            else
              if m < 193 then
                if m < 192 then
                  energyData2_191
                else
                  energyData2_192
              else
                if m < 194 then
                  energyData2_193
                else
                  if m < 195 then
                    energyData2_194
                  else
                    energyData2_195
          else
            if m < 201 then
              if m < 198 then
                if m < 197 then
                  energyData2_196
                else
                  energyData2_197
              else
                if m < 199 then
                  energyData2_198
                else
                  if m < 200 then
                    energyData2_199
                  else
                    energyData2_200
            else
              if m < 203 then
                if m < 202 then
                  energyData2_201
                else
                  energyData2_202
              else
                if m < 204 then
                  energyData2_203
                else
                  if m < 205 then
                    energyData2_204
                  else
                    energyData2_205
        else
          if m < 215 then
            if m < 210 then
              if m < 208 then
                if m < 207 then
                  energyData2_206
                else
                  energyData2_207
              else
                if m < 209 then
                  energyData2_208
                else
                  energyData2_209
            else
              if m < 212 then
                if m < 211 then
                  energyData2_210
                else
                  energyData2_211
              else
                if m < 213 then
                  energyData2_212
                else
                  if m < 214 then
                    energyData2_213
                  else
                    energyData2_214
          else
            if m < 220 then
              if m < 217 then
                if m < 216 then
                  energyData2_215
                else
                  energyData2_216
              else
                if m < 218 then
                  energyData2_217
                else
                  if m < 219 then
                    energyData2_218
                  else
                    energyData2_219
            else
              if m < 222 then
                if m < 221 then
                  energyData2_220
                else
                  energyData2_221
              else
                if m < 223 then
                  energyData2_222
                else
                  if m < 224 then
                    energyData2_223
                  else
                    energyData2_224
    else
      if m < 263 then
        if m < 244 then
          if m < 234 then
            if m < 229 then
              if m < 227 then
                if m < 226 then
                  energyData2_225
                else
                  energyData2_226
              else
                if m < 228 then
                  energyData2_227
                else
                  energyData2_228
            else
              if m < 231 then
                if m < 230 then
                  energyData2_229
                else
                  energyData2_230
              else
                if m < 232 then
                  energyData2_231
                else
                  if m < 233 then
                    energyData2_232
                  else
                    energyData2_233
          else
            if m < 239 then
              if m < 236 then
                if m < 235 then
                  energyData2_234
                else
                  energyData2_235
              else
                if m < 237 then
                  energyData2_236
                else
                  if m < 238 then
                    energyData2_237
                  else
                    energyData2_238
            else
              if m < 241 then
                if m < 240 then
                  energyData2_239
                else
                  energyData2_240
              else
                if m < 242 then
                  energyData2_241
                else
                  if m < 243 then
                    energyData2_242
                  else
                    energyData2_243
        else
          if m < 253 then
            if m < 248 then
              if m < 246 then
                if m < 245 then
                  energyData2_244
                else
                  energyData2_245
              else
                if m < 247 then
                  energyData2_246
                else
                  energyData2_247
            else
              if m < 250 then
                if m < 249 then
                  energyData2_248
                else
                  energyData2_249
              else
                if m < 251 then
                  energyData2_250
                else
                  if m < 252 then
                    energyData2_251
                  else
                    energyData2_252
          else
            if m < 258 then
              if m < 255 then
                if m < 254 then
                  energyData2_253
                else
                  energyData2_254
              else
                if m < 256 then
                  energyData2_255
                else
                  if m < 257 then
                    energyData2_256
                  else
                    energyData2_257
            else
              if m < 260 then
                if m < 259 then
                  energyData2_258
                else
                  energyData2_259
              else
                if m < 261 then
                  energyData2_260
                else
                  if m < 262 then
                    energyData2_261
                  else
                    energyData2_262
      else
        if m < 282 then
          if m < 272 then
            if m < 267 then
              if m < 265 then
                if m < 264 then
                  energyData2_263
                else
                  energyData2_264
              else
                if m < 266 then
                  energyData2_265
                else
                  energyData2_266
            else
              if m < 269 then
                if m < 268 then
                  energyData2_267
                else
                  energyData2_268
              else
                if m < 270 then
                  energyData2_269
                else
                  if m < 271 then
                    energyData2_270
                  else
                    energyData2_271
          else
            if m < 277 then
              if m < 274 then
                if m < 273 then
                  energyData2_272
                else
                  energyData2_273
              else
                if m < 275 then
                  energyData2_274
                else
                  if m < 276 then
                    energyData2_275
                  else
                    energyData2_276
            else
              if m < 279 then
                if m < 278 then
                  energyData2_277
                else
                  energyData2_278
              else
                if m < 280 then
                  energyData2_279
                else
                  if m < 281 then
                    energyData2_280
                  else
                    energyData2_281
        else
          if m < 291 then
            if m < 286 then
              if m < 284 then
                if m < 283 then
                  energyData2_282
                else
                  energyData2_283
              else
                if m < 285 then
                  energyData2_284
                else
                  energyData2_285
            else
              if m < 288 then
                if m < 287 then
                  energyData2_286
                else
                  energyData2_287
              else
                if m < 289 then
                  energyData2_288
                else
                  if m < 290 then
                    energyData2_289
                  else
                    energyData2_290
          else
            if m < 296 then
              if m < 293 then
                if m < 292 then
                  energyData2_291
                else
                  energyData2_292
              else
                if m < 294 then
                  energyData2_293
                else
                  if m < 295 then
                    energyData2_294
                  else
                    energyData2_295
            else
              if m < 298 then
                if m < 297 then
                  energyData2_296
                else
                  energyData2_297
              else
                if m < 299 then
                  energyData2_298
                else
                  if m < 300 then
                    energyData2_299
                  else
                    energyData2_300

end NavierStokes.Nonuniqueness.Determinant
