/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData1Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData1Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyData1Part2

/-!
# Stored data rows of the energy kernel, source 1

The lookup `energyData1At` of the 302 packed rows `Shifted.dataFast Shifted.Zero.family 1 m`,
`m < 302`, of the source `1` (`Data.EnergyData1Part*`) by a balanced tree of comparisons.
`Certificates.EnergyData1Part*` compare them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored data row `m` of source `1`. -/
def energyData1At (m : ℕ) : ℕ :=
  if m < 151 then
    if m < 75 then
      if m < 37 then
        if m < 18 then
          if m < 9 then
            if m < 4 then
              if m < 2 then
                if m < 1 then
                  energyData1_0
                else
                  energyData1_1
              else
                if m < 3 then
                  energyData1_2
                else
                  energyData1_3
            else
              if m < 6 then
                if m < 5 then
                  energyData1_4
                else
                  energyData1_5
              else
                if m < 7 then
                  energyData1_6
                else
                  if m < 8 then
                    energyData1_7
                  else
                    energyData1_8
          else
            if m < 13 then
              if m < 11 then
                if m < 10 then
                  energyData1_9
                else
                  energyData1_10
              else
                if m < 12 then
                  energyData1_11
                else
                  energyData1_12
            else
              if m < 15 then
                if m < 14 then
                  energyData1_13
                else
                  energyData1_14
              else
                if m < 16 then
                  energyData1_15
                else
                  if m < 17 then
                    energyData1_16
                  else
                    energyData1_17
        else
          if m < 27 then
            if m < 22 then
              if m < 20 then
                if m < 19 then
                  energyData1_18
                else
                  energyData1_19
              else
                if m < 21 then
                  energyData1_20
                else
                  energyData1_21
            else
              if m < 24 then
                if m < 23 then
                  energyData1_22
                else
                  energyData1_23
              else
                if m < 25 then
                  energyData1_24
                else
                  if m < 26 then
                    energyData1_25
                  else
                    energyData1_26
          else
            if m < 32 then
              if m < 29 then
                if m < 28 then
                  energyData1_27
                else
                  energyData1_28
              else
                if m < 30 then
                  energyData1_29
                else
                  if m < 31 then
                    energyData1_30
                  else
                    energyData1_31
            else
              if m < 34 then
                if m < 33 then
                  energyData1_32
                else
                  energyData1_33
              else
                if m < 35 then
                  energyData1_34
                else
                  if m < 36 then
                    energyData1_35
                  else
                    energyData1_36
      else
        if m < 56 then
          if m < 46 then
            if m < 41 then
              if m < 39 then
                if m < 38 then
                  energyData1_37
                else
                  energyData1_38
              else
                if m < 40 then
                  energyData1_39
                else
                  energyData1_40
            else
              if m < 43 then
                if m < 42 then
                  energyData1_41
                else
                  energyData1_42
              else
                if m < 44 then
                  energyData1_43
                else
                  if m < 45 then
                    energyData1_44
                  else
                    energyData1_45
          else
            if m < 51 then
              if m < 48 then
                if m < 47 then
                  energyData1_46
                else
                  energyData1_47
              else
                if m < 49 then
                  energyData1_48
                else
                  if m < 50 then
                    energyData1_49
                  else
                    energyData1_50
            else
              if m < 53 then
                if m < 52 then
                  energyData1_51
                else
                  energyData1_52
              else
                if m < 54 then
                  energyData1_53
                else
                  if m < 55 then
                    energyData1_54
                  else
                    energyData1_55
        else
          if m < 65 then
            if m < 60 then
              if m < 58 then
                if m < 57 then
                  energyData1_56
                else
                  energyData1_57
              else
                if m < 59 then
                  energyData1_58
                else
                  energyData1_59
            else
              if m < 62 then
                if m < 61 then
                  energyData1_60
                else
                  energyData1_61
              else
                if m < 63 then
                  energyData1_62
                else
                  if m < 64 then
                    energyData1_63
                  else
                    energyData1_64
          else
            if m < 70 then
              if m < 67 then
                if m < 66 then
                  energyData1_65
                else
                  energyData1_66
              else
                if m < 68 then
                  energyData1_67
                else
                  if m < 69 then
                    energyData1_68
                  else
                    energyData1_69
            else
              if m < 72 then
                if m < 71 then
                  energyData1_70
                else
                  energyData1_71
              else
                if m < 73 then
                  energyData1_72
                else
                  if m < 74 then
                    energyData1_73
                  else
                    energyData1_74
    else
      if m < 113 then
        if m < 94 then
          if m < 84 then
            if m < 79 then
              if m < 77 then
                if m < 76 then
                  energyData1_75
                else
                  energyData1_76
              else
                if m < 78 then
                  energyData1_77
                else
                  energyData1_78
            else
              if m < 81 then
                if m < 80 then
                  energyData1_79
                else
                  energyData1_80
              else
                if m < 82 then
                  energyData1_81
                else
                  if m < 83 then
                    energyData1_82
                  else
                    energyData1_83
          else
            if m < 89 then
              if m < 86 then
                if m < 85 then
                  energyData1_84
                else
                  energyData1_85
              else
                if m < 87 then
                  energyData1_86
                else
                  if m < 88 then
                    energyData1_87
                  else
                    energyData1_88
            else
              if m < 91 then
                if m < 90 then
                  energyData1_89
                else
                  energyData1_90
              else
                if m < 92 then
                  energyData1_91
                else
                  if m < 93 then
                    energyData1_92
                  else
                    energyData1_93
        else
          if m < 103 then
            if m < 98 then
              if m < 96 then
                if m < 95 then
                  energyData1_94
                else
                  energyData1_95
              else
                if m < 97 then
                  energyData1_96
                else
                  energyData1_97
            else
              if m < 100 then
                if m < 99 then
                  energyData1_98
                else
                  energyData1_99
              else
                if m < 101 then
                  energyData1_100
                else
                  if m < 102 then
                    energyData1_101
                  else
                    energyData1_102
          else
            if m < 108 then
              if m < 105 then
                if m < 104 then
                  energyData1_103
                else
                  energyData1_104
              else
                if m < 106 then
                  energyData1_105
                else
                  if m < 107 then
                    energyData1_106
                  else
                    energyData1_107
            else
              if m < 110 then
                if m < 109 then
                  energyData1_108
                else
                  energyData1_109
              else
                if m < 111 then
                  energyData1_110
                else
                  if m < 112 then
                    energyData1_111
                  else
                    energyData1_112
      else
        if m < 132 then
          if m < 122 then
            if m < 117 then
              if m < 115 then
                if m < 114 then
                  energyData1_113
                else
                  energyData1_114
              else
                if m < 116 then
                  energyData1_115
                else
                  energyData1_116
            else
              if m < 119 then
                if m < 118 then
                  energyData1_117
                else
                  energyData1_118
              else
                if m < 120 then
                  energyData1_119
                else
                  if m < 121 then
                    energyData1_120
                  else
                    energyData1_121
          else
            if m < 127 then
              if m < 124 then
                if m < 123 then
                  energyData1_122
                else
                  energyData1_123
              else
                if m < 125 then
                  energyData1_124
                else
                  if m < 126 then
                    energyData1_125
                  else
                    energyData1_126
            else
              if m < 129 then
                if m < 128 then
                  energyData1_127
                else
                  energyData1_128
              else
                if m < 130 then
                  energyData1_129
                else
                  if m < 131 then
                    energyData1_130
                  else
                    energyData1_131
        else
          if m < 141 then
            if m < 136 then
              if m < 134 then
                if m < 133 then
                  energyData1_132
                else
                  energyData1_133
              else
                if m < 135 then
                  energyData1_134
                else
                  energyData1_135
            else
              if m < 138 then
                if m < 137 then
                  energyData1_136
                else
                  energyData1_137
              else
                if m < 139 then
                  energyData1_138
                else
                  if m < 140 then
                    energyData1_139
                  else
                    energyData1_140
          else
            if m < 146 then
              if m < 143 then
                if m < 142 then
                  energyData1_141
                else
                  energyData1_142
              else
                if m < 144 then
                  energyData1_143
                else
                  if m < 145 then
                    energyData1_144
                  else
                    energyData1_145
            else
              if m < 148 then
                if m < 147 then
                  energyData1_146
                else
                  energyData1_147
              else
                if m < 149 then
                  energyData1_148
                else
                  if m < 150 then
                    energyData1_149
                  else
                    energyData1_150
  else
    if m < 226 then
      if m < 188 then
        if m < 169 then
          if m < 160 then
            if m < 155 then
              if m < 153 then
                if m < 152 then
                  energyData1_151
                else
                  energyData1_152
              else
                if m < 154 then
                  energyData1_153
                else
                  energyData1_154
            else
              if m < 157 then
                if m < 156 then
                  energyData1_155
                else
                  energyData1_156
              else
                if m < 158 then
                  energyData1_157
                else
                  if m < 159 then
                    energyData1_158
                  else
                    energyData1_159
          else
            if m < 164 then
              if m < 162 then
                if m < 161 then
                  energyData1_160
                else
                  energyData1_161
              else
                if m < 163 then
                  energyData1_162
                else
                  energyData1_163
            else
              if m < 166 then
                if m < 165 then
                  energyData1_164
                else
                  energyData1_165
              else
                if m < 167 then
                  energyData1_166
                else
                  if m < 168 then
                    energyData1_167
                  else
                    energyData1_168
        else
          if m < 178 then
            if m < 173 then
              if m < 171 then
                if m < 170 then
                  energyData1_169
                else
                  energyData1_170
              else
                if m < 172 then
                  energyData1_171
                else
                  energyData1_172
            else
              if m < 175 then
                if m < 174 then
                  energyData1_173
                else
                  energyData1_174
              else
                if m < 176 then
                  energyData1_175
                else
                  if m < 177 then
                    energyData1_176
                  else
                    energyData1_177
          else
            if m < 183 then
              if m < 180 then
                if m < 179 then
                  energyData1_178
                else
                  energyData1_179
              else
                if m < 181 then
                  energyData1_180
                else
                  if m < 182 then
                    energyData1_181
                  else
                    energyData1_182
            else
              if m < 185 then
                if m < 184 then
                  energyData1_183
                else
                  energyData1_184
              else
                if m < 186 then
                  energyData1_185
                else
                  if m < 187 then
                    energyData1_186
                  else
                    energyData1_187
      else
        if m < 207 then
          if m < 197 then
            if m < 192 then
              if m < 190 then
                if m < 189 then
                  energyData1_188
                else
                  energyData1_189
              else
                if m < 191 then
                  energyData1_190
                else
                  energyData1_191
            else
              if m < 194 then
                if m < 193 then
                  energyData1_192
                else
                  energyData1_193
              else
                if m < 195 then
                  energyData1_194
                else
                  if m < 196 then
                    energyData1_195
                  else
                    energyData1_196
          else
            if m < 202 then
              if m < 199 then
                if m < 198 then
                  energyData1_197
                else
                  energyData1_198
              else
                if m < 200 then
                  energyData1_199
                else
                  if m < 201 then
                    energyData1_200
                  else
                    energyData1_201
            else
              if m < 204 then
                if m < 203 then
                  energyData1_202
                else
                  energyData1_203
              else
                if m < 205 then
                  energyData1_204
                else
                  if m < 206 then
                    energyData1_205
                  else
                    energyData1_206
        else
          if m < 216 then
            if m < 211 then
              if m < 209 then
                if m < 208 then
                  energyData1_207
                else
                  energyData1_208
              else
                if m < 210 then
                  energyData1_209
                else
                  energyData1_210
            else
              if m < 213 then
                if m < 212 then
                  energyData1_211
                else
                  energyData1_212
              else
                if m < 214 then
                  energyData1_213
                else
                  if m < 215 then
                    energyData1_214
                  else
                    energyData1_215
          else
            if m < 221 then
              if m < 218 then
                if m < 217 then
                  energyData1_216
                else
                  energyData1_217
              else
                if m < 219 then
                  energyData1_218
                else
                  if m < 220 then
                    energyData1_219
                  else
                    energyData1_220
            else
              if m < 223 then
                if m < 222 then
                  energyData1_221
                else
                  energyData1_222
              else
                if m < 224 then
                  energyData1_223
                else
                  if m < 225 then
                    energyData1_224
                  else
                    energyData1_225
    else
      if m < 264 then
        if m < 245 then
          if m < 235 then
            if m < 230 then
              if m < 228 then
                if m < 227 then
                  energyData1_226
                else
                  energyData1_227
              else
                if m < 229 then
                  energyData1_228
                else
                  energyData1_229
            else
              if m < 232 then
                if m < 231 then
                  energyData1_230
                else
                  energyData1_231
              else
                if m < 233 then
                  energyData1_232
                else
                  if m < 234 then
                    energyData1_233
                  else
                    energyData1_234
          else
            if m < 240 then
              if m < 237 then
                if m < 236 then
                  energyData1_235
                else
                  energyData1_236
              else
                if m < 238 then
                  energyData1_237
                else
                  if m < 239 then
                    energyData1_238
                  else
                    energyData1_239
            else
              if m < 242 then
                if m < 241 then
                  energyData1_240
                else
                  energyData1_241
              else
                if m < 243 then
                  energyData1_242
                else
                  if m < 244 then
                    energyData1_243
                  else
                    energyData1_244
        else
          if m < 254 then
            if m < 249 then
              if m < 247 then
                if m < 246 then
                  energyData1_245
                else
                  energyData1_246
              else
                if m < 248 then
                  energyData1_247
                else
                  energyData1_248
            else
              if m < 251 then
                if m < 250 then
                  energyData1_249
                else
                  energyData1_250
              else
                if m < 252 then
                  energyData1_251
                else
                  if m < 253 then
                    energyData1_252
                  else
                    energyData1_253
          else
            if m < 259 then
              if m < 256 then
                if m < 255 then
                  energyData1_254
                else
                  energyData1_255
              else
                if m < 257 then
                  energyData1_256
                else
                  if m < 258 then
                    energyData1_257
                  else
                    energyData1_258
            else
              if m < 261 then
                if m < 260 then
                  energyData1_259
                else
                  energyData1_260
              else
                if m < 262 then
                  energyData1_261
                else
                  if m < 263 then
                    energyData1_262
                  else
                    energyData1_263
      else
        if m < 283 then
          if m < 273 then
            if m < 268 then
              if m < 266 then
                if m < 265 then
                  energyData1_264
                else
                  energyData1_265
              else
                if m < 267 then
                  energyData1_266
                else
                  energyData1_267
            else
              if m < 270 then
                if m < 269 then
                  energyData1_268
                else
                  energyData1_269
              else
                if m < 271 then
                  energyData1_270
                else
                  if m < 272 then
                    energyData1_271
                  else
                    energyData1_272
          else
            if m < 278 then
              if m < 275 then
                if m < 274 then
                  energyData1_273
                else
                  energyData1_274
              else
                if m < 276 then
                  energyData1_275
                else
                  if m < 277 then
                    energyData1_276
                  else
                    energyData1_277
            else
              if m < 280 then
                if m < 279 then
                  energyData1_278
                else
                  energyData1_279
              else
                if m < 281 then
                  energyData1_280
                else
                  if m < 282 then
                    energyData1_281
                  else
                    energyData1_282
        else
          if m < 292 then
            if m < 287 then
              if m < 285 then
                if m < 284 then
                  energyData1_283
                else
                  energyData1_284
              else
                if m < 286 then
                  energyData1_285
                else
                  energyData1_286
            else
              if m < 289 then
                if m < 288 then
                  energyData1_287
                else
                  energyData1_288
              else
                if m < 290 then
                  energyData1_289
                else
                  if m < 291 then
                    energyData1_290
                  else
                    energyData1_291
          else
            if m < 297 then
              if m < 294 then
                if m < 293 then
                  energyData1_292
                else
                  energyData1_293
              else
                if m < 295 then
                  energyData1_294
                else
                  if m < 296 then
                    energyData1_295
                  else
                    energyData1_296
            else
              if m < 299 then
                if m < 298 then
                  energyData1_297
                else
                  energyData1_298
              else
                if m < 300 then
                  energyData1_299
                else
                  if m < 301 then
                    energyData1_300
                  else
                    energyData1_301

end NavierStokes.Nonuniqueness.Determinant
