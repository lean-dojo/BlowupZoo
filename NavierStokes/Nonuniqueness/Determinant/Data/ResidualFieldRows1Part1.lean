/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored data rows of the residual kernel, source 1, rows 101 to 201

The packed data rows `Shifted.dataFast Shifted.Zero.family 1 m`, `101 ≤ m < 202`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `101` of source `1`. -/
def resFieldRow1_101 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 101)

/-- Stored data row `102` of source `1`. -/
def resFieldRow1_102 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 102)

/-- Stored data row `103` of source `1`. -/
def resFieldRow1_103 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 103)

/-- Stored data row `104` of source `1`. -/
def resFieldRow1_104 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 104)

/-- Stored data row `105` of source `1`. -/
def resFieldRow1_105 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 105)

/-- Stored data row `106` of source `1`. -/
def resFieldRow1_106 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 106)

/-- Stored data row `107` of source `1`. -/
def resFieldRow1_107 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 107)

/-- Stored data row `108` of source `1`. -/
def resFieldRow1_108 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 108)

/-- Stored data row `109` of source `1`. -/
def resFieldRow1_109 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 109)

/-- Stored data row `110` of source `1`. -/
def resFieldRow1_110 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 110)

/-- Stored data row `111` of source `1`. -/
def resFieldRow1_111 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 111)

/-- Stored data row `112` of source `1`. -/
def resFieldRow1_112 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 112)

/-- Stored data row `113` of source `1`. -/
def resFieldRow1_113 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 113)

/-- Stored data row `114` of source `1`. -/
def resFieldRow1_114 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 114)

/-- Stored data row `115` of source `1`. -/
def resFieldRow1_115 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 115)

/-- Stored data row `116` of source `1`. -/
def resFieldRow1_116 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 116)

/-- Stored data row `117` of source `1`. -/
def resFieldRow1_117 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 117)

/-- Stored data row `118` of source `1`. -/
def resFieldRow1_118 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 118)

/-- Stored data row `119` of source `1`. -/
def resFieldRow1_119 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 119)

/-- Stored data row `120` of source `1`. -/
def resFieldRow1_120 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 120)

/-- Stored data row `121` of source `1`. -/
def resFieldRow1_121 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 121)

/-- Stored data row `122` of source `1`. -/
def resFieldRow1_122 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 122)

/-- Stored data row `123` of source `1`. -/
def resFieldRow1_123 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 123)

/-- Stored data row `124` of source `1`. -/
def resFieldRow1_124 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 124)

/-- Stored data row `125` of source `1`. -/
def resFieldRow1_125 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 125)

/-- Stored data row `126` of source `1`. -/
def resFieldRow1_126 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 126)

/-- Stored data row `127` of source `1`. -/
def resFieldRow1_127 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 127)

/-- Stored data row `128` of source `1`. -/
def resFieldRow1_128 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 128)

/-- Stored data row `129` of source `1`. -/
def resFieldRow1_129 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 129)

/-- Stored data row `130` of source `1`. -/
def resFieldRow1_130 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 130)

/-- Stored data row `131` of source `1`. -/
def resFieldRow1_131 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 131)

/-- Stored data row `132` of source `1`. -/
def resFieldRow1_132 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 132)

/-- Stored data row `133` of source `1`. -/
def resFieldRow1_133 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 133)

/-- Stored data row `134` of source `1`. -/
def resFieldRow1_134 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 134)

/-- Stored data row `135` of source `1`. -/
def resFieldRow1_135 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 135)

/-- Stored data row `136` of source `1`. -/
def resFieldRow1_136 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 136)

/-- Stored data row `137` of source `1`. -/
def resFieldRow1_137 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 137)

/-- Stored data row `138` of source `1`. -/
def resFieldRow1_138 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 138)

/-- Stored data row `139` of source `1`. -/
def resFieldRow1_139 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 139)

/-- Stored data row `140` of source `1`. -/
def resFieldRow1_140 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 140)

/-- Stored data row `141` of source `1`. -/
def resFieldRow1_141 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 141)

/-- Stored data row `142` of source `1`. -/
def resFieldRow1_142 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 142)

/-- Stored data row `143` of source `1`. -/
def resFieldRow1_143 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 143)

/-- Stored data row `144` of source `1`. -/
def resFieldRow1_144 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 144)

/-- Stored data row `145` of source `1`. -/
def resFieldRow1_145 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 145)

/-- Stored data row `146` of source `1`. -/
def resFieldRow1_146 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 146)

/-- Stored data row `147` of source `1`. -/
def resFieldRow1_147 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 147)

/-- Stored data row `148` of source `1`. -/
def resFieldRow1_148 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 148)

/-- Stored data row `149` of source `1`. -/
def resFieldRow1_149 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 149)

/-- Stored data row `150` of source `1`. -/
def resFieldRow1_150 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 150)

/-- Stored data row `151` of source `1`. -/
def resFieldRow1_151 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 151)

/-- Stored data row `152` of source `1`. -/
def resFieldRow1_152 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 152)

/-- Stored data row `153` of source `1`. -/
def resFieldRow1_153 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 153)

/-- Stored data row `154` of source `1`. -/
def resFieldRow1_154 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 154)

/-- Stored data row `155` of source `1`. -/
def resFieldRow1_155 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 155)

/-- Stored data row `156` of source `1`. -/
def resFieldRow1_156 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 156)

/-- Stored data row `157` of source `1`. -/
def resFieldRow1_157 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 157)

/-- Stored data row `158` of source `1`. -/
def resFieldRow1_158 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 158)

/-- Stored data row `159` of source `1`. -/
def resFieldRow1_159 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 159)

/-- Stored data row `160` of source `1`. -/
def resFieldRow1_160 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 160)

/-- Stored data row `161` of source `1`. -/
def resFieldRow1_161 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 161)

/-- Stored data row `162` of source `1`. -/
def resFieldRow1_162 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 162)

/-- Stored data row `163` of source `1`. -/
def resFieldRow1_163 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 163)

/-- Stored data row `164` of source `1`. -/
def resFieldRow1_164 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 164)

/-- Stored data row `165` of source `1`. -/
def resFieldRow1_165 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 165)

/-- Stored data row `166` of source `1`. -/
def resFieldRow1_166 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 166)

/-- Stored data row `167` of source `1`. -/
def resFieldRow1_167 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 167)

/-- Stored data row `168` of source `1`. -/
def resFieldRow1_168 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 168)

/-- Stored data row `169` of source `1`. -/
def resFieldRow1_169 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 169)

/-- Stored data row `170` of source `1`. -/
def resFieldRow1_170 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 170)

/-- Stored data row `171` of source `1`. -/
def resFieldRow1_171 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 171)

/-- Stored data row `172` of source `1`. -/
def resFieldRow1_172 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 172)

/-- Stored data row `173` of source `1`. -/
def resFieldRow1_173 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 173)

/-- Stored data row `174` of source `1`. -/
def resFieldRow1_174 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 174)

/-- Stored data row `175` of source `1`. -/
def resFieldRow1_175 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 175)

/-- Stored data row `176` of source `1`. -/
def resFieldRow1_176 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 176)

/-- Stored data row `177` of source `1`. -/
def resFieldRow1_177 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 177)

/-- Stored data row `178` of source `1`. -/
def resFieldRow1_178 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 178)

/-- Stored data row `179` of source `1`. -/
def resFieldRow1_179 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 179)

/-- Stored data row `180` of source `1`. -/
def resFieldRow1_180 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 180)

/-- Stored data row `181` of source `1`. -/
def resFieldRow1_181 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 181)

/-- Stored data row `182` of source `1`. -/
def resFieldRow1_182 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 182)

/-- Stored data row `183` of source `1`. -/
def resFieldRow1_183 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 183)

/-- Stored data row `184` of source `1`. -/
def resFieldRow1_184 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 184)

/-- Stored data row `185` of source `1`. -/
def resFieldRow1_185 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 185)

/-- Stored data row `186` of source `1`. -/
def resFieldRow1_186 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 186)

/-- Stored data row `187` of source `1`. -/
def resFieldRow1_187 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 187)

/-- Stored data row `188` of source `1`. -/
def resFieldRow1_188 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 188)

/-- Stored data row `189` of source `1`. -/
def resFieldRow1_189 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 189)

/-- Stored data row `190` of source `1`. -/
def resFieldRow1_190 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 190)

/-- Stored data row `191` of source `1`. -/
def resFieldRow1_191 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 191)

/-- Stored data row `192` of source `1`. -/
def resFieldRow1_192 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 192)

/-- Stored data row `193` of source `1`. -/
def resFieldRow1_193 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 193)

/-- Stored data row `194` of source `1`. -/
def resFieldRow1_194 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 194)

/-- Stored data row `195` of source `1`. -/
def resFieldRow1_195 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 195)

/-- Stored data row `196` of source `1`. -/
def resFieldRow1_196 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 196)

/-- Stored data row `197` of source `1`. -/
def resFieldRow1_197 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 197)

/-- Stored data row `198` of source `1`. -/
def resFieldRow1_198 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 198)

/-- Stored data row `199` of source `1`. -/
def resFieldRow1_199 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 199)

/-- Stored data row `200` of source `1`. -/
def resFieldRow1_200 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 200)

/-- Stored data row `201` of source `1`. -/
def resFieldRow1_201 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 201)

end NavierStokes.Nonuniqueness.Determinant
