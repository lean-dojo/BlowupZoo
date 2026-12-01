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
# Stored data rows of the residual kernel, source 2, rows 101 to 200

The packed data rows `Shifted.dataFast Shifted.Zero.family 2 m`, `101 ≤ m < 201`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data
rows in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `101` of source `2`. -/
def resFieldRow2_101 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 101)

/-- Stored data row `102` of source `2`. -/
def resFieldRow2_102 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 102)

/-- Stored data row `103` of source `2`. -/
def resFieldRow2_103 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 103)

/-- Stored data row `104` of source `2`. -/
def resFieldRow2_104 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 104)

/-- Stored data row `105` of source `2`. -/
def resFieldRow2_105 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 105)

/-- Stored data row `106` of source `2`. -/
def resFieldRow2_106 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 106)

/-- Stored data row `107` of source `2`. -/
def resFieldRow2_107 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 107)

/-- Stored data row `108` of source `2`. -/
def resFieldRow2_108 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 108)

/-- Stored data row `109` of source `2`. -/
def resFieldRow2_109 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 109)

/-- Stored data row `110` of source `2`. -/
def resFieldRow2_110 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 110)

/-- Stored data row `111` of source `2`. -/
def resFieldRow2_111 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 111)

/-- Stored data row `112` of source `2`. -/
def resFieldRow2_112 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 112)

/-- Stored data row `113` of source `2`. -/
def resFieldRow2_113 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 113)

/-- Stored data row `114` of source `2`. -/
def resFieldRow2_114 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 114)

/-- Stored data row `115` of source `2`. -/
def resFieldRow2_115 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 115)

/-- Stored data row `116` of source `2`. -/
def resFieldRow2_116 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 116)

/-- Stored data row `117` of source `2`. -/
def resFieldRow2_117 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 117)

/-- Stored data row `118` of source `2`. -/
def resFieldRow2_118 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 118)

/-- Stored data row `119` of source `2`. -/
def resFieldRow2_119 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 119)

/-- Stored data row `120` of source `2`. -/
def resFieldRow2_120 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 120)

/-- Stored data row `121` of source `2`. -/
def resFieldRow2_121 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 121)

/-- Stored data row `122` of source `2`. -/
def resFieldRow2_122 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 122)

/-- Stored data row `123` of source `2`. -/
def resFieldRow2_123 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 123)

/-- Stored data row `124` of source `2`. -/
def resFieldRow2_124 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 124)

/-- Stored data row `125` of source `2`. -/
def resFieldRow2_125 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 125)

/-- Stored data row `126` of source `2`. -/
def resFieldRow2_126 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 126)

/-- Stored data row `127` of source `2`. -/
def resFieldRow2_127 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 127)

/-- Stored data row `128` of source `2`. -/
def resFieldRow2_128 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 128)

/-- Stored data row `129` of source `2`. -/
def resFieldRow2_129 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 129)

/-- Stored data row `130` of source `2`. -/
def resFieldRow2_130 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 130)

/-- Stored data row `131` of source `2`. -/
def resFieldRow2_131 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 131)

/-- Stored data row `132` of source `2`. -/
def resFieldRow2_132 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 132)

/-- Stored data row `133` of source `2`. -/
def resFieldRow2_133 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 133)

/-- Stored data row `134` of source `2`. -/
def resFieldRow2_134 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 134)

/-- Stored data row `135` of source `2`. -/
def resFieldRow2_135 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 135)

/-- Stored data row `136` of source `2`. -/
def resFieldRow2_136 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 136)

/-- Stored data row `137` of source `2`. -/
def resFieldRow2_137 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 137)

/-- Stored data row `138` of source `2`. -/
def resFieldRow2_138 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 138)

/-- Stored data row `139` of source `2`. -/
def resFieldRow2_139 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 139)

/-- Stored data row `140` of source `2`. -/
def resFieldRow2_140 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 140)

/-- Stored data row `141` of source `2`. -/
def resFieldRow2_141 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 141)

/-- Stored data row `142` of source `2`. -/
def resFieldRow2_142 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 142)

/-- Stored data row `143` of source `2`. -/
def resFieldRow2_143 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 143)

/-- Stored data row `144` of source `2`. -/
def resFieldRow2_144 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 144)

/-- Stored data row `145` of source `2`. -/
def resFieldRow2_145 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 145)

/-- Stored data row `146` of source `2`. -/
def resFieldRow2_146 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 146)

/-- Stored data row `147` of source `2`. -/
def resFieldRow2_147 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 147)

/-- Stored data row `148` of source `2`. -/
def resFieldRow2_148 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 148)

/-- Stored data row `149` of source `2`. -/
def resFieldRow2_149 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 149)

/-- Stored data row `150` of source `2`. -/
def resFieldRow2_150 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 150)

/-- Stored data row `151` of source `2`. -/
def resFieldRow2_151 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 151)

/-- Stored data row `152` of source `2`. -/
def resFieldRow2_152 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 152)

/-- Stored data row `153` of source `2`. -/
def resFieldRow2_153 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 153)

/-- Stored data row `154` of source `2`. -/
def resFieldRow2_154 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 154)

/-- Stored data row `155` of source `2`. -/
def resFieldRow2_155 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 155)

/-- Stored data row `156` of source `2`. -/
def resFieldRow2_156 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 156)

/-- Stored data row `157` of source `2`. -/
def resFieldRow2_157 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 157)

/-- Stored data row `158` of source `2`. -/
def resFieldRow2_158 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 158)

/-- Stored data row `159` of source `2`. -/
def resFieldRow2_159 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 159)

/-- Stored data row `160` of source `2`. -/
def resFieldRow2_160 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 160)

/-- Stored data row `161` of source `2`. -/
def resFieldRow2_161 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 161)

/-- Stored data row `162` of source `2`. -/
def resFieldRow2_162 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 162)

/-- Stored data row `163` of source `2`. -/
def resFieldRow2_163 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 163)

/-- Stored data row `164` of source `2`. -/
def resFieldRow2_164 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 164)

/-- Stored data row `165` of source `2`. -/
def resFieldRow2_165 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 165)

/-- Stored data row `166` of source `2`. -/
def resFieldRow2_166 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 166)

/-- Stored data row `167` of source `2`. -/
def resFieldRow2_167 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 167)

/-- Stored data row `168` of source `2`. -/
def resFieldRow2_168 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 168)

/-- Stored data row `169` of source `2`. -/
def resFieldRow2_169 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 169)

/-- Stored data row `170` of source `2`. -/
def resFieldRow2_170 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 170)

/-- Stored data row `171` of source `2`. -/
def resFieldRow2_171 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 171)

/-- Stored data row `172` of source `2`. -/
def resFieldRow2_172 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 172)

/-- Stored data row `173` of source `2`. -/
def resFieldRow2_173 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 173)

/-- Stored data row `174` of source `2`. -/
def resFieldRow2_174 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 174)

/-- Stored data row `175` of source `2`. -/
def resFieldRow2_175 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 175)

/-- Stored data row `176` of source `2`. -/
def resFieldRow2_176 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 176)

/-- Stored data row `177` of source `2`. -/
def resFieldRow2_177 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 177)

/-- Stored data row `178` of source `2`. -/
def resFieldRow2_178 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 178)

/-- Stored data row `179` of source `2`. -/
def resFieldRow2_179 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 179)

/-- Stored data row `180` of source `2`. -/
def resFieldRow2_180 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 180)

/-- Stored data row `181` of source `2`. -/
def resFieldRow2_181 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 181)

/-- Stored data row `182` of source `2`. -/
def resFieldRow2_182 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 182)

/-- Stored data row `183` of source `2`. -/
def resFieldRow2_183 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 183)

/-- Stored data row `184` of source `2`. -/
def resFieldRow2_184 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 184)

/-- Stored data row `185` of source `2`. -/
def resFieldRow2_185 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 185)

/-- Stored data row `186` of source `2`. -/
def resFieldRow2_186 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 186)

/-- Stored data row `187` of source `2`. -/
def resFieldRow2_187 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 187)

/-- Stored data row `188` of source `2`. -/
def resFieldRow2_188 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 188)

/-- Stored data row `189` of source `2`. -/
def resFieldRow2_189 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 189)

/-- Stored data row `190` of source `2`. -/
def resFieldRow2_190 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 190)

/-- Stored data row `191` of source `2`. -/
def resFieldRow2_191 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 191)

/-- Stored data row `192` of source `2`. -/
def resFieldRow2_192 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 192)

/-- Stored data row `193` of source `2`. -/
def resFieldRow2_193 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 193)

/-- Stored data row `194` of source `2`. -/
def resFieldRow2_194 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 194)

/-- Stored data row `195` of source `2`. -/
def resFieldRow2_195 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 195)

/-- Stored data row `196` of source `2`. -/
def resFieldRow2_196 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 196)

/-- Stored data row `197` of source `2`. -/
def resFieldRow2_197 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 197)

/-- Stored data row `198` of source `2`. -/
def resFieldRow2_198 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 198)

/-- Stored data row `199` of source `2`. -/
def resFieldRow2_199 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 199)

/-- Stored data row `200` of source `2`. -/
def resFieldRow2_200 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 200)

end NavierStokes.Nonuniqueness.Determinant
