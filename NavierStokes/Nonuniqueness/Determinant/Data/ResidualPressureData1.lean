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
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored pressure rows of the residual kernel, rows 100 to 199

The packed pressure rows `Shifted.pressFast Shifted.Zero.family m`, `100 ≤ m < 200`, of the 25
stored odd fields (slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored pressure row `100`. -/
def pressData_100 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 100)

/-- Stored pressure row `101`. -/
def pressData_101 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 101)

/-- Stored pressure row `102`. -/
def pressData_102 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 102)

/-- Stored pressure row `103`. -/
def pressData_103 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 103)

/-- Stored pressure row `104`. -/
def pressData_104 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 104)

/-- Stored pressure row `105`. -/
def pressData_105 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 105)

/-- Stored pressure row `106`. -/
def pressData_106 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 106)

/-- Stored pressure row `107`. -/
def pressData_107 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 107)

/-- Stored pressure row `108`. -/
def pressData_108 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 108)

/-- Stored pressure row `109`. -/
def pressData_109 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 109)

/-- Stored pressure row `110`. -/
def pressData_110 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 110)

/-- Stored pressure row `111`. -/
def pressData_111 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 111)

/-- Stored pressure row `112`. -/
def pressData_112 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 112)

/-- Stored pressure row `113`. -/
def pressData_113 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 113)

/-- Stored pressure row `114`. -/
def pressData_114 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 114)

/-- Stored pressure row `115`. -/
def pressData_115 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 115)

/-- Stored pressure row `116`. -/
def pressData_116 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 116)

/-- Stored pressure row `117`. -/
def pressData_117 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 117)

/-- Stored pressure row `118`. -/
def pressData_118 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 118)

/-- Stored pressure row `119`. -/
def pressData_119 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 119)

/-- Stored pressure row `120`. -/
def pressData_120 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 120)

/-- Stored pressure row `121`. -/
def pressData_121 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 121)

/-- Stored pressure row `122`. -/
def pressData_122 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 122)

/-- Stored pressure row `123`. -/
def pressData_123 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 123)

/-- Stored pressure row `124`. -/
def pressData_124 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 124)

/-- Stored pressure row `125`. -/
def pressData_125 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 125)

/-- Stored pressure row `126`. -/
def pressData_126 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 126)

/-- Stored pressure row `127`. -/
def pressData_127 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 127)

/-- Stored pressure row `128`. -/
def pressData_128 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 128)

/-- Stored pressure row `129`. -/
def pressData_129 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 129)

/-- Stored pressure row `130`. -/
def pressData_130 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 130)

/-- Stored pressure row `131`. -/
def pressData_131 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 131)

/-- Stored pressure row `132`. -/
def pressData_132 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 132)

/-- Stored pressure row `133`. -/
def pressData_133 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 133)

/-- Stored pressure row `134`. -/
def pressData_134 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 134)

/-- Stored pressure row `135`. -/
def pressData_135 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 135)

/-- Stored pressure row `136`. -/
def pressData_136 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 136)

/-- Stored pressure row `137`. -/
def pressData_137 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 137)

/-- Stored pressure row `138`. -/
def pressData_138 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 138)

/-- Stored pressure row `139`. -/
def pressData_139 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 139)

/-- Stored pressure row `140`. -/
def pressData_140 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 140)

/-- Stored pressure row `141`. -/
def pressData_141 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 141)

/-- Stored pressure row `142`. -/
def pressData_142 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 142)

/-- Stored pressure row `143`. -/
def pressData_143 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 143)

/-- Stored pressure row `144`. -/
def pressData_144 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 144)

/-- Stored pressure row `145`. -/
def pressData_145 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 145)

/-- Stored pressure row `146`. -/
def pressData_146 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 146)

/-- Stored pressure row `147`. -/
def pressData_147 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 147)

/-- Stored pressure row `148`. -/
def pressData_148 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 148)

/-- Stored pressure row `149`. -/
def pressData_149 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 149)

/-- Stored pressure row `150`. -/
def pressData_150 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 150)

/-- Stored pressure row `151`. -/
def pressData_151 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 151)

/-- Stored pressure row `152`. -/
def pressData_152 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 152)

/-- Stored pressure row `153`. -/
def pressData_153 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 153)

/-- Stored pressure row `154`. -/
def pressData_154 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 154)

/-- Stored pressure row `155`. -/
def pressData_155 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 155)

/-- Stored pressure row `156`. -/
def pressData_156 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 156)

/-- Stored pressure row `157`. -/
def pressData_157 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 157)

/-- Stored pressure row `158`. -/
def pressData_158 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 158)

/-- Stored pressure row `159`. -/
def pressData_159 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 159)

/-- Stored pressure row `160`. -/
def pressData_160 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 160)

/-- Stored pressure row `161`. -/
def pressData_161 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 161)

/-- Stored pressure row `162`. -/
def pressData_162 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 162)

/-- Stored pressure row `163`. -/
def pressData_163 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 163)

/-- Stored pressure row `164`. -/
def pressData_164 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 164)

/-- Stored pressure row `165`. -/
def pressData_165 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 165)

/-- Stored pressure row `166`. -/
def pressData_166 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 166)

/-- Stored pressure row `167`. -/
def pressData_167 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 167)

/-- Stored pressure row `168`. -/
def pressData_168 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 168)

/-- Stored pressure row `169`. -/
def pressData_169 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 169)

/-- Stored pressure row `170`. -/
def pressData_170 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 170)

/-- Stored pressure row `171`. -/
def pressData_171 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 171)

/-- Stored pressure row `172`. -/
def pressData_172 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 172)

/-- Stored pressure row `173`. -/
def pressData_173 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 173)

/-- Stored pressure row `174`. -/
def pressData_174 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 174)

/-- Stored pressure row `175`. -/
def pressData_175 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 175)

/-- Stored pressure row `176`. -/
def pressData_176 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 176)

/-- Stored pressure row `177`. -/
def pressData_177 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 177)

/-- Stored pressure row `178`. -/
def pressData_178 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 178)

/-- Stored pressure row `179`. -/
def pressData_179 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 179)

/-- Stored pressure row `180`. -/
def pressData_180 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 180)

/-- Stored pressure row `181`. -/
def pressData_181 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 181)

/-- Stored pressure row `182`. -/
def pressData_182 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 182)

/-- Stored pressure row `183`. -/
def pressData_183 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 183)

/-- Stored pressure row `184`. -/
def pressData_184 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 184)

/-- Stored pressure row `185`. -/
def pressData_185 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 185)

/-- Stored pressure row `186`. -/
def pressData_186 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 186)

/-- Stored pressure row `187`. -/
def pressData_187 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 187)

/-- Stored pressure row `188`. -/
def pressData_188 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 188)

/-- Stored pressure row `189`. -/
def pressData_189 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 189)

/-- Stored pressure row `190`. -/
def pressData_190 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 190)

/-- Stored pressure row `191`. -/
def pressData_191 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 191)

/-- Stored pressure row `192`. -/
def pressData_192 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 192)

/-- Stored pressure row `193`. -/
def pressData_193 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 193)

/-- Stored pressure row `194`. -/
def pressData_194 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 194)

/-- Stored pressure row `195`. -/
def pressData_195 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 195)

/-- Stored pressure row `196`. -/
def pressData_196 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 196)

/-- Stored pressure row `197`. -/
def pressData_197 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 197)

/-- Stored pressure row `198`. -/
def pressData_198 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 198)

/-- Stored pressure row `199`. -/
def pressData_199 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 199)

end NavierStokes.Nonuniqueness.Determinant
