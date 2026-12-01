/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData2
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows0Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows1Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldRows2Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPressureData2 -- shake: keep
import CAS.Numerics.PackedListComb -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# The data rows of the residual kernel as lists

The stored data rows of the four sources (the energy data rows of the radial, stencil and swirl
c-forms and the pressure rows), each list from the last row, and their sums computed during
elaboration. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The data rows of source `0` (the radial c-forms) from the last. -/
def resData0 : List ℕ :=
  [resFieldRow0_300, resFieldRow0_299, resFieldRow0_298, resFieldRow0_297, resFieldRow0_296,
    resFieldRow0_295, resFieldRow0_294, resFieldRow0_293, resFieldRow0_292, resFieldRow0_291,
    resFieldRow0_290, resFieldRow0_289, resFieldRow0_288, resFieldRow0_287, resFieldRow0_286,
    resFieldRow0_285, resFieldRow0_284, resFieldRow0_283, resFieldRow0_282, resFieldRow0_281,
    resFieldRow0_280, resFieldRow0_279, resFieldRow0_278, resFieldRow0_277, resFieldRow0_276,
    resFieldRow0_275, resFieldRow0_274, resFieldRow0_273, resFieldRow0_272, resFieldRow0_271,
    resFieldRow0_270, resFieldRow0_269, resFieldRow0_268, resFieldRow0_267, resFieldRow0_266,
    resFieldRow0_265, resFieldRow0_264, resFieldRow0_263, resFieldRow0_262, resFieldRow0_261,
    resFieldRow0_260, resFieldRow0_259, resFieldRow0_258, resFieldRow0_257, resFieldRow0_256,
    resFieldRow0_255, resFieldRow0_254, resFieldRow0_253, resFieldRow0_252, resFieldRow0_251,
    resFieldRow0_250, resFieldRow0_249, resFieldRow0_248, resFieldRow0_247, resFieldRow0_246,
    resFieldRow0_245, resFieldRow0_244, resFieldRow0_243, resFieldRow0_242, resFieldRow0_241,
    resFieldRow0_240, resFieldRow0_239, resFieldRow0_238, resFieldRow0_237, resFieldRow0_236,
    resFieldRow0_235, resFieldRow0_234, resFieldRow0_233, resFieldRow0_232, resFieldRow0_231,
    resFieldRow0_230, resFieldRow0_229, resFieldRow0_228, resFieldRow0_227, resFieldRow0_226,
    resFieldRow0_225, resFieldRow0_224, resFieldRow0_223, resFieldRow0_222, resFieldRow0_221,
    resFieldRow0_220, resFieldRow0_219, resFieldRow0_218, resFieldRow0_217, resFieldRow0_216,
    resFieldRow0_215, resFieldRow0_214, resFieldRow0_213, resFieldRow0_212, resFieldRow0_211,
    resFieldRow0_210, resFieldRow0_209, resFieldRow0_208, resFieldRow0_207, resFieldRow0_206,
    resFieldRow0_205, resFieldRow0_204, resFieldRow0_203, resFieldRow0_202, resFieldRow0_201,
    resFieldRow0_200, resFieldRow0_199, resFieldRow0_198, resFieldRow0_197, resFieldRow0_196,
    resFieldRow0_195, resFieldRow0_194, resFieldRow0_193, resFieldRow0_192, resFieldRow0_191,
    resFieldRow0_190, resFieldRow0_189, resFieldRow0_188, resFieldRow0_187, resFieldRow0_186,
    resFieldRow0_185, resFieldRow0_184, resFieldRow0_183, resFieldRow0_182, resFieldRow0_181,
    resFieldRow0_180, resFieldRow0_179, resFieldRow0_178, resFieldRow0_177, resFieldRow0_176,
    resFieldRow0_175, resFieldRow0_174, resFieldRow0_173, resFieldRow0_172, resFieldRow0_171,
    resFieldRow0_170, resFieldRow0_169, resFieldRow0_168, resFieldRow0_167, resFieldRow0_166,
    resFieldRow0_165, resFieldRow0_164, resFieldRow0_163, resFieldRow0_162, resFieldRow0_161,
    resFieldRow0_160, resFieldRow0_159, resFieldRow0_158, resFieldRow0_157, resFieldRow0_156,
    resFieldRow0_155, resFieldRow0_154, resFieldRow0_153, resFieldRow0_152, resFieldRow0_151,
    resFieldRow0_150, resFieldRow0_149, resFieldRow0_148, resFieldRow0_147, resFieldRow0_146,
    resFieldRow0_145, resFieldRow0_144, resFieldRow0_143, resFieldRow0_142, resFieldRow0_141,
    resFieldRow0_140, resFieldRow0_139, resFieldRow0_138, resFieldRow0_137, resFieldRow0_136,
    resFieldRow0_135, resFieldRow0_134, resFieldRow0_133, resFieldRow0_132, resFieldRow0_131,
    resFieldRow0_130, resFieldRow0_129, resFieldRow0_128, resFieldRow0_127, resFieldRow0_126,
    resFieldRow0_125, resFieldRow0_124, resFieldRow0_123, resFieldRow0_122, resFieldRow0_121,
    resFieldRow0_120, resFieldRow0_119, resFieldRow0_118, resFieldRow0_117, resFieldRow0_116,
    resFieldRow0_115, resFieldRow0_114, resFieldRow0_113, resFieldRow0_112, resFieldRow0_111,
    resFieldRow0_110, resFieldRow0_109, resFieldRow0_108, resFieldRow0_107, resFieldRow0_106,
    resFieldRow0_105, resFieldRow0_104, resFieldRow0_103, resFieldRow0_102, resFieldRow0_101,
    resFieldRow0_100, resFieldRow0_99, resFieldRow0_98, resFieldRow0_97, resFieldRow0_96,
    resFieldRow0_95, resFieldRow0_94, resFieldRow0_93, resFieldRow0_92, resFieldRow0_91,
    resFieldRow0_90, resFieldRow0_89, resFieldRow0_88, resFieldRow0_87, resFieldRow0_86,
    resFieldRow0_85, resFieldRow0_84, resFieldRow0_83, resFieldRow0_82, resFieldRow0_81,
    resFieldRow0_80, resFieldRow0_79, resFieldRow0_78, resFieldRow0_77, resFieldRow0_76,
    resFieldRow0_75, resFieldRow0_74, resFieldRow0_73, resFieldRow0_72, resFieldRow0_71,
    resFieldRow0_70, resFieldRow0_69, resFieldRow0_68, resFieldRow0_67, resFieldRow0_66,
    resFieldRow0_65, resFieldRow0_64, resFieldRow0_63, resFieldRow0_62, resFieldRow0_61,
    resFieldRow0_60, resFieldRow0_59, resFieldRow0_58, resFieldRow0_57, resFieldRow0_56,
    resFieldRow0_55, resFieldRow0_54, resFieldRow0_53, resFieldRow0_52, resFieldRow0_51,
    resFieldRow0_50, resFieldRow0_49, resFieldRow0_48, resFieldRow0_47, resFieldRow0_46,
    resFieldRow0_45, resFieldRow0_44, resFieldRow0_43, resFieldRow0_42, resFieldRow0_41,
    resFieldRow0_40, resFieldRow0_39, resFieldRow0_38, resFieldRow0_37, resFieldRow0_36,
    resFieldRow0_35, resFieldRow0_34, resFieldRow0_33, resFieldRow0_32, resFieldRow0_31,
    resFieldRow0_30, resFieldRow0_29, resFieldRow0_28, resFieldRow0_27, resFieldRow0_26,
    resFieldRow0_25, resFieldRow0_24, resFieldRow0_23, resFieldRow0_22, resFieldRow0_21,
    resFieldRow0_20, resFieldRow0_19, resFieldRow0_18, resFieldRow0_17, resFieldRow0_16,
    resFieldRow0_15, resFieldRow0_14, resFieldRow0_13, resFieldRow0_12, resFieldRow0_11,
    resFieldRow0_10, resFieldRow0_9, resFieldRow0_8, resFieldRow0_7, resFieldRow0_6,
    resFieldRow0_5, resFieldRow0_4, resFieldRow0_3, resFieldRow0_2, resFieldRow0_1, resFieldRow0_0]

/-- The sum of the data rows of source `0`. -/
def resDataSum0 : ℕ :=
  nat_literal_priv% (listRowSum resData0)

/-- The data rows of source `1` (the polar stencil c-forms) from the last. -/
def resData1 : List ℕ :=
  [resFieldRow1_301, resFieldRow1_300, resFieldRow1_299, resFieldRow1_298, resFieldRow1_297,
    resFieldRow1_296, resFieldRow1_295, resFieldRow1_294, resFieldRow1_293, resFieldRow1_292,
    resFieldRow1_291, resFieldRow1_290, resFieldRow1_289, resFieldRow1_288, resFieldRow1_287,
    resFieldRow1_286, resFieldRow1_285, resFieldRow1_284, resFieldRow1_283, resFieldRow1_282,
    resFieldRow1_281, resFieldRow1_280, resFieldRow1_279, resFieldRow1_278, resFieldRow1_277,
    resFieldRow1_276, resFieldRow1_275, resFieldRow1_274, resFieldRow1_273, resFieldRow1_272,
    resFieldRow1_271, resFieldRow1_270, resFieldRow1_269, resFieldRow1_268, resFieldRow1_267,
    resFieldRow1_266, resFieldRow1_265, resFieldRow1_264, resFieldRow1_263, resFieldRow1_262,
    resFieldRow1_261, resFieldRow1_260, resFieldRow1_259, resFieldRow1_258, resFieldRow1_257,
    resFieldRow1_256, resFieldRow1_255, resFieldRow1_254, resFieldRow1_253, resFieldRow1_252,
    resFieldRow1_251, resFieldRow1_250, resFieldRow1_249, resFieldRow1_248, resFieldRow1_247,
    resFieldRow1_246, resFieldRow1_245, resFieldRow1_244, resFieldRow1_243, resFieldRow1_242,
    resFieldRow1_241, resFieldRow1_240, resFieldRow1_239, resFieldRow1_238, resFieldRow1_237,
    resFieldRow1_236, resFieldRow1_235, resFieldRow1_234, resFieldRow1_233, resFieldRow1_232,
    resFieldRow1_231, resFieldRow1_230, resFieldRow1_229, resFieldRow1_228, resFieldRow1_227,
    resFieldRow1_226, resFieldRow1_225, resFieldRow1_224, resFieldRow1_223, resFieldRow1_222,
    resFieldRow1_221, resFieldRow1_220, resFieldRow1_219, resFieldRow1_218, resFieldRow1_217,
    resFieldRow1_216, resFieldRow1_215, resFieldRow1_214, resFieldRow1_213, resFieldRow1_212,
    resFieldRow1_211, resFieldRow1_210, resFieldRow1_209, resFieldRow1_208, resFieldRow1_207,
    resFieldRow1_206, resFieldRow1_205, resFieldRow1_204, resFieldRow1_203, resFieldRow1_202,
    resFieldRow1_201, resFieldRow1_200, resFieldRow1_199, resFieldRow1_198, resFieldRow1_197,
    resFieldRow1_196, resFieldRow1_195, resFieldRow1_194, resFieldRow1_193, resFieldRow1_192,
    resFieldRow1_191, resFieldRow1_190, resFieldRow1_189, resFieldRow1_188, resFieldRow1_187,
    resFieldRow1_186, resFieldRow1_185, resFieldRow1_184, resFieldRow1_183, resFieldRow1_182,
    resFieldRow1_181, resFieldRow1_180, resFieldRow1_179, resFieldRow1_178, resFieldRow1_177,
    resFieldRow1_176, resFieldRow1_175, resFieldRow1_174, resFieldRow1_173, resFieldRow1_172,
    resFieldRow1_171, resFieldRow1_170, resFieldRow1_169, resFieldRow1_168, resFieldRow1_167,
    resFieldRow1_166, resFieldRow1_165, resFieldRow1_164, resFieldRow1_163, resFieldRow1_162,
    resFieldRow1_161, resFieldRow1_160, resFieldRow1_159, resFieldRow1_158, resFieldRow1_157,
    resFieldRow1_156, resFieldRow1_155, resFieldRow1_154, resFieldRow1_153, resFieldRow1_152,
    resFieldRow1_151, resFieldRow1_150, resFieldRow1_149, resFieldRow1_148, resFieldRow1_147,
    resFieldRow1_146, resFieldRow1_145, resFieldRow1_144, resFieldRow1_143, resFieldRow1_142,
    resFieldRow1_141, resFieldRow1_140, resFieldRow1_139, resFieldRow1_138, resFieldRow1_137,
    resFieldRow1_136, resFieldRow1_135, resFieldRow1_134, resFieldRow1_133, resFieldRow1_132,
    resFieldRow1_131, resFieldRow1_130, resFieldRow1_129, resFieldRow1_128, resFieldRow1_127,
    resFieldRow1_126, resFieldRow1_125, resFieldRow1_124, resFieldRow1_123, resFieldRow1_122,
    resFieldRow1_121, resFieldRow1_120, resFieldRow1_119, resFieldRow1_118, resFieldRow1_117,
    resFieldRow1_116, resFieldRow1_115, resFieldRow1_114, resFieldRow1_113, resFieldRow1_112,
    resFieldRow1_111, resFieldRow1_110, resFieldRow1_109, resFieldRow1_108, resFieldRow1_107,
    resFieldRow1_106, resFieldRow1_105, resFieldRow1_104, resFieldRow1_103, resFieldRow1_102,
    resFieldRow1_101, resFieldRow1_100, resFieldRow1_99, resFieldRow1_98, resFieldRow1_97,
    resFieldRow1_96, resFieldRow1_95, resFieldRow1_94, resFieldRow1_93, resFieldRow1_92,
    resFieldRow1_91, resFieldRow1_90, resFieldRow1_89, resFieldRow1_88, resFieldRow1_87,
    resFieldRow1_86, resFieldRow1_85, resFieldRow1_84, resFieldRow1_83, resFieldRow1_82,
    resFieldRow1_81, resFieldRow1_80, resFieldRow1_79, resFieldRow1_78, resFieldRow1_77,
    resFieldRow1_76, resFieldRow1_75, resFieldRow1_74, resFieldRow1_73, resFieldRow1_72,
    resFieldRow1_71, resFieldRow1_70, resFieldRow1_69, resFieldRow1_68, resFieldRow1_67,
    resFieldRow1_66, resFieldRow1_65, resFieldRow1_64, resFieldRow1_63, resFieldRow1_62,
    resFieldRow1_61, resFieldRow1_60, resFieldRow1_59, resFieldRow1_58, resFieldRow1_57,
    resFieldRow1_56, resFieldRow1_55, resFieldRow1_54, resFieldRow1_53, resFieldRow1_52,
    resFieldRow1_51, resFieldRow1_50, resFieldRow1_49, resFieldRow1_48, resFieldRow1_47,
    resFieldRow1_46, resFieldRow1_45, resFieldRow1_44, resFieldRow1_43, resFieldRow1_42,
    resFieldRow1_41, resFieldRow1_40, resFieldRow1_39, resFieldRow1_38, resFieldRow1_37,
    resFieldRow1_36, resFieldRow1_35, resFieldRow1_34, resFieldRow1_33, resFieldRow1_32,
    resFieldRow1_31, resFieldRow1_30, resFieldRow1_29, resFieldRow1_28, resFieldRow1_27,
    resFieldRow1_26, resFieldRow1_25, resFieldRow1_24, resFieldRow1_23, resFieldRow1_22,
    resFieldRow1_21, resFieldRow1_20, resFieldRow1_19, resFieldRow1_18, resFieldRow1_17,
    resFieldRow1_16, resFieldRow1_15, resFieldRow1_14, resFieldRow1_13, resFieldRow1_12,
    resFieldRow1_11, resFieldRow1_10, resFieldRow1_9, resFieldRow1_8, resFieldRow1_7,
    resFieldRow1_6, resFieldRow1_5, resFieldRow1_4, resFieldRow1_3, resFieldRow1_2, resFieldRow1_1,
    resFieldRow1_0]

/-- The sum of the data rows of source `1`. -/
def resDataSum1 : ℕ :=
  nat_literal_priv% (listRowSum resData1)

/-- The data rows of source `2` (the swirl c-forms) from the last. -/
def resData2 : List ℕ :=
  [resFieldRow2_300, resFieldRow2_299, resFieldRow2_298, resFieldRow2_297, resFieldRow2_296,
    resFieldRow2_295, resFieldRow2_294, resFieldRow2_293, resFieldRow2_292, resFieldRow2_291,
    resFieldRow2_290, resFieldRow2_289, resFieldRow2_288, resFieldRow2_287, resFieldRow2_286,
    resFieldRow2_285, resFieldRow2_284, resFieldRow2_283, resFieldRow2_282, resFieldRow2_281,
    resFieldRow2_280, resFieldRow2_279, resFieldRow2_278, resFieldRow2_277, resFieldRow2_276,
    resFieldRow2_275, resFieldRow2_274, resFieldRow2_273, resFieldRow2_272, resFieldRow2_271,
    resFieldRow2_270, resFieldRow2_269, resFieldRow2_268, resFieldRow2_267, resFieldRow2_266,
    resFieldRow2_265, resFieldRow2_264, resFieldRow2_263, resFieldRow2_262, resFieldRow2_261,
    resFieldRow2_260, resFieldRow2_259, resFieldRow2_258, resFieldRow2_257, resFieldRow2_256,
    resFieldRow2_255, resFieldRow2_254, resFieldRow2_253, resFieldRow2_252, resFieldRow2_251,
    resFieldRow2_250, resFieldRow2_249, resFieldRow2_248, resFieldRow2_247, resFieldRow2_246,
    resFieldRow2_245, resFieldRow2_244, resFieldRow2_243, resFieldRow2_242, resFieldRow2_241,
    resFieldRow2_240, resFieldRow2_239, resFieldRow2_238, resFieldRow2_237, resFieldRow2_236,
    resFieldRow2_235, resFieldRow2_234, resFieldRow2_233, resFieldRow2_232, resFieldRow2_231,
    resFieldRow2_230, resFieldRow2_229, resFieldRow2_228, resFieldRow2_227, resFieldRow2_226,
    resFieldRow2_225, resFieldRow2_224, resFieldRow2_223, resFieldRow2_222, resFieldRow2_221,
    resFieldRow2_220, resFieldRow2_219, resFieldRow2_218, resFieldRow2_217, resFieldRow2_216,
    resFieldRow2_215, resFieldRow2_214, resFieldRow2_213, resFieldRow2_212, resFieldRow2_211,
    resFieldRow2_210, resFieldRow2_209, resFieldRow2_208, resFieldRow2_207, resFieldRow2_206,
    resFieldRow2_205, resFieldRow2_204, resFieldRow2_203, resFieldRow2_202, resFieldRow2_201,
    resFieldRow2_200, resFieldRow2_199, resFieldRow2_198, resFieldRow2_197, resFieldRow2_196,
    resFieldRow2_195, resFieldRow2_194, resFieldRow2_193, resFieldRow2_192, resFieldRow2_191,
    resFieldRow2_190, resFieldRow2_189, resFieldRow2_188, resFieldRow2_187, resFieldRow2_186,
    resFieldRow2_185, resFieldRow2_184, resFieldRow2_183, resFieldRow2_182, resFieldRow2_181,
    resFieldRow2_180, resFieldRow2_179, resFieldRow2_178, resFieldRow2_177, resFieldRow2_176,
    resFieldRow2_175, resFieldRow2_174, resFieldRow2_173, resFieldRow2_172, resFieldRow2_171,
    resFieldRow2_170, resFieldRow2_169, resFieldRow2_168, resFieldRow2_167, resFieldRow2_166,
    resFieldRow2_165, resFieldRow2_164, resFieldRow2_163, resFieldRow2_162, resFieldRow2_161,
    resFieldRow2_160, resFieldRow2_159, resFieldRow2_158, resFieldRow2_157, resFieldRow2_156,
    resFieldRow2_155, resFieldRow2_154, resFieldRow2_153, resFieldRow2_152, resFieldRow2_151,
    resFieldRow2_150, resFieldRow2_149, resFieldRow2_148, resFieldRow2_147, resFieldRow2_146,
    resFieldRow2_145, resFieldRow2_144, resFieldRow2_143, resFieldRow2_142, resFieldRow2_141,
    resFieldRow2_140, resFieldRow2_139, resFieldRow2_138, resFieldRow2_137, resFieldRow2_136,
    resFieldRow2_135, resFieldRow2_134, resFieldRow2_133, resFieldRow2_132, resFieldRow2_131,
    resFieldRow2_130, resFieldRow2_129, resFieldRow2_128, resFieldRow2_127, resFieldRow2_126,
    resFieldRow2_125, resFieldRow2_124, resFieldRow2_123, resFieldRow2_122, resFieldRow2_121,
    resFieldRow2_120, resFieldRow2_119, resFieldRow2_118, resFieldRow2_117, resFieldRow2_116,
    resFieldRow2_115, resFieldRow2_114, resFieldRow2_113, resFieldRow2_112, resFieldRow2_111,
    resFieldRow2_110, resFieldRow2_109, resFieldRow2_108, resFieldRow2_107, resFieldRow2_106,
    resFieldRow2_105, resFieldRow2_104, resFieldRow2_103, resFieldRow2_102, resFieldRow2_101,
    resFieldRow2_100, resFieldRow2_99, resFieldRow2_98, resFieldRow2_97, resFieldRow2_96,
    resFieldRow2_95, resFieldRow2_94, resFieldRow2_93, resFieldRow2_92, resFieldRow2_91,
    resFieldRow2_90, resFieldRow2_89, resFieldRow2_88, resFieldRow2_87, resFieldRow2_86,
    resFieldRow2_85, resFieldRow2_84, resFieldRow2_83, resFieldRow2_82, resFieldRow2_81,
    resFieldRow2_80, resFieldRow2_79, resFieldRow2_78, resFieldRow2_77, resFieldRow2_76,
    resFieldRow2_75, resFieldRow2_74, resFieldRow2_73, resFieldRow2_72, resFieldRow2_71,
    resFieldRow2_70, resFieldRow2_69, resFieldRow2_68, resFieldRow2_67, resFieldRow2_66,
    resFieldRow2_65, resFieldRow2_64, resFieldRow2_63, resFieldRow2_62, resFieldRow2_61,
    resFieldRow2_60, resFieldRow2_59, resFieldRow2_58, resFieldRow2_57, resFieldRow2_56,
    resFieldRow2_55, resFieldRow2_54, resFieldRow2_53, resFieldRow2_52, resFieldRow2_51,
    resFieldRow2_50, resFieldRow2_49, resFieldRow2_48, resFieldRow2_47, resFieldRow2_46,
    resFieldRow2_45, resFieldRow2_44, resFieldRow2_43, resFieldRow2_42, resFieldRow2_41,
    resFieldRow2_40, resFieldRow2_39, resFieldRow2_38, resFieldRow2_37, resFieldRow2_36,
    resFieldRow2_35, resFieldRow2_34, resFieldRow2_33, resFieldRow2_32, resFieldRow2_31,
    resFieldRow2_30, resFieldRow2_29, resFieldRow2_28, resFieldRow2_27, resFieldRow2_26,
    resFieldRow2_25, resFieldRow2_24, resFieldRow2_23, resFieldRow2_22, resFieldRow2_21,
    resFieldRow2_20, resFieldRow2_19, resFieldRow2_18, resFieldRow2_17, resFieldRow2_16,
    resFieldRow2_15, resFieldRow2_14, resFieldRow2_13, resFieldRow2_12, resFieldRow2_11,
    resFieldRow2_10, resFieldRow2_9, resFieldRow2_8, resFieldRow2_7, resFieldRow2_6,
    resFieldRow2_5, resFieldRow2_4, resFieldRow2_3, resFieldRow2_2, resFieldRow2_1, resFieldRow2_0]

/-- The sum of the data rows of source `2`. -/
def resDataSum2 : ℕ :=
  nat_literal_priv% (listRowSum resData2)

/-- The data rows of source `3` (the pressure rows) from the last. -/
def resData3 : List ℕ :=
  [pressData_299, pressData_298, pressData_297, pressData_296, pressData_295, pressData_294,
    pressData_293, pressData_292, pressData_291, pressData_290, pressData_289, pressData_288,
    pressData_287, pressData_286, pressData_285, pressData_284, pressData_283, pressData_282,
    pressData_281, pressData_280, pressData_279, pressData_278, pressData_277, pressData_276,
    pressData_275, pressData_274, pressData_273, pressData_272, pressData_271, pressData_270,
    pressData_269, pressData_268, pressData_267, pressData_266, pressData_265, pressData_264,
    pressData_263, pressData_262, pressData_261, pressData_260, pressData_259, pressData_258,
    pressData_257, pressData_256, pressData_255, pressData_254, pressData_253, pressData_252,
    pressData_251, pressData_250, pressData_249, pressData_248, pressData_247, pressData_246,
    pressData_245, pressData_244, pressData_243, pressData_242, pressData_241, pressData_240,
    pressData_239, pressData_238, pressData_237, pressData_236, pressData_235, pressData_234,
    pressData_233, pressData_232, pressData_231, pressData_230, pressData_229, pressData_228,
    pressData_227, pressData_226, pressData_225, pressData_224, pressData_223, pressData_222,
    pressData_221, pressData_220, pressData_219, pressData_218, pressData_217, pressData_216,
    pressData_215, pressData_214, pressData_213, pressData_212, pressData_211, pressData_210,
    pressData_209, pressData_208, pressData_207, pressData_206, pressData_205, pressData_204,
    pressData_203, pressData_202, pressData_201, pressData_200, pressData_199, pressData_198,
    pressData_197, pressData_196, pressData_195, pressData_194, pressData_193, pressData_192,
    pressData_191, pressData_190, pressData_189, pressData_188, pressData_187, pressData_186,
    pressData_185, pressData_184, pressData_183, pressData_182, pressData_181, pressData_180,
    pressData_179, pressData_178, pressData_177, pressData_176, pressData_175, pressData_174,
    pressData_173, pressData_172, pressData_171, pressData_170, pressData_169, pressData_168,
    pressData_167, pressData_166, pressData_165, pressData_164, pressData_163, pressData_162,
    pressData_161, pressData_160, pressData_159, pressData_158, pressData_157, pressData_156,
    pressData_155, pressData_154, pressData_153, pressData_152, pressData_151, pressData_150,
    pressData_149, pressData_148, pressData_147, pressData_146, pressData_145, pressData_144,
    pressData_143, pressData_142, pressData_141, pressData_140, pressData_139, pressData_138,
    pressData_137, pressData_136, pressData_135, pressData_134, pressData_133, pressData_132,
    pressData_131, pressData_130, pressData_129, pressData_128, pressData_127, pressData_126,
    pressData_125, pressData_124, pressData_123, pressData_122, pressData_121, pressData_120,
    pressData_119, pressData_118, pressData_117, pressData_116, pressData_115, pressData_114,
    pressData_113, pressData_112, pressData_111, pressData_110, pressData_109, pressData_108,
    pressData_107, pressData_106, pressData_105, pressData_104, pressData_103, pressData_102,
    pressData_101, pressData_100, pressData_99, pressData_98, pressData_97, pressData_96,
    pressData_95, pressData_94, pressData_93, pressData_92, pressData_91, pressData_90,
    pressData_89, pressData_88, pressData_87, pressData_86, pressData_85, pressData_84,
    pressData_83, pressData_82, pressData_81, pressData_80, pressData_79, pressData_78,
    pressData_77, pressData_76, pressData_75, pressData_74, pressData_73, pressData_72,
    pressData_71, pressData_70, pressData_69, pressData_68, pressData_67, pressData_66,
    pressData_65, pressData_64, pressData_63, pressData_62, pressData_61, pressData_60,
    pressData_59, pressData_58, pressData_57, pressData_56, pressData_55, pressData_54,
    pressData_53, pressData_52, pressData_51, pressData_50, pressData_49, pressData_48,
    pressData_47, pressData_46, pressData_45, pressData_44, pressData_43, pressData_42,
    pressData_41, pressData_40, pressData_39, pressData_38, pressData_37, pressData_36,
    pressData_35, pressData_34, pressData_33, pressData_32, pressData_31, pressData_30,
    pressData_29, pressData_28, pressData_27, pressData_26, pressData_25, pressData_24,
    pressData_23, pressData_22, pressData_21, pressData_20, pressData_19, pressData_18,
    pressData_17, pressData_16, pressData_15, pressData_14, pressData_13, pressData_12,
    pressData_11, pressData_10, pressData_9, pressData_8, pressData_7, pressData_6, pressData_5,
    pressData_4, pressData_3, pressData_2, pressData_1, pressData_0]

/-- The sum of the data rows of source `3`. -/
def resDataSum3 : ℕ :=
  nat_literal_priv% (listRowSum resData3)

end NavierStokes.Nonuniqueness.Determinant
