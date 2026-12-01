/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part3
public import CAS.Numerics.NatLiteralPrivate
public import CAS.Numerics.PackedListComb

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData.Rows2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureRows -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows0Part3 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows1Part3 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows2Part3 -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# The data lists of the residual kernel of the upper family

The data rows of the seven sources of the residual kernel for the shifted fields of the upper
endpoint, each list from the last row: the energy data rows of the family (sources `0` to `2`), its
pressure rows (`3`) and the three components of the subtracted table `Q` (`4` to `6`, the rows
`qRow` of `QRows`), with their sums computed during elaboration. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- The data rows of source `0` (the radial c-forms) from the last. -/
def dataList0 : List ℕ :=
  [energyData0_300, energyData0_299, energyData0_298, energyData0_297, energyData0_296,
    energyData0_295, energyData0_294, energyData0_293, energyData0_292, energyData0_291,
    energyData0_290, energyData0_289, energyData0_288, energyData0_287, energyData0_286,
    energyData0_285, energyData0_284, energyData0_283, energyData0_282, energyData0_281,
    energyData0_280, energyData0_279, energyData0_278, energyData0_277, energyData0_276,
    energyData0_275, energyData0_274, energyData0_273, energyData0_272, energyData0_271,
    energyData0_270, energyData0_269, energyData0_268, energyData0_267, energyData0_266,
    energyData0_265, energyData0_264, energyData0_263, energyData0_262, energyData0_261,
    energyData0_260, energyData0_259, energyData0_258, energyData0_257, energyData0_256,
    energyData0_255, energyData0_254, energyData0_253, energyData0_252, energyData0_251,
    energyData0_250, energyData0_249, energyData0_248, energyData0_247, energyData0_246,
    energyData0_245, energyData0_244, energyData0_243, energyData0_242, energyData0_241,
    energyData0_240, energyData0_239, energyData0_238, energyData0_237, energyData0_236,
    energyData0_235, energyData0_234, energyData0_233, energyData0_232, energyData0_231,
    energyData0_230, energyData0_229, energyData0_228, energyData0_227, energyData0_226,
    energyData0_225, energyData0_224, energyData0_223, energyData0_222, energyData0_221,
    energyData0_220, energyData0_219, energyData0_218, energyData0_217, energyData0_216,
    energyData0_215, energyData0_214, energyData0_213, energyData0_212, energyData0_211,
    energyData0_210, energyData0_209, energyData0_208, energyData0_207, energyData0_206,
    energyData0_205, energyData0_204, energyData0_203, energyData0_202, energyData0_201,
    energyData0_200, energyData0_199, energyData0_198, energyData0_197, energyData0_196,
    energyData0_195, energyData0_194, energyData0_193, energyData0_192, energyData0_191,
    energyData0_190, energyData0_189, energyData0_188, energyData0_187, energyData0_186,
    energyData0_185, energyData0_184, energyData0_183, energyData0_182, energyData0_181,
    energyData0_180, energyData0_179, energyData0_178, energyData0_177, energyData0_176,
    energyData0_175, energyData0_174, energyData0_173, energyData0_172, energyData0_171,
    energyData0_170, energyData0_169, energyData0_168, energyData0_167, energyData0_166,
    energyData0_165, energyData0_164, energyData0_163, energyData0_162, energyData0_161,
    energyData0_160, energyData0_159, energyData0_158, energyData0_157, energyData0_156,
    energyData0_155, energyData0_154, energyData0_153, energyData0_152, energyData0_151,
    energyData0_150, energyData0_149, energyData0_148, energyData0_147, energyData0_146,
    energyData0_145, energyData0_144, energyData0_143, energyData0_142, energyData0_141,
    energyData0_140, energyData0_139, energyData0_138, energyData0_137, energyData0_136,
    energyData0_135, energyData0_134, energyData0_133, energyData0_132, energyData0_131,
    energyData0_130, energyData0_129, energyData0_128, energyData0_127, energyData0_126,
    energyData0_125, energyData0_124, energyData0_123, energyData0_122, energyData0_121,
    energyData0_120, energyData0_119, energyData0_118, energyData0_117, energyData0_116,
    energyData0_115, energyData0_114, energyData0_113, energyData0_112, energyData0_111,
    energyData0_110, energyData0_109, energyData0_108, energyData0_107, energyData0_106,
    energyData0_105, energyData0_104, energyData0_103, energyData0_102, energyData0_101,
    energyData0_100, energyData0_99, energyData0_98, energyData0_97, energyData0_96, energyData0_95,
    energyData0_94, energyData0_93, energyData0_92, energyData0_91, energyData0_90, energyData0_89,
    energyData0_88, energyData0_87, energyData0_86, energyData0_85, energyData0_84, energyData0_83,
    energyData0_82, energyData0_81, energyData0_80, energyData0_79, energyData0_78, energyData0_77,
    energyData0_76, energyData0_75, energyData0_74, energyData0_73, energyData0_72, energyData0_71,
    energyData0_70, energyData0_69, energyData0_68, energyData0_67, energyData0_66, energyData0_65,
    energyData0_64, energyData0_63, energyData0_62, energyData0_61, energyData0_60, energyData0_59,
    energyData0_58, energyData0_57, energyData0_56, energyData0_55, energyData0_54, energyData0_53,
    energyData0_52, energyData0_51, energyData0_50, energyData0_49, energyData0_48, energyData0_47,
    energyData0_46, energyData0_45, energyData0_44, energyData0_43, energyData0_42, energyData0_41,
    energyData0_40, energyData0_39, energyData0_38, energyData0_37, energyData0_36, energyData0_35,
    energyData0_34, energyData0_33, energyData0_32, energyData0_31, energyData0_30, energyData0_29,
    energyData0_28, energyData0_27, energyData0_26, energyData0_25, energyData0_24, energyData0_23,
    energyData0_22, energyData0_21, energyData0_20, energyData0_19, energyData0_18, energyData0_17,
    energyData0_16, energyData0_15, energyData0_14, energyData0_13, energyData0_12, energyData0_11,
    energyData0_10, energyData0_9, energyData0_8, energyData0_7, energyData0_6, energyData0_5,
    energyData0_4, energyData0_3, energyData0_2, energyData0_1, energyData0_0]

/-- The sum of the data rows of source `0`. -/
def dataSum0 : ℕ :=
  nat_literal_priv% (listRowSum dataList0)

/-- The data rows of source `1` (the polar stencil c-forms) from the last. -/
def dataList1 : List ℕ :=
  [energyData1_301, energyData1_300, energyData1_299, energyData1_298, energyData1_297,
    energyData1_296, energyData1_295, energyData1_294, energyData1_293, energyData1_292,
    energyData1_291, energyData1_290, energyData1_289, energyData1_288, energyData1_287,
    energyData1_286, energyData1_285, energyData1_284, energyData1_283, energyData1_282,
    energyData1_281, energyData1_280, energyData1_279, energyData1_278, energyData1_277,
    energyData1_276, energyData1_275, energyData1_274, energyData1_273, energyData1_272,
    energyData1_271, energyData1_270, energyData1_269, energyData1_268, energyData1_267,
    energyData1_266, energyData1_265, energyData1_264, energyData1_263, energyData1_262,
    energyData1_261, energyData1_260, energyData1_259, energyData1_258, energyData1_257,
    energyData1_256, energyData1_255, energyData1_254, energyData1_253, energyData1_252,
    energyData1_251, energyData1_250, energyData1_249, energyData1_248, energyData1_247,
    energyData1_246, energyData1_245, energyData1_244, energyData1_243, energyData1_242,
    energyData1_241, energyData1_240, energyData1_239, energyData1_238, energyData1_237,
    energyData1_236, energyData1_235, energyData1_234, energyData1_233, energyData1_232,
    energyData1_231, energyData1_230, energyData1_229, energyData1_228, energyData1_227,
    energyData1_226, energyData1_225, energyData1_224, energyData1_223, energyData1_222,
    energyData1_221, energyData1_220, energyData1_219, energyData1_218, energyData1_217,
    energyData1_216, energyData1_215, energyData1_214, energyData1_213, energyData1_212,
    energyData1_211, energyData1_210, energyData1_209, energyData1_208, energyData1_207,
    energyData1_206, energyData1_205, energyData1_204, energyData1_203, energyData1_202,
    energyData1_201, energyData1_200, energyData1_199, energyData1_198, energyData1_197,
    energyData1_196, energyData1_195, energyData1_194, energyData1_193, energyData1_192,
    energyData1_191, energyData1_190, energyData1_189, energyData1_188, energyData1_187,
    energyData1_186, energyData1_185, energyData1_184, energyData1_183, energyData1_182,
    energyData1_181, energyData1_180, energyData1_179, energyData1_178, energyData1_177,
    energyData1_176, energyData1_175, energyData1_174, energyData1_173, energyData1_172,
    energyData1_171, energyData1_170, energyData1_169, energyData1_168, energyData1_167,
    energyData1_166, energyData1_165, energyData1_164, energyData1_163, energyData1_162,
    energyData1_161, energyData1_160, energyData1_159, energyData1_158, energyData1_157,
    energyData1_156, energyData1_155, energyData1_154, energyData1_153, energyData1_152,
    energyData1_151, energyData1_150, energyData1_149, energyData1_148, energyData1_147,
    energyData1_146, energyData1_145, energyData1_144, energyData1_143, energyData1_142,
    energyData1_141, energyData1_140, energyData1_139, energyData1_138, energyData1_137,
    energyData1_136, energyData1_135, energyData1_134, energyData1_133, energyData1_132,
    energyData1_131, energyData1_130, energyData1_129, energyData1_128, energyData1_127,
    energyData1_126, energyData1_125, energyData1_124, energyData1_123, energyData1_122,
    energyData1_121, energyData1_120, energyData1_119, energyData1_118, energyData1_117,
    energyData1_116, energyData1_115, energyData1_114, energyData1_113, energyData1_112,
    energyData1_111, energyData1_110, energyData1_109, energyData1_108, energyData1_107,
    energyData1_106, energyData1_105, energyData1_104, energyData1_103, energyData1_102,
    energyData1_101, energyData1_100, energyData1_99, energyData1_98, energyData1_97,
    energyData1_96, energyData1_95, energyData1_94, energyData1_93, energyData1_92, energyData1_91,
    energyData1_90, energyData1_89, energyData1_88, energyData1_87, energyData1_86, energyData1_85,
    energyData1_84, energyData1_83, energyData1_82, energyData1_81, energyData1_80, energyData1_79,
    energyData1_78, energyData1_77, energyData1_76, energyData1_75, energyData1_74, energyData1_73,
    energyData1_72, energyData1_71, energyData1_70, energyData1_69, energyData1_68, energyData1_67,
    energyData1_66, energyData1_65, energyData1_64, energyData1_63, energyData1_62, energyData1_61,
    energyData1_60, energyData1_59, energyData1_58, energyData1_57, energyData1_56, energyData1_55,
    energyData1_54, energyData1_53, energyData1_52, energyData1_51, energyData1_50, energyData1_49,
    energyData1_48, energyData1_47, energyData1_46, energyData1_45, energyData1_44, energyData1_43,
    energyData1_42, energyData1_41, energyData1_40, energyData1_39, energyData1_38, energyData1_37,
    energyData1_36, energyData1_35, energyData1_34, energyData1_33, energyData1_32, energyData1_31,
    energyData1_30, energyData1_29, energyData1_28, energyData1_27, energyData1_26, energyData1_25,
    energyData1_24, energyData1_23, energyData1_22, energyData1_21, energyData1_20, energyData1_19,
    energyData1_18, energyData1_17, energyData1_16, energyData1_15, energyData1_14, energyData1_13,
    energyData1_12, energyData1_11, energyData1_10, energyData1_9, energyData1_8, energyData1_7,
    energyData1_6, energyData1_5, energyData1_4, energyData1_3, energyData1_2, energyData1_1,
    energyData1_0]

/-- The sum of the data rows of source `1`. -/
def dataSum1 : ℕ :=
  nat_literal_priv% (listRowSum dataList1)

/-- The data rows of source `2` (the swirl c-forms) from the last. -/
def dataList2 : List ℕ :=
  [energyData2_300, energyData2_299, energyData2_298, energyData2_297, energyData2_296,
    energyData2_295, energyData2_294, energyData2_293, energyData2_292, energyData2_291,
    energyData2_290, energyData2_289, energyData2_288, energyData2_287, energyData2_286,
    energyData2_285, energyData2_284, energyData2_283, energyData2_282, energyData2_281,
    energyData2_280, energyData2_279, energyData2_278, energyData2_277, energyData2_276,
    energyData2_275, energyData2_274, energyData2_273, energyData2_272, energyData2_271,
    energyData2_270, energyData2_269, energyData2_268, energyData2_267, energyData2_266,
    energyData2_265, energyData2_264, energyData2_263, energyData2_262, energyData2_261,
    energyData2_260, energyData2_259, energyData2_258, energyData2_257, energyData2_256,
    energyData2_255, energyData2_254, energyData2_253, energyData2_252, energyData2_251,
    energyData2_250, energyData2_249, energyData2_248, energyData2_247, energyData2_246,
    energyData2_245, energyData2_244, energyData2_243, energyData2_242, energyData2_241,
    energyData2_240, energyData2_239, energyData2_238, energyData2_237, energyData2_236,
    energyData2_235, energyData2_234, energyData2_233, energyData2_232, energyData2_231,
    energyData2_230, energyData2_229, energyData2_228, energyData2_227, energyData2_226,
    energyData2_225, energyData2_224, energyData2_223, energyData2_222, energyData2_221,
    energyData2_220, energyData2_219, energyData2_218, energyData2_217, energyData2_216,
    energyData2_215, energyData2_214, energyData2_213, energyData2_212, energyData2_211,
    energyData2_210, energyData2_209, energyData2_208, energyData2_207, energyData2_206,
    energyData2_205, energyData2_204, energyData2_203, energyData2_202, energyData2_201,
    energyData2_200, energyData2_199, energyData2_198, energyData2_197, energyData2_196,
    energyData2_195, energyData2_194, energyData2_193, energyData2_192, energyData2_191,
    energyData2_190, energyData2_189, energyData2_188, energyData2_187, energyData2_186,
    energyData2_185, energyData2_184, energyData2_183, energyData2_182, energyData2_181,
    energyData2_180, energyData2_179, energyData2_178, energyData2_177, energyData2_176,
    energyData2_175, energyData2_174, energyData2_173, energyData2_172, energyData2_171,
    energyData2_170, energyData2_169, energyData2_168, energyData2_167, energyData2_166,
    energyData2_165, energyData2_164, energyData2_163, energyData2_162, energyData2_161,
    energyData2_160, energyData2_159, energyData2_158, energyData2_157, energyData2_156,
    energyData2_155, energyData2_154, energyData2_153, energyData2_152, energyData2_151,
    energyData2_150, energyData2_149, energyData2_148, energyData2_147, energyData2_146,
    energyData2_145, energyData2_144, energyData2_143, energyData2_142, energyData2_141,
    energyData2_140, energyData2_139, energyData2_138, energyData2_137, energyData2_136,
    energyData2_135, energyData2_134, energyData2_133, energyData2_132, energyData2_131,
    energyData2_130, energyData2_129, energyData2_128, energyData2_127, energyData2_126,
    energyData2_125, energyData2_124, energyData2_123, energyData2_122, energyData2_121,
    energyData2_120, energyData2_119, energyData2_118, energyData2_117, energyData2_116,
    energyData2_115, energyData2_114, energyData2_113, energyData2_112, energyData2_111,
    energyData2_110, energyData2_109, energyData2_108, energyData2_107, energyData2_106,
    energyData2_105, energyData2_104, energyData2_103, energyData2_102, energyData2_101,
    energyData2_100, energyData2_99, energyData2_98, energyData2_97, energyData2_96, energyData2_95,
    energyData2_94, energyData2_93, energyData2_92, energyData2_91, energyData2_90, energyData2_89,
    energyData2_88, energyData2_87, energyData2_86, energyData2_85, energyData2_84, energyData2_83,
    energyData2_82, energyData2_81, energyData2_80, energyData2_79, energyData2_78, energyData2_77,
    energyData2_76, energyData2_75, energyData2_74, energyData2_73, energyData2_72, energyData2_71,
    energyData2_70, energyData2_69, energyData2_68, energyData2_67, energyData2_66, energyData2_65,
    energyData2_64, energyData2_63, energyData2_62, energyData2_61, energyData2_60, energyData2_59,
    energyData2_58, energyData2_57, energyData2_56, energyData2_55, energyData2_54, energyData2_53,
    energyData2_52, energyData2_51, energyData2_50, energyData2_49, energyData2_48, energyData2_47,
    energyData2_46, energyData2_45, energyData2_44, energyData2_43, energyData2_42, energyData2_41,
    energyData2_40, energyData2_39, energyData2_38, energyData2_37, energyData2_36, energyData2_35,
    energyData2_34, energyData2_33, energyData2_32, energyData2_31, energyData2_30, energyData2_29,
    energyData2_28, energyData2_27, energyData2_26, energyData2_25, energyData2_24, energyData2_23,
    energyData2_22, energyData2_21, energyData2_20, energyData2_19, energyData2_18, energyData2_17,
    energyData2_16, energyData2_15, energyData2_14, energyData2_13, energyData2_12, energyData2_11,
    energyData2_10, energyData2_9, energyData2_8, energyData2_7, energyData2_6, energyData2_5,
    energyData2_4, energyData2_3, energyData2_2, energyData2_1, energyData2_0]

/-- The sum of the data rows of source `2`. -/
def dataSum2 : ℕ :=
  nat_literal_priv% (listRowSum dataList2)

/-- The data rows of source `3` (the pressure rows) from the last. -/
def dataList3 : List ℕ :=
  [pressureRow_299, pressureRow_298, pressureRow_297, pressureRow_296, pressureRow_295,
    pressureRow_294, pressureRow_293, pressureRow_292, pressureRow_291, pressureRow_290,
    pressureRow_289, pressureRow_288, pressureRow_287, pressureRow_286, pressureRow_285,
    pressureRow_284, pressureRow_283, pressureRow_282, pressureRow_281, pressureRow_280,
    pressureRow_279, pressureRow_278, pressureRow_277, pressureRow_276, pressureRow_275,
    pressureRow_274, pressureRow_273, pressureRow_272, pressureRow_271, pressureRow_270,
    pressureRow_269, pressureRow_268, pressureRow_267, pressureRow_266, pressureRow_265,
    pressureRow_264, pressureRow_263, pressureRow_262, pressureRow_261, pressureRow_260,
    pressureRow_259, pressureRow_258, pressureRow_257, pressureRow_256, pressureRow_255,
    pressureRow_254, pressureRow_253, pressureRow_252, pressureRow_251, pressureRow_250,
    pressureRow_249, pressureRow_248, pressureRow_247, pressureRow_246, pressureRow_245,
    pressureRow_244, pressureRow_243, pressureRow_242, pressureRow_241, pressureRow_240,
    pressureRow_239, pressureRow_238, pressureRow_237, pressureRow_236, pressureRow_235,
    pressureRow_234, pressureRow_233, pressureRow_232, pressureRow_231, pressureRow_230,
    pressureRow_229, pressureRow_228, pressureRow_227, pressureRow_226, pressureRow_225,
    pressureRow_224, pressureRow_223, pressureRow_222, pressureRow_221, pressureRow_220,
    pressureRow_219, pressureRow_218, pressureRow_217, pressureRow_216, pressureRow_215,
    pressureRow_214, pressureRow_213, pressureRow_212, pressureRow_211, pressureRow_210,
    pressureRow_209, pressureRow_208, pressureRow_207, pressureRow_206, pressureRow_205,
    pressureRow_204, pressureRow_203, pressureRow_202, pressureRow_201, pressureRow_200,
    pressureRow_199, pressureRow_198, pressureRow_197, pressureRow_196, pressureRow_195,
    pressureRow_194, pressureRow_193, pressureRow_192, pressureRow_191, pressureRow_190,
    pressureRow_189, pressureRow_188, pressureRow_187, pressureRow_186, pressureRow_185,
    pressureRow_184, pressureRow_183, pressureRow_182, pressureRow_181, pressureRow_180,
    pressureRow_179, pressureRow_178, pressureRow_177, pressureRow_176, pressureRow_175,
    pressureRow_174, pressureRow_173, pressureRow_172, pressureRow_171, pressureRow_170,
    pressureRow_169, pressureRow_168, pressureRow_167, pressureRow_166, pressureRow_165,
    pressureRow_164, pressureRow_163, pressureRow_162, pressureRow_161, pressureRow_160,
    pressureRow_159, pressureRow_158, pressureRow_157, pressureRow_156, pressureRow_155,
    pressureRow_154, pressureRow_153, pressureRow_152, pressureRow_151, pressureRow_150,
    pressureRow_149, pressureRow_148, pressureRow_147, pressureRow_146, pressureRow_145,
    pressureRow_144, pressureRow_143, pressureRow_142, pressureRow_141, pressureRow_140,
    pressureRow_139, pressureRow_138, pressureRow_137, pressureRow_136, pressureRow_135,
    pressureRow_134, pressureRow_133, pressureRow_132, pressureRow_131, pressureRow_130,
    pressureRow_129, pressureRow_128, pressureRow_127, pressureRow_126, pressureRow_125,
    pressureRow_124, pressureRow_123, pressureRow_122, pressureRow_121, pressureRow_120,
    pressureRow_119, pressureRow_118, pressureRow_117, pressureRow_116, pressureRow_115,
    pressureRow_114, pressureRow_113, pressureRow_112, pressureRow_111, pressureRow_110,
    pressureRow_109, pressureRow_108, pressureRow_107, pressureRow_106, pressureRow_105,
    pressureRow_104, pressureRow_103, pressureRow_102, pressureRow_101, pressureRow_100,
    pressureRow_99, pressureRow_98, pressureRow_97, pressureRow_96, pressureRow_95, pressureRow_94,
    pressureRow_93, pressureRow_92, pressureRow_91, pressureRow_90, pressureRow_89, pressureRow_88,
    pressureRow_87, pressureRow_86, pressureRow_85, pressureRow_84, pressureRow_83, pressureRow_82,
    pressureRow_81, pressureRow_80, pressureRow_79, pressureRow_78, pressureRow_77, pressureRow_76,
    pressureRow_75, pressureRow_74, pressureRow_73, pressureRow_72, pressureRow_71, pressureRow_70,
    pressureRow_69, pressureRow_68, pressureRow_67, pressureRow_66, pressureRow_65, pressureRow_64,
    pressureRow_63, pressureRow_62, pressureRow_61, pressureRow_60, pressureRow_59, pressureRow_58,
    pressureRow_57, pressureRow_56, pressureRow_55, pressureRow_54, pressureRow_53, pressureRow_52,
    pressureRow_51, pressureRow_50, pressureRow_49, pressureRow_48, pressureRow_47, pressureRow_46,
    pressureRow_45, pressureRow_44, pressureRow_43, pressureRow_42, pressureRow_41, pressureRow_40,
    pressureRow_39, pressureRow_38, pressureRow_37, pressureRow_36, pressureRow_35, pressureRow_34,
    pressureRow_33, pressureRow_32, pressureRow_31, pressureRow_30, pressureRow_29, pressureRow_28,
    pressureRow_27, pressureRow_26, pressureRow_25, pressureRow_24, pressureRow_23, pressureRow_22,
    pressureRow_21, pressureRow_20, pressureRow_19, pressureRow_18, pressureRow_17, pressureRow_16,
    pressureRow_15, pressureRow_14, pressureRow_13, pressureRow_12, pressureRow_11, pressureRow_10,
    pressureRow_9, pressureRow_8, pressureRow_7, pressureRow_6, pressureRow_5, pressureRow_4,
    pressureRow_3, pressureRow_2, pressureRow_1, pressureRow_0]

/-- The sum of the data rows of source `3`. -/
def dataSum3 : ℕ :=
  nat_literal_priv% (listRowSum dataList3)

/-- The data rows of source `4` (the radial component of the table) from the last. -/
def dataList4 : List ℕ :=
  [qRow0_300, qRow0_299, qRow0_298, qRow0_297, qRow0_296, qRow0_295, qRow0_294, qRow0_293,
    qRow0_292, qRow0_291, qRow0_290, qRow0_289, qRow0_288, qRow0_287, qRow0_286, qRow0_285,
    qRow0_284, qRow0_283, qRow0_282, qRow0_281, qRow0_280, qRow0_279, qRow0_278, qRow0_277,
    qRow0_276, qRow0_275, qRow0_274, qRow0_273, qRow0_272, qRow0_271, qRow0_270, qRow0_269,
    qRow0_268, qRow0_267, qRow0_266, qRow0_265, qRow0_264, qRow0_263, qRow0_262, qRow0_261,
    qRow0_260, qRow0_259, qRow0_258, qRow0_257, qRow0_256, qRow0_255, qRow0_254, qRow0_253,
    qRow0_252, qRow0_251, qRow0_250, qRow0_249, qRow0_248, qRow0_247, qRow0_246, qRow0_245,
    qRow0_244, qRow0_243, qRow0_242, qRow0_241, qRow0_240, qRow0_239, qRow0_238, qRow0_237,
    qRow0_236, qRow0_235, qRow0_234, qRow0_233, qRow0_232, qRow0_231, qRow0_230, qRow0_229,
    qRow0_228, qRow0_227, qRow0_226, qRow0_225, qRow0_224, qRow0_223, qRow0_222, qRow0_221,
    qRow0_220, qRow0_219, qRow0_218, qRow0_217, qRow0_216, qRow0_215, qRow0_214, qRow0_213,
    qRow0_212, qRow0_211, qRow0_210, qRow0_209, qRow0_208, qRow0_207, qRow0_206, qRow0_205,
    qRow0_204, qRow0_203, qRow0_202, qRow0_201, qRow0_200, qRow0_199, qRow0_198, qRow0_197,
    qRow0_196, qRow0_195, qRow0_194, qRow0_193, qRow0_192, qRow0_191, qRow0_190, qRow0_189,
    qRow0_188, qRow0_187, qRow0_186, qRow0_185, qRow0_184, qRow0_183, qRow0_182, qRow0_181,
    qRow0_180, qRow0_179, qRow0_178, qRow0_177, qRow0_176, qRow0_175, qRow0_174, qRow0_173,
    qRow0_172, qRow0_171, qRow0_170, qRow0_169, qRow0_168, qRow0_167, qRow0_166, qRow0_165,
    qRow0_164, qRow0_163, qRow0_162, qRow0_161, qRow0_160, qRow0_159, qRow0_158, qRow0_157,
    qRow0_156, qRow0_155, qRow0_154, qRow0_153, qRow0_152, qRow0_151, qRow0_150, qRow0_149,
    qRow0_148, qRow0_147, qRow0_146, qRow0_145, qRow0_144, qRow0_143, qRow0_142, qRow0_141,
    qRow0_140, qRow0_139, qRow0_138, qRow0_137, qRow0_136, qRow0_135, qRow0_134, qRow0_133,
    qRow0_132, qRow0_131, qRow0_130, qRow0_129, qRow0_128, qRow0_127, qRow0_126, qRow0_125,
    qRow0_124, qRow0_123, qRow0_122, qRow0_121, qRow0_120, qRow0_119, qRow0_118, qRow0_117,
    qRow0_116, qRow0_115, qRow0_114, qRow0_113, qRow0_112, qRow0_111, qRow0_110, qRow0_109,
    qRow0_108, qRow0_107, qRow0_106, qRow0_105, qRow0_104, qRow0_103, qRow0_102, qRow0_101,
    qRow0_100, qRow0_99, qRow0_98, qRow0_97, qRow0_96, qRow0_95, qRow0_94, qRow0_93, qRow0_92,
    qRow0_91, qRow0_90, qRow0_89, qRow0_88, qRow0_87, qRow0_86, qRow0_85, qRow0_84, qRow0_83,
    qRow0_82, qRow0_81, qRow0_80, qRow0_79, qRow0_78, qRow0_77, qRow0_76, qRow0_75, qRow0_74,
    qRow0_73, qRow0_72, qRow0_71, qRow0_70, qRow0_69, qRow0_68, qRow0_67, qRow0_66, qRow0_65,
    qRow0_64, qRow0_63, qRow0_62, qRow0_61, qRow0_60, qRow0_59, qRow0_58, qRow0_57, qRow0_56,
    qRow0_55, qRow0_54, qRow0_53, qRow0_52, qRow0_51, qRow0_50, qRow0_49, qRow0_48, qRow0_47,
    qRow0_46, qRow0_45, qRow0_44, qRow0_43, qRow0_42, qRow0_41, qRow0_40, qRow0_39, qRow0_38,
    qRow0_37, qRow0_36, qRow0_35, qRow0_34, qRow0_33, qRow0_32, qRow0_31, qRow0_30, qRow0_29,
    qRow0_28, qRow0_27, qRow0_26, qRow0_25, qRow0_24, qRow0_23, qRow0_22, qRow0_21, qRow0_20,
    qRow0_19, qRow0_18, qRow0_17, qRow0_16, qRow0_15, qRow0_14, qRow0_13, qRow0_12, qRow0_11,
    qRow0_10, qRow0_9, qRow0_8, qRow0_7, qRow0_6, qRow0_5, qRow0_4, qRow0_3, qRow0_2, qRow0_1,
    qRow0_0]

/-- The sum of the data rows of source `4`. -/
def dataSum4 : ℕ :=
  nat_literal_priv% (listRowSum dataList4)

/-- The data rows of source `5` (the polar component of the table) from the last. -/
def dataList5 : List ℕ :=
  [qRow1_300, qRow1_299, qRow1_298, qRow1_297, qRow1_296, qRow1_295, qRow1_294, qRow1_293,
    qRow1_292, qRow1_291, qRow1_290, qRow1_289, qRow1_288, qRow1_287, qRow1_286, qRow1_285,
    qRow1_284, qRow1_283, qRow1_282, qRow1_281, qRow1_280, qRow1_279, qRow1_278, qRow1_277,
    qRow1_276, qRow1_275, qRow1_274, qRow1_273, qRow1_272, qRow1_271, qRow1_270, qRow1_269,
    qRow1_268, qRow1_267, qRow1_266, qRow1_265, qRow1_264, qRow1_263, qRow1_262, qRow1_261,
    qRow1_260, qRow1_259, qRow1_258, qRow1_257, qRow1_256, qRow1_255, qRow1_254, qRow1_253,
    qRow1_252, qRow1_251, qRow1_250, qRow1_249, qRow1_248, qRow1_247, qRow1_246, qRow1_245,
    qRow1_244, qRow1_243, qRow1_242, qRow1_241, qRow1_240, qRow1_239, qRow1_238, qRow1_237,
    qRow1_236, qRow1_235, qRow1_234, qRow1_233, qRow1_232, qRow1_231, qRow1_230, qRow1_229,
    qRow1_228, qRow1_227, qRow1_226, qRow1_225, qRow1_224, qRow1_223, qRow1_222, qRow1_221,
    qRow1_220, qRow1_219, qRow1_218, qRow1_217, qRow1_216, qRow1_215, qRow1_214, qRow1_213,
    qRow1_212, qRow1_211, qRow1_210, qRow1_209, qRow1_208, qRow1_207, qRow1_206, qRow1_205,
    qRow1_204, qRow1_203, qRow1_202, qRow1_201, qRow1_200, qRow1_199, qRow1_198, qRow1_197,
    qRow1_196, qRow1_195, qRow1_194, qRow1_193, qRow1_192, qRow1_191, qRow1_190, qRow1_189,
    qRow1_188, qRow1_187, qRow1_186, qRow1_185, qRow1_184, qRow1_183, qRow1_182, qRow1_181,
    qRow1_180, qRow1_179, qRow1_178, qRow1_177, qRow1_176, qRow1_175, qRow1_174, qRow1_173,
    qRow1_172, qRow1_171, qRow1_170, qRow1_169, qRow1_168, qRow1_167, qRow1_166, qRow1_165,
    qRow1_164, qRow1_163, qRow1_162, qRow1_161, qRow1_160, qRow1_159, qRow1_158, qRow1_157,
    qRow1_156, qRow1_155, qRow1_154, qRow1_153, qRow1_152, qRow1_151, qRow1_150, qRow1_149,
    qRow1_148, qRow1_147, qRow1_146, qRow1_145, qRow1_144, qRow1_143, qRow1_142, qRow1_141,
    qRow1_140, qRow1_139, qRow1_138, qRow1_137, qRow1_136, qRow1_135, qRow1_134, qRow1_133,
    qRow1_132, qRow1_131, qRow1_130, qRow1_129, qRow1_128, qRow1_127, qRow1_126, qRow1_125,
    qRow1_124, qRow1_123, qRow1_122, qRow1_121, qRow1_120, qRow1_119, qRow1_118, qRow1_117,
    qRow1_116, qRow1_115, qRow1_114, qRow1_113, qRow1_112, qRow1_111, qRow1_110, qRow1_109,
    qRow1_108, qRow1_107, qRow1_106, qRow1_105, qRow1_104, qRow1_103, qRow1_102, qRow1_101,
    qRow1_100, qRow1_99, qRow1_98, qRow1_97, qRow1_96, qRow1_95, qRow1_94, qRow1_93, qRow1_92,
    qRow1_91, qRow1_90, qRow1_89, qRow1_88, qRow1_87, qRow1_86, qRow1_85, qRow1_84, qRow1_83,
    qRow1_82, qRow1_81, qRow1_80, qRow1_79, qRow1_78, qRow1_77, qRow1_76, qRow1_75, qRow1_74,
    qRow1_73, qRow1_72, qRow1_71, qRow1_70, qRow1_69, qRow1_68, qRow1_67, qRow1_66, qRow1_65,
    qRow1_64, qRow1_63, qRow1_62, qRow1_61, qRow1_60, qRow1_59, qRow1_58, qRow1_57, qRow1_56,
    qRow1_55, qRow1_54, qRow1_53, qRow1_52, qRow1_51, qRow1_50, qRow1_49, qRow1_48, qRow1_47,
    qRow1_46, qRow1_45, qRow1_44, qRow1_43, qRow1_42, qRow1_41, qRow1_40, qRow1_39, qRow1_38,
    qRow1_37, qRow1_36, qRow1_35, qRow1_34, qRow1_33, qRow1_32, qRow1_31, qRow1_30, qRow1_29,
    qRow1_28, qRow1_27, qRow1_26, qRow1_25, qRow1_24, qRow1_23, qRow1_22, qRow1_21, qRow1_20,
    qRow1_19, qRow1_18, qRow1_17, qRow1_16, qRow1_15, qRow1_14, qRow1_13, qRow1_12, qRow1_11,
    qRow1_10, qRow1_9, qRow1_8, qRow1_7, qRow1_6, qRow1_5, qRow1_4, qRow1_3, qRow1_2, qRow1_1,
    qRow1_0]

/-- The sum of the data rows of source `5`. -/
def dataSum5 : ℕ :=
  nat_literal_priv% (listRowSum dataList5)

/-- The data rows of source `6` (the swirl component of the table) from the last. -/
def dataList6 : List ℕ :=
  [qRow2_300, qRow2_299, qRow2_298, qRow2_297, qRow2_296, qRow2_295, qRow2_294, qRow2_293,
    qRow2_292, qRow2_291, qRow2_290, qRow2_289, qRow2_288, qRow2_287, qRow2_286, qRow2_285,
    qRow2_284, qRow2_283, qRow2_282, qRow2_281, qRow2_280, qRow2_279, qRow2_278, qRow2_277,
    qRow2_276, qRow2_275, qRow2_274, qRow2_273, qRow2_272, qRow2_271, qRow2_270, qRow2_269,
    qRow2_268, qRow2_267, qRow2_266, qRow2_265, qRow2_264, qRow2_263, qRow2_262, qRow2_261,
    qRow2_260, qRow2_259, qRow2_258, qRow2_257, qRow2_256, qRow2_255, qRow2_254, qRow2_253,
    qRow2_252, qRow2_251, qRow2_250, qRow2_249, qRow2_248, qRow2_247, qRow2_246, qRow2_245,
    qRow2_244, qRow2_243, qRow2_242, qRow2_241, qRow2_240, qRow2_239, qRow2_238, qRow2_237,
    qRow2_236, qRow2_235, qRow2_234, qRow2_233, qRow2_232, qRow2_231, qRow2_230, qRow2_229,
    qRow2_228, qRow2_227, qRow2_226, qRow2_225, qRow2_224, qRow2_223, qRow2_222, qRow2_221,
    qRow2_220, qRow2_219, qRow2_218, qRow2_217, qRow2_216, qRow2_215, qRow2_214, qRow2_213,
    qRow2_212, qRow2_211, qRow2_210, qRow2_209, qRow2_208, qRow2_207, qRow2_206, qRow2_205,
    qRow2_204, qRow2_203, qRow2_202, qRow2_201, qRow2_200, qRow2_199, qRow2_198, qRow2_197,
    qRow2_196, qRow2_195, qRow2_194, qRow2_193, qRow2_192, qRow2_191, qRow2_190, qRow2_189,
    qRow2_188, qRow2_187, qRow2_186, qRow2_185, qRow2_184, qRow2_183, qRow2_182, qRow2_181,
    qRow2_180, qRow2_179, qRow2_178, qRow2_177, qRow2_176, qRow2_175, qRow2_174, qRow2_173,
    qRow2_172, qRow2_171, qRow2_170, qRow2_169, qRow2_168, qRow2_167, qRow2_166, qRow2_165,
    qRow2_164, qRow2_163, qRow2_162, qRow2_161, qRow2_160, qRow2_159, qRow2_158, qRow2_157,
    qRow2_156, qRow2_155, qRow2_154, qRow2_153, qRow2_152, qRow2_151, qRow2_150, qRow2_149,
    qRow2_148, qRow2_147, qRow2_146, qRow2_145, qRow2_144, qRow2_143, qRow2_142, qRow2_141,
    qRow2_140, qRow2_139, qRow2_138, qRow2_137, qRow2_136, qRow2_135, qRow2_134, qRow2_133,
    qRow2_132, qRow2_131, qRow2_130, qRow2_129, qRow2_128, qRow2_127, qRow2_126, qRow2_125,
    qRow2_124, qRow2_123, qRow2_122, qRow2_121, qRow2_120, qRow2_119, qRow2_118, qRow2_117,
    qRow2_116, qRow2_115, qRow2_114, qRow2_113, qRow2_112, qRow2_111, qRow2_110, qRow2_109,
    qRow2_108, qRow2_107, qRow2_106, qRow2_105, qRow2_104, qRow2_103, qRow2_102, qRow2_101,
    qRow2_100, qRow2_99, qRow2_98, qRow2_97, qRow2_96, qRow2_95, qRow2_94, qRow2_93, qRow2_92,
    qRow2_91, qRow2_90, qRow2_89, qRow2_88, qRow2_87, qRow2_86, qRow2_85, qRow2_84, qRow2_83,
    qRow2_82, qRow2_81, qRow2_80, qRow2_79, qRow2_78, qRow2_77, qRow2_76, qRow2_75, qRow2_74,
    qRow2_73, qRow2_72, qRow2_71, qRow2_70, qRow2_69, qRow2_68, qRow2_67, qRow2_66, qRow2_65,
    qRow2_64, qRow2_63, qRow2_62, qRow2_61, qRow2_60, qRow2_59, qRow2_58, qRow2_57, qRow2_56,
    qRow2_55, qRow2_54, qRow2_53, qRow2_52, qRow2_51, qRow2_50, qRow2_49, qRow2_48, qRow2_47,
    qRow2_46, qRow2_45, qRow2_44, qRow2_43, qRow2_42, qRow2_41, qRow2_40, qRow2_39, qRow2_38,
    qRow2_37, qRow2_36, qRow2_35, qRow2_34, qRow2_33, qRow2_32, qRow2_31, qRow2_30, qRow2_29,
    qRow2_28, qRow2_27, qRow2_26, qRow2_25, qRow2_24, qRow2_23, qRow2_22, qRow2_21, qRow2_20,
    qRow2_19, qRow2_18, qRow2_17, qRow2_16, qRow2_15, qRow2_14, qRow2_13, qRow2_12, qRow2_11,
    qRow2_10, qRow2_9, qRow2_8, qRow2_7, qRow2_6, qRow2_5, qRow2_4, qRow2_3, qRow2_2, qRow2_1,
    qRow2_0]

/-- The sum of the data rows of source `6`. -/
def dataSum6 : ℕ :=
  nat_literal_priv% (listRowSum dataList6)

/-- The data rows of the sources. -/
def dataLists (src : ℕ) : List ℕ :=
  cond (Nat.beq src 0) dataList0 <|
  cond (Nat.beq src 1) dataList1 <|
  cond (Nat.beq src 2) dataList2 <|
  cond (Nat.beq src 3) dataList3 <|
  cond (Nat.beq src 4) dataList4 <|
  cond (Nat.beq src 5) dataList5 <|
  dataList6

/-- The sums of the data rows of the sources. -/
def dataSums (src : ℕ) : ℕ :=
  cond (Nat.beq src 0) dataSum0 <|
  cond (Nat.beq src 1) dataSum1 <|
  cond (Nat.beq src 2) dataSum2 <|
  cond (Nat.beq src 3) dataSum3 <|
  cond (Nat.beq src 4) dataSum4 <|
  cond (Nat.beq src 5) dataSum5 <|
  dataSum6

end NavierStokes.Nonuniqueness.Shifted.Upper
