/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches00
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches01
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches02
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches03
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches04
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches05
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches06
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches07
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches08
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches09
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches10
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches11
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Batches12
import Mathlib.Tactic.IntervalCases

/-!
# Every node of the mesh passes the tests of the pairings of the odd residual columns

## Motivation

The modules `Nodes0000.lean` to `Nodes1003.lean` of the family for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
test 8 nodes of the mesh `2008` each, with a stored value for each node. Which single
function gives the stored value of a node, and does every node pass with it?

## The idea

`nodeBatch t` selects the stored values of the module `t` by a tree of comparisons, and
`storedNode a` is the value at the place `a % 8` of the module `a / 8`. The kernel
tests of the 8032 nodes are put together by cases on the module; no number is evaluated
here.

## Main results

One example (the November data).

* `nodeBatch`, `storedNode`: the stored values of all nodes as functions.
* `node_checks`: `NodeChecks a (storedNode a)` for every `a < 8032`.

## Relations

`NodeChecks` (`NodeCheck.lean`); `nodeBatch<t>` and `nodeBatch<t>_check` are those of
`Batches00.lean` to `Batches12.lean`.

## What stays open

That the passed tests enclose the three kinds of integrals is not part of this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored values of the nodes `8 t, …, 8 t + 7`, `t < 1004`, as a
function of the place in the module. -/
def nodeBatch (t : ℕ) : ℕ → ℕ :=
  (nat_tree% [
    nodeBatch0000, nodeBatch0001, nodeBatch0002, nodeBatch0003, nodeBatch0004, nodeBatch0005,
    nodeBatch0006, nodeBatch0007, nodeBatch0008, nodeBatch0009, nodeBatch0010, nodeBatch0011,
    nodeBatch0012, nodeBatch0013, nodeBatch0014, nodeBatch0015, nodeBatch0016, nodeBatch0017,
    nodeBatch0018, nodeBatch0019, nodeBatch0020, nodeBatch0021, nodeBatch0022, nodeBatch0023,
    nodeBatch0024, nodeBatch0025, nodeBatch0026, nodeBatch0027, nodeBatch0028, nodeBatch0029,
    nodeBatch0030, nodeBatch0031, nodeBatch0032, nodeBatch0033, nodeBatch0034, nodeBatch0035,
    nodeBatch0036, nodeBatch0037, nodeBatch0038, nodeBatch0039, nodeBatch0040, nodeBatch0041,
    nodeBatch0042, nodeBatch0043, nodeBatch0044, nodeBatch0045, nodeBatch0046, nodeBatch0047,
    nodeBatch0048, nodeBatch0049, nodeBatch0050, nodeBatch0051, nodeBatch0052, nodeBatch0053,
    nodeBatch0054, nodeBatch0055, nodeBatch0056, nodeBatch0057, nodeBatch0058, nodeBatch0059,
    nodeBatch0060, nodeBatch0061, nodeBatch0062, nodeBatch0063, nodeBatch0064, nodeBatch0065,
    nodeBatch0066, nodeBatch0067, nodeBatch0068, nodeBatch0069, nodeBatch0070, nodeBatch0071,
    nodeBatch0072, nodeBatch0073, nodeBatch0074, nodeBatch0075, nodeBatch0076, nodeBatch0077,
    nodeBatch0078, nodeBatch0079, nodeBatch0080, nodeBatch0081, nodeBatch0082, nodeBatch0083,
    nodeBatch0084, nodeBatch0085, nodeBatch0086, nodeBatch0087, nodeBatch0088, nodeBatch0089,
    nodeBatch0090, nodeBatch0091, nodeBatch0092, nodeBatch0093, nodeBatch0094, nodeBatch0095,
    nodeBatch0096, nodeBatch0097, nodeBatch0098, nodeBatch0099, nodeBatch0100, nodeBatch0101,
    nodeBatch0102, nodeBatch0103, nodeBatch0104, nodeBatch0105, nodeBatch0106, nodeBatch0107,
    nodeBatch0108, nodeBatch0109, nodeBatch0110, nodeBatch0111, nodeBatch0112, nodeBatch0113,
    nodeBatch0114, nodeBatch0115, nodeBatch0116, nodeBatch0117, nodeBatch0118, nodeBatch0119,
    nodeBatch0120, nodeBatch0121, nodeBatch0122, nodeBatch0123, nodeBatch0124, nodeBatch0125,
    nodeBatch0126, nodeBatch0127, nodeBatch0128, nodeBatch0129, nodeBatch0130, nodeBatch0131,
    nodeBatch0132, nodeBatch0133, nodeBatch0134, nodeBatch0135, nodeBatch0136, nodeBatch0137,
    nodeBatch0138, nodeBatch0139, nodeBatch0140, nodeBatch0141, nodeBatch0142, nodeBatch0143,
    nodeBatch0144, nodeBatch0145, nodeBatch0146, nodeBatch0147, nodeBatch0148, nodeBatch0149,
    nodeBatch0150, nodeBatch0151, nodeBatch0152, nodeBatch0153, nodeBatch0154, nodeBatch0155,
    nodeBatch0156, nodeBatch0157, nodeBatch0158, nodeBatch0159, nodeBatch0160, nodeBatch0161,
    nodeBatch0162, nodeBatch0163, nodeBatch0164, nodeBatch0165, nodeBatch0166, nodeBatch0167,
    nodeBatch0168, nodeBatch0169, nodeBatch0170, nodeBatch0171, nodeBatch0172, nodeBatch0173,
    nodeBatch0174, nodeBatch0175, nodeBatch0176, nodeBatch0177, nodeBatch0178, nodeBatch0179,
    nodeBatch0180, nodeBatch0181, nodeBatch0182, nodeBatch0183, nodeBatch0184, nodeBatch0185,
    nodeBatch0186, nodeBatch0187, nodeBatch0188, nodeBatch0189, nodeBatch0190, nodeBatch0191,
    nodeBatch0192, nodeBatch0193, nodeBatch0194, nodeBatch0195, nodeBatch0196, nodeBatch0197,
    nodeBatch0198, nodeBatch0199, nodeBatch0200, nodeBatch0201, nodeBatch0202, nodeBatch0203,
    nodeBatch0204, nodeBatch0205, nodeBatch0206, nodeBatch0207, nodeBatch0208, nodeBatch0209,
    nodeBatch0210, nodeBatch0211, nodeBatch0212, nodeBatch0213, nodeBatch0214, nodeBatch0215,
    nodeBatch0216, nodeBatch0217, nodeBatch0218, nodeBatch0219, nodeBatch0220, nodeBatch0221,
    nodeBatch0222, nodeBatch0223, nodeBatch0224, nodeBatch0225, nodeBatch0226, nodeBatch0227,
    nodeBatch0228, nodeBatch0229, nodeBatch0230, nodeBatch0231, nodeBatch0232, nodeBatch0233,
    nodeBatch0234, nodeBatch0235, nodeBatch0236, nodeBatch0237, nodeBatch0238, nodeBatch0239,
    nodeBatch0240, nodeBatch0241, nodeBatch0242, nodeBatch0243, nodeBatch0244, nodeBatch0245,
    nodeBatch0246, nodeBatch0247, nodeBatch0248, nodeBatch0249, nodeBatch0250, nodeBatch0251,
    nodeBatch0252, nodeBatch0253, nodeBatch0254, nodeBatch0255, nodeBatch0256, nodeBatch0257,
    nodeBatch0258, nodeBatch0259, nodeBatch0260, nodeBatch0261, nodeBatch0262, nodeBatch0263,
    nodeBatch0264, nodeBatch0265, nodeBatch0266, nodeBatch0267, nodeBatch0268, nodeBatch0269,
    nodeBatch0270, nodeBatch0271, nodeBatch0272, nodeBatch0273, nodeBatch0274, nodeBatch0275,
    nodeBatch0276, nodeBatch0277, nodeBatch0278, nodeBatch0279, nodeBatch0280, nodeBatch0281,
    nodeBatch0282, nodeBatch0283, nodeBatch0284, nodeBatch0285, nodeBatch0286, nodeBatch0287,
    nodeBatch0288, nodeBatch0289, nodeBatch0290, nodeBatch0291, nodeBatch0292, nodeBatch0293,
    nodeBatch0294, nodeBatch0295, nodeBatch0296, nodeBatch0297, nodeBatch0298, nodeBatch0299,
    nodeBatch0300, nodeBatch0301, nodeBatch0302, nodeBatch0303, nodeBatch0304, nodeBatch0305,
    nodeBatch0306, nodeBatch0307, nodeBatch0308, nodeBatch0309, nodeBatch0310, nodeBatch0311,
    nodeBatch0312, nodeBatch0313, nodeBatch0314, nodeBatch0315, nodeBatch0316, nodeBatch0317,
    nodeBatch0318, nodeBatch0319, nodeBatch0320, nodeBatch0321, nodeBatch0322, nodeBatch0323,
    nodeBatch0324, nodeBatch0325, nodeBatch0326, nodeBatch0327, nodeBatch0328, nodeBatch0329,
    nodeBatch0330, nodeBatch0331, nodeBatch0332, nodeBatch0333, nodeBatch0334, nodeBatch0335,
    nodeBatch0336, nodeBatch0337, nodeBatch0338, nodeBatch0339, nodeBatch0340, nodeBatch0341,
    nodeBatch0342, nodeBatch0343, nodeBatch0344, nodeBatch0345, nodeBatch0346, nodeBatch0347,
    nodeBatch0348, nodeBatch0349, nodeBatch0350, nodeBatch0351, nodeBatch0352, nodeBatch0353,
    nodeBatch0354, nodeBatch0355, nodeBatch0356, nodeBatch0357, nodeBatch0358, nodeBatch0359,
    nodeBatch0360, nodeBatch0361, nodeBatch0362, nodeBatch0363, nodeBatch0364, nodeBatch0365,
    nodeBatch0366, nodeBatch0367, nodeBatch0368, nodeBatch0369, nodeBatch0370, nodeBatch0371,
    nodeBatch0372, nodeBatch0373, nodeBatch0374, nodeBatch0375, nodeBatch0376, nodeBatch0377,
    nodeBatch0378, nodeBatch0379, nodeBatch0380, nodeBatch0381, nodeBatch0382, nodeBatch0383,
    nodeBatch0384, nodeBatch0385, nodeBatch0386, nodeBatch0387, nodeBatch0388, nodeBatch0389,
    nodeBatch0390, nodeBatch0391, nodeBatch0392, nodeBatch0393, nodeBatch0394, nodeBatch0395,
    nodeBatch0396, nodeBatch0397, nodeBatch0398, nodeBatch0399, nodeBatch0400, nodeBatch0401,
    nodeBatch0402, nodeBatch0403, nodeBatch0404, nodeBatch0405, nodeBatch0406, nodeBatch0407,
    nodeBatch0408, nodeBatch0409, nodeBatch0410, nodeBatch0411, nodeBatch0412, nodeBatch0413,
    nodeBatch0414, nodeBatch0415, nodeBatch0416, nodeBatch0417, nodeBatch0418, nodeBatch0419,
    nodeBatch0420, nodeBatch0421, nodeBatch0422, nodeBatch0423, nodeBatch0424, nodeBatch0425,
    nodeBatch0426, nodeBatch0427, nodeBatch0428, nodeBatch0429, nodeBatch0430, nodeBatch0431,
    nodeBatch0432, nodeBatch0433, nodeBatch0434, nodeBatch0435, nodeBatch0436, nodeBatch0437,
    nodeBatch0438, nodeBatch0439, nodeBatch0440, nodeBatch0441, nodeBatch0442, nodeBatch0443,
    nodeBatch0444, nodeBatch0445, nodeBatch0446, nodeBatch0447, nodeBatch0448, nodeBatch0449,
    nodeBatch0450, nodeBatch0451, nodeBatch0452, nodeBatch0453, nodeBatch0454, nodeBatch0455,
    nodeBatch0456, nodeBatch0457, nodeBatch0458, nodeBatch0459, nodeBatch0460, nodeBatch0461,
    nodeBatch0462, nodeBatch0463, nodeBatch0464, nodeBatch0465, nodeBatch0466, nodeBatch0467,
    nodeBatch0468, nodeBatch0469, nodeBatch0470, nodeBatch0471, nodeBatch0472, nodeBatch0473,
    nodeBatch0474, nodeBatch0475, nodeBatch0476, nodeBatch0477, nodeBatch0478, nodeBatch0479,
    nodeBatch0480, nodeBatch0481, nodeBatch0482, nodeBatch0483, nodeBatch0484, nodeBatch0485,
    nodeBatch0486, nodeBatch0487, nodeBatch0488, nodeBatch0489, nodeBatch0490, nodeBatch0491,
    nodeBatch0492, nodeBatch0493, nodeBatch0494, nodeBatch0495, nodeBatch0496, nodeBatch0497,
    nodeBatch0498, nodeBatch0499, nodeBatch0500, nodeBatch0501, nodeBatch0502, nodeBatch0503,
    nodeBatch0504, nodeBatch0505, nodeBatch0506, nodeBatch0507, nodeBatch0508, nodeBatch0509,
    nodeBatch0510, nodeBatch0511, nodeBatch0512, nodeBatch0513, nodeBatch0514, nodeBatch0515,
    nodeBatch0516, nodeBatch0517, nodeBatch0518, nodeBatch0519, nodeBatch0520, nodeBatch0521,
    nodeBatch0522, nodeBatch0523, nodeBatch0524, nodeBatch0525, nodeBatch0526, nodeBatch0527,
    nodeBatch0528, nodeBatch0529, nodeBatch0530, nodeBatch0531, nodeBatch0532, nodeBatch0533,
    nodeBatch0534, nodeBatch0535, nodeBatch0536, nodeBatch0537, nodeBatch0538, nodeBatch0539,
    nodeBatch0540, nodeBatch0541, nodeBatch0542, nodeBatch0543, nodeBatch0544, nodeBatch0545,
    nodeBatch0546, nodeBatch0547, nodeBatch0548, nodeBatch0549, nodeBatch0550, nodeBatch0551,
    nodeBatch0552, nodeBatch0553, nodeBatch0554, nodeBatch0555, nodeBatch0556, nodeBatch0557,
    nodeBatch0558, nodeBatch0559, nodeBatch0560, nodeBatch0561, nodeBatch0562, nodeBatch0563,
    nodeBatch0564, nodeBatch0565, nodeBatch0566, nodeBatch0567, nodeBatch0568, nodeBatch0569,
    nodeBatch0570, nodeBatch0571, nodeBatch0572, nodeBatch0573, nodeBatch0574, nodeBatch0575,
    nodeBatch0576, nodeBatch0577, nodeBatch0578, nodeBatch0579, nodeBatch0580, nodeBatch0581,
    nodeBatch0582, nodeBatch0583, nodeBatch0584, nodeBatch0585, nodeBatch0586, nodeBatch0587,
    nodeBatch0588, nodeBatch0589, nodeBatch0590, nodeBatch0591, nodeBatch0592, nodeBatch0593,
    nodeBatch0594, nodeBatch0595, nodeBatch0596, nodeBatch0597, nodeBatch0598, nodeBatch0599,
    nodeBatch0600, nodeBatch0601, nodeBatch0602, nodeBatch0603, nodeBatch0604, nodeBatch0605,
    nodeBatch0606, nodeBatch0607, nodeBatch0608, nodeBatch0609, nodeBatch0610, nodeBatch0611,
    nodeBatch0612, nodeBatch0613, nodeBatch0614, nodeBatch0615, nodeBatch0616, nodeBatch0617,
    nodeBatch0618, nodeBatch0619, nodeBatch0620, nodeBatch0621, nodeBatch0622, nodeBatch0623,
    nodeBatch0624, nodeBatch0625, nodeBatch0626, nodeBatch0627, nodeBatch0628, nodeBatch0629,
    nodeBatch0630, nodeBatch0631, nodeBatch0632, nodeBatch0633, nodeBatch0634, nodeBatch0635,
    nodeBatch0636, nodeBatch0637, nodeBatch0638, nodeBatch0639, nodeBatch0640, nodeBatch0641,
    nodeBatch0642, nodeBatch0643, nodeBatch0644, nodeBatch0645, nodeBatch0646, nodeBatch0647,
    nodeBatch0648, nodeBatch0649, nodeBatch0650, nodeBatch0651, nodeBatch0652, nodeBatch0653,
    nodeBatch0654, nodeBatch0655, nodeBatch0656, nodeBatch0657, nodeBatch0658, nodeBatch0659,
    nodeBatch0660, nodeBatch0661, nodeBatch0662, nodeBatch0663, nodeBatch0664, nodeBatch0665,
    nodeBatch0666, nodeBatch0667, nodeBatch0668, nodeBatch0669, nodeBatch0670, nodeBatch0671,
    nodeBatch0672, nodeBatch0673, nodeBatch0674, nodeBatch0675, nodeBatch0676, nodeBatch0677,
    nodeBatch0678, nodeBatch0679, nodeBatch0680, nodeBatch0681, nodeBatch0682, nodeBatch0683,
    nodeBatch0684, nodeBatch0685, nodeBatch0686, nodeBatch0687, nodeBatch0688, nodeBatch0689,
    nodeBatch0690, nodeBatch0691, nodeBatch0692, nodeBatch0693, nodeBatch0694, nodeBatch0695,
    nodeBatch0696, nodeBatch0697, nodeBatch0698, nodeBatch0699, nodeBatch0700, nodeBatch0701,
    nodeBatch0702, nodeBatch0703, nodeBatch0704, nodeBatch0705, nodeBatch0706, nodeBatch0707,
    nodeBatch0708, nodeBatch0709, nodeBatch0710, nodeBatch0711, nodeBatch0712, nodeBatch0713,
    nodeBatch0714, nodeBatch0715, nodeBatch0716, nodeBatch0717, nodeBatch0718, nodeBatch0719,
    nodeBatch0720, nodeBatch0721, nodeBatch0722, nodeBatch0723, nodeBatch0724, nodeBatch0725,
    nodeBatch0726, nodeBatch0727, nodeBatch0728, nodeBatch0729, nodeBatch0730, nodeBatch0731,
    nodeBatch0732, nodeBatch0733, nodeBatch0734, nodeBatch0735, nodeBatch0736, nodeBatch0737,
    nodeBatch0738, nodeBatch0739, nodeBatch0740, nodeBatch0741, nodeBatch0742, nodeBatch0743,
    nodeBatch0744, nodeBatch0745, nodeBatch0746, nodeBatch0747, nodeBatch0748, nodeBatch0749,
    nodeBatch0750, nodeBatch0751, nodeBatch0752, nodeBatch0753, nodeBatch0754, nodeBatch0755,
    nodeBatch0756, nodeBatch0757, nodeBatch0758, nodeBatch0759, nodeBatch0760, nodeBatch0761,
    nodeBatch0762, nodeBatch0763, nodeBatch0764, nodeBatch0765, nodeBatch0766, nodeBatch0767,
    nodeBatch0768, nodeBatch0769, nodeBatch0770, nodeBatch0771, nodeBatch0772, nodeBatch0773,
    nodeBatch0774, nodeBatch0775, nodeBatch0776, nodeBatch0777, nodeBatch0778, nodeBatch0779,
    nodeBatch0780, nodeBatch0781, nodeBatch0782, nodeBatch0783, nodeBatch0784, nodeBatch0785,
    nodeBatch0786, nodeBatch0787, nodeBatch0788, nodeBatch0789, nodeBatch0790, nodeBatch0791,
    nodeBatch0792, nodeBatch0793, nodeBatch0794, nodeBatch0795, nodeBatch0796, nodeBatch0797,
    nodeBatch0798, nodeBatch0799, nodeBatch0800, nodeBatch0801, nodeBatch0802, nodeBatch0803,
    nodeBatch0804, nodeBatch0805, nodeBatch0806, nodeBatch0807, nodeBatch0808, nodeBatch0809,
    nodeBatch0810, nodeBatch0811, nodeBatch0812, nodeBatch0813, nodeBatch0814, nodeBatch0815,
    nodeBatch0816, nodeBatch0817, nodeBatch0818, nodeBatch0819, nodeBatch0820, nodeBatch0821,
    nodeBatch0822, nodeBatch0823, nodeBatch0824, nodeBatch0825, nodeBatch0826, nodeBatch0827,
    nodeBatch0828, nodeBatch0829, nodeBatch0830, nodeBatch0831, nodeBatch0832, nodeBatch0833,
    nodeBatch0834, nodeBatch0835, nodeBatch0836, nodeBatch0837, nodeBatch0838, nodeBatch0839,
    nodeBatch0840, nodeBatch0841, nodeBatch0842, nodeBatch0843, nodeBatch0844, nodeBatch0845,
    nodeBatch0846, nodeBatch0847, nodeBatch0848, nodeBatch0849, nodeBatch0850, nodeBatch0851,
    nodeBatch0852, nodeBatch0853, nodeBatch0854, nodeBatch0855, nodeBatch0856, nodeBatch0857,
    nodeBatch0858, nodeBatch0859, nodeBatch0860, nodeBatch0861, nodeBatch0862, nodeBatch0863,
    nodeBatch0864, nodeBatch0865, nodeBatch0866, nodeBatch0867, nodeBatch0868, nodeBatch0869,
    nodeBatch0870, nodeBatch0871, nodeBatch0872, nodeBatch0873, nodeBatch0874, nodeBatch0875,
    nodeBatch0876, nodeBatch0877, nodeBatch0878, nodeBatch0879, nodeBatch0880, nodeBatch0881,
    nodeBatch0882, nodeBatch0883, nodeBatch0884, nodeBatch0885, nodeBatch0886, nodeBatch0887,
    nodeBatch0888, nodeBatch0889, nodeBatch0890, nodeBatch0891, nodeBatch0892, nodeBatch0893,
    nodeBatch0894, nodeBatch0895, nodeBatch0896, nodeBatch0897, nodeBatch0898, nodeBatch0899,
    nodeBatch0900, nodeBatch0901, nodeBatch0902, nodeBatch0903, nodeBatch0904, nodeBatch0905,
    nodeBatch0906, nodeBatch0907, nodeBatch0908, nodeBatch0909, nodeBatch0910, nodeBatch0911,
    nodeBatch0912, nodeBatch0913, nodeBatch0914, nodeBatch0915, nodeBatch0916, nodeBatch0917,
    nodeBatch0918, nodeBatch0919, nodeBatch0920, nodeBatch0921, nodeBatch0922, nodeBatch0923,
    nodeBatch0924, nodeBatch0925, nodeBatch0926, nodeBatch0927, nodeBatch0928, nodeBatch0929,
    nodeBatch0930, nodeBatch0931, nodeBatch0932, nodeBatch0933, nodeBatch0934, nodeBatch0935,
    nodeBatch0936, nodeBatch0937, nodeBatch0938, nodeBatch0939, nodeBatch0940, nodeBatch0941,
    nodeBatch0942, nodeBatch0943, nodeBatch0944, nodeBatch0945, nodeBatch0946, nodeBatch0947,
    nodeBatch0948, nodeBatch0949, nodeBatch0950, nodeBatch0951, nodeBatch0952, nodeBatch0953,
    nodeBatch0954, nodeBatch0955, nodeBatch0956, nodeBatch0957, nodeBatch0958, nodeBatch0959,
    nodeBatch0960, nodeBatch0961, nodeBatch0962, nodeBatch0963, nodeBatch0964, nodeBatch0965,
    nodeBatch0966, nodeBatch0967, nodeBatch0968, nodeBatch0969, nodeBatch0970, nodeBatch0971,
    nodeBatch0972, nodeBatch0973, nodeBatch0974, nodeBatch0975, nodeBatch0976, nodeBatch0977,
    nodeBatch0978, nodeBatch0979, nodeBatch0980, nodeBatch0981, nodeBatch0982, nodeBatch0983,
    nodeBatch0984, nodeBatch0985, nodeBatch0986, nodeBatch0987, nodeBatch0988, nodeBatch0989,
    nodeBatch0990, nodeBatch0991, nodeBatch0992, nodeBatch0993, nodeBatch0994, nodeBatch0995,
    nodeBatch0996, nodeBatch0997, nodeBatch0998, nodeBatch0999, nodeBatch1000, nodeBatch1001,
    nodeBatch1002, nodeBatch1003]) t

/-- The stored value of the node `a` of the mesh `2008`: `54` signed slots of width
`96`. -/
def storedNode (a : ℕ) : ℕ := nodeBatch (a / 8) (a % 8)

/-- **Every node of the mesh `2008` passes its two tests with its stored value**: the
kernel tests of the family, as one statement. -/
theorem node_checks {a : ℕ} (ha : a < 8032) : NodeChecks a (storedNode a) := by
  have key : ∀ t < 1004, ∀ i < 8,
      NodeChecks (8 * t + i) (nodeBatch t i) := by
    intro t ht
    interval_cases t
    · exact fun i hi ↦ nodeBatch0000_check hi
    · exact fun i hi ↦ nodeBatch0001_check hi
    · exact fun i hi ↦ nodeBatch0002_check hi
    · exact fun i hi ↦ nodeBatch0003_check hi
    · exact fun i hi ↦ nodeBatch0004_check hi
    · exact fun i hi ↦ nodeBatch0005_check hi
    · exact fun i hi ↦ nodeBatch0006_check hi
    · exact fun i hi ↦ nodeBatch0007_check hi
    · exact fun i hi ↦ nodeBatch0008_check hi
    · exact fun i hi ↦ nodeBatch0009_check hi
    · exact fun i hi ↦ nodeBatch0010_check hi
    · exact fun i hi ↦ nodeBatch0011_check hi
    · exact fun i hi ↦ nodeBatch0012_check hi
    · exact fun i hi ↦ nodeBatch0013_check hi
    · exact fun i hi ↦ nodeBatch0014_check hi
    · exact fun i hi ↦ nodeBatch0015_check hi
    · exact fun i hi ↦ nodeBatch0016_check hi
    · exact fun i hi ↦ nodeBatch0017_check hi
    · exact fun i hi ↦ nodeBatch0018_check hi
    · exact fun i hi ↦ nodeBatch0019_check hi
    · exact fun i hi ↦ nodeBatch0020_check hi
    · exact fun i hi ↦ nodeBatch0021_check hi
    · exact fun i hi ↦ nodeBatch0022_check hi
    · exact fun i hi ↦ nodeBatch0023_check hi
    · exact fun i hi ↦ nodeBatch0024_check hi
    · exact fun i hi ↦ nodeBatch0025_check hi
    · exact fun i hi ↦ nodeBatch0026_check hi
    · exact fun i hi ↦ nodeBatch0027_check hi
    · exact fun i hi ↦ nodeBatch0028_check hi
    · exact fun i hi ↦ nodeBatch0029_check hi
    · exact fun i hi ↦ nodeBatch0030_check hi
    · exact fun i hi ↦ nodeBatch0031_check hi
    · exact fun i hi ↦ nodeBatch0032_check hi
    · exact fun i hi ↦ nodeBatch0033_check hi
    · exact fun i hi ↦ nodeBatch0034_check hi
    · exact fun i hi ↦ nodeBatch0035_check hi
    · exact fun i hi ↦ nodeBatch0036_check hi
    · exact fun i hi ↦ nodeBatch0037_check hi
    · exact fun i hi ↦ nodeBatch0038_check hi
    · exact fun i hi ↦ nodeBatch0039_check hi
    · exact fun i hi ↦ nodeBatch0040_check hi
    · exact fun i hi ↦ nodeBatch0041_check hi
    · exact fun i hi ↦ nodeBatch0042_check hi
    · exact fun i hi ↦ nodeBatch0043_check hi
    · exact fun i hi ↦ nodeBatch0044_check hi
    · exact fun i hi ↦ nodeBatch0045_check hi
    · exact fun i hi ↦ nodeBatch0046_check hi
    · exact fun i hi ↦ nodeBatch0047_check hi
    · exact fun i hi ↦ nodeBatch0048_check hi
    · exact fun i hi ↦ nodeBatch0049_check hi
    · exact fun i hi ↦ nodeBatch0050_check hi
    · exact fun i hi ↦ nodeBatch0051_check hi
    · exact fun i hi ↦ nodeBatch0052_check hi
    · exact fun i hi ↦ nodeBatch0053_check hi
    · exact fun i hi ↦ nodeBatch0054_check hi
    · exact fun i hi ↦ nodeBatch0055_check hi
    · exact fun i hi ↦ nodeBatch0056_check hi
    · exact fun i hi ↦ nodeBatch0057_check hi
    · exact fun i hi ↦ nodeBatch0058_check hi
    · exact fun i hi ↦ nodeBatch0059_check hi
    · exact fun i hi ↦ nodeBatch0060_check hi
    · exact fun i hi ↦ nodeBatch0061_check hi
    · exact fun i hi ↦ nodeBatch0062_check hi
    · exact fun i hi ↦ nodeBatch0063_check hi
    · exact fun i hi ↦ nodeBatch0064_check hi
    · exact fun i hi ↦ nodeBatch0065_check hi
    · exact fun i hi ↦ nodeBatch0066_check hi
    · exact fun i hi ↦ nodeBatch0067_check hi
    · exact fun i hi ↦ nodeBatch0068_check hi
    · exact fun i hi ↦ nodeBatch0069_check hi
    · exact fun i hi ↦ nodeBatch0070_check hi
    · exact fun i hi ↦ nodeBatch0071_check hi
    · exact fun i hi ↦ nodeBatch0072_check hi
    · exact fun i hi ↦ nodeBatch0073_check hi
    · exact fun i hi ↦ nodeBatch0074_check hi
    · exact fun i hi ↦ nodeBatch0075_check hi
    · exact fun i hi ↦ nodeBatch0076_check hi
    · exact fun i hi ↦ nodeBatch0077_check hi
    · exact fun i hi ↦ nodeBatch0078_check hi
    · exact fun i hi ↦ nodeBatch0079_check hi
    · exact fun i hi ↦ nodeBatch0080_check hi
    · exact fun i hi ↦ nodeBatch0081_check hi
    · exact fun i hi ↦ nodeBatch0082_check hi
    · exact fun i hi ↦ nodeBatch0083_check hi
    · exact fun i hi ↦ nodeBatch0084_check hi
    · exact fun i hi ↦ nodeBatch0085_check hi
    · exact fun i hi ↦ nodeBatch0086_check hi
    · exact fun i hi ↦ nodeBatch0087_check hi
    · exact fun i hi ↦ nodeBatch0088_check hi
    · exact fun i hi ↦ nodeBatch0089_check hi
    · exact fun i hi ↦ nodeBatch0090_check hi
    · exact fun i hi ↦ nodeBatch0091_check hi
    · exact fun i hi ↦ nodeBatch0092_check hi
    · exact fun i hi ↦ nodeBatch0093_check hi
    · exact fun i hi ↦ nodeBatch0094_check hi
    · exact fun i hi ↦ nodeBatch0095_check hi
    · exact fun i hi ↦ nodeBatch0096_check hi
    · exact fun i hi ↦ nodeBatch0097_check hi
    · exact fun i hi ↦ nodeBatch0098_check hi
    · exact fun i hi ↦ nodeBatch0099_check hi
    · exact fun i hi ↦ nodeBatch0100_check hi
    · exact fun i hi ↦ nodeBatch0101_check hi
    · exact fun i hi ↦ nodeBatch0102_check hi
    · exact fun i hi ↦ nodeBatch0103_check hi
    · exact fun i hi ↦ nodeBatch0104_check hi
    · exact fun i hi ↦ nodeBatch0105_check hi
    · exact fun i hi ↦ nodeBatch0106_check hi
    · exact fun i hi ↦ nodeBatch0107_check hi
    · exact fun i hi ↦ nodeBatch0108_check hi
    · exact fun i hi ↦ nodeBatch0109_check hi
    · exact fun i hi ↦ nodeBatch0110_check hi
    · exact fun i hi ↦ nodeBatch0111_check hi
    · exact fun i hi ↦ nodeBatch0112_check hi
    · exact fun i hi ↦ nodeBatch0113_check hi
    · exact fun i hi ↦ nodeBatch0114_check hi
    · exact fun i hi ↦ nodeBatch0115_check hi
    · exact fun i hi ↦ nodeBatch0116_check hi
    · exact fun i hi ↦ nodeBatch0117_check hi
    · exact fun i hi ↦ nodeBatch0118_check hi
    · exact fun i hi ↦ nodeBatch0119_check hi
    · exact fun i hi ↦ nodeBatch0120_check hi
    · exact fun i hi ↦ nodeBatch0121_check hi
    · exact fun i hi ↦ nodeBatch0122_check hi
    · exact fun i hi ↦ nodeBatch0123_check hi
    · exact fun i hi ↦ nodeBatch0124_check hi
    · exact fun i hi ↦ nodeBatch0125_check hi
    · exact fun i hi ↦ nodeBatch0126_check hi
    · exact fun i hi ↦ nodeBatch0127_check hi
    · exact fun i hi ↦ nodeBatch0128_check hi
    · exact fun i hi ↦ nodeBatch0129_check hi
    · exact fun i hi ↦ nodeBatch0130_check hi
    · exact fun i hi ↦ nodeBatch0131_check hi
    · exact fun i hi ↦ nodeBatch0132_check hi
    · exact fun i hi ↦ nodeBatch0133_check hi
    · exact fun i hi ↦ nodeBatch0134_check hi
    · exact fun i hi ↦ nodeBatch0135_check hi
    · exact fun i hi ↦ nodeBatch0136_check hi
    · exact fun i hi ↦ nodeBatch0137_check hi
    · exact fun i hi ↦ nodeBatch0138_check hi
    · exact fun i hi ↦ nodeBatch0139_check hi
    · exact fun i hi ↦ nodeBatch0140_check hi
    · exact fun i hi ↦ nodeBatch0141_check hi
    · exact fun i hi ↦ nodeBatch0142_check hi
    · exact fun i hi ↦ nodeBatch0143_check hi
    · exact fun i hi ↦ nodeBatch0144_check hi
    · exact fun i hi ↦ nodeBatch0145_check hi
    · exact fun i hi ↦ nodeBatch0146_check hi
    · exact fun i hi ↦ nodeBatch0147_check hi
    · exact fun i hi ↦ nodeBatch0148_check hi
    · exact fun i hi ↦ nodeBatch0149_check hi
    · exact fun i hi ↦ nodeBatch0150_check hi
    · exact fun i hi ↦ nodeBatch0151_check hi
    · exact fun i hi ↦ nodeBatch0152_check hi
    · exact fun i hi ↦ nodeBatch0153_check hi
    · exact fun i hi ↦ nodeBatch0154_check hi
    · exact fun i hi ↦ nodeBatch0155_check hi
    · exact fun i hi ↦ nodeBatch0156_check hi
    · exact fun i hi ↦ nodeBatch0157_check hi
    · exact fun i hi ↦ nodeBatch0158_check hi
    · exact fun i hi ↦ nodeBatch0159_check hi
    · exact fun i hi ↦ nodeBatch0160_check hi
    · exact fun i hi ↦ nodeBatch0161_check hi
    · exact fun i hi ↦ nodeBatch0162_check hi
    · exact fun i hi ↦ nodeBatch0163_check hi
    · exact fun i hi ↦ nodeBatch0164_check hi
    · exact fun i hi ↦ nodeBatch0165_check hi
    · exact fun i hi ↦ nodeBatch0166_check hi
    · exact fun i hi ↦ nodeBatch0167_check hi
    · exact fun i hi ↦ nodeBatch0168_check hi
    · exact fun i hi ↦ nodeBatch0169_check hi
    · exact fun i hi ↦ nodeBatch0170_check hi
    · exact fun i hi ↦ nodeBatch0171_check hi
    · exact fun i hi ↦ nodeBatch0172_check hi
    · exact fun i hi ↦ nodeBatch0173_check hi
    · exact fun i hi ↦ nodeBatch0174_check hi
    · exact fun i hi ↦ nodeBatch0175_check hi
    · exact fun i hi ↦ nodeBatch0176_check hi
    · exact fun i hi ↦ nodeBatch0177_check hi
    · exact fun i hi ↦ nodeBatch0178_check hi
    · exact fun i hi ↦ nodeBatch0179_check hi
    · exact fun i hi ↦ nodeBatch0180_check hi
    · exact fun i hi ↦ nodeBatch0181_check hi
    · exact fun i hi ↦ nodeBatch0182_check hi
    · exact fun i hi ↦ nodeBatch0183_check hi
    · exact fun i hi ↦ nodeBatch0184_check hi
    · exact fun i hi ↦ nodeBatch0185_check hi
    · exact fun i hi ↦ nodeBatch0186_check hi
    · exact fun i hi ↦ nodeBatch0187_check hi
    · exact fun i hi ↦ nodeBatch0188_check hi
    · exact fun i hi ↦ nodeBatch0189_check hi
    · exact fun i hi ↦ nodeBatch0190_check hi
    · exact fun i hi ↦ nodeBatch0191_check hi
    · exact fun i hi ↦ nodeBatch0192_check hi
    · exact fun i hi ↦ nodeBatch0193_check hi
    · exact fun i hi ↦ nodeBatch0194_check hi
    · exact fun i hi ↦ nodeBatch0195_check hi
    · exact fun i hi ↦ nodeBatch0196_check hi
    · exact fun i hi ↦ nodeBatch0197_check hi
    · exact fun i hi ↦ nodeBatch0198_check hi
    · exact fun i hi ↦ nodeBatch0199_check hi
    · exact fun i hi ↦ nodeBatch0200_check hi
    · exact fun i hi ↦ nodeBatch0201_check hi
    · exact fun i hi ↦ nodeBatch0202_check hi
    · exact fun i hi ↦ nodeBatch0203_check hi
    · exact fun i hi ↦ nodeBatch0204_check hi
    · exact fun i hi ↦ nodeBatch0205_check hi
    · exact fun i hi ↦ nodeBatch0206_check hi
    · exact fun i hi ↦ nodeBatch0207_check hi
    · exact fun i hi ↦ nodeBatch0208_check hi
    · exact fun i hi ↦ nodeBatch0209_check hi
    · exact fun i hi ↦ nodeBatch0210_check hi
    · exact fun i hi ↦ nodeBatch0211_check hi
    · exact fun i hi ↦ nodeBatch0212_check hi
    · exact fun i hi ↦ nodeBatch0213_check hi
    · exact fun i hi ↦ nodeBatch0214_check hi
    · exact fun i hi ↦ nodeBatch0215_check hi
    · exact fun i hi ↦ nodeBatch0216_check hi
    · exact fun i hi ↦ nodeBatch0217_check hi
    · exact fun i hi ↦ nodeBatch0218_check hi
    · exact fun i hi ↦ nodeBatch0219_check hi
    · exact fun i hi ↦ nodeBatch0220_check hi
    · exact fun i hi ↦ nodeBatch0221_check hi
    · exact fun i hi ↦ nodeBatch0222_check hi
    · exact fun i hi ↦ nodeBatch0223_check hi
    · exact fun i hi ↦ nodeBatch0224_check hi
    · exact fun i hi ↦ nodeBatch0225_check hi
    · exact fun i hi ↦ nodeBatch0226_check hi
    · exact fun i hi ↦ nodeBatch0227_check hi
    · exact fun i hi ↦ nodeBatch0228_check hi
    · exact fun i hi ↦ nodeBatch0229_check hi
    · exact fun i hi ↦ nodeBatch0230_check hi
    · exact fun i hi ↦ nodeBatch0231_check hi
    · exact fun i hi ↦ nodeBatch0232_check hi
    · exact fun i hi ↦ nodeBatch0233_check hi
    · exact fun i hi ↦ nodeBatch0234_check hi
    · exact fun i hi ↦ nodeBatch0235_check hi
    · exact fun i hi ↦ nodeBatch0236_check hi
    · exact fun i hi ↦ nodeBatch0237_check hi
    · exact fun i hi ↦ nodeBatch0238_check hi
    · exact fun i hi ↦ nodeBatch0239_check hi
    · exact fun i hi ↦ nodeBatch0240_check hi
    · exact fun i hi ↦ nodeBatch0241_check hi
    · exact fun i hi ↦ nodeBatch0242_check hi
    · exact fun i hi ↦ nodeBatch0243_check hi
    · exact fun i hi ↦ nodeBatch0244_check hi
    · exact fun i hi ↦ nodeBatch0245_check hi
    · exact fun i hi ↦ nodeBatch0246_check hi
    · exact fun i hi ↦ nodeBatch0247_check hi
    · exact fun i hi ↦ nodeBatch0248_check hi
    · exact fun i hi ↦ nodeBatch0249_check hi
    · exact fun i hi ↦ nodeBatch0250_check hi
    · exact fun i hi ↦ nodeBatch0251_check hi
    · exact fun i hi ↦ nodeBatch0252_check hi
    · exact fun i hi ↦ nodeBatch0253_check hi
    · exact fun i hi ↦ nodeBatch0254_check hi
    · exact fun i hi ↦ nodeBatch0255_check hi
    · exact fun i hi ↦ nodeBatch0256_check hi
    · exact fun i hi ↦ nodeBatch0257_check hi
    · exact fun i hi ↦ nodeBatch0258_check hi
    · exact fun i hi ↦ nodeBatch0259_check hi
    · exact fun i hi ↦ nodeBatch0260_check hi
    · exact fun i hi ↦ nodeBatch0261_check hi
    · exact fun i hi ↦ nodeBatch0262_check hi
    · exact fun i hi ↦ nodeBatch0263_check hi
    · exact fun i hi ↦ nodeBatch0264_check hi
    · exact fun i hi ↦ nodeBatch0265_check hi
    · exact fun i hi ↦ nodeBatch0266_check hi
    · exact fun i hi ↦ nodeBatch0267_check hi
    · exact fun i hi ↦ nodeBatch0268_check hi
    · exact fun i hi ↦ nodeBatch0269_check hi
    · exact fun i hi ↦ nodeBatch0270_check hi
    · exact fun i hi ↦ nodeBatch0271_check hi
    · exact fun i hi ↦ nodeBatch0272_check hi
    · exact fun i hi ↦ nodeBatch0273_check hi
    · exact fun i hi ↦ nodeBatch0274_check hi
    · exact fun i hi ↦ nodeBatch0275_check hi
    · exact fun i hi ↦ nodeBatch0276_check hi
    · exact fun i hi ↦ nodeBatch0277_check hi
    · exact fun i hi ↦ nodeBatch0278_check hi
    · exact fun i hi ↦ nodeBatch0279_check hi
    · exact fun i hi ↦ nodeBatch0280_check hi
    · exact fun i hi ↦ nodeBatch0281_check hi
    · exact fun i hi ↦ nodeBatch0282_check hi
    · exact fun i hi ↦ nodeBatch0283_check hi
    · exact fun i hi ↦ nodeBatch0284_check hi
    · exact fun i hi ↦ nodeBatch0285_check hi
    · exact fun i hi ↦ nodeBatch0286_check hi
    · exact fun i hi ↦ nodeBatch0287_check hi
    · exact fun i hi ↦ nodeBatch0288_check hi
    · exact fun i hi ↦ nodeBatch0289_check hi
    · exact fun i hi ↦ nodeBatch0290_check hi
    · exact fun i hi ↦ nodeBatch0291_check hi
    · exact fun i hi ↦ nodeBatch0292_check hi
    · exact fun i hi ↦ nodeBatch0293_check hi
    · exact fun i hi ↦ nodeBatch0294_check hi
    · exact fun i hi ↦ nodeBatch0295_check hi
    · exact fun i hi ↦ nodeBatch0296_check hi
    · exact fun i hi ↦ nodeBatch0297_check hi
    · exact fun i hi ↦ nodeBatch0298_check hi
    · exact fun i hi ↦ nodeBatch0299_check hi
    · exact fun i hi ↦ nodeBatch0300_check hi
    · exact fun i hi ↦ nodeBatch0301_check hi
    · exact fun i hi ↦ nodeBatch0302_check hi
    · exact fun i hi ↦ nodeBatch0303_check hi
    · exact fun i hi ↦ nodeBatch0304_check hi
    · exact fun i hi ↦ nodeBatch0305_check hi
    · exact fun i hi ↦ nodeBatch0306_check hi
    · exact fun i hi ↦ nodeBatch0307_check hi
    · exact fun i hi ↦ nodeBatch0308_check hi
    · exact fun i hi ↦ nodeBatch0309_check hi
    · exact fun i hi ↦ nodeBatch0310_check hi
    · exact fun i hi ↦ nodeBatch0311_check hi
    · exact fun i hi ↦ nodeBatch0312_check hi
    · exact fun i hi ↦ nodeBatch0313_check hi
    · exact fun i hi ↦ nodeBatch0314_check hi
    · exact fun i hi ↦ nodeBatch0315_check hi
    · exact fun i hi ↦ nodeBatch0316_check hi
    · exact fun i hi ↦ nodeBatch0317_check hi
    · exact fun i hi ↦ nodeBatch0318_check hi
    · exact fun i hi ↦ nodeBatch0319_check hi
    · exact fun i hi ↦ nodeBatch0320_check hi
    · exact fun i hi ↦ nodeBatch0321_check hi
    · exact fun i hi ↦ nodeBatch0322_check hi
    · exact fun i hi ↦ nodeBatch0323_check hi
    · exact fun i hi ↦ nodeBatch0324_check hi
    · exact fun i hi ↦ nodeBatch0325_check hi
    · exact fun i hi ↦ nodeBatch0326_check hi
    · exact fun i hi ↦ nodeBatch0327_check hi
    · exact fun i hi ↦ nodeBatch0328_check hi
    · exact fun i hi ↦ nodeBatch0329_check hi
    · exact fun i hi ↦ nodeBatch0330_check hi
    · exact fun i hi ↦ nodeBatch0331_check hi
    · exact fun i hi ↦ nodeBatch0332_check hi
    · exact fun i hi ↦ nodeBatch0333_check hi
    · exact fun i hi ↦ nodeBatch0334_check hi
    · exact fun i hi ↦ nodeBatch0335_check hi
    · exact fun i hi ↦ nodeBatch0336_check hi
    · exact fun i hi ↦ nodeBatch0337_check hi
    · exact fun i hi ↦ nodeBatch0338_check hi
    · exact fun i hi ↦ nodeBatch0339_check hi
    · exact fun i hi ↦ nodeBatch0340_check hi
    · exact fun i hi ↦ nodeBatch0341_check hi
    · exact fun i hi ↦ nodeBatch0342_check hi
    · exact fun i hi ↦ nodeBatch0343_check hi
    · exact fun i hi ↦ nodeBatch0344_check hi
    · exact fun i hi ↦ nodeBatch0345_check hi
    · exact fun i hi ↦ nodeBatch0346_check hi
    · exact fun i hi ↦ nodeBatch0347_check hi
    · exact fun i hi ↦ nodeBatch0348_check hi
    · exact fun i hi ↦ nodeBatch0349_check hi
    · exact fun i hi ↦ nodeBatch0350_check hi
    · exact fun i hi ↦ nodeBatch0351_check hi
    · exact fun i hi ↦ nodeBatch0352_check hi
    · exact fun i hi ↦ nodeBatch0353_check hi
    · exact fun i hi ↦ nodeBatch0354_check hi
    · exact fun i hi ↦ nodeBatch0355_check hi
    · exact fun i hi ↦ nodeBatch0356_check hi
    · exact fun i hi ↦ nodeBatch0357_check hi
    · exact fun i hi ↦ nodeBatch0358_check hi
    · exact fun i hi ↦ nodeBatch0359_check hi
    · exact fun i hi ↦ nodeBatch0360_check hi
    · exact fun i hi ↦ nodeBatch0361_check hi
    · exact fun i hi ↦ nodeBatch0362_check hi
    · exact fun i hi ↦ nodeBatch0363_check hi
    · exact fun i hi ↦ nodeBatch0364_check hi
    · exact fun i hi ↦ nodeBatch0365_check hi
    · exact fun i hi ↦ nodeBatch0366_check hi
    · exact fun i hi ↦ nodeBatch0367_check hi
    · exact fun i hi ↦ nodeBatch0368_check hi
    · exact fun i hi ↦ nodeBatch0369_check hi
    · exact fun i hi ↦ nodeBatch0370_check hi
    · exact fun i hi ↦ nodeBatch0371_check hi
    · exact fun i hi ↦ nodeBatch0372_check hi
    · exact fun i hi ↦ nodeBatch0373_check hi
    · exact fun i hi ↦ nodeBatch0374_check hi
    · exact fun i hi ↦ nodeBatch0375_check hi
    · exact fun i hi ↦ nodeBatch0376_check hi
    · exact fun i hi ↦ nodeBatch0377_check hi
    · exact fun i hi ↦ nodeBatch0378_check hi
    · exact fun i hi ↦ nodeBatch0379_check hi
    · exact fun i hi ↦ nodeBatch0380_check hi
    · exact fun i hi ↦ nodeBatch0381_check hi
    · exact fun i hi ↦ nodeBatch0382_check hi
    · exact fun i hi ↦ nodeBatch0383_check hi
    · exact fun i hi ↦ nodeBatch0384_check hi
    · exact fun i hi ↦ nodeBatch0385_check hi
    · exact fun i hi ↦ nodeBatch0386_check hi
    · exact fun i hi ↦ nodeBatch0387_check hi
    · exact fun i hi ↦ nodeBatch0388_check hi
    · exact fun i hi ↦ nodeBatch0389_check hi
    · exact fun i hi ↦ nodeBatch0390_check hi
    · exact fun i hi ↦ nodeBatch0391_check hi
    · exact fun i hi ↦ nodeBatch0392_check hi
    · exact fun i hi ↦ nodeBatch0393_check hi
    · exact fun i hi ↦ nodeBatch0394_check hi
    · exact fun i hi ↦ nodeBatch0395_check hi
    · exact fun i hi ↦ nodeBatch0396_check hi
    · exact fun i hi ↦ nodeBatch0397_check hi
    · exact fun i hi ↦ nodeBatch0398_check hi
    · exact fun i hi ↦ nodeBatch0399_check hi
    · exact fun i hi ↦ nodeBatch0400_check hi
    · exact fun i hi ↦ nodeBatch0401_check hi
    · exact fun i hi ↦ nodeBatch0402_check hi
    · exact fun i hi ↦ nodeBatch0403_check hi
    · exact fun i hi ↦ nodeBatch0404_check hi
    · exact fun i hi ↦ nodeBatch0405_check hi
    · exact fun i hi ↦ nodeBatch0406_check hi
    · exact fun i hi ↦ nodeBatch0407_check hi
    · exact fun i hi ↦ nodeBatch0408_check hi
    · exact fun i hi ↦ nodeBatch0409_check hi
    · exact fun i hi ↦ nodeBatch0410_check hi
    · exact fun i hi ↦ nodeBatch0411_check hi
    · exact fun i hi ↦ nodeBatch0412_check hi
    · exact fun i hi ↦ nodeBatch0413_check hi
    · exact fun i hi ↦ nodeBatch0414_check hi
    · exact fun i hi ↦ nodeBatch0415_check hi
    · exact fun i hi ↦ nodeBatch0416_check hi
    · exact fun i hi ↦ nodeBatch0417_check hi
    · exact fun i hi ↦ nodeBatch0418_check hi
    · exact fun i hi ↦ nodeBatch0419_check hi
    · exact fun i hi ↦ nodeBatch0420_check hi
    · exact fun i hi ↦ nodeBatch0421_check hi
    · exact fun i hi ↦ nodeBatch0422_check hi
    · exact fun i hi ↦ nodeBatch0423_check hi
    · exact fun i hi ↦ nodeBatch0424_check hi
    · exact fun i hi ↦ nodeBatch0425_check hi
    · exact fun i hi ↦ nodeBatch0426_check hi
    · exact fun i hi ↦ nodeBatch0427_check hi
    · exact fun i hi ↦ nodeBatch0428_check hi
    · exact fun i hi ↦ nodeBatch0429_check hi
    · exact fun i hi ↦ nodeBatch0430_check hi
    · exact fun i hi ↦ nodeBatch0431_check hi
    · exact fun i hi ↦ nodeBatch0432_check hi
    · exact fun i hi ↦ nodeBatch0433_check hi
    · exact fun i hi ↦ nodeBatch0434_check hi
    · exact fun i hi ↦ nodeBatch0435_check hi
    · exact fun i hi ↦ nodeBatch0436_check hi
    · exact fun i hi ↦ nodeBatch0437_check hi
    · exact fun i hi ↦ nodeBatch0438_check hi
    · exact fun i hi ↦ nodeBatch0439_check hi
    · exact fun i hi ↦ nodeBatch0440_check hi
    · exact fun i hi ↦ nodeBatch0441_check hi
    · exact fun i hi ↦ nodeBatch0442_check hi
    · exact fun i hi ↦ nodeBatch0443_check hi
    · exact fun i hi ↦ nodeBatch0444_check hi
    · exact fun i hi ↦ nodeBatch0445_check hi
    · exact fun i hi ↦ nodeBatch0446_check hi
    · exact fun i hi ↦ nodeBatch0447_check hi
    · exact fun i hi ↦ nodeBatch0448_check hi
    · exact fun i hi ↦ nodeBatch0449_check hi
    · exact fun i hi ↦ nodeBatch0450_check hi
    · exact fun i hi ↦ nodeBatch0451_check hi
    · exact fun i hi ↦ nodeBatch0452_check hi
    · exact fun i hi ↦ nodeBatch0453_check hi
    · exact fun i hi ↦ nodeBatch0454_check hi
    · exact fun i hi ↦ nodeBatch0455_check hi
    · exact fun i hi ↦ nodeBatch0456_check hi
    · exact fun i hi ↦ nodeBatch0457_check hi
    · exact fun i hi ↦ nodeBatch0458_check hi
    · exact fun i hi ↦ nodeBatch0459_check hi
    · exact fun i hi ↦ nodeBatch0460_check hi
    · exact fun i hi ↦ nodeBatch0461_check hi
    · exact fun i hi ↦ nodeBatch0462_check hi
    · exact fun i hi ↦ nodeBatch0463_check hi
    · exact fun i hi ↦ nodeBatch0464_check hi
    · exact fun i hi ↦ nodeBatch0465_check hi
    · exact fun i hi ↦ nodeBatch0466_check hi
    · exact fun i hi ↦ nodeBatch0467_check hi
    · exact fun i hi ↦ nodeBatch0468_check hi
    · exact fun i hi ↦ nodeBatch0469_check hi
    · exact fun i hi ↦ nodeBatch0470_check hi
    · exact fun i hi ↦ nodeBatch0471_check hi
    · exact fun i hi ↦ nodeBatch0472_check hi
    · exact fun i hi ↦ nodeBatch0473_check hi
    · exact fun i hi ↦ nodeBatch0474_check hi
    · exact fun i hi ↦ nodeBatch0475_check hi
    · exact fun i hi ↦ nodeBatch0476_check hi
    · exact fun i hi ↦ nodeBatch0477_check hi
    · exact fun i hi ↦ nodeBatch0478_check hi
    · exact fun i hi ↦ nodeBatch0479_check hi
    · exact fun i hi ↦ nodeBatch0480_check hi
    · exact fun i hi ↦ nodeBatch0481_check hi
    · exact fun i hi ↦ nodeBatch0482_check hi
    · exact fun i hi ↦ nodeBatch0483_check hi
    · exact fun i hi ↦ nodeBatch0484_check hi
    · exact fun i hi ↦ nodeBatch0485_check hi
    · exact fun i hi ↦ nodeBatch0486_check hi
    · exact fun i hi ↦ nodeBatch0487_check hi
    · exact fun i hi ↦ nodeBatch0488_check hi
    · exact fun i hi ↦ nodeBatch0489_check hi
    · exact fun i hi ↦ nodeBatch0490_check hi
    · exact fun i hi ↦ nodeBatch0491_check hi
    · exact fun i hi ↦ nodeBatch0492_check hi
    · exact fun i hi ↦ nodeBatch0493_check hi
    · exact fun i hi ↦ nodeBatch0494_check hi
    · exact fun i hi ↦ nodeBatch0495_check hi
    · exact fun i hi ↦ nodeBatch0496_check hi
    · exact fun i hi ↦ nodeBatch0497_check hi
    · exact fun i hi ↦ nodeBatch0498_check hi
    · exact fun i hi ↦ nodeBatch0499_check hi
    · exact fun i hi ↦ nodeBatch0500_check hi
    · exact fun i hi ↦ nodeBatch0501_check hi
    · exact fun i hi ↦ nodeBatch0502_check hi
    · exact fun i hi ↦ nodeBatch0503_check hi
    · exact fun i hi ↦ nodeBatch0504_check hi
    · exact fun i hi ↦ nodeBatch0505_check hi
    · exact fun i hi ↦ nodeBatch0506_check hi
    · exact fun i hi ↦ nodeBatch0507_check hi
    · exact fun i hi ↦ nodeBatch0508_check hi
    · exact fun i hi ↦ nodeBatch0509_check hi
    · exact fun i hi ↦ nodeBatch0510_check hi
    · exact fun i hi ↦ nodeBatch0511_check hi
    · exact fun i hi ↦ nodeBatch0512_check hi
    · exact fun i hi ↦ nodeBatch0513_check hi
    · exact fun i hi ↦ nodeBatch0514_check hi
    · exact fun i hi ↦ nodeBatch0515_check hi
    · exact fun i hi ↦ nodeBatch0516_check hi
    · exact fun i hi ↦ nodeBatch0517_check hi
    · exact fun i hi ↦ nodeBatch0518_check hi
    · exact fun i hi ↦ nodeBatch0519_check hi
    · exact fun i hi ↦ nodeBatch0520_check hi
    · exact fun i hi ↦ nodeBatch0521_check hi
    · exact fun i hi ↦ nodeBatch0522_check hi
    · exact fun i hi ↦ nodeBatch0523_check hi
    · exact fun i hi ↦ nodeBatch0524_check hi
    · exact fun i hi ↦ nodeBatch0525_check hi
    · exact fun i hi ↦ nodeBatch0526_check hi
    · exact fun i hi ↦ nodeBatch0527_check hi
    · exact fun i hi ↦ nodeBatch0528_check hi
    · exact fun i hi ↦ nodeBatch0529_check hi
    · exact fun i hi ↦ nodeBatch0530_check hi
    · exact fun i hi ↦ nodeBatch0531_check hi
    · exact fun i hi ↦ nodeBatch0532_check hi
    · exact fun i hi ↦ nodeBatch0533_check hi
    · exact fun i hi ↦ nodeBatch0534_check hi
    · exact fun i hi ↦ nodeBatch0535_check hi
    · exact fun i hi ↦ nodeBatch0536_check hi
    · exact fun i hi ↦ nodeBatch0537_check hi
    · exact fun i hi ↦ nodeBatch0538_check hi
    · exact fun i hi ↦ nodeBatch0539_check hi
    · exact fun i hi ↦ nodeBatch0540_check hi
    · exact fun i hi ↦ nodeBatch0541_check hi
    · exact fun i hi ↦ nodeBatch0542_check hi
    · exact fun i hi ↦ nodeBatch0543_check hi
    · exact fun i hi ↦ nodeBatch0544_check hi
    · exact fun i hi ↦ nodeBatch0545_check hi
    · exact fun i hi ↦ nodeBatch0546_check hi
    · exact fun i hi ↦ nodeBatch0547_check hi
    · exact fun i hi ↦ nodeBatch0548_check hi
    · exact fun i hi ↦ nodeBatch0549_check hi
    · exact fun i hi ↦ nodeBatch0550_check hi
    · exact fun i hi ↦ nodeBatch0551_check hi
    · exact fun i hi ↦ nodeBatch0552_check hi
    · exact fun i hi ↦ nodeBatch0553_check hi
    · exact fun i hi ↦ nodeBatch0554_check hi
    · exact fun i hi ↦ nodeBatch0555_check hi
    · exact fun i hi ↦ nodeBatch0556_check hi
    · exact fun i hi ↦ nodeBatch0557_check hi
    · exact fun i hi ↦ nodeBatch0558_check hi
    · exact fun i hi ↦ nodeBatch0559_check hi
    · exact fun i hi ↦ nodeBatch0560_check hi
    · exact fun i hi ↦ nodeBatch0561_check hi
    · exact fun i hi ↦ nodeBatch0562_check hi
    · exact fun i hi ↦ nodeBatch0563_check hi
    · exact fun i hi ↦ nodeBatch0564_check hi
    · exact fun i hi ↦ nodeBatch0565_check hi
    · exact fun i hi ↦ nodeBatch0566_check hi
    · exact fun i hi ↦ nodeBatch0567_check hi
    · exact fun i hi ↦ nodeBatch0568_check hi
    · exact fun i hi ↦ nodeBatch0569_check hi
    · exact fun i hi ↦ nodeBatch0570_check hi
    · exact fun i hi ↦ nodeBatch0571_check hi
    · exact fun i hi ↦ nodeBatch0572_check hi
    · exact fun i hi ↦ nodeBatch0573_check hi
    · exact fun i hi ↦ nodeBatch0574_check hi
    · exact fun i hi ↦ nodeBatch0575_check hi
    · exact fun i hi ↦ nodeBatch0576_check hi
    · exact fun i hi ↦ nodeBatch0577_check hi
    · exact fun i hi ↦ nodeBatch0578_check hi
    · exact fun i hi ↦ nodeBatch0579_check hi
    · exact fun i hi ↦ nodeBatch0580_check hi
    · exact fun i hi ↦ nodeBatch0581_check hi
    · exact fun i hi ↦ nodeBatch0582_check hi
    · exact fun i hi ↦ nodeBatch0583_check hi
    · exact fun i hi ↦ nodeBatch0584_check hi
    · exact fun i hi ↦ nodeBatch0585_check hi
    · exact fun i hi ↦ nodeBatch0586_check hi
    · exact fun i hi ↦ nodeBatch0587_check hi
    · exact fun i hi ↦ nodeBatch0588_check hi
    · exact fun i hi ↦ nodeBatch0589_check hi
    · exact fun i hi ↦ nodeBatch0590_check hi
    · exact fun i hi ↦ nodeBatch0591_check hi
    · exact fun i hi ↦ nodeBatch0592_check hi
    · exact fun i hi ↦ nodeBatch0593_check hi
    · exact fun i hi ↦ nodeBatch0594_check hi
    · exact fun i hi ↦ nodeBatch0595_check hi
    · exact fun i hi ↦ nodeBatch0596_check hi
    · exact fun i hi ↦ nodeBatch0597_check hi
    · exact fun i hi ↦ nodeBatch0598_check hi
    · exact fun i hi ↦ nodeBatch0599_check hi
    · exact fun i hi ↦ nodeBatch0600_check hi
    · exact fun i hi ↦ nodeBatch0601_check hi
    · exact fun i hi ↦ nodeBatch0602_check hi
    · exact fun i hi ↦ nodeBatch0603_check hi
    · exact fun i hi ↦ nodeBatch0604_check hi
    · exact fun i hi ↦ nodeBatch0605_check hi
    · exact fun i hi ↦ nodeBatch0606_check hi
    · exact fun i hi ↦ nodeBatch0607_check hi
    · exact fun i hi ↦ nodeBatch0608_check hi
    · exact fun i hi ↦ nodeBatch0609_check hi
    · exact fun i hi ↦ nodeBatch0610_check hi
    · exact fun i hi ↦ nodeBatch0611_check hi
    · exact fun i hi ↦ nodeBatch0612_check hi
    · exact fun i hi ↦ nodeBatch0613_check hi
    · exact fun i hi ↦ nodeBatch0614_check hi
    · exact fun i hi ↦ nodeBatch0615_check hi
    · exact fun i hi ↦ nodeBatch0616_check hi
    · exact fun i hi ↦ nodeBatch0617_check hi
    · exact fun i hi ↦ nodeBatch0618_check hi
    · exact fun i hi ↦ nodeBatch0619_check hi
    · exact fun i hi ↦ nodeBatch0620_check hi
    · exact fun i hi ↦ nodeBatch0621_check hi
    · exact fun i hi ↦ nodeBatch0622_check hi
    · exact fun i hi ↦ nodeBatch0623_check hi
    · exact fun i hi ↦ nodeBatch0624_check hi
    · exact fun i hi ↦ nodeBatch0625_check hi
    · exact fun i hi ↦ nodeBatch0626_check hi
    · exact fun i hi ↦ nodeBatch0627_check hi
    · exact fun i hi ↦ nodeBatch0628_check hi
    · exact fun i hi ↦ nodeBatch0629_check hi
    · exact fun i hi ↦ nodeBatch0630_check hi
    · exact fun i hi ↦ nodeBatch0631_check hi
    · exact fun i hi ↦ nodeBatch0632_check hi
    · exact fun i hi ↦ nodeBatch0633_check hi
    · exact fun i hi ↦ nodeBatch0634_check hi
    · exact fun i hi ↦ nodeBatch0635_check hi
    · exact fun i hi ↦ nodeBatch0636_check hi
    · exact fun i hi ↦ nodeBatch0637_check hi
    · exact fun i hi ↦ nodeBatch0638_check hi
    · exact fun i hi ↦ nodeBatch0639_check hi
    · exact fun i hi ↦ nodeBatch0640_check hi
    · exact fun i hi ↦ nodeBatch0641_check hi
    · exact fun i hi ↦ nodeBatch0642_check hi
    · exact fun i hi ↦ nodeBatch0643_check hi
    · exact fun i hi ↦ nodeBatch0644_check hi
    · exact fun i hi ↦ nodeBatch0645_check hi
    · exact fun i hi ↦ nodeBatch0646_check hi
    · exact fun i hi ↦ nodeBatch0647_check hi
    · exact fun i hi ↦ nodeBatch0648_check hi
    · exact fun i hi ↦ nodeBatch0649_check hi
    · exact fun i hi ↦ nodeBatch0650_check hi
    · exact fun i hi ↦ nodeBatch0651_check hi
    · exact fun i hi ↦ nodeBatch0652_check hi
    · exact fun i hi ↦ nodeBatch0653_check hi
    · exact fun i hi ↦ nodeBatch0654_check hi
    · exact fun i hi ↦ nodeBatch0655_check hi
    · exact fun i hi ↦ nodeBatch0656_check hi
    · exact fun i hi ↦ nodeBatch0657_check hi
    · exact fun i hi ↦ nodeBatch0658_check hi
    · exact fun i hi ↦ nodeBatch0659_check hi
    · exact fun i hi ↦ nodeBatch0660_check hi
    · exact fun i hi ↦ nodeBatch0661_check hi
    · exact fun i hi ↦ nodeBatch0662_check hi
    · exact fun i hi ↦ nodeBatch0663_check hi
    · exact fun i hi ↦ nodeBatch0664_check hi
    · exact fun i hi ↦ nodeBatch0665_check hi
    · exact fun i hi ↦ nodeBatch0666_check hi
    · exact fun i hi ↦ nodeBatch0667_check hi
    · exact fun i hi ↦ nodeBatch0668_check hi
    · exact fun i hi ↦ nodeBatch0669_check hi
    · exact fun i hi ↦ nodeBatch0670_check hi
    · exact fun i hi ↦ nodeBatch0671_check hi
    · exact fun i hi ↦ nodeBatch0672_check hi
    · exact fun i hi ↦ nodeBatch0673_check hi
    · exact fun i hi ↦ nodeBatch0674_check hi
    · exact fun i hi ↦ nodeBatch0675_check hi
    · exact fun i hi ↦ nodeBatch0676_check hi
    · exact fun i hi ↦ nodeBatch0677_check hi
    · exact fun i hi ↦ nodeBatch0678_check hi
    · exact fun i hi ↦ nodeBatch0679_check hi
    · exact fun i hi ↦ nodeBatch0680_check hi
    · exact fun i hi ↦ nodeBatch0681_check hi
    · exact fun i hi ↦ nodeBatch0682_check hi
    · exact fun i hi ↦ nodeBatch0683_check hi
    · exact fun i hi ↦ nodeBatch0684_check hi
    · exact fun i hi ↦ nodeBatch0685_check hi
    · exact fun i hi ↦ nodeBatch0686_check hi
    · exact fun i hi ↦ nodeBatch0687_check hi
    · exact fun i hi ↦ nodeBatch0688_check hi
    · exact fun i hi ↦ nodeBatch0689_check hi
    · exact fun i hi ↦ nodeBatch0690_check hi
    · exact fun i hi ↦ nodeBatch0691_check hi
    · exact fun i hi ↦ nodeBatch0692_check hi
    · exact fun i hi ↦ nodeBatch0693_check hi
    · exact fun i hi ↦ nodeBatch0694_check hi
    · exact fun i hi ↦ nodeBatch0695_check hi
    · exact fun i hi ↦ nodeBatch0696_check hi
    · exact fun i hi ↦ nodeBatch0697_check hi
    · exact fun i hi ↦ nodeBatch0698_check hi
    · exact fun i hi ↦ nodeBatch0699_check hi
    · exact fun i hi ↦ nodeBatch0700_check hi
    · exact fun i hi ↦ nodeBatch0701_check hi
    · exact fun i hi ↦ nodeBatch0702_check hi
    · exact fun i hi ↦ nodeBatch0703_check hi
    · exact fun i hi ↦ nodeBatch0704_check hi
    · exact fun i hi ↦ nodeBatch0705_check hi
    · exact fun i hi ↦ nodeBatch0706_check hi
    · exact fun i hi ↦ nodeBatch0707_check hi
    · exact fun i hi ↦ nodeBatch0708_check hi
    · exact fun i hi ↦ nodeBatch0709_check hi
    · exact fun i hi ↦ nodeBatch0710_check hi
    · exact fun i hi ↦ nodeBatch0711_check hi
    · exact fun i hi ↦ nodeBatch0712_check hi
    · exact fun i hi ↦ nodeBatch0713_check hi
    · exact fun i hi ↦ nodeBatch0714_check hi
    · exact fun i hi ↦ nodeBatch0715_check hi
    · exact fun i hi ↦ nodeBatch0716_check hi
    · exact fun i hi ↦ nodeBatch0717_check hi
    · exact fun i hi ↦ nodeBatch0718_check hi
    · exact fun i hi ↦ nodeBatch0719_check hi
    · exact fun i hi ↦ nodeBatch0720_check hi
    · exact fun i hi ↦ nodeBatch0721_check hi
    · exact fun i hi ↦ nodeBatch0722_check hi
    · exact fun i hi ↦ nodeBatch0723_check hi
    · exact fun i hi ↦ nodeBatch0724_check hi
    · exact fun i hi ↦ nodeBatch0725_check hi
    · exact fun i hi ↦ nodeBatch0726_check hi
    · exact fun i hi ↦ nodeBatch0727_check hi
    · exact fun i hi ↦ nodeBatch0728_check hi
    · exact fun i hi ↦ nodeBatch0729_check hi
    · exact fun i hi ↦ nodeBatch0730_check hi
    · exact fun i hi ↦ nodeBatch0731_check hi
    · exact fun i hi ↦ nodeBatch0732_check hi
    · exact fun i hi ↦ nodeBatch0733_check hi
    · exact fun i hi ↦ nodeBatch0734_check hi
    · exact fun i hi ↦ nodeBatch0735_check hi
    · exact fun i hi ↦ nodeBatch0736_check hi
    · exact fun i hi ↦ nodeBatch0737_check hi
    · exact fun i hi ↦ nodeBatch0738_check hi
    · exact fun i hi ↦ nodeBatch0739_check hi
    · exact fun i hi ↦ nodeBatch0740_check hi
    · exact fun i hi ↦ nodeBatch0741_check hi
    · exact fun i hi ↦ nodeBatch0742_check hi
    · exact fun i hi ↦ nodeBatch0743_check hi
    · exact fun i hi ↦ nodeBatch0744_check hi
    · exact fun i hi ↦ nodeBatch0745_check hi
    · exact fun i hi ↦ nodeBatch0746_check hi
    · exact fun i hi ↦ nodeBatch0747_check hi
    · exact fun i hi ↦ nodeBatch0748_check hi
    · exact fun i hi ↦ nodeBatch0749_check hi
    · exact fun i hi ↦ nodeBatch0750_check hi
    · exact fun i hi ↦ nodeBatch0751_check hi
    · exact fun i hi ↦ nodeBatch0752_check hi
    · exact fun i hi ↦ nodeBatch0753_check hi
    · exact fun i hi ↦ nodeBatch0754_check hi
    · exact fun i hi ↦ nodeBatch0755_check hi
    · exact fun i hi ↦ nodeBatch0756_check hi
    · exact fun i hi ↦ nodeBatch0757_check hi
    · exact fun i hi ↦ nodeBatch0758_check hi
    · exact fun i hi ↦ nodeBatch0759_check hi
    · exact fun i hi ↦ nodeBatch0760_check hi
    · exact fun i hi ↦ nodeBatch0761_check hi
    · exact fun i hi ↦ nodeBatch0762_check hi
    · exact fun i hi ↦ nodeBatch0763_check hi
    · exact fun i hi ↦ nodeBatch0764_check hi
    · exact fun i hi ↦ nodeBatch0765_check hi
    · exact fun i hi ↦ nodeBatch0766_check hi
    · exact fun i hi ↦ nodeBatch0767_check hi
    · exact fun i hi ↦ nodeBatch0768_check hi
    · exact fun i hi ↦ nodeBatch0769_check hi
    · exact fun i hi ↦ nodeBatch0770_check hi
    · exact fun i hi ↦ nodeBatch0771_check hi
    · exact fun i hi ↦ nodeBatch0772_check hi
    · exact fun i hi ↦ nodeBatch0773_check hi
    · exact fun i hi ↦ nodeBatch0774_check hi
    · exact fun i hi ↦ nodeBatch0775_check hi
    · exact fun i hi ↦ nodeBatch0776_check hi
    · exact fun i hi ↦ nodeBatch0777_check hi
    · exact fun i hi ↦ nodeBatch0778_check hi
    · exact fun i hi ↦ nodeBatch0779_check hi
    · exact fun i hi ↦ nodeBatch0780_check hi
    · exact fun i hi ↦ nodeBatch0781_check hi
    · exact fun i hi ↦ nodeBatch0782_check hi
    · exact fun i hi ↦ nodeBatch0783_check hi
    · exact fun i hi ↦ nodeBatch0784_check hi
    · exact fun i hi ↦ nodeBatch0785_check hi
    · exact fun i hi ↦ nodeBatch0786_check hi
    · exact fun i hi ↦ nodeBatch0787_check hi
    · exact fun i hi ↦ nodeBatch0788_check hi
    · exact fun i hi ↦ nodeBatch0789_check hi
    · exact fun i hi ↦ nodeBatch0790_check hi
    · exact fun i hi ↦ nodeBatch0791_check hi
    · exact fun i hi ↦ nodeBatch0792_check hi
    · exact fun i hi ↦ nodeBatch0793_check hi
    · exact fun i hi ↦ nodeBatch0794_check hi
    · exact fun i hi ↦ nodeBatch0795_check hi
    · exact fun i hi ↦ nodeBatch0796_check hi
    · exact fun i hi ↦ nodeBatch0797_check hi
    · exact fun i hi ↦ nodeBatch0798_check hi
    · exact fun i hi ↦ nodeBatch0799_check hi
    · exact fun i hi ↦ nodeBatch0800_check hi
    · exact fun i hi ↦ nodeBatch0801_check hi
    · exact fun i hi ↦ nodeBatch0802_check hi
    · exact fun i hi ↦ nodeBatch0803_check hi
    · exact fun i hi ↦ nodeBatch0804_check hi
    · exact fun i hi ↦ nodeBatch0805_check hi
    · exact fun i hi ↦ nodeBatch0806_check hi
    · exact fun i hi ↦ nodeBatch0807_check hi
    · exact fun i hi ↦ nodeBatch0808_check hi
    · exact fun i hi ↦ nodeBatch0809_check hi
    · exact fun i hi ↦ nodeBatch0810_check hi
    · exact fun i hi ↦ nodeBatch0811_check hi
    · exact fun i hi ↦ nodeBatch0812_check hi
    · exact fun i hi ↦ nodeBatch0813_check hi
    · exact fun i hi ↦ nodeBatch0814_check hi
    · exact fun i hi ↦ nodeBatch0815_check hi
    · exact fun i hi ↦ nodeBatch0816_check hi
    · exact fun i hi ↦ nodeBatch0817_check hi
    · exact fun i hi ↦ nodeBatch0818_check hi
    · exact fun i hi ↦ nodeBatch0819_check hi
    · exact fun i hi ↦ nodeBatch0820_check hi
    · exact fun i hi ↦ nodeBatch0821_check hi
    · exact fun i hi ↦ nodeBatch0822_check hi
    · exact fun i hi ↦ nodeBatch0823_check hi
    · exact fun i hi ↦ nodeBatch0824_check hi
    · exact fun i hi ↦ nodeBatch0825_check hi
    · exact fun i hi ↦ nodeBatch0826_check hi
    · exact fun i hi ↦ nodeBatch0827_check hi
    · exact fun i hi ↦ nodeBatch0828_check hi
    · exact fun i hi ↦ nodeBatch0829_check hi
    · exact fun i hi ↦ nodeBatch0830_check hi
    · exact fun i hi ↦ nodeBatch0831_check hi
    · exact fun i hi ↦ nodeBatch0832_check hi
    · exact fun i hi ↦ nodeBatch0833_check hi
    · exact fun i hi ↦ nodeBatch0834_check hi
    · exact fun i hi ↦ nodeBatch0835_check hi
    · exact fun i hi ↦ nodeBatch0836_check hi
    · exact fun i hi ↦ nodeBatch0837_check hi
    · exact fun i hi ↦ nodeBatch0838_check hi
    · exact fun i hi ↦ nodeBatch0839_check hi
    · exact fun i hi ↦ nodeBatch0840_check hi
    · exact fun i hi ↦ nodeBatch0841_check hi
    · exact fun i hi ↦ nodeBatch0842_check hi
    · exact fun i hi ↦ nodeBatch0843_check hi
    · exact fun i hi ↦ nodeBatch0844_check hi
    · exact fun i hi ↦ nodeBatch0845_check hi
    · exact fun i hi ↦ nodeBatch0846_check hi
    · exact fun i hi ↦ nodeBatch0847_check hi
    · exact fun i hi ↦ nodeBatch0848_check hi
    · exact fun i hi ↦ nodeBatch0849_check hi
    · exact fun i hi ↦ nodeBatch0850_check hi
    · exact fun i hi ↦ nodeBatch0851_check hi
    · exact fun i hi ↦ nodeBatch0852_check hi
    · exact fun i hi ↦ nodeBatch0853_check hi
    · exact fun i hi ↦ nodeBatch0854_check hi
    · exact fun i hi ↦ nodeBatch0855_check hi
    · exact fun i hi ↦ nodeBatch0856_check hi
    · exact fun i hi ↦ nodeBatch0857_check hi
    · exact fun i hi ↦ nodeBatch0858_check hi
    · exact fun i hi ↦ nodeBatch0859_check hi
    · exact fun i hi ↦ nodeBatch0860_check hi
    · exact fun i hi ↦ nodeBatch0861_check hi
    · exact fun i hi ↦ nodeBatch0862_check hi
    · exact fun i hi ↦ nodeBatch0863_check hi
    · exact fun i hi ↦ nodeBatch0864_check hi
    · exact fun i hi ↦ nodeBatch0865_check hi
    · exact fun i hi ↦ nodeBatch0866_check hi
    · exact fun i hi ↦ nodeBatch0867_check hi
    · exact fun i hi ↦ nodeBatch0868_check hi
    · exact fun i hi ↦ nodeBatch0869_check hi
    · exact fun i hi ↦ nodeBatch0870_check hi
    · exact fun i hi ↦ nodeBatch0871_check hi
    · exact fun i hi ↦ nodeBatch0872_check hi
    · exact fun i hi ↦ nodeBatch0873_check hi
    · exact fun i hi ↦ nodeBatch0874_check hi
    · exact fun i hi ↦ nodeBatch0875_check hi
    · exact fun i hi ↦ nodeBatch0876_check hi
    · exact fun i hi ↦ nodeBatch0877_check hi
    · exact fun i hi ↦ nodeBatch0878_check hi
    · exact fun i hi ↦ nodeBatch0879_check hi
    · exact fun i hi ↦ nodeBatch0880_check hi
    · exact fun i hi ↦ nodeBatch0881_check hi
    · exact fun i hi ↦ nodeBatch0882_check hi
    · exact fun i hi ↦ nodeBatch0883_check hi
    · exact fun i hi ↦ nodeBatch0884_check hi
    · exact fun i hi ↦ nodeBatch0885_check hi
    · exact fun i hi ↦ nodeBatch0886_check hi
    · exact fun i hi ↦ nodeBatch0887_check hi
    · exact fun i hi ↦ nodeBatch0888_check hi
    · exact fun i hi ↦ nodeBatch0889_check hi
    · exact fun i hi ↦ nodeBatch0890_check hi
    · exact fun i hi ↦ nodeBatch0891_check hi
    · exact fun i hi ↦ nodeBatch0892_check hi
    · exact fun i hi ↦ nodeBatch0893_check hi
    · exact fun i hi ↦ nodeBatch0894_check hi
    · exact fun i hi ↦ nodeBatch0895_check hi
    · exact fun i hi ↦ nodeBatch0896_check hi
    · exact fun i hi ↦ nodeBatch0897_check hi
    · exact fun i hi ↦ nodeBatch0898_check hi
    · exact fun i hi ↦ nodeBatch0899_check hi
    · exact fun i hi ↦ nodeBatch0900_check hi
    · exact fun i hi ↦ nodeBatch0901_check hi
    · exact fun i hi ↦ nodeBatch0902_check hi
    · exact fun i hi ↦ nodeBatch0903_check hi
    · exact fun i hi ↦ nodeBatch0904_check hi
    · exact fun i hi ↦ nodeBatch0905_check hi
    · exact fun i hi ↦ nodeBatch0906_check hi
    · exact fun i hi ↦ nodeBatch0907_check hi
    · exact fun i hi ↦ nodeBatch0908_check hi
    · exact fun i hi ↦ nodeBatch0909_check hi
    · exact fun i hi ↦ nodeBatch0910_check hi
    · exact fun i hi ↦ nodeBatch0911_check hi
    · exact fun i hi ↦ nodeBatch0912_check hi
    · exact fun i hi ↦ nodeBatch0913_check hi
    · exact fun i hi ↦ nodeBatch0914_check hi
    · exact fun i hi ↦ nodeBatch0915_check hi
    · exact fun i hi ↦ nodeBatch0916_check hi
    · exact fun i hi ↦ nodeBatch0917_check hi
    · exact fun i hi ↦ nodeBatch0918_check hi
    · exact fun i hi ↦ nodeBatch0919_check hi
    · exact fun i hi ↦ nodeBatch0920_check hi
    · exact fun i hi ↦ nodeBatch0921_check hi
    · exact fun i hi ↦ nodeBatch0922_check hi
    · exact fun i hi ↦ nodeBatch0923_check hi
    · exact fun i hi ↦ nodeBatch0924_check hi
    · exact fun i hi ↦ nodeBatch0925_check hi
    · exact fun i hi ↦ nodeBatch0926_check hi
    · exact fun i hi ↦ nodeBatch0927_check hi
    · exact fun i hi ↦ nodeBatch0928_check hi
    · exact fun i hi ↦ nodeBatch0929_check hi
    · exact fun i hi ↦ nodeBatch0930_check hi
    · exact fun i hi ↦ nodeBatch0931_check hi
    · exact fun i hi ↦ nodeBatch0932_check hi
    · exact fun i hi ↦ nodeBatch0933_check hi
    · exact fun i hi ↦ nodeBatch0934_check hi
    · exact fun i hi ↦ nodeBatch0935_check hi
    · exact fun i hi ↦ nodeBatch0936_check hi
    · exact fun i hi ↦ nodeBatch0937_check hi
    · exact fun i hi ↦ nodeBatch0938_check hi
    · exact fun i hi ↦ nodeBatch0939_check hi
    · exact fun i hi ↦ nodeBatch0940_check hi
    · exact fun i hi ↦ nodeBatch0941_check hi
    · exact fun i hi ↦ nodeBatch0942_check hi
    · exact fun i hi ↦ nodeBatch0943_check hi
    · exact fun i hi ↦ nodeBatch0944_check hi
    · exact fun i hi ↦ nodeBatch0945_check hi
    · exact fun i hi ↦ nodeBatch0946_check hi
    · exact fun i hi ↦ nodeBatch0947_check hi
    · exact fun i hi ↦ nodeBatch0948_check hi
    · exact fun i hi ↦ nodeBatch0949_check hi
    · exact fun i hi ↦ nodeBatch0950_check hi
    · exact fun i hi ↦ nodeBatch0951_check hi
    · exact fun i hi ↦ nodeBatch0952_check hi
    · exact fun i hi ↦ nodeBatch0953_check hi
    · exact fun i hi ↦ nodeBatch0954_check hi
    · exact fun i hi ↦ nodeBatch0955_check hi
    · exact fun i hi ↦ nodeBatch0956_check hi
    · exact fun i hi ↦ nodeBatch0957_check hi
    · exact fun i hi ↦ nodeBatch0958_check hi
    · exact fun i hi ↦ nodeBatch0959_check hi
    · exact fun i hi ↦ nodeBatch0960_check hi
    · exact fun i hi ↦ nodeBatch0961_check hi
    · exact fun i hi ↦ nodeBatch0962_check hi
    · exact fun i hi ↦ nodeBatch0963_check hi
    · exact fun i hi ↦ nodeBatch0964_check hi
    · exact fun i hi ↦ nodeBatch0965_check hi
    · exact fun i hi ↦ nodeBatch0966_check hi
    · exact fun i hi ↦ nodeBatch0967_check hi
    · exact fun i hi ↦ nodeBatch0968_check hi
    · exact fun i hi ↦ nodeBatch0969_check hi
    · exact fun i hi ↦ nodeBatch0970_check hi
    · exact fun i hi ↦ nodeBatch0971_check hi
    · exact fun i hi ↦ nodeBatch0972_check hi
    · exact fun i hi ↦ nodeBatch0973_check hi
    · exact fun i hi ↦ nodeBatch0974_check hi
    · exact fun i hi ↦ nodeBatch0975_check hi
    · exact fun i hi ↦ nodeBatch0976_check hi
    · exact fun i hi ↦ nodeBatch0977_check hi
    · exact fun i hi ↦ nodeBatch0978_check hi
    · exact fun i hi ↦ nodeBatch0979_check hi
    · exact fun i hi ↦ nodeBatch0980_check hi
    · exact fun i hi ↦ nodeBatch0981_check hi
    · exact fun i hi ↦ nodeBatch0982_check hi
    · exact fun i hi ↦ nodeBatch0983_check hi
    · exact fun i hi ↦ nodeBatch0984_check hi
    · exact fun i hi ↦ nodeBatch0985_check hi
    · exact fun i hi ↦ nodeBatch0986_check hi
    · exact fun i hi ↦ nodeBatch0987_check hi
    · exact fun i hi ↦ nodeBatch0988_check hi
    · exact fun i hi ↦ nodeBatch0989_check hi
    · exact fun i hi ↦ nodeBatch0990_check hi
    · exact fun i hi ↦ nodeBatch0991_check hi
    · exact fun i hi ↦ nodeBatch0992_check hi
    · exact fun i hi ↦ nodeBatch0993_check hi
    · exact fun i hi ↦ nodeBatch0994_check hi
    · exact fun i hi ↦ nodeBatch0995_check hi
    · exact fun i hi ↦ nodeBatch0996_check hi
    · exact fun i hi ↦ nodeBatch0997_check hi
    · exact fun i hi ↦ nodeBatch0998_check hi
    · exact fun i hi ↦ nodeBatch0999_check hi
    · exact fun i hi ↦ nodeBatch1000_check hi
    · exact fun i hi ↦ nodeBatch1001_check hi
    · exact fun i hi ↦ nodeBatch1002_check hi
    · exact fun i hi ↦ nodeBatch1003_check hi
  have h := key (a / 8) (by omega) (a % 8) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at h

end NavierStokes.Nonuniqueness.Exact.OddPairing
