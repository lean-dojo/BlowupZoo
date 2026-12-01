/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0116
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1024` to `1031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1024` to `1031`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1024` to `node1031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1024_first`, `_second` to `node1031_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1024 : ℕ :=
  consChunk 288 0x8000000000001339fecacf888000000000004a91e7f359067fffffffffffafaa0eeab00d <|
  consChunk 288 0x80000000000009253a482c9a7fffffffffffec4a677e1b6b7fffffffffffed25f9af2f7d <|
  consChunk 288 0x7ffffffffffffaa9cd533197800000000000043fa9d228957ffffffffffff38b58002e2d <|
  consChunk 288 0x8000000000000205ece46dba7ffffffffffffd8bcc3f12de80000000000008495c98869c <|
  consChunk 288 0x7ffffffffffffe70eb05f9aa7ffffffffffffd93c11d158b800000000000053bbf39ecbd <|
  consChunk 288 0x7ffffffffffffe01a47fdd1a80000000000003105ca358a180000000000000cea4eb0ed0 <|
  consChunk 288 0x7fffffffffffff49b6155477800000000000013c2bbb33cf7ffffffffffffe57c3fe7e65 <|
  consChunk 288 0x7ffffffffffffeb0f1579073800000000000001e3253c4e77ffffffffffffdeb3b68856e <|
  consChunk 288 0x800000000038190ef101d0d18000000000558ee2f111e5f38000000000000028bc2d61c4 <|
  consChunk 288 0x80000000000ea9cb6cf2e797800000000012d39fc06c5298800000000019ed2278000a5c <|
  consChunk 288 0x800000000009aa51249e73f180000000000cebff9a1431ce80000000000b455b119f5deb <|
  consChunk 288 0x8000000000021113b7ac2a64800000000003b2c451cfc3488000000000039e256c48e22d <|
  consChunk 288 0x8000000000005b4b21668f1e80000000000842c6ceeac4d1800000000009920c208bab5a <|
  consChunk 288 0x8000000000001d4704e7a84f800000000003d343313901468000000000021a38e0eac9f9 <|
  consChunk 288 0x800000000000de2bdb2e328280000000000034aa6aeeeb1a80000000000468ceea3fadd6 <|
  consChunk 288 0x800000000004e231930790f780000000000025e290a4c2be800000000002945be956ead1 <|
  consChunk 288 0x80000000000008652ce0ae63800000000004ecf3c6853d7c8000000000001581ceb12f3c <|
  0x80000000000057bd70b6ed1b800000000001637b0b0dfa3080000000000000022acf2cdf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1024` pass. -/
theorem node1024_first : firstCheck 1024 node1024 = true := by
  cega

/-- The fields `13` to `24` of the node `1024` pass. -/
theorem node1024_second : fieldsCheck 13 12 1024 node1024 = true := by
  cega

/-- The stored value of the node `1025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1025 : ℕ :=
  consChunk 288 0x8000000000001276656862dc800000000000479b38dae9867fffffffffffb2d56c7d190a <|
  consChunk 288 0x80000000000008c73ea9a4757fffffffffffed1297aea96e7fffffffffffede4b6a32236 <|
  consChunk 288 0x7ffffffffffffae2cffb829f800000000000041170022fe07ffffffffffff406e314f364 <|
  consChunk 288 0x80000000000001f75b7d34057ffffffffffffdad9164264b80000000000007fa5d191e2f <|
  consChunk 288 0x7ffffffffffffe8a4b7c203f7ffffffffffffdaab9a727f0800000000000050c2068b199 <|
  consChunk 288 0x7ffffffffffffe107a4f9d8780000000000002f6cc5e0fe480000000000000c4550946ff <|
  consChunk 288 0x7fffffffffffff5559df40508000000000000126572f8bc47ffffffffffffe66ecb721e0 <|
  consChunk 288 0x7ffffffffffffec4f5bcace7800000000000001c94173e707ffffffffffffdf951cf8c1e <|
  consChunk 288 0x800000000035ddaf35e26ec680000000005263bda96b5751800000000000002a2d86bf03 <|
  consChunk 288 0x80000000000e0c65696df89a80000000001202bb211fffee800000000018d55dc60290e6 <|
  consChunk 288 0x8000000000095a0e9382704580000000000c79305cd5dc3080000000000ad3e6d8d15683 <|
  consChunk 288 0x800000000002115a61b90656800000000003a1f7928a6a2f800000000003833303f3265c <|
  consChunk 288 0x80000000000055aefd5bd97a8000000000080ddd651142668000000000090ea131898566 <|
  consChunk 288 0x8000000000001b6bdeb3f9248000000000039fa80f167e5880000000000225502fbdb643 <|
  consChunk 288 0x800000000000eaf3afcea687800000000000318e0c42f1848000000000045430293ba2b3 <|
  consChunk 288 0x800000000004a1b5b83d62ce8000000000002a75e9cee0c580000000000265fb0ee97927 <|
  consChunk 288 0x800000000000080feff239a6800000000004bd329fb9b3598000000000001858c19b638e <|
  0x80000000000057eb6d23df5f8000000000015b0fdd76515c80000000000000021d90ddb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1025` pass. -/
theorem node1025_first : firstCheck 1025 node1025 = true := by
  cega

/-- The fields `13` to `24` of the node `1025` pass. -/
theorem node1025_second : fieldsCheck 13 12 1025 node1025 = true := by
  cega

/-- The stored value of the node `1026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1026 : ℕ :=
  consChunk 288 0x80000000000011bba40c536980000000000044c647f4356e7fffffffffffb5dc972f8983 <|
  consChunk 288 0x800000000000086d7776936f7fffffffffffedd1c7ad0be97fffffffffffee9b0a60c657 <|
  consChunk 288 0x7ffffffffffffb1927538df480000000000003e55dba8c9c7ffffffffffff47cffddde9d <|
  consChunk 288 0x80000000000001e93439754b7ffffffffffffdcd70575d9480000000000007aeac296ea5 <|
  consChunk 288 0x7ffffffffffffea21fa972397ffffffffffffdc0bcd0507a80000000000004de5fe5e1bb <|
  consChunk 288 0x7ffffffffffffe1ef0195bda80000000000002de2cb9e37280000000000000ba85a92b6a <|
  consChunk 288 0x7fffffffffffff605755c49f8000000000000111e492a1a87ffffffffffffe757d290e6a <|
  consChunk 288 0x7ffffffffffffed7cffc36cb800000000000001afad36a3a7ffffffffffffe071052ba25 <|
  consChunk 288 0x800000000033bcfff61cfba780000000004f5bbf95510a4f800000000000002b67633197 <|
  consChunk 288 0x80000000000d765534e90aaf8000000000113c42d4ba7651800000000017cae176366ec5 <|
  consChunk 288 0x8000000000090cce7b9d44c980000000000c0a9b8397865480000000000a6788d7a35c79 <|
  consChunk 288 0x800000000002116f056b63f68000000000039107e7fc3a3180000000000369050e60e70a <|
  consChunk 288 0x8000000000005071a902d65a800000000007d9ac52a8c9bc80000000000892dd9aed548e <|
  consChunk 288 0x8000000000001a0a408cad3a8000000000036ecc7083c38c8000000000022f4fbc4fb62b <|
  consChunk 288 0x800000000000f73cd733eac78000000000002eb678b3165a8000000000043f4412070f15 <|
  consChunk 288 0x800000000004645ca2cd705b8000000000002f338cf1ce058000000000023aea6030375d <|
  consChunk 288 0x80000000000007be7f6d112b8000000000048f05ba831c8e8000000000001b7e10d094e3 <|
  0x8000000000005818c4d6a3f780000000000152e5add941a0800000000000000210ba1e34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1026` pass. -/
theorem node1026_first : firstCheck 1026 node1026 = true := by
  cega

/-- The fields `13` to `24` of the node `1026` pass. -/
theorem node1026_second : fieldsCheck 13 12 1026 node1026 = true := by
  cega

/-- The stored value of the node `1027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1027 : ℕ :=
  consChunk 288 0x800000000000110951602df28000000000004211984874ee7fffffffffffb8c1341154d4 <|
  consChunk 288 0x8000000000000817b6a8ada17fffffffffffee88612337da7fffffffffffef4950d35723 <|
  consChunk 288 0x7ffffffffffffb4cf2b2362280000000000003bb5b2bd41f7ffffffffffff4edeca8e96f <|
  consChunk 288 0x80000000000001db76cc0eaa7ffffffffffffdeb843820698000000000000766272a3f01 <|
  consChunk 288 0x7ffffffffffffeb87eeb139d7ffffffffffffdd5d4997f3f80000000000004b26c0169b3 <|
  consChunk 288 0x7ffffffffffffe2d0560957080000000000002c675bfaaf880000000000000b1305ff7f9 <|
  consChunk 288 0x7fffffffffffff6ab72850d980000000000000febe73a9237ffffffffffffe837b004d8f <|
  consChunk 288 0x7ffffffffffffee990d43cc180000000000000196837b85a7ffffffffffffe14770b96a0 <|
  consChunk 288 0x800000000031b5d75db24eb380000000004c7506f57565d9800000000000002c6ebacd6b <|
  consChunk 288 0x80000000000ce72dcfb9c0288000000000107fc25d241698800000000016cce341c8451e <|
  consChunk 288 0x800000000008c271119739ed80000000000ba00d57bf10df80000000000a0015433f4c39 <|
  consChunk 288 0x800000000002115134dd5fa98000000000037ffa99298b378000000000034fa147a2e269 <|
  consChunk 288 0x8000000000004b8cc85fe0da800000000007a63f272ebfc78000000000081e4a878a0bdd <|
  consChunk 288 0x800000000000191362715e76800000000003408d3dc200cb8000000000023844386c6c82 <|
  consChunk 288 0x80000000000102fcd4e3ec388000000000002c1d93aed9b88000000000042a1c91ebdb2a <|
  consChunk 288 0x8000000000042a089e0635f7800000000000340b5830a94480000000000212f24adc458c <|
  consChunk 288 0x8000000000000770afafdeb880000000000462695a9b0bc88000000000001ee01413b76d <|
  0x800000000000584580d4f07a8000000000014afa588c726f800000000000000204476b71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1027` pass. -/
theorem node1027_first : firstCheck 1027 node1027 = true := by
  cega

/-- The fields `13` to `24` of the node `1027` pass. -/
theorem node1027_second : fieldsCheck 13 12 1027 node1027 = true := by
  cega

/-- The stored value of the node `1028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1028 : ℕ :=
  consChunk 288 0x800000000000105f069531cb8000000000003f7bb7434bb97fffffffffffbb84db9dbd43 <|
  consChunk 288 0x80000000000007c5ce6e166c7fffffffffffef36cb019ccc7fffffffffffefefe471cc3c <|
  consChunk 288 0x7ffffffffffffb7e51426c86800000000000039350b644c67ffffffffffff559e653c941 <|
  consChunk 288 0x80000000000001ce21f70f657ffffffffffffe07e75c4c838000000000000720abc7f1af <|
  consChunk 288 0x7ffffffffffffecd7fb98cf67ffffffffffffdea0acf50c1800000000000048832f58fbb <|
  consChunk 288 0x7ffffffffffffe3aba64dd3580000000000002af9f2fbd9380000000000000a84f4bab5e <|
  consChunk 288 0x7fffffffffffff748174a07e80000000000000ecd063c8cb7ffffffffffffe90ebd671b5 <|
  consChunk 288 0x7ffffffffffffefa483505e68000000000000017dd8623787ffffffffffffe21869f3a92 <|
  consChunk 288 0x80000000002fc6f59f58126d800000000049ade111291519800000000000002d48300e87 <|
  consChunk 288 0x80000000000c5e926e0947af80000000000fccba2faca190800000000015dab43e319dfd <|
  consChunk 288 0x8000000000087ad5ff05119980000000000b395c831af38f8000000000099d57833fe3b1 <|
  consChunk 288 0x80000000000210fed51981e88000000000036ed8737c03b28000000000033707c5f8fcb2 <|
  consChunk 288 0x80000000000046fa65ef4e1e80000000000773a1e9488ece800000000007b07768e0691d <|
  consChunk 288 0x8000000000001879f5775eb080000000000314c8694c7343800000000002403900f32160 <|
  consChunk 288 0x8000000000010e2b4a6b077e80000000000029bdb8ce49a780000000000414cad21a0807 <|
  consChunk 288 0x800000000003f29bb35a5c4580000000000038ef3ada14fd800000000001edddf91a55c9 <|
  consChunk 288 0x8000000000000726567978328000000000043758be7601cf800000000000226f2a683696 <|
  0x8000000000005871976594fc800000000001434bb7d5da3d8000000000000001f835597d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1028` pass. -/
theorem node1028_first : firstCheck 1028 node1028 = true := by
  cega

/-- The fields `13` to `24` of the node `1028` pass. -/
theorem node1028_second : fieldsCheck 13 12 1028 node1028 = true := by
  cega

/-- The stored value of the node `1029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1029 : ℕ :=
  consChunk 288 0x8000000000000fbc5fac98f08000000000003d033d75ded07fffffffffffbe2918ed7014 <|
  consChunk 288 0x8000000000000777916e68647fffffffffffefdd6947bb177ffffffffffff08f1de9c45b <|
  consChunk 288 0x7ffffffffffffbad61d2cb97800000000000036d270886b37ffffffffffff5c1282e0d6f <|
  consChunk 288 0x80000000000001c133b6aea47ffffffffffffe22b344558780000000000006de181b4094 <|
  consChunk 288 0x7ffffffffffffee137aab9687ffffffffffffdfd69001b08800000000000045fa2ff90be <|
  consChunk 288 0x7ffffffffffffe481005bee68000000000000299a09b5df0800000000000009fdd071693 <|
  consChunk 288 0x7fffffffffffff7dbdce266480000000000000dc06eaf5a87ffffffffffffe9dd52ac81d <|
  consChunk 288 0x7fffffffffffff0a054740f480000000000000165ba357fc7ffffffffffffe2e4026ffa6 <|
  consChunk 288 0x80000000002def0620152d4c80000000004704cb6e6964f2800000000000002df818e5da <|
  consChunk 288 0x80000000000bdc362ddaf08580000000000f22a01933f33c800000000014f3c08f170fe2 <|
  consChunk 288 0x80000000000835dc3ec80d2980000000000ad66a319839198000000000093f1257f3f03d <|
  consChunk 288 0x8000000000021073a0438f6c8000000000035dae13b14eb08000000000031f33067d6a44 <|
  consChunk 288 0x80000000000042b4ed3e2b5580000000000741e17d9e508e80000000000748f9e8c25731 <|
  consChunk 288 0x800000000000183221876d34800000000002eb5d1092cc0c8000000000024737b2d7197c <|
  consChunk 288 0x80000000000118c17500e5cf8000000000002791b3beafdc800000000003ff5f60b1490c <|
  consChunk 288 0x800000000003bdf7dcf2c3b78000000000003dd31602220f800000000001cb7b688008a6 <|
  consChunk 288 0x80000000000006df4afa67578000000000040dce334bd339800000000000261d895dfc1e <|
  0x800000000000589d00911a3b8000000000013bd7b56468878000000000000001ec809461

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1029` pass. -/
theorem node1029_first : firstCheck 1029 node1029 = true := by
  cega

/-- The fields `13` to `24` of the node `1029` pass. -/
theorem node1029_second : fieldsCheck 13 12 1029 node1029 = true := by
  cega

/-- The stored value of the node `1030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1030 : ℕ :=
  consChunk 288 0x8000000000000f20fbf960cd8000000000003aa6cf473a207fffffffffffc0af68ccc0d5 <|
  consChunk 288 0x800000000000072cd330392c7ffffffffffff07c9ca446a17ffffffffffff12753b2ba71 <|
  consChunk 288 0x7ffffffffffffbda42835eef8000000000000348c7483f187ffffffffffff623ebbc5de8 <|
  consChunk 288 0x80000000000001b4a97b82f67ffffffffffffe3c0073b46c800000000000069e4ae09f07 <|
  consChunk 288 0x7ffffffffffffef3bb6048c77ffffffffffffe0ff87444818000000000000438aa868c2c <|
  consChunk 288 0x7ffffffffffffe55079c16338000000000000284718765508000000000000097d4925aee <|
  consChunk 288 0x7fffffffffffff86734ff68080000000000000cc4f879ae87ffffffffffffeaa3c5c3261 <|
  consChunk 288 0x7fffffffffffff18d671bf2c8000000000000014e32d8c407ffffffffffffe3aa511e5cb <|
  consChunk 288 0x80000000002c2ca827943920800000000044786ec8e631f3800000000000002e8283d047 <|
  consChunk 288 0x80000000000b5fd942ace68d80000000000e80e3206071a7800000000014178b243e77cf <|
  consChunk 288 0x800000000007f362801a3f4980000000000a77200e505bef800000000008e5022a1e5afc <|
  consChunk 288 0x8000000000020fa96ae5c3248000000000034c8b15c458fb8000000000030818feee5eb9 <|
  consChunk 288 0x8000000000003eb725a71778800000000007110b4fedad22800000000006e76ddffd9899 <|
  consChunk 288 0x800000000000183173724aa8800000000002c42b976fbfb08000000000024d48417e23fd <|
  consChunk 288 0x80000000000122b9e1b2a52e8000000000002594b9e15523800000000003e9ea22330d34 <|
  consChunk 288 0x8000000000038bff2f92b2f380000000000042ac9835d94a800000000001ab9b7026d1ac <|
  consChunk 288 0x800000000000069b65e0ded6800000000003e5c31ff37f8c80000000000029df0ee1aac0 <|
  0x80000000000058c7b59bd0f9800000000001349c4abb58d88000000000000001e125e0d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1030` pass. -/
theorem node1030_first : firstCheck 1030 node1030 = true := by
  cega

/-- The fields `13` to `24` of the node `1030` pass. -/
theorem node1030_second : fieldsCheck 13 12 1030 node1030 = true := by
  cega

/-- The stored value of the node `1031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1031 : ℕ :=
  consChunk 288 0x8000000000000e8c7ec00ec480000000000038651d936e3d7fffffffffffc31938d4ce17 <|
  consChunk 288 0x80000000000006e5689021097ffffffffffff114c1fe64167ffffffffffff1b8d9937cc7 <|
  consChunk 288 0x7ffffffffffffc0510614cb180000000000003261b401ea67ffffffffffff6826867862e <|
  consChunk 288 0x80000000000001a8806bec2f7ffffffffffffe53e638e25c800000000000066123befc8f <|
  consChunk 288 0x7fffffffffffff051e6971e37ffffffffffffe21c228dadd8000000000000413384c0860 <|
  consChunk 288 0x7ffffffffffffe61a2cdd649800000000000027009937f2080000000000000903134bcfd <|
  consChunk 288 0x7fffffffffffff8ea8b566b080000000000000bd98b699c47ffffffffffffeb626a4b6b4 <|
  consChunk 288 0x7fffffffffffff26c95e74978000000000000013749643f17ffffffffffffe46b702a26c <|
  consChunk 288 0x80000000002a7e7cd1803ab280000000004207950d962ccd800000000000002eeb38e621 <|
  consChunk 288 0x80000000000ae9444edc7b3480000000000de6f1e337044280000000001345a69190ea73 <|
  consChunk 288 0x800000000007b347f22dc46580000000000a1b6ca7cb9ba88000000000088ee0f44ab17b <|
  consChunk 288 0x8000000000020e990e92bf048000000000033b80667aa7e1800000000002f1acf6d3b32f <|
  consChunk 288 0x8000000000003afc2d67730c800000000006e12c62750ed58000000000068b75456fdf67 <|
  consChunk 288 0x800000000000186eb9aba6098000000000029f15bb3baf9a80000000000252717ef6015f <|
  consChunk 288 0x8000000000012c1057f09ac880000000000023c2655e4943800000000003d47a11c29357 <|
  consChunk 288 0x8000000000035c93fe566f7d8000000000004773120f8fc98000000000018e11b49570ca <|
  consChunk 288 0x800000000000065a815fd6a0800000000003bf300d94ef748000000000002da918415dc2 <|
  0x80000000000058f1ae446bcf8000000000012d977ffc371b8000000000000001d6221cc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1031` pass. -/
theorem node1031_first : firstCheck 1031 node1031 = true := by
  cega

/-- The fields `13` to `24` of the node `1031` pass. -/
theorem node1031_second : fieldsCheck 13 12 1031 node1031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
