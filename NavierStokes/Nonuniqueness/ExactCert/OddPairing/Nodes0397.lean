/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0385
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3176` to `3183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3176` to `3183`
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

* `node3176` to `node3183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3176_first`, `_second` to `node3183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3176 : ℕ :=
  consChunk 288 0x8000000000061b5534b093e38000000000094c8eaf2cc23d7ffffffffffa68b5df1c5a55 <|
  consChunk 288 0x800000000002b46b69b087007ffffffffffc8014dc2692157ffffffffffc315d30836f74 <|
  consChunk 288 0x7ffffffffffe420568990130800000000000e4ee419126757ffffffffffe246f76ea64ae <|
  consChunk 288 0x800000000000957f439625a97fffffffffff17475be097d48000000000012d5e2aceb94d <|
  consChunk 288 0x7fffffffffff772bc4cdfe3e7fffffffffff7914e9411323800000000000b510cfeeda0e <|
  consChunk 288 0x7fffffffffffc0a5bfe9fcf08000000000009fb655f53ea28000000000000889bb72d92a <|
  consChunk 288 0x7fffffffffffec04f5ea39d2800000000000554fa2d6e7dd7fffffffffffa372869db66a <|
  consChunk 288 0x7fffffffffffaf51ae1455a67ffffffffffff12430d721d07fffffffffff9ac2a0745265 <|
  consChunk 288 0x800000429ec9d4ec9f364de08000001aa69c8702483e882480000000000005bf5643adb3 <|
  consChunk 288 0x8000000955d70f5b3c1075f28000000ac279aedd20ab865e8000001c1198588f19ed9dc4 <|
  consChunk 288 0x8000000094ea49f59070a44980000002a25a115ef5e12f79800000057134572da7054f0e <|
  consChunk 288 0x80000000a43610f9d89ca0af800000010b7d17dcbcc15118800000024588fd9751184d4f <|
  consChunk 288 0x8000000034375ca49729588d80000000636c112e147986f4800000003c20751b730b6047 <|
  consChunk 288 0x800000004a78b11d5a803a2080000000006b9c285b60044f8000000037c903e2feb65a90 <|
  consChunk 288 0x80000000164a04be0a38da5980000000189bbb59075abed3800000000bc36d42c5baa700 <|
  consChunk 288 0x8000000000c2685328838a33800000001e8ceff9226e0b4280000000016bdbe18cf0a837 <|
  consChunk 288 0x8000000000000caf8ff634e1800000000015e5c9436423728000000012f137f4f5b2e27d <|
  0x80000000003dfb89985c4b2580000000003ee46521dfba1f8000000000000002ce2e3455

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3176` pass. -/
theorem node3176_first : firstCheck 3176 node3176 = true := by
  cega

/-- The fields `13` to `24` of the node `3176` pass. -/
theorem node3176_second : fieldsCheck 13 12 3176 node3176 = true := by
  cega

/-- The stored value of the node `3177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3177 : ℕ :=
  consChunk 288 0x800000000005d3776b9d8b06800000000008d63d21858e2c7ffffffffffab2f66aca8673 <|
  consChunk 288 0x8000000000029559f86e4dc77ffffffffffcabc7392133697ffffffffffc5f173a30b5d7 <|
  consChunk 288 0x7ffffffffffe5694392eeb4c800000000000da26dfebea627ffffffffffe3c251f027add <|
  consChunk 288 0x8000000000008f30c88098537fffffffffff236e68c640208000000000011f7304b8f17c <|
  consChunk 288 0x7fffffffffff7e4aac97ee127fffffffffff7f431fdd6050800000000000ad4171691273 <|
  consChunk 288 0x7fffffffffffc35d57e92c2480000000000097f578d5a4f3800000000000082c7b67bac5 <|
  consChunk 288 0x7fffffffffffed0ed59a7499800000000000519afed693bc7fffffffffffa774f023e49b <|
  consChunk 288 0x7fffffffffffb252628ec4bd7ffffffffffff1a25f1753107fffffffffffa03d9c149b7d <|
  consChunk 288 0x8000003fd1b4947e50d8750080000019843b14b751564804800000000000055ac43a7ef9 <|
  consChunk 288 0x80000008f1e0d40f2f28991c8000000a56b7b1b5906362bc8000001b004a7020c1e72cdc <|
  consChunk 288 0x800000008f1af4a1c33044d28000000284e703e6d02d1dc0800000053f25ac8742a8d1fc <|
  consChunk 288 0x800000009c6c4d4d5ef44713800000010185c9dbfce373d0800000022f653953a3a87406 <|
  consChunk 288 0x80000000323ae4336b2fff5a800000006049a227ca2a3e5d800000003a16dfc04bfd023c <|
  consChunk 288 0x800000004766cebb1e7715718000000000695c1127ddba7a800000003520fab5fd6750ed <|
  consChunk 288 0x8000000015977e0e166c9d318000000017c221f77dac9112800000000b5a29083df31886 <|
  consChunk 288 0x8000000000c211ec828b1962800000001d047bac6ea21bd080000000015ba7ab71b5f2ed <|
  consChunk 288 0x8000000000000c61b5d65d308000000000140b14653763ec800000001279386e2e40e2f2 <|
  0x80000000003cfb64a8ec44ae80000000003ddb7ecdd710978000000000000002c93963b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3177` pass. -/
theorem node3177_first : firstCheck 3177 node3177 = true := by
  cega

/-- The fields `13` to `24` of the node `3177` pass. -/
theorem node3177_second : fieldsCheck 13 12 3177 node3177 = true := by
  cega

/-- The stored value of the node `3178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3178 : ℕ :=
  consChunk 288 0x8000000000058de83022d6408000000000086418b3ffc88d7ffffffffffafa5c9aedf8ea <|
  consChunk 288 0x800000000002773ff274719a7ffffffffffcd5f90b16bc277ffffffffffc8b4f862e18cc <|
  consChunk 288 0x7ffffffffffe6a7cdecff43c800000000000cfb6ae38f58d7ffffffffffe53016edfd2d8 <|
  consChunk 288 0x800000000000890a1fa3fe1a7fffffffffff2f23335af17080000000000111ff76b3f0b7 <|
  consChunk 288 0x7fffffffffff8520b061ba957fffffffffff853fa7a04b26800000000000a5ae15988e30 <|
  consChunk 288 0x7fffffffffffc605b7d60c9b800000000000907402c2b20680000000000007d2edce3dee <|
  consChunk 288 0x7fffffffffffee11205c46d08000000000004e0831fffe617fffffffffffab583605b5cf <|
  consChunk 288 0x7fffffffffffb5429b5909787ffffffffffff21bad7661447fffffffffffa58517ccd571 <|
  consChunk 288 0x8000003d1992bd5e9370d7a0800000186b6f7d30fdd8439480000000000004fc53ea75b8 <|
  consChunk 288 0x8000000890c4181243009f0680000009edcb7e3f7136e0ac80000019f5e8027c7c263c6c <|
  consChunk 288 0x80000000896d6db7148afa6d800000026861184d0300f54a800000050e408429ba93684a <|
  consChunk 288 0x8000000094e43a2a4839dc6280000000f7d5c0d1211e4ef88000000219c6dc2e40d9dc2f <|
  consChunk 288 0x80000000304a7bda40af55f9800000005d3722e9786c36dd800000003813167070e6b6bd <|
  consChunk 288 0x800000004467e0b5528b5f328000000000672c8509eb057d80000000329420a1aaf2d6c6 <|
  consChunk 288 0x8000000014ea955af022ba8e8000000016ed89849cef880a800000000af152aea4e06b44 <|
  consChunk 288 0x8000000000c1dee7ef1b1fc3800000001b89342cfcddacc480000000014bb4237b64a202 <|
  consChunk 288 0x8000000000000c15f2b3cb5080000000001269a532bf807b800000001201836bc4bff75e <|
  0x80000000003bf884ceed016380000000003cd00c0a0f73008000000000000002c41489d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3178` pass. -/
theorem node3178_first : firstCheck 3178 node3178 = true := by
  cega

/-- The fields `13` to `24` of the node `3178` pass. -/
theorem node3178_second : fieldsCheck 13 12 3178 node3178 = true := by
  cega

/-- The stored value of the node `3179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3179 : ℕ :=
  consChunk 288 0x8000000000054aa54c25857a800000000007f61763f499017ffffffffffb3ef3d5e840a4 <|
  consChunk 288 0x8000000000025a1cd9edfb907ffffffffffcfead453e78ac7ffffffffffcb60811cd80a0 <|
  consChunk 288 0x7ffffffffffe7dbfbe497499800000000000c59da4a74aeb7ffffffffffe69069fe0a2f4 <|
  consChunk 288 0x800000000000830c23e0f9ab7fffffffffff3a66e4fc860380000000000105028d25ff98 <|
  consChunk 288 0x7fffffffffff8baf0daa43c07fffffffffff8b0a8f5cdfd48000000000009e567eadf58e <|
  consChunk 288 0x7fffffffffffc89e6000cd268000000000008931fa10cff5800000000000077cd61dc70b <|
  consChunk 288 0x7fffffffffffef0bd689c5268000000000004a967be3e80f7fffffffffffaf1c57869e7b <|
  consChunk 288 0x7fffffffffffb822221a32c57ffffffffffff2906118210f7fffffffffffaa99555a1602 <|
  consChunk 288 0x8000003a767f6e658fbde2c0800000175c32595807ead6a080000000000004a3f58106b7 <|
  consChunk 288 0x80000008328532fc8c83215a8000000987bca02cec62014c80000018f285bcfbfe04b530 <|
  consChunk 288 0x8000000083e29ed03daf4d82800000024cc82a5fbf21cdb980000004de89f3e1c253c2be <|
  consChunk 288 0x800000008d9de6bdb946bb9c80000000ee6d2281f37dc1d98000000204b05e5247b938d2 <|
  consChunk 288 0x800000002e6660af6a64e54a800000005a34c7486daf8d0e800000003615c6a5b4160ecf <|
  consChunk 288 0x80000000417c6ae2796ab27b8000000000650aaef9858aa58000000030220ade07e45c30 <|
  consChunk 288 0x8000000014431a3243f5206080000000161e09bb7f2cf74e800000000a891a6407e81c38 <|
  consChunk 288 0x8000000000c1cb2aed7a8201800000001a1b3ae64dec265580000000013c05e4ccdf0892 <|
  consChunk 288 0x8000000000000bcc2fe5fd6c800000000010ff2174cc346480000000118a2e6b2c3fb84e <|
  0x80000000003af35b183df48880000000003bc27d969057588000000000000002bec99171

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3179` pass. -/
theorem node3179_first : firstCheck 3179 node3179 = true := by
  cega

/-- The fields `13` to `24` of the node `3179` pass. -/
theorem node3179_second : fieldsCheck 13 12 3179 node3179 = true := by
  cega

/-- The stored value of the node `3180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3180 : ℕ :=
  consChunk 288 0x80000000000509ab19709f568000000000078c2d07ec481f7ffffffffffb80c8a604e1e5 <|
  consChunk 288 0x8000000000023def8e61bc697ffffffffffd25e7aeb26be97ffffffffffcdf43c22d1950 <|
  consChunk 288 0x7ffffffffffe905da76e870d800000000000bbdb7ea6299e7ffffffffffe7e375b3cb69b <|
  consChunk 288 0x8000000000007d3784520f427fffffffffff453ae2dfa985800000000000f87b115c091f <|
  consChunk 288 0x7fffffffffff91f721c279b37fffffffffff90a4071bce2e800000000000973a4c8fe754 <|
  consChunk 288 0x7fffffffffffcb26e1b5c0fc800000000000822f383da6288000000000000729fcae95cf <|
  consChunk 288 0x7fffffffffffeffef9a27be9800000000000474513a047e37fffffffffffb2c169d49fc1 <|
  consChunk 288 0x7fffffffffffbaf0ca59a6b57ffffffffffff300bdd80b4f7fffffffffffaf7ab9919aea <|
  consChunk 288 0x80000037e885fc21d816ad28800000165675ea91a25b92c48000000000000451931c0265 <|
  consChunk 288 0x80000007d726592953c4c9ee8000000924905c05fb598b5a80000017f632b0e5bafa9fa4 <|
  consChunk 288 0x800000007e7b4e393036af9080000002321b77770fe4e26b80000004b0060e42d0b3f972 <|
  consChunk 288 0x8000000086993213f9345ba780000000e54be473640147e780000001f023c26dc6c00720 <|
  consChunk 288 0x800000002c8ec481d2fe9ffd800000005742b958a74f990480000000341f92c78226794e <|
  consChunk 288 0x800000003ea4dcc270ee67cc800000000062f3f76304a1a2800000002dca404ce6dbb846 <|
  consChunk 288 0x8000000013a0dc1a3ef2c028800000001553b5b9d069b729800000000a21af17e5d0faed <|
  consChunk 288 0x8000000000c1d29052e5f0618000000018baa35532be878f80000000012ca19dfd6dd944 <|
  consChunk 288 0x8000000000000b8457fb473080000000000fc8fb2919ef918000000011134fa606e2c453 <|
  0x800000000039ec53dbb9822080000000003ab33f7d72081b8000000000000002b9634de5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3180` pass. -/
theorem node3180_first : firstCheck 3180 node3180 = true := by
  cega

/-- The fields `13` to `24` of the node `3180` pass. -/
theorem node3180_second : fieldsCheck 13 12 3180 node3180 = true := by
  cega

/-- The stored value of the node `3181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3181 : ℕ :=
  consChunk 288 0x800000000004caf4a2d9c22e800000000007264b8590b1137ffffffffffbbfe89603b435 <|
  consChunk 288 0x80000000000222b65b6cf34a7ffffffffffd4baccd8e5b3b7ffffffffffd07064ea41c32 <|
  consChunk 288 0x7ffffffffffea257cb278a41800000000000b26fc025bf3b7ffffffffffe9296ae005186 <|
  consChunk 288 0x800000000000778cc77c36217fffffffffff4fa0c7913c4a800000000000ec6790c66b82 <|
  consChunk 288 0x7fffffffffff97fa657178a47fffffffffff960c5d7039138000000000009059007875dd <|
  consChunk 288 0x7fffffffffffcd9ede2415978000000000007b6b6da7b87f80000000000006da2e3f520f <|
  consChunk 288 0x7ffffffffffff0ea8c9ea309800000000000441329de35667fffffffffffb647964475fb <|
  consChunk 288 0x7fffffffffffbdae70cf29887ffffffffffff36d0617f0837fffffffffffb429c9453050 <|
  consChunk 288 0x800000356fa2e24405d13d60800000155a2698231ba15e7c80000000000004051118ea4c <|
  consChunk 288 0x800000077ea7bc12dc6917b480000008c449cda4306e50868000001700f89e7f17693cd8 <|
  consChunk 288 0x8000000079382040d5033564800000021859a95711f031088000000482b7eeaea45a5533 <|
  consChunk 288 0x800000007fd5ce38e36dcb2780000000dc71cf2cdcacd63780000001dc229aea302cbf92 <|
  consChunk 288 0x800000002ac3ce5260f2da4d80000000546119f571a659e28000000032311212d488d4ff <|
  consChunk 288 0x800000003be19225ca653e68800000000060e6031c7c2a8a800000002b8c3b14bb47283d <|
  consChunk 288 0x800000001303aae01bf852c180000000148e9c351ac595b18000000009bb3e492e243509 <|
  consChunk 288 0x8000000000c1f0eb8d169c4a80000000176773c742431ab180000000011d8c06f8fc6b18 <|
  consChunk 288 0x8000000000000b3e56aeabeb80000000000ec47be6ac777880000000109cfdfb49c0db65 <|
  0x800000000038e3d673e572c3800000000039a2b8b2dccd758000000000000002b3d299ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3181` pass. -/
theorem node3181_first : firstCheck 3181 node3181 = true := by
  cega

/-- The fields `13` to `24` of the node `3181` pass. -/
theorem node3181_second : fieldsCheck 13 12 3181 node3181 = true := by
  cega

/-- The stored value of the node `3182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3182 : ℕ :=
  consChunk 288 0x8000000000048e7bc46e18f3800000000006c463054fb1017ffffffffffbfc620f0f7aff <|
  consChunk 288 0x800000000002086f0723c4be7ffffffffffd7001d2ba70497ffffffffffd2d542be43abb <|
  consChunk 288 0x7ffffffffffeb3afb1b19a48800000000000a959bac1ce017ffffffffffea627fd7009fc <|
  consChunk 288 0x800000000000720c4e86f7377fffffffffff599a5c9eb9b3800000000000e0c66400ff8f <|
  consChunk 288 0x7fffffffffff9dba68bdfb3c7fffffffffff9b43fce520ac80000000000089b2007ed4a7 <|
  consChunk 288 0x7fffffffffffd0060533dbd580000000000074e625371105800000000000068d3b6e8456 <|
  consChunk 288 0x7ffffffffffff1ce94458cc780000000000040ffeab530d57fffffffffffb9af189f47b9 <|
  consChunk 288 0x7fffffffffffc05afabb3b037ffffffffffff3d57aa948537fffffffffffb8a726349b2a <|
  consChunk 288 0x800000330bc4b30d314eeb1880000014672b6aec5f480be080000000000003be4e69411c <|
  consChunk 288 0x800000072907aa30eb4ef0f68000000866ea05df3420ffc88000001612dc404b090e9d40 <|
  consChunk 288 0x8000000074199893dc45759380000001ff80e089858fb5638000000456a1c5034ee4a940 <|
  consChunk 288 0x800000007953434b2bf6a16780000000d3de8120cdcdb7c680000001c8ae0f1038e40048 <|
  consChunk 288 0x8000000029059ad4357af0c1800000005190012463d2526780000000304ad0863587321b <|
  consChunk 288 0x800000003932d3e08021cac580000000005edeb2b0a82b188000000029676a1f0aabca65 <|
  consChunk 288 0x80000000126b56d2cb8873e48000000013cec7b24706ff5e800000000955f3d31cd3a53c <|
  consChunk 288 0x8000000000c2220cb416aa20800000001621a62306f158cb80000000010ec9d762df8e8d <|
  consChunk 288 0x8000000000000afa18dd3fdf80000000000deed033d045f280000000102750d19b2c377a <|
  0x800000000037da458344856d800000000038914b8239960a8000000000000002ae1a5a02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3182` pass. -/
theorem node3182_first : firstCheck 3182 node3182 = true := by
  cega

/-- The fields `13` to `24` of the node `3182` pass. -/
theorem node3182_second : fieldsCheck 13 12 3182 node3182 = true := by
  cega

/-- The stored value of the node `3183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3183 : ℕ :=
  consChunk 288 0x80000000000454394a16eaf88000000000066662234f151e7ffffffffffc364438b56681 <|
  consChunk 288 0x800000000001ef16dfb7b5ca7ffffffffffd92ec86cca74a7ffffffffffd52327830585f <|
  consChunk 288 0x7ffffffffffec46731618226800000000000a09892b1c3077ffffffffffeb8eefc23a7ee <|
  consChunk 288 0x8000000000006cb65851c5427fffffffffff6329949fd598800000000000d595b5672d7f <|
  consChunk 288 0x7fffffffffffa338cf0521eb7fffffffffffa04b6983faab80000000000083449ae3e97c <|
  consChunk 288 0x7fffffffffffd25c1469597d8000000000006e9ec7dd56838000000000000642f83ea2e0 <|
  consChunk 288 0x7ffffffffffff2ab17756d738000000000003e0a7f5c872f7fffffffffffbcf83d81f4d9 <|
  consChunk 288 0x7fffffffffffc2f6554ce9de7ffffffffffff43a5abe64a77fffffffffffbcf38c1e913a <|
  consChunk 288 0x80000030bccd04d5bfcaaf98800000137d66864cd946f4dc800000000000037d24f2543d <|
  consChunk 288 0x80000006d642ae48c1626421800000080c7027b5b93a5890800000152bdd95fa7a0ed6a8 <|
  consChunk 288 0x800000006f201b9ce9a279ed80000001e78ebe46f6747159800000042bc4e10e77a60d06 <|
  consChunk 288 0x800000007310f280525da66380000000cb917150003c8dd680000001b5c6e01dd5e871fb <|
  consChunk 288 0x8000000027543cf1eb3e9862800000004ecf7e5f46c54aae800000002e6d4ed3102900c1 <|
  consChunk 288 0x800000003698d88684943da980000000005cdc21d0c301ad80000000275b327c0215a95c <|
  consChunk 288 0x8000000011d7b0ed15d960f58000000013143ebeb17cc9148000000008f1f9bbab841b41 <|
  consChunk 288 0x8000000000c261c53ca2c8ca8000000014e928b635f62a868000000001005fbd4b26074f <|
  consChunk 288 0x8000000000000ab78c7b2a7a80000000000d4512a865aa8b800000000fb25ff4dba4af92 <|
  0x800000000036cfff1430f1d68000000000377f55931d9ce98000000000000002a83b2927

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3183` pass. -/
theorem node3183_first : firstCheck 3183 node3183 = true := by
  cega

/-- The fields `13` to `24` of the node `3183` pass. -/
theorem node3183_second : fieldsCheck 13 12 3183 node3183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
