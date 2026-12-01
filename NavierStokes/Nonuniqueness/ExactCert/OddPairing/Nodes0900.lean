/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0888
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7200` to `7207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7200` to `7207`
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

* `node7200` to `node7207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7200_first`, `_second` to `node7207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7200 : ℕ :=
  consChunk 288 0x800000000002bebfd2bd5dcc800000000002e45f0ee7ef497fffffffffff1d6d08352e46 <|
  consChunk 288 0x80000000000141b491c1cdf57ffffffffffebe26cb0e74a07ffffffffffe7442a2eccd8f <|
  consChunk 288 0x7fffffffffff41db17cfa14d8000000000005f19c95001207fffffffffff60d242f0677b <|
  consChunk 288 0x80000000000050ce4873a0ef7fffffffffffbebbc09d884f80000000000081b02601f02a <|
  consChunk 288 0x7fffffffffffd5b4780fcb217fffffffffffc4f6cc917fa98000000000005670b13a0d42 <|
  consChunk 288 0x7fffffffffffe1d178a359088000000000003b557a2c842c80000000000002a3281b7ca0 <|
  consChunk 288 0x7ffffffffffffb8f61835223800000000000281d31981c757fffffffffffd27ecdf01391 <|
  consChunk 288 0x7fffffffffffd26008fe75857ffffffffffff4ef4e568eb97fffffffffffe3b5261fc90f <|
  consChunk 288 0x800000106c2b53d48f7117a880000006380944f5195d188c7fffffffffffff4209c3f982 <|
  consChunk 288 0x80000002604c11fde574ac9e80000002c35cbe8944a8887380000007e04348c4a219f25c <|
  consChunk 288 0x800000002afeab553eaf19f880000000a19fdabb7bd51878800000018927c537802be3d0 <|
  consChunk 288 0x8000000027787320c89b347d8000000047021a6d57f29148800000009ec3d16be380e318 <|
  consChunk 288 0x800000000e47b167524fabd5800000001c5a47df5dd4187480000000138ff452802a42df <|
  consChunk 288 0x8000000013317c4a7efc5a02800000000024282d1b06947d800000000d33b087624ef2b9 <|
  consChunk 288 0x8000000006547a838c6fa82d8000000007512f134e1b7d5e800000000398224053e0a5d5 <|
  consChunk 288 0x8000000000576f806bafc22480000000074558253d4f1add80000000006cefd1c1329760 <|
  consChunk 288 0x8000000000000a76a088616980000000000e6c63e7166d8480000000064e71ee770cb9ae <|
  0x80000000001ce8fad09f86f980000000001d91972862db368000000000000002be1d6b2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7200` pass. -/
theorem node7200_first : firstCheck 7200 node7200 = true := by
  cega

/-- The fields `13` to `24` of the node `7200` pass. -/
theorem node7200_second : fieldsCheck 13 12 7200 node7200 = true := by
  cega

/-- The stored value of the node `7201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7201 : ℕ :=
  consChunk 288 0x8000000000028c3f8f2d9a2c80000000000292e706ca85d67fffffffffff4cdbb1f8c8e3 <|
  consChunk 288 0x8000000000012bd5a23d9de67ffffffffffedca9ec4f58eb7ffffffffffe93e4f79d1bcb <|
  consChunk 288 0x7fffffffffff50b296dcd4d08000000000005703b79cebe27fffffffffff70b2a838ddeb <|
  consChunk 288 0x8000000000004b9f1b46c9f87fffffffffffc711e26c09a58000000000007873f85ede98 <|
  consChunk 288 0x7fffffffffffda094b1925087fffffffffffc965cec0263b80000000000050fa8b68ee88 <|
  consChunk 288 0x7fffffffffffe436adb1c2eb80000000000035a09e934d468000000000000271a8bceb55 <|
  consChunk 288 0x7ffffffffffffc777a2f1dd980000000000025daa5de8f367fffffffffffd552ca88d6f9 <|
  consChunk 288 0x7fffffffffffd4d154e1cc927ffffffffffff51ccc0e36f37fffffffffffe771e0fe7368 <|
  consChunk 288 0x8000000f8268aada73ff371480000005f4422aeb1703bd727fffffffffffff2451bf9c57 <|
  consChunk 288 0x800000023c2b93b21434272b8000000299e400e8833c6591800000076c4c437586ab2360 <|
  consChunk 288 0x800000002895b954fcf5b2968000000097ce0958e785ad7f80000001734f108d3186f812 <|
  consChunk 288 0x800000002508015b3ff05aa480000000431737c150f9b5c480000000958f356a18ee07a2 <|
  consChunk 288 0x800000000d734b3da168f763800000001aeb840854d88c4a800000001272f6d7d9f6437f <|
  consChunk 288 0x80000000120441ff81bf20018000000000237383f19ee2f9800000000c65e330fd21de17 <|
  consChunk 288 0x80000000060bb64250670e898000000006ee9b2c33754a0a80000000036259c8425480ef <|
  consChunk 288 0x80000000005747a6ccd42e138000000006ca4285524f6e14800000000068303a5e962be9 <|
  consChunk 288 0x8000000000000a374505329780000000000e96f932b92e00800000000603a13f138f7680 <|
  0x80000000001c4be5b536547280000000001cae9f9aaefb918000000000000002b81f64e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7201` pass. -/
theorem node7201_first : firstCheck 7201 node7201 = true := by
  cega

/-- The fields `13` to `24` of the node `7201` pass. -/
theorem node7201_second : fieldsCheck 13 12 7201 node7201 = true := by
  cega

/-- The stored value of the node `7202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7202 : ℕ :=
  consChunk 288 0x8000000000025ba3839ea20680000000000244ea667ccc8a7fffffffffff79f61f1c5493 <|
  consChunk 288 0x80000000000116bf85fa07aa7ffffffffffef9ecfe31ad027ffffffffffeb247384eed90 <|
  consChunk 288 0x7fffffffffff5f021430a4488000000000004f3a2436023e7fffffffffff7fdd10c09c2f <|
  consChunk 288 0x8000000000004694058c24357fffffffffffcf04c281ef158000000000006f97e866fdac <|
  consChunk 288 0x7fffffffffffde2116fb29b67fffffffffffcdaafc2851bf8000000000004baee6c1c8af <|
  consChunk 288 0x7fffffffffffe68e6c6b261c8000000000003024ac1ff237800000000000023f2fb78990 <|
  consChunk 288 0x7ffffffffffffd5a2face6eb80000000000023ac1cc45f407fffffffffffd80d46dac3de <|
  consChunk 288 0x7fffffffffffd739c0ef4c327ffffffffffff54a8f2fa2907fffffffffffeafd0c1bb4d5 <|
  consChunk 288 0x8000000ea90ea8457d4b16dc80000005b6490311cd5aad057fffffffffffff0f46263d76 <|
  consChunk 288 0x800000021a6af511482a3bf58000000272fedbd215b8217b80000006fef518e5897eabc8 <|
  consChunk 288 0x8000000026512e386d068ab5800000008ead47e507143353800000015eaa30199544eaba <|
  consChunk 288 0x8000000022c6949e57d5754f800000003f685913e44eb1bf800000008ce3641c46936895 <|
  consChunk 288 0x800000000cab5a4b63345ccb80000000198ec6bd08593c8d800000001163dc7abd70ab14 <|
  consChunk 288 0x8000000010ea8266ab138e00800000000022c4d2b092e3d1800000000ba7b2d4c8c34c68 <|
  consChunk 288 0x8000000005c695f31b11e8b98000000006915e26c2f594d280000000032f57f1b467522f <|
  consChunk 288 0x8000000000571f6dd88abacd800000000658b65227c79d21800000000063e23c5c1512fe <|
  consChunk 288 0x80000000000009f96ae6b13980000000000ecfb2c37986698000000005bb653df03c4104 <|
  0x80000000001bb07b5712154580000000001c0d8050398a828000000000000002b1fb203b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7202` pass. -/
theorem node7202_first : firstCheck 7202 node7202 = true := by
  cega

/-- The fields `13` to `24` of the node `7202` pass. -/
theorem node7202_second : fieldsCheck 13 12 7202 node7202 = true := by
  cega

/-- The stored value of the node `7203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7203 : ℕ :=
  consChunk 288 0x8000000000022cea0945a48c800000000001fa6153b1042f7fffffffffffa4c5564a7bf1 <|
  consChunk 288 0x8000000000010271ee13d7e87fffffffffff15f2340d616d7ffffffffffecf6b0f90a543 <|
  consChunk 288 0x7fffffffffff6cc98cb6718b80000000000047bd241091a07fffffffffff8e536f58c00a <|
  consChunk 288 0x80000000000041ae0365e5d07fffffffffffd69548d1da40800000000000671af892d268 <|
  consChunk 288 0x7fffffffffffe1fd430f66837fffffffffffd1c6564932c7800000000000468dbbd22a50 <|
  consChunk 288 0x7fffffffffffe8d7da1c4f1c8000000000002ae1cea238f3800000000000020ba1e36641 <|
  consChunk 288 0x7ffffffffffffe3739096f248000000000002190df297fa17fffffffffffdaae42439445 <|
  consChunk 288 0x7fffffffffffd998af8c8f4c7ffffffffffff57904d460f47fffffffffffee5711927c9e <|
  consChunk 288 0x8000000ddf55951679a14638800000057dc6d055f5ccfd1a7fffffffffffff02a432c9aa <|
  consChunk 288 0x80000001faef986ff5b8e20c800000024e91da8e2c3a33788000000697fd8cbec88e3dc8 <|
  consChunk 288 0x80000000242fb537305e222a800000008634e650c0f280ac800000014b2e07308fbf04ba <|
  consChunk 288 0x8000000020b1cb45ace41442800000003bf2d56bf175b3128000000084bb7f0c0d9f1655 <|
  consChunk 288 0x800000000bef67d51834aef58000000018438061b008188780000000106264e6c40804bc <|
  consChunk 288 0x800000000fe37c74d2c6d4548000000000221c23046f3c6c800000000af82ca0bb857de1 <|
  consChunk 288 0x800000000584e9a83d2d232d8000000006394615f726cd428000000002ff1b69e120f4d9 <|
  consChunk 288 0x800000000056f422f0b73c458000000005f02db7570e67058000000000600559f13b31fe <|
  consChunk 288 0x80000000000009bd040b185f80000000000f14a6aa44ae1e800000000575c1d3c049098a <|
  0x80000000001b16bb3dad6e6080000000001b6e324b2a44638000000000000002abb2893e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7203` pass. -/
theorem node7203_first : firstCheck 7203 node7203 = true := by
  cega

/-- The fields `13` to `24` of the node `7203` pass. -/
theorem node7203_second : fieldsCheck 13 12 7203 node7203 = true := by
  cega

/-- The stored value of the node `7204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7204 : ℕ :=
  consChunk 288 0x800000000002001040ed0ead800000000001b342062b4ebb7fffffffffffcd536c63de07 <|
  consChunk 288 0x800000000000eeec02bea7d97fffffffffff30bc7ca013b17ffffffffffeeb52f16cae96 <|
  consChunk 288 0x7fffffffffff7a095958732a800000000000408c95811fef7fffffffffff9c181bdcc5d8 <|
  consChunk 288 0x8000000000003cede991204e7fffffffffffddc496d9c93f8000000000005efbf2ee634e <|
  consChunk 288 0x7fffffffffffe59f5344785a7fffffffffffd5b7fba025c48000000000004196eace47d1 <|
  consChunk 288 0x7fffffffffffeb122d1f96d980000000000025d806a1c26480000000000001d6ebcb50b8 <|
  consChunk 288 0x7fffffffffffff0e4e2e6e8d8000000000001f8836df080e7fffffffffffdd35cebd585c <|
  consChunk 288 0x7fffffffffffdbed87e4e6e87ffffffffffff5a8924669107ffffffffffff18080eebd05 <|
  consChunk 288 0x8000000d247854d2d4be1c52800000054a66f0ff4f6ba0137ffffffffffffefe1f39bcea <|
  consChunk 288 0x80000001dd9f158e1fd88c7d800000022c81a84864d039a88000000637255b157991ef94 <|
  consChunk 288 0x80000000222ff58e0e89c09d800000007e5c56b69d115d0d8000000138cf6d1b5db85a4c <|
  consChunk 288 0x800000001ec74b01874183838000000038b40ca17e8adec1800000007d129e2f9a70c5c2 <|
  consChunk 288 0x800000000b3efc87d2efcb268000000017092164a27fa5b1800000000f6e48ce99fcd98c <|
  consChunk 288 0x800000000eee6c524fd3410380000000002179a40bfa958d800000000a5665d9807ad384 <|
  consChunk 288 0x8000000005468418d3567a638000000005e620ee6320843e8000000002d1a032f008b186 <|
  consChunk 288 0x800000000056c346aafc4ca080000000059024467e09465980000000005c98b14325ce22 <|
  consChunk 288 0x8000000000000982032e33e380000000000f6432c9aec5ee800000000532b9f478d396ac <|
  0x80000000001a7ea2cede161d80000000001ad0b26491bb4e8000000000000002a547853c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7204` pass. -/
theorem node7204_first : firstCheck 7204 node7204 = true := by
  cega

/-- The fields `13` to `24` of the node `7204` pass. -/
theorem node7204_second : fieldsCheck 13 12 7204 node7204 = true := by
  cega

/-- The stored value of the node `7205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7205 : ℕ :=
  consChunk 288 0x800000000001d512284b999c8000000000016f80ef6d097a7ffffffffffff3ab6c5b1331 <|
  consChunk 288 0x800000000000dc2c6bae95c87fffffffffff4a4f74f64c8f7fffffffffff06020d7f1483 <|
  consChunk 288 0x7fffffffffff86c22a16196c80000000000039a82344041f7fffffffffffa92dcbf6fce3 <|
  consChunk 288 0x8000000000003854665a7d717fffffffffffe4940435033880000000000057396cff5291 <|
  consChunk 288 0x7fffffffffffe908e561d2607fffffffffffd980259e26c28000000000003cca3cc3b723 <|
  consChunk 288 0x7fffffffffffed3cad7df25a80000000000021072b70931580000000000001a101c2decf <|
  consChunk 288 0x7fffffffffffffdf280ea1278000000000001d916f6de3197fffffffffffdfa40f7f0d51 <|
  consChunk 288 0x7fffffffffffde37b6587eed7ffffffffffff5d9941f08127ffffffffffff47a0cc80839 <|
  consChunk 288 0x8000000c77b4ff5545b05778800000051bd74a64fed6f5ed7fffffffffffff0161a20a16 <|
  consChunk 288 0x80000001c25f50bbbd88efae800000020cb329ed0864310880000005dc2c76fee618cb85 <|
  consChunk 288 0x80000000205094311083692b80000000771b34374b7f607980000001278338eb12283e6c <|
  consChunk 288 0x800000001d04c31a7b7289b98000000035a9697a327b6bd68000000075e3d5699859484c <|
  consChunk 288 0x800000000a99a0f5c3c4c6998000000015df1ab3527b810c800000000e873a9af828ce51 <|
  consChunk 288 0x800000000e0a8c6697e10896800000000020dda5e18495b98000000009c17c577b50125d <|
  consChunk 288 0x80000000050b3a95f9d34e38800000000597bcb94cd26d7f8000000002a6dfc719b687c8 <|
  consChunk 288 0x8000000000568a930d47e18380000000053817a1093c8f0e8000000000599af465c980cf <|
  consChunk 288 0x80000000000009485bdddeb580000000000fbcfc7bec167b8000000004f24f896f2c8bc8 <|
  0x800000000019e8349b1251aa80000000001a350299d64ea180000000000000029ebbf2ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7205` pass. -/
theorem node7205_first : firstCheck 7205 node7205 = true := by
  cega

/-- The fields `13` to `24` of the node `7205` pass. -/
theorem node7205_second : fieldsCheck 13 12 7205 node7205 = true := by
  cega

/-- The stored value of the node `7206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7206 : ℕ :=
  consChunk 288 0x800000000001abeab003e55e8000000000012f10e25a4c7980000000000017d93ed39056 <|
  consChunk 288 0x800000000000ca315946080c7fffffffffff62af5aaa0b8b7fffffffffff1f7c404d2a07 <|
  consChunk 288 0x7fffffffffff92f50066effc800000000000330f47c64f0b7fffffffffffb5978b372e46 <|
  consChunk 288 0x80000000000033e202fde5497fffffffffffeb051aad728b8000000000004fd1cc490552 <|
  consChunk 288 0x7fffffffffffec3badf640337fffffffffffdd1f26ade7148000000000003827653bc86a <|
  consChunk 288 0x7fffffffffffef56b52d919f8000000000001c6eed77752f8000000000000169dfbb8566 <|
  consChunk 288 0x80000000000000a98101d48b8000000000001babd70c84267fffffffffffe1f937a8150b <|
  consChunk 288 0x7fffffffffffe076acd9c4797ffffffffffff60c5daa40817ffffffffffff74488352232 <|
  consChunk 288 0x8000000bd84d6b6908141daa80000004f1c86cb7c964c7127fffffffffffff0c0dbd64ea <|
  consChunk 288 0x80000001a916904b59bf4c4f80000001ef0b96b05338710b8000000586d345d40c2164b5 <|
  consChunk 288 0x800000001e90356e6b2e8fcc8000000070694954f993f38b80000001173e4d23ce921eb4 <|
  consChunk 288 0x800000001b67ee7c0898c6078000000032d063d197d18a3b800000006f2a39eebeb84d1f <|
  consChunk 288 0x8000000009fede0832b6b3008000000014c4de46413fa1e4800000000dace72c70813460 <|
  consChunk 288 0x800000000d3716585a889b988000000000204894e6b4edfa80000000093896f151b2a401 <|
  consChunk 288 0x8000000004d2e507a013278a80000000054de7c2ad36057780000000027ed143c371f286 <|
  consChunk 288 0x80000000005647ff9d01c6148000000004e7880f786200f18000000000570a6331d6cd6a <|
  consChunk 288 0x8000000000000910026ea4248000000000101def32e7171a8000000004b48361381a9393 <|
  0x800000000019536cc01450b18000000000199b1ea78ec7438000000000000002981fab70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7206` pass. -/
theorem node7206_first : firstCheck 7206 node7206 = true := by
  cega

/-- The fields `13` to `24` of the node `7206` pass. -/
theorem node7206_second : fieldsCheck 13 12 7206 node7206 = true := by
  cega

/-- The stored value of the node `7207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7207 : ℕ :=
  consChunk 288 0x8000000000018493d27b41e0800000000000f1e33ae1c7b380000000000039e991442386 <|
  consChunk 288 0x800000000000b8f88ea5fe087fffffffffff79e0fd54728a7fffffffffff37c603c73d16 <|
  consChunk 288 0x7fffffffffff9ea328cd20ef8000000000002cc150bd14f57fffffffffffc158b264a3bc <|
  consChunk 288 0x8000000000002f97258090727ffffffffffff11991b8cb3b80000000000048c34b82a740 <|
  consChunk 288 0x7fffffffffffef3974e45c1a7fffffffffffe095684b446580000000000033ae045bc82a <|
  consChunk 288 0x7ffffffffffff15fafe2958c800000000000180ed8c44023800000000000013188d0e9df <|
  consChunk 288 0x800000000000016d1556182980000000000019d6bfcc8d437fffffffffffe43588f766ad <|
  consChunk 288 0x7fffffffffffe2a9e3358ca57ffffffffffff6413896aeee7ffffffffffff9e0e414562d <|
  consChunk 288 0x8000000b4587a847c1d6733c80000004cbedaeafa499cffb7fffffffffffff1dbe7e4756 <|
  consChunk 288 0x8000000191ab8fc92fe3a90880000001d3708e83ca22cf928000000536dad648cb5a8a36 <|
  consChunk 288 0x800000001ced7e75bfc49015800000006a3e958622ef53988000000107f5a2d918242b4d <|
  consChunk 288 0x8000000019ee9571911375b680000000302682a781bbc3ed8000000068e0e75814de0608 <|
  consChunk 288 0x80000000096e3d67f576891d8000000013b9dfb26220713a800000000cdef6a536e7391a <|
  consChunk 288 0x800000000c7343fbd52eaa1480000000001fbaf55212a19a8000000008bae5cd3aa12484 <|
  consChunk 288 0x80000000049d5ded21ed41f880000000050870c29f8f22108000000002596996eb35ad1d <|
  consChunk 288 0x800000000055f9c33427f7f080000000049df9047f2264ef800000000054e4c845147fc9 <|
  consChunk 288 0x80000000000008d8ebf090358000000000108639ebd31e538000000004795523d6b36725 <|
  0x800000000018c04a534fdd7f8000000000190304f0fec9d9800000000000000291782abf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7207` pass. -/
theorem node7207_first : firstCheck 7207 node7207 = true := by
  cega

/-- The fields `13` to `24` of the node `7207` pass. -/
theorem node7207_second : fieldsCheck 13 12 7207 node7207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
