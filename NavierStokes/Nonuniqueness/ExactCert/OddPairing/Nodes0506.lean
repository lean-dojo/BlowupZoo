/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0494
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4048` to `4055` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4048` to `4055`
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

* `node4048` to `node4055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4048_first`, `_second` to `node4055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4048`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4048 : ℕ :=
  consChunk 288 0x7fffffffffffffa28deab40f7fffffffffffff9ba450da8f800000000000006152a35915 <|
  consChunk 288 0x7fffffffffffffc542d0524880000000000000432e993010800000000000004e149019a0 <|
  consChunk 288 0x80000000000000292d44661d7fffffffffffffef9449ecb3800000000000002fe603c809 <|
  consChunk 288 0x7ffffffffffffff1182e6ada800000000000001911d652107fffffffffffffde98c97d36 <|
  consChunk 288 0x80000000000000112d7ce07c8000000000000005306c38637fffffffffffffec3ff3b582 <|
  consChunk 288 0x8000000000000008e8ebd16c7ffffffffffffff315d9c6ae8000000000000002366a636e <|
  consChunk 288 0x7fffffffffffffff85f0ca197ffffffffffffff5375501678000000000000006876ab722 <|
  consChunk 288 0x80000000000000072f1597fb7fffffffffffffff32e4e4bf8000000000000009b712242e <|
  consChunk 288 0x8000000072d776b5ff0be4e2800000006bfbfe91d3b4070280000000000000006bad4de4 <|
  consChunk 288 0x80000000337469bf06d06efa80000000457d82417f22acf280000000637eff0e4f764d72 <|
  consChunk 288 0x800000000313d45bfd70e2b9800000001a2c4b8cafd33c04800000002758385e3fccdba6 <|
  consChunk 288 0x80000000072f80c0fae8140b800000000cbf0d7628139d9480000000135a7786bc9b71aa <|
  consChunk 288 0x80000000004e83d142c2cc07800000000477973a29be703e80000000028aeb600e6be0df <|
  consChunk 288 0x8000000001e8a129d1b5240280000000000f3255bf521e36800000000361bd1b850fa033 <|
  consChunk 288 0x80000000015769fcbd3559e280000000007c4779c0c73e578000000000eb14c409137895 <|
  consChunk 288 0x80000000000352641044d28e800000000115d6de873eb4c8800000000001b05945561149 <|
  consChunk 288 0x800000000000000001611d55800000000001c7929f444b57800000000098586f2dccce61 <|
  0x800000000001a8a2ecaa40258000000000016001710d13688000000000000000004dbd78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4048` pass. -/
theorem node4048_first : firstCheck 4048 node4048 = true := by
  cega

/-- The fields `13` to `24` of the node `4048` pass. -/
theorem node4048_second : fieldsCheck 13 12 4048 node4048 = true := by
  cega

/-- The stored value of the node `4049`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4049 : ℕ :=
  consChunk 288 0x7fffffffffffff9cdfe2e2407fffffffffffff95889524888000000000000067402d44fe <|
  consChunk 288 0x7fffffffffffffc1b743830a80000000000000473f80c0da8000000000000052d126fd6f <|
  consChunk 288 0x800000000000002ba4994bfc7fffffffffffffee97cf9c348000000000000032c785a360 <|
  consChunk 288 0x7ffffffffffffff036ca4826800000000000001a8eaa11017fffffffffffffdc9b1d2934 <|
  consChunk 288 0x800000000000001230897512800000000000000583f8a2ac7fffffffffffffeb15d47386 <|
  consChunk 288 0x80000000000000096bba73a57ffffffffffffff250ca3c10800000000000000253552eb2 <|
  consChunk 288 0x7fffffffffffffff83442af17ffffffffffffff4965102688000000000000006ee84fba2 <|
  consChunk 288 0x80000000000000079cac7aff7fffffffffffffff2acc3c1e800000000000000a4a8c621e <|
  consChunk 288 0x8000000079dcb1023ebd479b8000000072982a8e57e7921b80000000000000006f234470 <|
  consChunk 288 0x8000000036916feb21b3aec58000000049b675cba5c636c68000000069902e3481c4104a <|
  consChunk 288 0x800000000342da7fcf5fad59800000001bbd35f0765fee508000000029b69bfadc1cefca <|
  consChunk 288 0x80000000079b136b2512ee8a800000000d7f4372dd380cf2800000001480bb8000f34501 <|
  consChunk 288 0x800000000053a0c5fc0096e28000000004b9d25e9915a4d48000000002b0b2b0c381086e <|
  consChunk 288 0x800000000205827aca2491bf80000000000ff1dfeb16902e800000000393dbbda302f17c <|
  consChunk 288 0x80000000016b25410912d785800000000084139c59223c518000000000f835ed1954ba4b <|
  consChunk 288 0x8000000000039920492f00ac8000000001263e448b736d6d800000000001d96fd2eb5430 <|
  consChunk 288 0x80000000000000000176bd2f800000000001fdde5d81676c8000000000a17a269fa82073 <|
  0x800000000001af3d8403e5a88000000000016b0a3281d28b800000000000000000503cf3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4049` pass. -/
theorem node4049_first : firstCheck 4049 node4049 = true := by
  cega

/-- The fields `13` to `24` of the node `4049` pass. -/
theorem node4049_second : fieldsCheck 13 12 4049 node4049 = true := by
  cega

/-- The stored value of the node `4050`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4050 : ℕ :=
  consChunk 288 0x7fffffffffffff970d31d7f67fffffffffffff8f4522cdab800000000000006d5466e99a <|
  consChunk 288 0x7fffffffffffffbe15b1d2e6800000000000004b6a0dfe1c8000000000000057ac000370 <|
  consChunk 288 0x800000000000002e2a96d8727fffffffffffffed955fd3f68000000000000035ba93fced <|
  consChunk 288 0x7fffffffffffffef5097ecbb800000000000001c13d9865d7fffffffffffffda91f18b99 <|
  consChunk 288 0x80000000000000133901c7648000000000000005d9fe15d27fffffffffffffe9e56dad07 <|
  consChunk 288 0x8000000000000009f0c62baa7ffffffffffffff1874a5bb98000000000000002703ced36 <|
  consChunk 288 0x7fffffffffffffff812d9c7b7ffffffffffffff3f22b3c458000000000000007586db001 <|
  consChunk 288 0x80000000000000080cb5b4d77fffffffffffffff231db077800000000000000ae13b8aa6 <|
  consChunk 288 0x800000008110aff840474e24800000007960a9cfca5835928000000000000000723aa2b4 <|
  consChunk 288 0x8000000039c22446f82259ad800000004e0ab2321823890c800000006fc947bc41f39262 <|
  consChunk 288 0x800000000372f48b648a2003800000001d5771b7ea802714800000002c23937170cb7299 <|
  consChunk 288 0x800000000808d4356a574bb3800000000e438cf18d4cdea98000000015ad8dcec0a50ec4 <|
  consChunk 288 0x800000000058ea572521eaf58000000004fd4fe82cc276038000000002d734a385d343c6 <|
  consChunk 288 0x80000000022303f5a7f48f8f800000000010b190fb6b20178000000003c6ede11759d3b9 <|
  consChunk 288 0x80000000017f3bc26a0293aa80000000008c1abf304c536280000000010587b3509b64e7 <|
  consChunk 288 0x800000000003e520e5e32206800000000137004b01c24a1e80000000000206889b6774d9 <|
  consChunk 288 0x8000000000000000018cf06380000000000239afe3f700f08000000000aad2e4c6dd7bb9 <|
  0x800000000001b5c0979cec7580000000000176165bdf76b280000000000000000052bdc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4050` pass. -/
theorem node4050_first : firstCheck 4050 node4050 = true := by
  cega

/-- The fields `13` to `24` of the node `4050` pass. -/
theorem node4050_second : fieldsCheck 13 12 4050 node4050 = true := by
  cega

/-- The stored value of the node `4051`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4051 : ℕ :=
  consChunk 288 0x7fffffffffffff9116a2df187fffffffffffff88dacd179e80000000000000738e86d1fd <|
  consChunk 288 0x7fffffffffffffba5eb007f0800000000000004fada02eb9800000000000005ca469a0b5 <|
  consChunk 288 0x8000000000000030bec512327fffffffffffffec8d282ada8000000000000038bead4825 <|
  consChunk 288 0x7fffffffffffffee65ccb7c1800000000000001da11053747fffffffffffffd87dafdb10 <|
  consChunk 288 0x800000000000001446a5ef1b8000000000000006327995e87fffffffffffffe8af07fc8b <|
  consChunk 288 0x800000000000000a77e239a17ffffffffffffff0b982f84380000000000000028d0b1860 <|
  consChunk 288 0x7fffffffffffffff7fbe42527ffffffffffffff34b1193008000000000000007c51bdb07 <|
  consChunk 288 0x80000000000000087f19b7447fffffffffffffff1beace1a800000000000000b7afe18df <|
  consChunk 288 0x800000008872d9adf2de5bba800000008054f0e09b2b4f8f800000000000000074e620bd <|
  consChunk 288 0x800000003d062debe83c6005800000005279ca5825431096800000007629bcb8c00574d0 <|
  consChunk 288 0x8000000003a41bb6adab6828800000001efac758cd4fbea2800000002e9ed3a72e1dfb9f <|
  consChunk 288 0x800000000878aeedf0766eba800000000f0bc8a01c4e982f8000000016e0c0b2114a0ccd <|
  consChunk 288 0x80000000005e6105fba9984a8000000005420248fb3d5da58000000002fe699268a3ea1b <|
  consChunk 288 0x8000000002412101d15facbf8000000000117166790a407e8000000003fae9598e6aae60 <|
  consChunk 288 0x800000000193a98e58793da18000000000945cda5d00173980000000011306e8eabc9bf9 <|
  consChunk 288 0x8000000000043707bb33ad708000000001481a76aebd98f4800000000002383ca03815c8 <|
  consChunk 288 0x800000000000000001a3b5398000000000027b95608a3edd8000000000b4619bd9f45102 <|
  0x800000000001bc2f27248dc6800000000001812955cb2658800000000000000000553fe6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4051` pass. -/
theorem node4051_first : firstCheck 4051 node4051 = true := by
  cega

/-- The fields `13` to `24` of the node `4051` pass. -/
theorem node4051_second : fieldsCheck 13 12 4051 node4051 = true := by
  cega

/-- The stored value of the node `4052`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4052 : ℕ :=
  consChunk 288 0x7fffffffffffff8afd09c65a7fffffffffffff824a7000cc8000000000000079edbb4630 <|
  consChunk 288 0x7fffffffffffffb692d96ee58000000000000054098fa4c88000000000000061b9aab940 <|
  consChunk 288 0x800000000000003360a6a49b7fffffffffffffeb7f583f02800000000000003bd34a39d3 <|
  consChunk 288 0x7fffffffffffffed76a06ac6800000000000001f35f654f67fffffffffffffd65ec60442 <|
  consChunk 288 0x800000000000001559333ebd80000000000000068d68342b7fffffffffffffe772ef34d1 <|
  consChunk 288 0x800000000000000b00dfd6b67fffffffffffffefe79e829e8000000000000002a9a8044a <|
  consChunk 288 0x7fffffffffffffff7f0834ca7ffffffffffffff2a133da0a800000000000000834866377 <|
  consChunk 288 0x8000000000000008f3c027cb7fffffffffffffff15461cad800000000000000c17b14b57 <|
  consChunk 288 0x800000009002870ac36fb20f8000000087746853ae74b12c80000000000000007717a623 <|
  consChunk 288 0x80000000405d2c85238f21fb80000000570347ea2a019e30800000007cb0f2139410cd96 <|
  consChunk 288 0x8000000003d648acb47c58208000000020a6fac313154fb48000000031280b4d7d3fa299 <|
  consChunk 288 0x8000000008ea8dc872d29741800000000fd7d286224d453380000000181a22bc7b053136 <|
  consChunk 288 0x800000000064055bfa3ea5c9800000000587dadb43ebb453800000000326493c60157362 <|
  consChunk 288 0x80000000025fd4ae668e20da800000000012315471a36f3e80000000042fc328587935c6 <|
  consChunk 288 0x8000000001a86a4f52d5951080000000009cd9ea477d3615800000000120b00bb60d2326 <|
  consChunk 288 0x8000000000048f6e2ca1d95a8000000001598a1750c779b38000000000026f21ccf6eaeb <|
  consChunk 288 0x800000000000000001bb09f3800000000002c41565d430f68000000000be2524d89e6775 <|
  0x800000000001c28b0a7d46cf8000000000018c44d2eb584580000000000000000057c362

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4052` pass. -/
theorem node4052_first : firstCheck 4052 node4052 = true := by
  cega

/-- The fields `13` to `24` of the node `4052` pass. -/
theorem node4052_second : fieldsCheck 13 12 4052 node4052 = true := by
  cega

/-- The stored value of the node `4053`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4053 : ℕ :=
  consChunk 288 0x7fffffffffffff84c13e7d0a7fffffffffffff7b94ebadf78000000000000080712eb739 <|
  consChunk 288 0x7fffffffffffffb2b2ccc68680000000000000587d31203c8000000000000066eb066a12 <|
  consChunk 288 0x80000000000000360fbb41d67fffffffffffffea6c20ca6b800000000000003ef7e06978 <|
  consChunk 288 0x7fffffffffffffec834c28878000000000000020d2313fdb7fffffffffffffd435a49e5f <|
  consChunk 288 0x8000000000000016706575a08000000000000006eac72f3e7fffffffffffffe631710386 <|
  consChunk 288 0x800000000000000b8b8f05947fffffffffffffef11c842078000000000000002c5fb4361 <|
  consChunk 288 0x7fffffffffffffff7f1e2e407ffffffffffffff1f4c2f9a78000000000000008a6a43d6e <|
  consChunk 288 0x80000000000000096a904ddd7fffffffffffffff0f42c3d5800000000000000cb731c322 <|
  consChunk 288 0x8000000097befbb23e47b2ca800000008ebe65661817937b800000000000000078c0961d <|
  consChunk 288 0x8000000043c6b402b1edb097800000005ba6a5f155d60c6c80000000835e393e0b63fe8a <|
  consChunk 288 0x80000000040973399c2e823280000000225bc8c56cf3d02e8000000033bedf515924fdf8 <|
  consChunk 288 0x80000000095e5857e8658de48000000010a782678e42db208000000019597caac0ec102f <|
  consChunk 288 0x800000000069d7e54b2966dc8000000005cec91fe44802b080000000034eca5f481d407b <|
  consChunk 288 0x80000000027f196cc2129610800000000012f133c6f9564b8000000004656ee41966a5f1 <|
  consChunk 288 0x8000000001bd78f83bd504688000000000a591e8a597918280000000012e7efbb7eb2485 <|
  consChunk 288 0x800000000004eed499f6077f80000000016b4c169bbdcfee800000000002abbd56db19e9 <|
  consChunk 288 0x800000000000000001d2ecd280000000000313a31cc59dd48000000000c81c2599f663d7 <|
  0x800000000001c8d4f1ac8fd38000000000019768a92e11568000000000000000005a4837

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4053` pass. -/
theorem node4053_first : firstCheck 4053 node4053 = true := by
  cega

/-- The fields `13` to `24` of the node `4053` pass. -/
theorem node4053_second : fieldsCheck 13 12 4053 node4053 = true := by
  cega

/-- The stored value of the node `4054`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4054 : ℕ :=
  consChunk 288 0x7fffffffffffff7e64185ff27fffffffffffff74bb1f87758000000000000087180c6ee2 <|
  consChunk 288 0x7fffffffffffffaebf28dfba800000000000005d07d97c8c800000000000006c37c01f36 <|
  consChunk 288 0x8000000000000038cb824a817fffffffffffffe953b29e3580000000000000422be5391d <|
  consChunk 288 0x7fffffffffffffeb8c09507f8000000000000022756673ae7fffffffffffffd202bc9f31 <|
  consChunk 288 0x80000000000000178bf819fc80000000000000074a9406bc7fffffffffffffe4eadb645d <|
  consChunk 288 0x800000000000000c17bf87957fffffffffffffee382b7b7c8000000000000002e1ec247f <|
  consChunk 288 0x7fffffffffffffff80131e3f7ffffffffffffff145eff74d80000000000000091b6c8c9d <|
  consChunk 288 0x8000000000000009e37183e57fffffffffffffff09f4164d800000000000000d595c2dad <|
  consChunk 288 0x800000009fa760bec1bcc75480000000963225302591018d800000000000000079d23126 <|
  consChunk 288 0x80000000474249d333e057e08000000060634d51b5a75561800000008a30cb7219c120b9 <|
  consChunk 288 0x80000000043d921572722b89800000002418e55df8e1f650800000003662e88eb6bf167a <|
  consChunk 288 0x8000000009d3f2e0e440205680000000117aaab5cc07cd53800000001a9e8ffc50917521 <|
  consChunk 288 0x80000000006fd92ab59e501e800000000616ba3c619cce55800000000377e27440ff7531 <|
  consChunk 288 0x80000000029ee8dfd1e9f201800000000013b0b4c0f993d580000000049bde51b8cf12dc <|
  consChunk 288 0x8000000001d2cf899ae4ec808000000000ae84c5519c6ee780000000013c6ec8930357af <|
  consChunk 288 0x8000000000055595879f52e380000000017d5cd4fcaf7744800000000002ee78c62210af <|
  consChunk 288 0x800000000000000001eb5c148000000000036a9529d47ac18000000000d244fd62e6005e <|
  0x800000000001cf0c79045a8f800000000001a292d10005f58000000000000000005cce66

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4054` pass. -/
theorem node4054_first : firstCheck 4054 node4054 = true := by
  cega

/-- The fields `13` to `24` of the node `4054` pass. -/
theorem node4054_second : fieldsCheck 13 12 4054 node4054 = true := by
  cega

/-- The stored value of the node `4055`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4055 : ℕ :=
  consChunk 288 0x7fffffffffffff77e66a50287fffffffffffff6dbde62e6a800000000000008de1846a9c <|
  consChunk 288 0x7fffffffffffffaab889ba588000000000000061a8e0ceb580000000000000719f1f024d <|
  consChunk 288 0x800000000000003b937d1f397fffffffffffffe8363dc07e80000000000000456ed0584b <|
  consChunk 288 0x7fffffffffffffea9110790c80000000000000241f3c98eb7fffffffffffffcfc67d5498 <|
  consChunk 288 0x8000000000000018aba7ade18000000000000007accc7c287fffffffffffffe39f7b3d7f <|
  consChunk 288 0x800000000000000ca541c17e7fffffffffffffed5af2b9b48000000000000002fd6230bf <|
  consChunk 288 0x7fffffffffffffff81f9b8ba7ffffffffffffff094eb1744800000000000000992d6b236 <|
  consChunk 288 0x800000000000000a5e4b92207fffffffffffffff056d1b50800000000000000dfe0dd3a7 <|
  consChunk 288 0x80000000a7bac3b8900bdfd2800000009dcecbb1c428cbaf80000000000000007a3df85d <|
  consChunk 288 0x800000004acf6466bc8ca4d68000000065389426fa5b997f800000009127c8cc2f4cbb43 <|
  consChunk 288 0x8000000004729ada86e5c3b28000000025ddfb6e4d620ae2800000003913b369d9d2cc9e <|
  consChunk 288 0x800000000a4b3e350aa784d3800000001251185ad46e6396800000001be916b1254597c0 <|
  consChunk 288 0x80000000007609ac580ae56880000000065f98dca3ec679a8000000003a185a146f8745d <|
  consChunk 288 0x8000000002bf3bcd6b8118bb8000000000146f59759908d78000000004d3014b17f41bff <|
  consChunk 288 0x8000000001e86700ae3c74ac8000000000b7b26090aaec1480000000014a79a3977e28a0 <|
  consChunk 288 0x800000000005c3dfa81714a880000000018fb81d72b7f1e3800000000003379c5ef3d2f8 <|
  consChunk 288 0x8000000000000000020455f4800000000003c9216e3d07488000000000dc9dbcf1a28710 <|
  0x800000000001d530796af877800000000001adbfd6db7a058000000000000000005f55ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4055` pass. -/
theorem node4055_first : firstCheck 4055 node4055 = true := by
  cega

/-- The fields `13` to `24` of the node `4055` pass. -/
theorem node4055_second : fieldsCheck 13 12 4055 node4055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
