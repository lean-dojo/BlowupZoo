/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0463
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3800` to `3807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3800` to `3807`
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

* `node3800` to `node3807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3800_first`, `_second` to `node3807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3800 : ℕ :=
  consChunk 288 0x7ffffffffffffd39164b47537ffffffffffffcb8790ec94b8000000000000355ac771698 <|
  consChunk 288 0x7ffffffffffffec5011e108d800000000000019303051197800000000000020ff3e0e7cd <|
  consChunk 288 0x80000000000000b32c22002d7fffffffffffffb4198cc85380000000000000e5a195039e <|
  consChunk 288 0x7fffffffffffffceb7b9c533800000000000005fe4314c067fffffffffffff7b78dfc0ab <|
  consChunk 288 0x800000000000004457b29f86800000000000004bd626e8c27fffffffffffffb81f515a33 <|
  consChunk 288 0x8000000000000013673e8f4f7fffffffffffffbcc2737c757fffffffffffffea21a5043c <|
  consChunk 288 0x80000000000000066e31e3cf7fffffffffffffd99d123f118000000000000029ac2b7806 <|
  consChunk 288 0x800000000000001b19b4067f7fffffffffffffffb9e61672800000000000002604830693 <|
  consChunk 288 0x80000004a5e17352bc51d324800000048942d819a123110a800000000000000314ceba58 <|
  consChunk 288 0x8000000199e284a176c189df800000026406d57ff4f4ba8880000003bfba4bb445a60b0d <|
  consChunk 288 0x800000001210180437825ad780000000a2f84e007a187b4d800000011818e6e92d05a140 <|
  consChunk 288 0x800000001ae4e682a18b47ab80000000381373e90e93c4fa800000006663aac817ce10aa <|
  consChunk 288 0x800000000703258787042e88800000000d86a6e6a84b03cc8000000008113c59339cbf60 <|
  consChunk 288 0x800000000a1117ef647bb7d08000000000d3993d4f2349b1800000000ae4f5cb6a7f9e83 <|
  consChunk 288 0x8000000003e53e830ec072ac8000000005e28a826409c9d68000000001092aa8297a67a6 <|
  consChunk 288 0x8000000000492205fc3dc0a28000000005aa4a4c0fba563580000000009857ca8e9e56af <|
  consChunk 288 0x80000000000000001d1f457e800000000025b30f191912068000000003af68c53e151118 <|
  0x8000000000084abaf23bf2e88000000000084a007b957f01800000000000000001d09b39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3800` pass. -/
theorem node3800_first : firstCheck 3800 node3800 = true := by
  cega

/-- The fields `13` to `24` of the node `3800` pass. -/
theorem node3800_second : fieldsCheck 13 12 3800 node3800 = true := by
  cega

/-- The stored value of the node `3801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3801 : ℕ :=
  consChunk 288 0x7ffffffffffffd345f0fac597ffffffffffffcb3c9be4ccc8000000000000359fc6a3094 <|
  consChunk 288 0x7ffffffffffffec1e62e9e978000000000000196a628801480000000000002141db86962 <|
  consChunk 288 0x80000000000000b5147ca3e67fffffffffffffb34d2b46e880000000000000e80a4c83a2 <|
  consChunk 288 0x7fffffffffffffce28a7e2e38000000000000060db0ddd927fffffffffffff7a0e02b94c <|
  consChunk 288 0x8000000000000044f02687f1800000000000004c33b1d44d7fffffffffffffb775689162 <|
  consChunk 288 0x800000000000001372fc3dae7fffffffffffffbc197301aa7fffffffffffffe9e2185db8 <|
  consChunk 288 0x8000000000000006cb1a65197fffffffffffffd957141e87800000000000002a58393449 <|
  consChunk 288 0x800000000000001b545d4999800000000000000001e42cf380000000000000266a80a552 <|
  consChunk 288 0x80000004a24d2085d8dd505e8000000485a44ff34fcf67088000000000000002e912c7dd <|
  consChunk 288 0x800000019922d393db4c426e80000002628be48472b806b980000003bd0b05fd4ab60f2b <|
  consChunk 288 0x8000000012145cf94a44676280000000a305c0d5ed54d4e08000000117d6079ee3abcefd <|
  consChunk 288 0x800000001b030e38094522f580000000384679c817891d488000000066967b1e8667317f <|
  consChunk 288 0x8000000006fdafccc8541018800000000d94d07e50df7c3480000000081bf5027fd6774b <|
  consChunk 288 0x800000000a0a7a7005a00d978000000000d3e59b35f4eb74800000000ae7aa89e4bb0cb6 <|
  consChunk 288 0x8000000003dc7b49f131e0f48000000005de96d7eb5fa9b5800000000108ac6ab7909faa <|
  consChunk 288 0x80000000004aa7fbcd57562480000000059db3f201fa1e64800000000099cd710feb22ab <|
  consChunk 288 0x80000000000000001d045b00800000000026b2829bb9c5eb8000000003a88b173068682f <|
  0x80000000000842ee36096bc480000000000842336d184149800000000000000001cf29d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3801` pass. -/
theorem node3801_first : firstCheck 3801 node3801 = true := by
  cega

/-- The fields `13` to `24` of the node `3801` pass. -/
theorem node3801_second : fieldsCheck 13 12 3801 node3801 = true := by
  cega

/-- The stored value of the node `3802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3802 : ℕ :=
  consChunk 288 0x7ffffffffffffd2fbf975f5d7ffffffffffffcaf35ef40c8800000000000035e30ca0344 <|
  consChunk 288 0x7ffffffffffffebed4de2e1f800000000000019a3c260b02800000000000021835d9ba2b <|
  consChunk 288 0x80000000000000b6f886f0d77fffffffffffffb282c4b7b780000000000000ea6caab8f6 <|
  consChunk 288 0x7fffffffffffffcd9a39499a8000000000000061d044786a7fffffffffffff78a5d9c883 <|
  consChunk 288 0x800000000000004587943822800000000000004c8e2ee1107fffffffffffffb6cc603697 <|
  consChunk 288 0x80000000000000137f4e88d07fffffffffffffbb724103f07fffffffffffffe9a46c079f <|
  consChunk 288 0x800000000000000727f4041b7fffffffffffffd911766844800000000000002b02cf056b <|
  consChunk 288 0x800000000000001b8e8d644d80000000000000004ad170438000000000000026cffffb34 <|
  consChunk 288 0x800000049eb752740b9d9f53800000048204605e2d2399588000000000000002bba55792 <|
  consChunk 288 0x800000019860e4714a44c05680000002610f22f8c71aa80980000003ba5a3a39ff6a4245 <|
  consChunk 288 0x8000000012186a1645c1d27280000000a3115676f1c77130800000011790b7154ca19b5f <|
  consChunk 288 0x800000001b2178f867d732f380000000387945ce0789cdc28000000066c82dfcfb1f0791 <|
  consChunk 288 0x8000000006f82d7cf92d21e1800000000da3798808813b42800000000826dd5ca47237e3 <|
  consChunk 288 0x800000000a043d1b3c6df9a88000000000d42510ce585a0e800000000aeaec8d17001c1a <|
  consChunk 288 0x8000000003d41451f25cc50d8000000005daa00e2a6c9faf8000000001086135c79a8017 <|
  consChunk 288 0x80000000004c31eb3c5f40818000000005912fa8efdf307a80000000009b3ac7de228d2c <|
  consChunk 288 0x80000000000000001ce922c7800000000027b7df5d7401b98000000003a16ee8c9f4517a <|
  0x8000000000083b1c3c17390e8000000000083a612545192b800000000000000001cdb4a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3802` pass. -/
theorem node3802_first : firstCheck 3802 node3802 = true := by
  cega

/-- The fields `13` to `24` of the node `3802` pass. -/
theorem node3802_second : fieldsCheck 13 12 3802 node3802 = true := by
  cega

/-- The stored value of the node `3803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3803 : ℕ :=
  consChunk 288 0x7ffffffffffffd2b385648fb7ffffffffffffcaabe1581688000000000000362492ad9d7 <|
  consChunk 288 0x7ffffffffffffebbcd80813f800000000000019dc4a044cf800000000000021c3bdd4d3b <|
  consChunk 288 0x80000000000000b8d80610527fffffffffffffb1ba709edd80000000000000ecc86aa9f6 <|
  consChunk 288 0x7fffffffffffffcd0c82965e8000000000000062c3b277127fffffffffffff7740943bb4 <|
  consChunk 288 0x80000000000000461de71bd8800000000000004ce59614df7fffffffffffffb6245200df <|
  consChunk 288 0x80000000000000138c3424fd7fffffffffffffbaccef39827fffffffffffffe968a33519 <|
  consChunk 288 0x800000000000000784adeafd7fffffffffffffd8cc3b7ff1800000000000002babda8695 <|
  consChunk 288 0x800000000000001bc846828f8000000000000000949b89ce800000000000002734fd756a <|
  consChunk 288 0x800000049b1fd3b1f5b41ab7800000047e62d4889893db8a80000000000000028c94343d <|
  consChunk 288 0x80000001979ca9a9a2e28ec7800000025f9079b81a413f3d80000003b7a7beec2e819489 <|
  consChunk 288 0x80000000121c3e09c76e05e380000000a31b052ac2c004d3800000011748eb05d30c4bd9 <|
  consChunk 288 0x800000001b4020cac92c00a78000000038abcdef2b84cfbf8000000066f8b7e9e95b6097 <|
  consChunk 288 0x8000000006f29e9ae503e1c0800000000db29f0a1b3eb4dd800000000831f37934693cf6 <|
  consChunk 288 0x8000000009fe5f3476c6e26e8000000000d4584f528e4ca3800000000aeeb9c6484da68a <|
  consChunk 288 0x8000000003cc0b15e506843b8000000005d6a6d396d77a348000000001084901c9b878db <|
  consChunk 288 0x80000000004dbf238a4c2b73800000000584c2c3ff62091a80000000009c9f0f723d825f <|
  consChunk 288 0x80000000000000001ccd9cb0800000000028c308203503b380000000039a18ce9265f12b <|
  0x8000000000083344d89e2ada8000000000083289784e04b7800000000000000001cc3ba6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3803` pass. -/
theorem node3803_first : firstCheck 3803 node3803 = true := by
  cega

/-- The fields `13` to `24` of the node `3803` pass. -/
theorem node3803_second : fieldsCheck 13 12 3803 node3803 = true := by
  cega

/-- The stored value of the node `3804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3804 : ℕ :=
  consChunk 288 0x7ffffffffffffd26c9dcdf647ffffffffffffca662c28d5d8000000000000366450494f0 <|
  consChunk 288 0x7ffffffffffffeb8d07df73a80000000000001a13f234e1380000000000002202f42b41d <|
  consChunk 288 0x80000000000000bab2af01dd7fffffffffffffb0f44cbcd680000000000000ef1d35a14c <|
  consChunk 288 0x7fffffffffffffcc7f9f4d568000000000000063b52a25f87fffffffffffff75de6f5209 <|
  consChunk 288 0x8000000000000046b302544a800000000000004d39debd367fffffffffffffb57d611c22 <|
  consChunk 288 0x800000000000001399a5ffb47fffffffffffffba2994ad427fffffffffffffe92ebe2c4e <|
  consChunk 288 0x8000000000000007e13966c17fffffffffffffd8876baa61800000000000002c534847c6 <|
  consChunk 288 0x800000000000001c0188821b8000000000000000df321ff7800000000000002799717e6b <|
  consChunk 288 0x800000049786327fca8ba459800000047abf3f5b70ae918080000000000000025bec0113 <|
  consChunk 288 0x8000000196d5f8df8e609748800000025e0fab070d45aba580000003b4f3348b84fc1acc <|
  consChunk 288 0x80000000121fd5e47f02985680000000a322b538942fa1588000000116fe836ce43850c1 <|
  consChunk 288 0x800000001b5efc7281d1370e8000000038de0205a5b2b4028000000067280396299ce1af <|
  consChunk 288 0x8000000006ed0338c28161e6800000000dc23c299033676180000000083d345268465430 <|
  consChunk 288 0x8000000009f8def7b23bbdf68000000000d4806bb04ce93a800000000af30e9b86174975 <|
  consChunk 288 0x8000000003c4604b389b4c6e8000000005d2abdf64ff15b6800000000108639a0986f7ff <|
  consChunk 288 0x80000000004f4effda63f86980000000057872039febe57380000000009df9bbfddf94aa <|
  consChunk 288 0x80000000000000001cb1c89e800000000029d3d84fa0405f8000000003928d498d694170 <|
  0x8000000000082b678673c2a18000000000082aabe101a774800000000000000001cabef1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3804` pass. -/
theorem node3804_first : firstCheck 3804 node3804 = true := by
  cega

/-- The fields `13` to `24` of the node `3804` pass. -/
theorem node3804_second : fieldsCheck 13 12 3804 node3804 = true := by
  cega

/-- The stored value of the node `3805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3805 : ℕ :=
  consChunk 288 0x7ffffffffffffd2274bfc6fc7ffffffffffffca2248bc2c8800000000000036a23cb85d9 <|
  consChunk 288 0x7ffffffffffffeb5de433d3180000000000001a4ab37114b80000000000002240f855eb4 <|
  consChunk 288 0x80000000000000bc8832b5f17fffffffffffffb03078532a80000000000000f16ab0d487 <|
  consChunk 288 0x7fffffffffffffcbf3ad0f4b8000000000000064a47aa19f7fffffffffffff747fac15b3 <|
  consChunk 288 0x800000000000004746c66f64800000000000004d8b00bb777fffffffffffffb4d7b3a8e3 <|
  consChunk 288 0x8000000000000013a79aaf737fffffffffffffb98849a2927fffffffffffffe8f6bb8df1 <|
  consChunk 288 0x80000000000000083d8915907fffffffffffffd84311199d800000000000002cf9055cd8 <|
  consChunk 288 0x800000000000001c3a53590780000000000000012a85d15e8000000000000027fd53c09e <|
  consChunk 288 0x8000000493e9d75800d0fb7080000004771910add30c3082800000000000000229b90e1f <|
  consChunk 288 0x80000001960c9515fb0a3a1c800000025c8c609a1e8d82b080000003b23c19960e127ea9 <|
  consChunk 288 0x8000000012232d9aebabf11980000000a3284570f81ae7ee8000000116b151eed02bf84a <|
  consChunk 288 0x800000001b7e0043ca29fac080000000390fcd7feb693a96800000006755f4d6c715fd6c <|
  consChunk 288 0x8000000006e75b712b6722d5800000000dd24a9b8d88e5cf8000000008489c0d20a284ed <|
  consChunk 288 0x8000000009f3b9e95508f50a8000000000d49eb4fa4376cc800000000af7e654ec6df029 <|
  consChunk 288 0x8000000003bd1417db71536b8000000005ceafec9e91f98c800000000108b0a6389d93bc <|
  consChunk 288 0x800000000050e0e809b52d2480000000056c41b8304f3f0180000000009f4a6ba1671cce <|
  consChunk 288 0x80000000000000001c95a67f80000000002aea294545e26580000000038ad0d10d314b7c <|
  0x800000000008238395a2856480000000000822c7af63a6dd800000000000000001c93e8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3805` pass. -/
theorem node3805_first : firstCheck 3805 node3805 = true := by
  cega

/-- The fields `13` to `24` of the node `3805` pass. -/
theorem node3805_second : fieldsCheck 13 12 3805 node3805 = true := by
  cega

/-- The stored value of the node `3806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3806 : ℕ :=
  consChunk 288 0x7ffffffffffffd1e397e8c897ffffffffffffc9e03efc42a800000000000036de50a1160 <|
  consChunk 288 0x7ffffffffffffeb2f7301b7b80000000000001a808725fac8000000000000227dc323b3d <|
  consChunk 288 0x80000000000000be584afc707fffffffffffffaf6f0f1a7380000000000000f3b08be0ed <|
  consChunk 288 0x7fffffffffffffcb68c666438000000000000065917856047fffffffffffff7324847135 <|
  consChunk 288 0x8000000000000047d9179530800000000000004dd8f5b7787fffffffffffffb4336bad48 <|
  consChunk 288 0x8000000000000013b60a491e7fffffffffffffb8e92345e07fffffffffffffe8c099e69d <|
  consChunk 288 0x8000000000000008998fd0d97fffffffffffffd7ff33a963800000000000002d9d00cf08 <|
  consChunk 288 0x800000000000001c72a97b1580000000000000017686eeda8000000000000028609e825f <|
  consChunk 288 0x80000004904a23b0c667f7d580000004736fb213a82b6df78000000000000001f60860a8 <|
  consChunk 288 0x8000000195403cfe8be5a9fa800000025b063efe5e47499d80000003af81e606025fe706 <|
  consChunk 288 0x80000000122640c846d9b2a380000000a32b91e0bbabde74800000011661247731e2ba36 <|
  consChunk 288 0x800000001b9d1f7f0edb8a4c8000000039411a0d9fc4910c8000000067826d314289e5ed <|
  consChunk 288 0x8000000006e1a75e3544917a800000000de2c361e02e5b3e8000000008542667b038718a <|
  consChunk 288 0x8000000009eeed479741ca3b8000000000d4b47efb49dee4800000000afd3bc220acb61b <|
  consChunk 288 0x8000000003b6265cb15d01518000000005cab3b344173a918000000001092fb8ea1d8e89 <|
  consChunk 288 0x800000000052744ad5dfd9c780000000056035f556569c7d8000000000a090d299d62038 <|
  consChunk 288 0x80000000000000001c79364480000000002c05d4d8d31489800000000382e7e323668bb3 <|
  0x8000000000081b9850a56e0d8000000000081adc2de82966800000000000000001c7ba8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3806` pass. -/
theorem node3806_first : firstCheck 3806 node3806 = true := by
  cega

/-- The fields `13` to `24` of the node `3806` pass. -/
theorem node3806_second : fieldsCheck 13 12 3806 node3806 = true := by
  cega

/-- The stored value of the node `3807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3807 : ℕ :=
  consChunk 288 0x7ffffffffffffd1a186ef61a7ffffffffffffc9a0140cc878000000000000371887588ea <|
  consChunk 288 0x7ffffffffffffeb01b891bb380000000000001ab568ac870800000000000022b94f9840e <|
  consChunk 288 0x80000000000000c022c577dc7fffffffffffffaeb02501ce80000000000000f5ee8cf8f7 <|
  consChunk 288 0x7fffffffffffffcadefe4a2a80000000000000667c04472b7fffffffffffff71cd21df72 <|
  consChunk 288 0x800000000000004869e2d41e800000000000004e23b9f5e87fffffffffffffb390a0ff96 <|
  consChunk 288 0x8000000000000013c4f1c57e7fffffffffffffb84c3019827fffffffffffffe88c5932d4 <|
  consChunk 288 0x8000000000000008f53f90ed7fffffffffffffd7bbd53a74800000000000002e3f2ca0ef <|
  consChunk 288 0x800000000000001caa91b65b8000000000000001c3243d058000000000000028c3515ecb <|
  consChunk 288 0x800000048ca69228a85c2b44800000046fc2a4ed489a02438000000000000001c0e8b427 <|
  consChunk 288 0x800000019470ba42815d53d380000002597cfa1dad18a0a380000003acc4281f95fb30b4 <|
  consChunk 288 0x8000000012290b87e3413c3e80000000a32c7b34e877e5b480000001160dd0bcbe89153d <|
  consChunk 288 0x800000001bbc4de7af8e9549800000003971d2b5d95b10b68000000067ad50fbcab00110 <|
  consChunk 288 0x8000000006dbe710a017fe1c800000000df39fa9d614c0f880000000085fcf3d7cb4f003 <|
  consChunk 288 0x8000000009ea76849ef5b3a98000000000d4c2ecbd3a712f800000000b0309f3f58b75f6 <|
  consChunk 288 0x8000000003af970441fd6e128000000005c6b7e0ef236af5800000000109e06004c97b6e <|
  consChunk 288 0x800000000054089284ad19ca80000000055452ca10979f018000000000a1cca1d9c462f6 <|
  consChunk 288 0x80000000000000001c5c77e280000000002d26b455edca1580000000037ad7172b75e5bf <|
  0x80000000000813a524867de880000000000812e8c992729d800000000000000001c632f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3807` pass. -/
theorem node3807_first : firstCheck 3807 node3807 = true := by
  cega

/-- The fields `13` to `24` of the node `3807` pass. -/
theorem node3807_second : fieldsCheck 13 12 3807 node3807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
