/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0515
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4216` to `4223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4216` to `4223`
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

* `node4216` to `node4223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4216_first`, `_second` to `node4223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4216 : ℕ :=
  consChunk 288 0x7ffffffffffffcfee80839787ffffffffffffc80f70a3c168000000000000389f7dda963 <|
  consChunk 288 0x7ffffffffffffeb22e15e17080000000000001b4b4e8448a800000000000023f73d7a965 <|
  consChunk 288 0x80000000000000b1f2db2d827fffffffffffffb34cd6ce4480000000000000eb98601e20 <|
  consChunk 288 0x7fffffffffffffcc9be6e8bc8000000000000060624cd7397fffffffffffff7db3394585 <|
  consChunk 288 0x800000000000004c8bd8dfc18000000000000049b456368a7fffffffffffffb2d96af122 <|
  consChunk 288 0x800000000000001a57880d397fffffffffffffb38b62af337fffffffffffffecffc25816 <|
  consChunk 288 0x8000000000000008c6cd199b7fffffffffffffcfa5d4130e80000000000000307709021a <|
  consChunk 288 0x800000000000001e790af32b8000000000000002b2b82439800000000000002ee38e7dd5 <|
  consChunk 288 0x80000006e13da36fbea81d1d80000006d00ad6062d5f74417ffffffffffffffe9914ee24 <|
  consChunk 288 0x800000021a3e708776c22ff2800000034e4f648079bb75348000000568ebf1902016c072 <|
  consChunk 288 0x80000000151bb071f355e36680000000c0d983581ac123de800000015c896da1640dc772 <|
  consChunk 288 0x8000000021ac4d03cd4a32398000000041921e64ac4754e0800000007650b4d157d31dcc <|
  consChunk 288 0x800000000b1a7d394cc1e32180000000133d6278dde2be81800000000a427762ad4e1d82 <|
  consChunk 288 0x800000000fb9a34a5b14cb3780000000015632b3521f9d2a8000000010bef1c9374071fd <|
  consChunk 288 0x80000000065aaa76edaa80be800000000835b1909ba48f72800000000214028f87b25e59 <|
  consChunk 288 0x80000000003f19c82d0b743280000000077dfcea8d5791228000000000ab58321c475b01 <|
  consChunk 288 0x80000000000000001b4c0a3c8000000000226869b8365b908000000003e25a06d8845b5c <|
  0x800000000006f5f24396a8ce800000000006f580077922c480000000000000000208b47f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4216` pass. -/
theorem node4216_first : firstCheck 4216 node4216 = true := by
  cega

/-- The fields `13` to `24` of the node `4216` pass. -/
theorem node4216_second : fieldsCheck 13 12 4216 node4216 = true := by
  cega

/-- The stored value of the node `4217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4217 : ℕ :=
  consChunk 288 0x7ffffffffffffd0548d1794a7ffffffffffffc8744fe874e80000000000003843339794c <|
  consChunk 288 0x7ffffffffffffeb6acd9c7d580000000000001af8e4544bb8000000000000239b5822074 <|
  consChunk 288 0x80000000000000af47d5e17b7fffffffffffffb475423b0d80000000000000e819e8318b <|
  consChunk 288 0x7fffffffffffffcd32cf2583800000000000005f45fa50137fffffffffffff7f85adf6de <|
  consChunk 288 0x800000000000004bea9f0a4b800000000000004937a3d5ef7fffffffffffffb3852b3d89 <|
  consChunk 288 0x800000000000001a351120047fffffffffffffb4527f4dd57fffffffffffffed4ddc0360 <|
  consChunk 288 0x80000000000000088265cb557fffffffffffffd030f9af00800000000000002faf035bd9 <|
  consChunk 288 0x800000000000001dd5fe025e800000000000000294cf66f4800000000000002e176b3e1e <|
  consChunk 288 0x80000006e66f0edf6ba4fba780000006d61813be70dde4c57ffffffffffffffea1843b82 <|
  consChunk 288 0x8000000219f6ba2b586936eb800000034ef433cb4671c0b8800000056bb11b51225d3164 <|
  consChunk 288 0x80000000150ba84a521966b980000000c0559b1cc5d12698800000015bf25b48aaa76bdd <|
  consChunk 288 0x80000000219e7b216b5d571c800000004163a1a79307ebca8000000075f4351fa7886888 <|
  consChunk 288 0x800000000b24b3943459813380000000133d71dd875daed8800000000a3e3651d5d03764 <|
  consChunk 288 0x800000000fbe30ae32921382800000000154c22ca8afb35e8000000010c3a13af77cf701 <|
  consChunk 288 0x80000000065b9f3942451df48000000008301499ee1e341a8000000002133c2cdfcf11c3 <|
  consChunk 288 0x80000000003d6e47996d005b8000000007789aab898aa24b8000000000a7bab8d1a704a3 <|
  consChunk 288 0x80000000000000001b6b86fb80000000002244b95a26e1498000000003dc5b0e0f79db6b <|
  0x800000000006fadd917f26f2800000000006fa6bd63d619f8000000000000000020b0b49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4217` pass. -/
theorem node4217_first : firstCheck 4217 node4217 = true := by
  cega

/-- The fields `13` to `24` of the node `4217` pass. -/
theorem node4217_second : fieldsCheck 13 12 4217 node4217 = true := by
  cega

/-- The stored value of the node `4218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4218 : ℕ :=
  consChunk 288 0x7ffffffffffffd0bce6b86d27ffffffffffffc8dbcc17bf9800000000000037e451b12c1 <|
  consChunk 288 0x7ffffffffffffebb3a01acc480000000000001aa530ec33b8000000000000233db55de00 <|
  consChunk 288 0x80000000000000ac982969127fffffffffffffb5a0286e7f80000000000000e492f80d15 <|
  consChunk 288 0x7fffffffffffffcdcabeb918800000000000005e27cdea0a7fffffffffffff815a8981ab <|
  consChunk 288 0x800000000000004b458eb6368000000000000048b6c51a647fffffffffffffb4335a7919 <|
  consChunk 288 0x800000000000001a10542d377fffffffffffffb51e60b1967fffffffffffffed9d292b13 <|
  consChunk 288 0x80000000000000083ec7f9297fffffffffffffd0c01e0afe800000000000002ee475d178 <|
  consChunk 288 0x800000000000001d326b250c80000000000000027822df86800000000000002d488600fa <|
  consChunk 288 0x80000006eb88597fe294914580000006dc10197d15d738267ffffffffffffffea9165cdc <|
  consChunk 288 0x8000000219a547729633d3a3800000034f89f110385fb4d3800000056e602b2feded8037 <|
  consChunk 288 0x8000000014fb6e8053dd14a180000000bfcf79d20e6d163c800000015b55ab3b3e906979 <|
  consChunk 288 0x800000002190ecd03d4dcf1180000000413561e8daec7ec1800000007597385f89fcfc7c <|
  consChunk 288 0x800000000b2ea07b33b2e77080000000133da1f831a54f30800000000a3a0e75c27d4959 <|
  consChunk 288 0x800000000fc275bcc05752a48000000001533759f9bfe65f8000000010c84a269de0d554 <|
  consChunk 288 0x80000000065c7f699f8a92a480000000082a3002239bfb548000000002127ed87310a7b0 <|
  consChunk 288 0x80000000003bdc87e8f9f85a800000000772fc34464ddc2b8000000000a42b216fa3c5d5 <|
  consChunk 288 0x80000000000000001b8ab6288000000000222f8f7a57d30b8000000003d640d4ec44ff17 <|
  0x800000000006ffbb7705d2ce800000000006ff4a3f4483578000000000000000020d5f62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4218` pass. -/
theorem node4218_first : firstCheck 4218 node4218 = true := by
  cega

/-- The fields `13` to `24` of the node `4218` pass. -/
theorem node4218_second : fieldsCheck 13 12 4218 node4218 = true := by
  cega

/-- The stored value of the node `4219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4219 : ℕ :=
  consChunk 288 0x7ffffffffffffd12782db8697ffffffffffffc945db1bbf980000000000003782e149a38 <|
  consChunk 288 0x7ffffffffffffebfd501044480000000000001a503dc602a800000000000022de5f25c7d <|
  consChunk 288 0x80000000000000a9e42feec97fffffffffffffb6cd62952c80000000000000e10402c2ad <|
  consChunk 288 0x7fffffffffffffce63a6b4f3800000000000005d07e793b37fffffffffffff8331905b75 <|
  consChunk 288 0x800000000000004a9cb3802d800000000000004831c52aae7fffffffffffffb4e3eb2640 <|
  consChunk 288 0x8000000000000019e9555a4f7fffffffffffffb5eef289e47fffffffffffffededa05f49 <|
  consChunk 288 0x8000000000000007fbf5750c7fffffffffffffd153280c5e800000000000002e1778cfc9 <|
  consChunk 288 0x800000000000001c8e79810980000000000000025ca85a6e800000000000002c7708bbc2 <|
  consChunk 288 0x80000006f0891ccc067618c680000006e1f283a1f8b812117ffffffffffffffeafda97da <|
  consChunk 288 0x80000002194a00f8d2a352e880000003501070348595a78d8000000570f8d1b752d7c395 <|
  consChunk 288 0x8000000014eb025e009212ef80000000bf47194a5c7d8ac6800000015ab35158b3ceb568 <|
  consChunk 288 0x8000000021839dbc7e155bb880000000410759e811b9e6d1800000007539b94a564a702a <|
  consChunk 288 0x800000000b384397991aafed80000000133def17b9678985800000000a35fe1439def79e <|
  consChunk 288 0x800000000fc66fafc971a48d8000000001519395c0f5e4b78000000010cce9216c7b7f2d <|
  consChunk 288 0x80000000065d494fdab3949480000000082404aa8fe39294800000000211cb0c2119c763 <|
  consChunk 288 0x80000000003a64643579ffdd80000000076d20855794bc5d8000000000a0aab29197b435 <|
  consChunk 288 0x80000000000000001ba9978d80000000002227c84746f59e8000000003d00bc9e9ef1781 <|
  0x800000000007048bc51d3cf7800000000007041b137f92ce8000000000000000020fb0be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4219` pass. -/
theorem node4219_first : firstCheck 4219 node4219 = true := by
  cega

/-- The fields `13` to `24` of the node `4219` pass. -/
theorem node4219_second : fieldsCheck 13 12 4219 node4219 = true := by
  cega

/-- The stored value of the node `4220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4220 : ℕ :=
  consChunk 288 0x7ffffffffffffd19459c2a117ffffffffffffc9b275d06308000000000000371ee8aba97 <|
  consChunk 288 0x7ffffffffffffec47d6a6863800000000000019fa12387548000000000000227d5d0ad6f <|
  consChunk 288 0x80000000000000a72c2b6c297fffffffffffffb7fcd3348080000000000000dd6d60ba12 <|
  consChunk 288 0x7fffffffffffffcefd81d378800000000000005be6574e067fffffffffffff850a9b94bd <|
  consChunk 288 0x8000000000000049f00e53978000000000000047a8ad30277fffffffffffffb596dc9474 <|
  consChunk 288 0x8000000000000019c012bc327fffffffffffffb6c427a8f17fffffffffffffee3f358c6c <|
  consChunk 288 0x8000000000000007b9f14b087fffffffffffffd1ea05275f800000000000002d48222d90 <|
  consChunk 288 0x800000000000001bea4b9274800000000000000242573566800000000000002ba317d4c6 <|
  consChunk 288 0x80000006f5715fa203420fdc80000006e7bf53b0ede13ec57ffffffffffffffeb5debbe5 <|
  consChunk 288 0x8000000218e5025194277f38800000035087c9d64088db4480000005737b20385ce70d89 <|
  consChunk 288 0x8000000014da65f2542c537480000000bebc8b8bb73baf82800000015a0b67b3f4209127 <|
  consChunk 288 0x8000000021768e30e33259358000000040d98dd292e220418000000074dbc2ef5c6dc4dd <|
  consChunk 288 0x800000000b419cbcc0e613e680000000133e57eb6d147d07800000000a3204dde8ee322e <|
  consChunk 288 0x800000000fca1d75b5eada3280000000014fd7993c0bd6818000000010d17cce3bc20c65 <|
  consChunk 288 0x80000000065dfc2485515cbd80000000081d93a514f46a76800000000211213b27faebf7 <|
  consChunk 288 0x8000000000390573cf504c3280000000076707a785ade4ee80000000009d3a45e2585322 <|
  consChunk 288 0x80000000000000001bc82afe8000000000222c35f0fbffab8000000003c9bce4d779defb <|
  0x800000000007094ea89f8b5480000000000708de7fc7479480000000000000000211ff52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4220` pass. -/
theorem node4220_first : firstCheck 4220 node4220 = true := by
  cega

/-- The fields `13` to `24` of the node `4220` pass. -/
theorem node4220_second : fieldsCheck 13 12 4220 node4220 = true := by
  cega

/-- The stored value of the node `4221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4221 : ℕ :=
  consChunk 288 0x7ffffffffffffd2036742f197ffffffffffffca2198d33c1800000000000036b86a838d6 <|
  consChunk 288 0x7ffffffffffffec932f86901800000000000019a2b2dc7c38000000000000221ab38b09b <|
  consChunk 288 0x80000000000000a4703eda467fffffffffffffb92e68cb3480000000000000d9cf482970 <|
  consChunk 288 0x7fffffffffffffcf9857483b800000000000005ac3189db37fffffffffffff86e59ea8b3 <|
  consChunk 288 0x80000000000000493f921c2b80000000000000471b83f7c07fffffffffffffb64c3eaf0d <|
  consChunk 288 0x800000000000001994821ef97fffffffffffffb79dfc2b0e7fffffffffffffee91d8eb78 <|
  consChunk 288 0x800000000000000778c09ff97fffffffffffffd284abb2e8800000000000002c7684ae0f <|
  consChunk 288 0x800000000000001b45fe04c78000000000000002292957e1800000000000002accd071fc <|
  consChunk 288 0x80000006fa4195a70b41137280000006ed76efb30ea4aa317ffffffffffffffebb2e51cb <|
  consChunk 288 0x80000002187699ad4c630d6d8000000350f05aeb6f5aa9108000000575e7884cfa1db012 <|
  consChunk 288 0x8000000014c99e03b2b1b70480000000be2ffa6acd60807080000001595e2e2d0a6d7410 <|
  consChunk 288 0x800000002169c2dd1962e1c38000000040ac0ae78a1789f380000000747d7047c251ad5c <|
  consChunk 288 0x800000000b4aabf41c1e3da380000000133edd6357c60c1a800000000a2e23d9992755aa <|
  consChunk 288 0x800000000fcd7fb462082b9a80000000014e0383e50eec808000000010d605cf2af0245e <|
  consChunk 288 0x80000000065e981aedceaa6a800000000816de401ef504c180000000021081d92568bba4 <|
  consChunk 288 0x800000000037bf1c0c28a99b800000000760b2b390cce8b1800000000099da5839b88bd1 <|
  consChunk 288 0x80000000000000001be6705b8000000000223badb17cdd538000000003c355ac438232f5 <|
  0x8000000000070e04a88a47aa8000000000070d950b17d35c800000000000000002144b12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4221` pass. -/
theorem node4221_first : firstCheck 4221 node4221 = true := by
  cega

/-- The fields `13` to `24` of the node `4221` pass. -/
theorem node4221_second : fieldsCheck 13 12 4221 node4221 = true := by
  cega

/-- The stored value of the node `4222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4222 : ℕ :=
  consChunk 288 0x7ffffffffffffd274aabdc3c7ffffffffffffca93447a4618000000000000364f65e97e8 <|
  consChunk 288 0x7ffffffffffffecdf58d88598000000000000194a218f630800000000000021b66415a2f <|
  consChunk 288 0x80000000000000a1b06e0afd7fffffffffffffba621dd99e80000000000000d629cd00d6 <|
  consChunk 288 0x7fffffffffffffd0343adfd780000000000000599e125f6f7fffffffffffff88c2a7ab3f <|
  consChunk 288 0x80000000000000488b23a79780000000000000468a4e26717fffffffffffffb70432266a <|
  consChunk 288 0x80000000000000196690cf9a7fffffffffffffb87c756b097fffffffffffffeee576caa7 <|
  consChunk 288 0x8000000000000007386af2cb7fffffffffffffd3231b068c800000000000002ba2b0355d <|
  consChunk 288 0x800000000000001aa1a7c3528000000000000002111b745b8000000000000029f4487f31 <|
  consChunk 288 0x80000006fefa86eb18be5b1080000006f31a0ba224419eb97ffffffffffffffebfd2613b <|
  consChunk 288 0x8000000217ff3c70117264b380000003514ab5794af9169380000005783ec659c7798905 <|
  consChunk 288 0x8000000014b8b168c3579a0680000000bda1a1e6bc9b3a8d8000000158ac01c15a286665 <|
  consChunk 288 0x80000000215d43a1c044860780000000407ee516b636251f80000000741ee842ec81c0ba <|
  consChunk 288 0x800000000b53717f0ecfa63580000000133f821222d8151f800000000a2a5d03d9e8ebc5 <|
  consChunk 288 0x800000000fd0986c637d3b5280000000014c170673eea9088000000010da8647e510a627 <|
  consChunk 288 0x80000000065f1e31b8ad1d4480000000080fe606cbd81cf580000000020fed603591cecd <|
  consChunk 288 0x80000000003690a7024b7b6b80000000075a23a08e3a5f8b8000000000968b29ae0c42d3 <|
  consChunk 288 0x80000000000000001c04678d80000000002255116f9727d88000000003bcd81f272faef7 <|
  0x80000000000712ae81a08ad0800000000007123f723306088000000000000000021693f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4222` pass. -/
theorem node4222_first : firstCheck 4222 node4222 = true := by
  cega

/-- The fields `13` to `24` of the node `4222` pass. -/
theorem node4222_second : fieldsCheck 13 12 4222 node4222 = true := by
  cega

/-- The stored value of the node `4223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4223 : ℕ :=
  consChunk 288 0x7ffffffffffffd2e8264b4167ffffffffffffcb077bf28f5800000000000035e3d73b98f <|
  consChunk 288 0x7ffffffffffffed2c52b5b1c800000000000018f05e11e09800000000000021506dc05c1 <|
  consChunk 288 0x800000000000009eeca43b5a7fffffffffffffbb97f64d0780000000000000d27ce85566 <|
  consChunk 288 0x7fffffffffffffd0d14a63dc8000000000000058771b0f947fffffffffffff8aa1d9c3c7 <|
  consChunk 288 0x8000000000000047d29cc3b48000000000000045f50ef62f7fffffffffffffb7bee4e3de <|
  consChunk 288 0x8000000000000019362576a27fffffffffffffb95f9fc2c87fffffffffffffef39f83cb2 <|
  consChunk 288 0x8000000000000006f8f9b18b7fffffffffffffd3c5595a2a800000000000002accb2a35b <|
  consChunk 288 0x8000000000000019fd5b3c1c8000000000000001fa2c851c800000000000002919906a13 <|
  consChunk 288 0x80000007039d252580a1043f80000006f8a981d1d2c44d6b7ffffffffffffffec3d1d771 <|
  consChunk 288 0x80000002177f73428866768c80000003519785c3840fb60e800000057a81bbc934a06d7d <|
  consChunk 288 0x8000000014a7a7ed93d1cf7380000000bd11c68b91f3da9b8000000157f54d8394de6c06 <|
  consChunk 288 0x80000000215119a857c607a38000000040523325c3a373628000000073c05732083ce622 <|
  consChunk 288 0x800000000b5bedce4026a0508000000013404933a721f045800000000a26b2b90c6d5d9b <|
  consChunk 288 0x800000000fd36a50b939468880000000014a11a7745f64478000000010df010b2c54c485 <|
  consChunk 288 0x80000000065f8fd2e7512d94800000000808acb533665dee80000000020f6452fb86c8ee <|
  consChunk 288 0x80000000003579595d461ff58000000007535ce3cce5a8a88000000000934ce57a7adc75 <|
  consChunk 288 0x80000000000000001c22108c8000000000227753a9415aa68000000003b64687ee622c7c <|
  0x800000000007174cf9ea281c80000000000716de7b1f6da380000000000000000218d9ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4223` pass. -/
theorem node4223_first : firstCheck 4223 node4223 = true := by
  cega

/-- The fields `13` to `24` of the node `4223` pass. -/
theorem node4223_second : fieldsCheck 13 12 4223 node4223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
