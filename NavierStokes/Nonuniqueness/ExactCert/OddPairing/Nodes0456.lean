/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0444
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3648` to `3655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3648` to `3655`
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

* `node3648` to `node3655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3648_first`, `_second` to `node3655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3648 : ℕ :=
  consChunk 288 0x80000000000002e71aaf53598000000000000326937a42697ffffffffffffcf39bb4b954 <|
  consChunk 288 0x8000000000000161a728d2ce7ffffffffffffe3494d2d40a7ffffffffffffdb2d9487e1f <|
  consChunk 288 0x7fffffffffffff33c219ae688000000000000053ec22bcfd7fffffffffffff001fc34145 <|
  consChunk 288 0x80000000000000476e5376ef7fffffffffffff858f3e6bee80000000000000a258e8688d <|
  consChunk 288 0x7fffffffffffffa89feb1e1c7fffffffffffffbf47b55578800000000000005ddec9e697 <|
  consChunk 288 0x7fffffffffffffe701a034df800000000000005189a9be148000000000000016be2278d2 <|
  consChunk 288 0x7ffffffffffffff9f6f7e73e800000000000002c34943a307fffffffffffffcd960c1b0d <|
  consChunk 288 0x7fffffffffffffdd5e40633c7fffffffffffffffc6eb27387fffffffffffffd53ea087e8 <|
  consChunk 288 0x80000006393085df927c6a9680000006411c49ab53e76ec58000000000000000726e4929 <|
  consChunk 288 0x80000001762da4cfd7f69e0b8000000298fa2ad9ffbac90580000004a90dd93a6faffbec <|
  consChunk 288 0x800000000c6a35d0b8b8a9db80000000726581898c60882080000000d7f3f671707355ae <|
  consChunk 288 0x800000001e29d8715a7ad7a88000000032f1ea54fa9bd3e9800000004d072a3ccd90dbbb <|
  consChunk 288 0x80000000092f4f8b720875dd800000001167034e6722e1338000000009996474dbdff3f0 <|
  consChunk 288 0x800000000a5d59a5806b26828000000000d1b5fa50f36008800000000d9a270e368a824c <|
  consChunk 288 0x8000000003250ccd09718f628000000004016617888f7510800000000122b418571539a1 <|
  consChunk 288 0x800000000021181c7ccda43f8000000003e2d3cc9a1c1c4b8000000000360fffca055ae1 <|
  consChunk 288 0x8000000000000000321fac4b80000000000f3ffced4aeffd8000000002f8b2f3ca60b9de <|
  0x80000000000bce14fa37c61280000000000bce91fc0266728000000000000000032eb467

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3648` pass. -/
theorem node3648_first : firstCheck 3648 node3648 = true := by
  cega

/-- The fields `13` to `24` of the node `3648` pass. -/
theorem node3648_second : fieldsCheck 13 12 3648 node3648 = true := by
  cega

/-- The stored value of the node `3649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3649 : ℕ :=
  consChunk 288 0x80000000000002db505c22d980000000000003182b1c5a417ffffffffffffd02732d1f0a <|
  consChunk 288 0x800000000000015d71794b877ffffffffffffe3a4e2fed077ffffffffffffdbb0a974320 <|
  consChunk 288 0x7fffffffffffff36a075ca678000000000000052d3d325fe7fffffffffffff0348c0c772 <|
  consChunk 288 0x8000000000000046761a6c877fffffffffffff8775058236800000000000009fe0d68b28 <|
  consChunk 288 0x7fffffffffffffa9a2c2ebdc7fffffffffffffc06358adc3800000000000005c90360ae5 <|
  consChunk 288 0x7fffffffffffffe74ddcdd528000000000000050c676b78c80000000000000168c821eea <|
  consChunk 288 0x7ffffffffffffff9fe11ca22800000000000002bb324fb827fffffffffffffcdf5973d46 <|
  consChunk 288 0x7fffffffffffffde1ec745757fffffffffffffffcde0d1617fffffffffffffd5f2e832ab <|
  consChunk 288 0x8000000637f9e04cfb5db5ae800000063f5298fcb96529b080000000000000005f46434d <|
  consChunk 288 0x800000017745a8ab5397a021800000029a00fff5396f522f80000004a9375bf4732da86e <|
  consChunk 288 0x800000000c6e159f9786bbd680000000729f55b1faaac38080000000d8aca0d062b1ee33 <|
  consChunk 288 0x800000001e24b7be14b15a938000000032d53ec1296ab63d800000004cf6072a336438bd <|
  consChunk 288 0x80000000092cb5c9c1b6b9778000000011797c5fbeb897d180000000099d467431ee296b <|
  consChunk 288 0x800000000a6de49210eda35d8000000000d05f76cbf7d97f800000000db1706088837653 <|
  consChunk 288 0x800000000324d14b6f920b30800000000408dfa572b29c9a80000000012510bc635113c8 <|
  consChunk 288 0x80000000002156506f6f1c568000000003dbadd2c6f255e58000000000367ceebb77e80e <|
  consChunk 288 0x800000000000000031a978da80000000000faefff9d048718000000002f27b802606fa1f <|
  0x80000000000bc9fa39f2d18c80000000000bca73227ca73c8000000000000000032da5fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3649` pass. -/
theorem node3649_first : firstCheck 3649 node3649 = true := by
  cega

/-- The fields `13` to `24` of the node `3649` pass. -/
theorem node3649_second : fieldsCheck 13 12 3649 node3649 = true := by
  cega

/-- The stored value of the node `3650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3650 : ℕ :=
  consChunk 288 0x80000000000002cf85a4c0378000000000000309c72a0cad7ffffffffffffd1143faa262 <|
  consChunk 288 0x800000000000015937f497c47ffffffffffffe400cfbb2337ffffffffffffdc3401ffdad <|
  consChunk 288 0x7fffffffffffff397cd0e04c8000000000000051bbc481cf7fffffffffffff067263bb94 <|
  consChunk 288 0x80000000000000457cc2e7387fffffffffffff895ae12d62800000000000009d6a96f51a <|
  consChunk 288 0x7fffffffffffffaaa897a5a87fffffffffffffc17f541779800000000000005b3f40db24 <|
  consChunk 288 0x7fffffffffffffe79a655b5780000000000000500151f43980000000000000165ada4948 <|
  consChunk 288 0x7ffffffffffffffa058d3b5d800000000000002b332111b97fffffffffffffce5565fb90 <|
  consChunk 288 0x7fffffffffffffdedddefc1a7fffffffffffffffd52f82ed7fffffffffffffd6a4376036 <|
  consChunk 288 0x8000000636bb39bc730421c6800000063d824fdb599b8c4980000000000000004c553503 <|
  consChunk 288 0x80000001785ba47206c2c7a5800000029b02aee287ccaa2280000004a958bac46a001228 <|
  consChunk 288 0x800000000c72116423ca40f28000000072da03dd0cd9a0ad80000000d965793aef5a1b19 <|
  consChunk 288 0x800000001e1eaaf86fc2223c8000000032b810e3bc0b0092800000004ce55970c0a6387b <|
  consChunk 288 0x80000000092a0da5e9071d2380000000118b5c428dc6698a8000000009a0c57486295e00 <|
  consChunk 288 0x800000000a7e9a2dfad22a508000000000cefed13a5a062f800000000dc8a599d73ba4ef <|
  consChunk 288 0x800000000324e92aaf199ae480000000041067a0eb2e420b80000000012792e11d15dae0 <|
  consChunk 288 0x800000000021955d91f6aec68000000003d4b5ba19555eae800000000036ecefc86593f9 <|
  consChunk 288 0x8000000000000000313635e28000000000101e07edab83668000000002ec18bdb5594380 <|
  0x80000000000bc5d7560b7e9e80000000000bc64c2f4526f78000000000000000032c8cb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3650` pass. -/
theorem node3650_first : firstCheck 3650 node3650 = true := by
  cega

/-- The fields `13` to `24` of the node `3650` pass. -/
theorem node3650_second : fieldsCheck 13 12 3650 node3650 = true := by
  cega

/-- The stored value of the node `3651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3651 : ℕ :=
  consChunk 288 0x80000000000002c3ba1996cc80000000000002fb67297b057ffffffffffffd200e91af6f <|
  consChunk 288 0x8000000000000154fa3ae72d7ffffffffffffe45d18fa26d7ffffffffffffdcb7a409ce2 <|
  consChunk 288 0x7fffffffffffff3c577c9f898000000000000050a3d548167fffffffffffff099d09ba44 <|
  consChunk 288 0x80000000000000448241d4dd7fffffffffffff8b40e935f8800000000000009af5f67790 <|
  consChunk 288 0x7fffffffffffffabb188ab797fffffffffffffc29baa68178000000000000059ebd7d85b <|
  consChunk 288 0x7fffffffffffffe7e765f00c800000000000004f3a16459b800000000000001629398d40 <|
  consChunk 288 0x7ffffffffffffffa0d5deb7a800000000000002ab450f0f67fffffffffffffceb58719be <|
  consChunk 288 0x7fffffffffffffdf9b77f7837fffffffffffffffdcd435357fffffffffffffd752a763d3 <|
  consChunk 288 0x800000063574da7a667370fe800000063babb64f65537903800000000000000039934426 <|
  consChunk 288 0x80000001796fa1c7d07a24a3800000029bff4fbc46f40e2b80000004a9722afecd1fe3d3 <|
  consChunk 288 0x800000000c762a4d3709a00e80000000731594616b6513f280000000da1e86a01f673eed <|
  consChunk 288 0x800000001e17b80f7183433180000000329a6d4145043934800000004cd52d33b83e95b5 <|
  consChunk 288 0x800000000927579b8022676f80000000119ca09515ea3ce58000000009a3e2239c48a9c0 <|
  consChunk 288 0x800000000a8f78b1650a44c28000000000cd9498295b39f0800000000ddfc2b310f7495f <|
  consChunk 288 0x8000000003255560251bfb81800000000417fd85b00e550180000000012a3a9ff3d14301 <|
  consChunk 288 0x800000000021d55be2c017178000000003cdef00972a45c68000000000375fa34f08e8a9 <|
  consChunk 288 0x800000000000000030c5d33e8000000000108cf673ddfdcd8000000002e58e3ee86c8615 <|
  0x80000000000bc1ac80ae377080000000000bc21d5477469d8000000000000000032b68b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3651` pass. -/
theorem node3651_first : firstCheck 3651 node3651 = true := by
  cega

/-- The fields `13` to `24` of the node `3651` pass. -/
theorem node3651_second : fieldsCheck 13 12 3651 node3651 = true := by
  cega

/-- The stored value of the node `3652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3652 : ℕ :=
  consChunk 288 0x80000000000002b7ed5d0fd580000000000002ed0ab3be317ffffffffffffd2ed354877a <|
  consChunk 288 0x8000000000000150b7f914247ffffffffffffe4b9c376b5b7ffffffffffffdd3b9479ed2 <|
  consChunk 288 0x7fffffffffffff3f30c1ab44800000000000004f8be797777fffffffffffff0cc905bd08 <|
  consChunk 288 0x8000000000000043868fdb2c7fffffffffffff8d272faece800000000000009882c91a86 <|
  consChunk 288 0x7fffffffffffffacbdafcd387fffffffffffffc3b85dc02c800000000000005895ee1d71 <|
  consChunk 288 0x7fffffffffffffe83507394e800000000000004e70a254818000000000000015f7acb317 <|
  consChunk 288 0x7ffffffffffffffa1577ee36800000000000002a367fee757fffffffffffffcf1608698a <|
  consChunk 288 0x7fffffffffffffe0578266be7fffffffffffffffe4cbd5c17fffffffffffffd7fe50b341 <|
  consChunk 288 0x80000006342731aaf78565868000000639cf39b4829a51b4800000000000000026f87a9e <|
  consChunk 288 0x800000017a81b873dc914566800000029cf70faec611effc80000004a984026738987c07 <|
  consChunk 288 0x800000000c7a6243e64dd30680000000735215cc369bf60780000000dad7d9c27d7a5d1b <|
  consChunk 288 0x800000001e0fe76c3541403280000000327c63ff867ba40b800000004cc593644e3da954 <|
  consChunk 288 0x800000000924941a97a513228000000011ad48a0dda5bd9c8000000009a69e195c7c5f06 <|
  consChunk 288 0x800000000aa07ebc8e7f0b398000000000cc2142e0a9d53b800000000df6c4b81dab2b30 <|
  consChunk 288 0x80000000032617242f3b525b80000000041fa0c6fc0d2be480000000012d084925c58d78 <|
  consChunk 288 0x800000000022165388c009358000000003c75d3d105bf448800000000037d49888955197 <|
  consChunk 288 0x80000000000000003058410e800000000010fbb172a0457c8000000002dedfc006d3c226 <|
  0x80000000000bbd7a119e27eb80000000000bbde6e9c555bf8000000000000000032a3a0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3652` pass. -/
theorem node3652_first : firstCheck 3652 node3652 = true := by
  cega

/-- The fields `13` to `24` of the node `3652` pass. -/
theorem node3652_second : fieldsCheck 13 12 3652 node3652 = true := by
  cega

/-- The stored value of the node `3653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3653 : ℕ :=
  consChunk 288 0x80000000000002ac1f40461280000000000002deb19336eb7ffffffffffffd3d92763997 <|
  consChunk 288 0x800000000000014c70fc17357ffffffffffffe516d1b44247ffffffffffffddbfd5b81ae <|
  consChunk 288 0x7fffffffffffff4208d10951800000000000004e73e6e4257fffffffffffff0ff68fbfad <|
  consChunk 288 0x800000000000004289af20927fffffffffffff8f0db77396800000000000009610f65fa5 <|
  consChunk 288 0x7fffffffffffffadcd1a64387fffffffffffffc4d56e208480000000000000573d843b39 <|
  consChunk 288 0x7fffffffffffffe88369e5ea800000000000004da4dd84c28000000000000015c63d07f6 <|
  consChunk 288 0x7ffffffffffffffa1dd0ee918000000000000029b98124197fffffffffffffcf76f5173c <|
  consChunk 288 0x7fffffffffffffe111eb75477fffffffffffffffed14b2597fffffffffffffd8a746ff59 <|
  consChunk 288 0x8000000632d2bf274e5879178000000637ed570522c189238000000000000000147ba8f5 <|
  consChunk 288 0x800000017b92074f829b5480800000029dea25feee6aee8d80000004a98ea554e53739bb <|
  consChunk 288 0x800000000c7ebb8f4db358e480000000738f99c5faca423880000000db9188635c542b5b <|
  consChunk 288 0x800000001e0742bb6bcbd91580000000325e06ff18a11774800000004cb69f3d878d6f1b <|
  consChunk 288 0x800000000921c38cedb829a58000000011bd5496436a44d48000000009a8fb6ba2269d55 <|
  consChunk 288 0x800000000ab1ab1fae1d68fa8000000000caa53b144e777e800000000e0da93d74e1bd2d <|
  consChunk 288 0x8000000003272fcb76d6dd0e80000000042750d1f1e51dbc80000000012ffc43d8b42731 <|
  consChunk 288 0x80000000002258402e13b4fc8000000003c104026c03c1d38000000000384b534eb1ae3e <|
  consChunk 288 0x80000000000000002fed6fb98000000000116a23e84f6b7e8000000002d8111613553116 <|
  0x80000000000bb94074f8aae980000000000bb9a95b3bf87a8000000000000000032900ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3653` pass. -/
theorem node3653_first : firstCheck 3653 node3653 = true := by
  cega

/-- The fields `13` to `24` of the node `3653` pass. -/
theorem node3653_second : fieldsCheck 13 12 3653 node3653 = true := by
  cega

/-- The stored value of the node `3654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3654 : ℕ :=
  consChunk 288 0x80000000000002a04fd58e5d80000000000002d05bd725027ffffffffffffd4c4be7e15b <|
  consChunk 288 0x8000000000000148253d8d4c7ffffffffffffe574431f9577ffffffffffffde4466aeb00 <|
  consChunk 288 0x7fffffffffffff44dfbac61f800000000000004d5bcb9fd97fffffffffffff1325ba3b30 <|
  consChunk 288 0x80000000000000418baefd867fffffffffffff90f46e12c38000000000000093a0811fd8 <|
  consChunk 288 0x7fffffffffffffaedfc4e9e17fffffffffffffc5f2d878dc8000000000000055e2ad3cc5 <|
  consChunk 288 0x7fffffffffffffe8d2a3f7b6800000000000004cd6bb1d49800000000000001594ef52e8 <|
  consChunk 288 0x7ffffffffffffffa2660eef580000000000000293d3299477fffffffffffffcfd85488cb <|
  consChunk 288 0x7fffffffffffffe1ca9b81b07ffffffffffffffff5af5cc47fffffffffffffd94d96a840 <|
  consChunk 288 0x800000063177f98de0b53d5b8000000636068197c497b59880000000000000000211b85c <|
  consChunk 288 0x800000017ca0ab9126d5ea6f800000029ed8c6c1f5d692fd80000004a9927185463cfffd <|
  consChunk 288 0x800000000c8338625436f56a8000000073ce313c1c9c272d80000000dc4ba74072ceca46 <|
  consChunk 288 0x800000001dfdd3782ac5573880000000323f67935d4d3e4e800000004ca8633757088c6c <|
  consChunk 288 0x80000000091ee65c6d2d54bb8000000011ccc49a46d084878000000009aafc2a9e78a2d3 <|
  consChunk 288 0x800000000ac2fc91c2adeb548000000000c920e9a92956af800000000e246db1d7817a43 <|
  consChunk 288 0x800000000328a0969829bd9b80000000042f0d108f4b06ed80000000013316e6d14eca42 <|
  consChunk 288 0x8000000000229b15bfb6346f8000000003bae6be63478c3b800000000038c353e9db71c8 <|
  consChunk 288 0x80000000000000002f854fed800000000011d83f1a45740a8000000002d1261b9c6d0ae0 <|
  0x80000000000bb5000ee6516480000000000bb5650cf3273580000000000000000327bd61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3654` pass. -/
theorem node3654_first : firstCheck 3654 node3654 = true := by
  cega

/-- The fields `13` to `24` of the node `3654` pass. -/
theorem node3654_second : fieldsCheck 13 12 3654 node3654 = true := by
  cega

/-- The stored value of the node `3655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3655 : ℕ :=
  consChunk 288 0x80000000000002947f74dbe780000000000002c209d851ae7ffffffffffffd5aff543226 <|
  consChunk 288 0x8000000000000143d4e6a32a7ffffffffffffe5d213da6ac7ffffffffffffdec9428ea0a <|
  consChunk 288 0x7fffffffffffff47b56bcbfb800000000000004c439c13747fffffffffffff16566fb53d <|
  consChunk 288 0x80000000000000408caccc3f7fffffffffffff92db2a6f888000000000000091318956ca <|
  consChunk 288 0x7fffffffffffffaff599fd437fffffffffffffc7109664a78000000000000054858fc0e0 <|
  consChunk 288 0x7fffffffffffffe922c0268b800000000000004c063b07f6800000000000001563c3a4c6 <|
  consChunk 288 0x7ffffffffffffffa2f226fd28000000000000028c17e08cd7fffffffffffffd03a2a0e78 <|
  consChunk 288 0x7fffffffffffffe28175b1f97ffffffffffffffffe9ed7ad7fffffffffffffd9f14416a6 <|
  consChunk 288 0x800000063017363aad554bbc80000006341b0bdd1b68b7817fffffffffffffffefad9236 <|
  consChunk 288 0x800000017dadb85cb26d10e9800000029fc31631d9a652a780000004a98faa4598f64985 <|
  consChunk 288 0x800000000c87da6c68fb80e380000000740de8a5de302f6180000000dd0644350b3aea93 <|
  consChunk 288 0x800000001df3a18a0abbb7b78000000032209458d86fcc54800000004c9aee1c1b753daa <|
  consChunk 288 0x80000000091bfcf97ec2a4a58000000011db97dc3e5d5dac8000000009aca1e2da5fd019 <|
  consChunk 288 0x800000000ad4716658a898748000000000c794c3a04ebcef800000000e3b0eb2d161ec78 <|
  consChunk 288 0x80000000032a6a829cf4c37b800000000436d4ec85776f98800000000136585214ea02c2 <|
  consChunk 288 0x800000000022dec57847dc058000000003b5089ad79209298000000000393c1f4f059cd5 <|
  consChunk 288 0x80000000000000002f1fd2a080000000001245fbb72f5ebc8000000002ca229f123c677a <|
  0x80000000000bb0b927cafacd80000000000bb11a473e4101800000000000000003266f91

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3655` pass. -/
theorem node3655_first : firstCheck 3655 node3655 = true := by
  cega

/-- The fields `13` to `24` of the node `3655` pass. -/
theorem node3655_second : fieldsCheck 13 12 3655 node3655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
