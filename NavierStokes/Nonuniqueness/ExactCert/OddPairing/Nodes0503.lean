/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0491
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4024` to `4031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4024` to `4031`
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

* `node4024` to `node4031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4024_first`, `_second` to `node4031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4024 : ℕ :=
  consChunk 288 0x7ffffffffffffff9f24a05357ffffffffffffff981669f7680000000000000064b6aa514 <|
  consChunk 288 0x7ffffffffffffffc2ca6929180000000000000045dc4e855800000000000000510cd479b <|
  consChunk 288 0x8000000000000002b2776de87ffffffffffffffeed3967ff800000000000000320aa82e1 <|
  consChunk 288 0x7fffffffffffffff038bf5e88000000000000001a73631b67ffffffffffffffdcde701a5 <|
  consChunk 288 0x800000000000000123732793800000000000000053d479577ffffffffffffffeb11989f8 <|
  consChunk 288 0x800000000000000099e5dc147fffffffffffffff26b4a07780000000000000002907a3ca <|
  consChunk 288 0x7ffffffffffffffff490d0c07fffffffffffffff47e7c88b80000000000000006b329fe7 <|
  consChunk 288 0x800000000000000078b7c7717fffffffffffffffefa098308000000000000000a3f3c963 <|
  consChunk 288 0x800000000766c0576f1bba7b8000000006f3bca4085f79d4800000000000000008ef0f73 <|
  consChunk 288 0x800000000357cc464d29027980000000047ff619e985d15880000000066cd10264ead477 <|
  consChunk 288 0x800000000033b9f70ce516f98000000001b715921d98e0e1800000000290ef4820669b07 <|
  consChunk 288 0x80000000007aab89589d63198000000000d868c1e2ccb1ba80000000014686a35da5a26e <|
  consChunk 288 0x800000000004d0b1ce5c8e5480000000004cd1d4609caeb780000000002ba7a38ad7e540 <|
  consChunk 288 0x8000000000205778b00554898000000000012756c9e766b280000000003a2db15c48c3e5 <|
  consChunk 288 0x800000000017367ef3a9691f800000000007df014640da1f80000000001038bed98ed764 <|
  consChunk 288 0x8000000000002f2fa2eccd07800000000012693f061159c2800000000000171cb6b87b6d <|
  consChunk 288 0x80000000000000000016d1d08000000000000e27ebbb928a800000000009fb33e613e082 <|
  0x800000000000d3d19a9238e980000000000057960604a89880000000000000000037fc4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4024` pass. -/
theorem node4024_first : firstCheck 4024 node4024 = true := by
  cega

/-- The fields `13` to `24` of the node `4024` pass. -/
theorem node4024_second : fieldsCheck 13 12 4024 node4024 = true := by
  cega

/-- The stored value of the node `4025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4025 : ℕ :=
  consChunk 288 0x7ffffffffffffff857bfc4e77ffffffffffffff7c8ec9f078000000000000007f659571d <|
  consChunk 288 0x7ffffffffffffffb294c28ba800000000000000585d1be2d8000000000000006684f4e0d <|
  consChunk 288 0x8000000000000003694030657ffffffffffffffea4798f6e8000000000000003f4aa4506 <|
  consChunk 288 0x7ffffffffffffffec0c14e138000000000000002173352357ffffffffffffffd39221448 <|
  consChunk 288 0x8000000000000001708cf08f80000000000000006a0f6dd27ffffffffffffffe58809769 <|
  consChunk 288 0x8000000000000000c294102d7ffffffffffffffeed33059c800000000000000033d6922a <|
  consChunk 288 0x7ffffffffffffffff19284c27fffffffffffffff1736cda6800000000000000087996f69 <|
  consChunk 288 0x800000000000000098ad69ba7fffffffffffffffeb5029b78000000000000000cf5741e1 <|
  consChunk 288 0x80000000095ce555705f55ad8000000008cb6fb77ef4f90d80000000000000000b4cc0d4 <|
  consChunk 288 0x80000000043a77eb3f9416438000000005b125cb3fe3ab2b800000000820a910255514c2 <|
  consChunk 288 0x8000000000416a95e2436d7880000000022b4f5145893ef780000000033ee2650c72e7a2 <|
  consChunk 288 0x80000000009b199052f81120800000000111a4b7740d095380000000019cebfbf9f819de <|
  consChunk 288 0x80000000000618000401cf008000000000611e11084eb1db80000000003731094580ecc8 <|
  consChunk 288 0x800000000028e4dec3cd5b8880000000000174a5884efd908000000000498cd6636e1240 <|
  consChunk 288 0x80000000001d5801e9084e10800000000009f51672e9cec580000000001480282391b8a2 <|
  consChunk 288 0x8000000000003b8a44ddf558800000000017479c145935bb8000000000001d0efcfa4be9 <|
  consChunk 288 0x8000000000000000001cdcd980000000000011e9bc86851c80000000000c9f78c2bdf4a5 <|
  0x800000000000e0bea948a2f6800000000000629a15c1877f80000000000000000037f66c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4025` pass. -/
theorem node4025_first : firstCheck 4025 node4025 = true := by
  cega

/-- The fields `13` to `24` of the node `4025` pass. -/
theorem node4025_second : fieldsCheck 13 12 4025 node4025 = true := by
  cega

/-- The stored value of the node `4026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4026 : ℕ :=
  consChunk 288 0x7ffffffffffffff68d7c324c7ffffffffffffff5dd3a24588000000000000009d2ef6c52 <|
  consChunk 288 0x7ffffffffffffffa07d821ab8000000000000006d04018338000000000000007e7bb409c <|
  consChunk 288 0x800000000000000435364e5e7ffffffffffffffe534aa3cc8000000000000004e13fd0e8 <|
  consChunk 288 0x7ffffffffffffffe763f6595800000000000000294236fda7ffffffffffffffc93254c58 <|
  consChunk 288 0x8000000000000001c68dc544800000000000000082e496467ffffffffffffffdf5ac6268 <|
  consChunk 288 0x8000000000000000efef39737ffffffffffffffead09b1e280000000000000003fdd8d91 <|
  consChunk 288 0x7fffffffffffffffee41ece67ffffffffffffffee0e8761d8000000000000000a74f1327 <|
  consChunk 288 0x8000000000000000bc56e9537fffffffffffffffe68492ca8000000000000000ffbf861f <|
  consChunk 288 0x800000000b8d835736296cd8800000000ada14e6bd51362d80000000000000000deea214 <|
  consChunk 288 0x80000000053776ff04770883800000000705d1197b5d2956800000000a073941a144d6b6 <|
  consChunk 288 0x800000000050b0d721dfc4ce8000000002acff0bbbeccd7a80000000040102e4f79e83c1 <|
  consChunk 288 0x8000000000bf43a07a4224f98000000001517b013f0451ab8000000001fd4e24c204dae4 <|
  consChunk 288 0x80000000000785ea4a7549f7800000000077bf40bb9f4ad18000000000440decf0419da7 <|
  consChunk 288 0x8000000000326ee11f000e1c800000000001ca7119cbc57e80000000005aaffababdfc5c <|
  consChunk 288 0x8000000000242d7349d17e6780000000000c498bfdbf82af8000000000194454c8f04aa3 <|
  consChunk 288 0x800000000000494a321059b680000000001cb5b7d459f6e680000000000023a2d548c7db <|
  consChunk 288 0x800000000000000000239b958000000000001626992829cd80000000000f92023ded284f <|
  0x800000000000ecc05f501dbc8000000000006d6b273fae71800000000000000000380d32

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4026` pass. -/
theorem node4026_first : firstCheck 4026 node4026 = true := by
  cega

/-- The fields `13` to `24` of the node `4026` pass. -/
theorem node4026_second : fieldsCheck 13 12 4026 node4026 = true := by
  cega

/-- The stored value of the node `4027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4027 : ℕ :=
  consChunk 288 0x7ffffffffffffff493b5ab927ffffffffffffff3be87d295800000000000000be0f6d6b8 <|
  consChunk 288 0x7ffffffffffffff8c871d39880000000000000083ce5492380000000000000098ee1cb75 <|
  consChunk 288 0x8000000000000005163a58167ffffffffffffffdf9b89cb78000000000000005e6490b53 <|
  consChunk 288 0x7ffffffffffffffe24141af780000000000000031df0a27a7ffffffffffffffbdc0c1c20 <|
  consChunk 288 0x800000000000000225653eca80000000000000009e536c2a7ffffffffffffffd88af9e54 <|
  consChunk 288 0x800000000000000121ec0de67ffffffffffffffe6643090b80000000000000004d16e3ee <|
  consChunk 288 0x7fffffffffffffffeaa2f01c7ffffffffffffffea5081d9e8000000000000000ca50ffd7 <|
  consChunk 288 0x8000000000000000e3aeb7617fffffffffffffffe1416a74800000000000000135245317 <|
  consChunk 288 0x800000000df86cee4846f241800000000d1f830b071f5235800000000000000010d27971 <|
  consChunk 288 0x80000000064eaf45c0ced1c880000000087dd7d92bb75a99800000000c2057700e9a0702 <|
  consChunk 288 0x8000000000618ab42491022e80000000033c14308ad979bf8000000004d73a8b53cf38db <|
  consChunk 288 0x8000000000e7236531e3c632800000000197e15ff9d2f6758000000002679f4c92cbf228 <|
  consChunk 288 0x8000000000091a96468bb6df800000000090b1012fdb8b908000000000523bd78323ffbb <|
  consChunk 288 0x80000000003cf411a41a0eb280000000000228942600a54f80000000006d93c8418e44ce <|
  consChunk 288 0x80000000002bb56a3a5f680980000000000edc56e9db8c0b80000000001e840456ff3a49 <|
  consChunk 288 0x800000000000587e7aba0437800000000022b2bc85cf4ca58000000000002ae4e78e44f4 <|
  consChunk 288 0x8000000000000000002b0d438000000000001af1b535ba3d800000000012d2745e128faa <|
  0x800000000000f7f9e4d24bb4800000000000780a28ecdb0a8000000000000000003838b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4027` pass. -/
theorem node4027_first : firstCheck 4027 node4027 = true := by
  cega

/-- The fields `13` to `24` of the node `4027` pass. -/
theorem node4027_second : fieldsCheck 13 12 4027 node4027 = true := by
  cega

/-- The stored value of the node `4028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4028 : ℕ :=
  consChunk 288 0x7ffffffffffffff26aa900407ffffffffffffff16d14fa3e800000000000000e20333458 <|
  consChunk 288 0x7ffffffffffffff76b455f0d8000000000000009cb917dcf800000000000000b5d8df1cf <|
  consChunk 288 0x80000000000000060c28f65c7ffffffffffffffd97d0ebe18000000000000007039fa76a <|
  consChunk 288 0x7ffffffffffffffdca4f10d38000000000000003b4823ccb7ffffffffffffffb13f56739 <|
  consChunk 288 0x80000000000000028d00ddd28000000000000000bc5b70ec7ffffffffffffffd119f62bd <|
  consChunk 288 0x8000000000000001587dbcae7ffffffffffffffe18eab3c980000000000000005b7c106e <|
  consChunk 288 0x7fffffffffffffffe6ba1bec7ffffffffffffffe63a29e778000000000000000f09c78f9 <|
  consChunk 288 0x80000000000000010eae96fd7fffffffffffffffdb8aea0e80000000000000016f7c5fc3 <|
  consChunk 288 0x80000000109d6c1ed36bc345800000000f9b8946a287e47a800000000000000013f59585 <|
  consChunk 288 0x80000000078001a17330c020800000000a1913db9cda474e800000000e6bd18f482460e5 <|
  consChunk 288 0x800000000073f5c65763cd1d8000000003d87b1edd5790ca8000000005c16efb55d9188b <|
  consChunk 288 0x800000000112b15e744d4c8c8000000001e4cbb11fc2ac328000000002dbcf165b0429b9 <|
  consChunk 288 0x80000000000ad62f8dcf61418000000000abee1e92c45be4800000000061b7dd9c096886 <|
  consChunk 288 0x80000000004872c0bbf4415a8000000000028edf2e346ced8000000000823449bc8ad51c <|
  consChunk 288 0x800000000033ee362ed56753800000000011ad6ce49411bc8000000000243db4e30912cf <|
  consChunk 288 0x800000000000693480dbce308000000000293daddcf0f6e780000000000032e080860e38 <|
  consChunk 288 0x80000000000000000033310f800000000000205ea5009d338000000000166062eda2c5f7 <|
  0x80000000000103231d0ac9888000000000008316c93e4931800000000000000000382f6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4028` pass. -/
theorem node4028_first : firstCheck 4028 node4028 = true := by
  cega

/-- The fields `13` to `24` of the node `4028` pass. -/
theorem node4028_second : fieldsCheck 13 12 4028 node4028 = true := by
  cega

/-- The stored value of the node `4029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4029 : ℕ :=
  consChunk 288 0x7ffffffffffffff0129830987fffffffffffffeee9264e6a800000000000001090630aef <|
  consChunk 288 0x7ffffffffffffff5f082c123800000000000000b7c10bda0800000000000000d538627c9 <|
  consChunk 288 0x800000000000000716dba9f57ffffffffffffffd2da2348480000000000000083919f5e9 <|
  consChunk 288 0x7ffffffffffffffd690157db800000000000000457bd51ee7ffffffffffffffa3b02daf8 <|
  consChunk 288 0x8000000000000002fd4c6d458000000000000000dcfc21ad7ffffffffffffffc9092b91c <|
  consChunk 288 0x800000000000000193963c397ffffffffffffffdc50d6a9b80000000000000006b05ea16 <|
  consChunk 288 0x7fffffffffffffffe28c790c7ffffffffffffffe1cc60aa080000000000000011a2e8ea9 <|
  consChunk 288 0x80000000000000013d4fb80d7fffffffffffffffd565c1e08000000000000001aebd8781 <|
  consChunk 288 0x80000000137c3c8d634436d380000000124de9ab66113ffb80000000000000001754f1b2 <|
  consChunk 288 0x8000000008cb470497c83585800000000bd7550f1cdac5688000000010e9686c9729d58b <|
  consChunk 288 0x800000000087ef0e6d43dc5b8000000004821b56c31320628000000006bf7f3685fe3d5c <|
  consChunk 288 0x800000000141e434db2ec8f28000000002382ada685d879a800000000359c91f4d323816 <|
  consChunk 288 0x80000000000cb8e0e17748178000000000c97018bb4f156e8000000000727e5e5e100c70 <|
  consChunk 288 0x800000000054e8d11318cd15800000000002fd0cf70af5a88000000000988c8cfc366d50 <|
  consChunk 288 0x80000000003cd5b0059d93bc800000000014bcbc685a73c780000000002a6f792e3f8f38 <|
  consChunk 288 0x8000000000007b6df0189f50800000000030554dbfbf4a548000000000003b96608e7516 <|
  consChunk 288 0x8000000000000000003c0616800000000000267a7b2bf42880000000001a3b435e9e7e2c <|
  0x8000000000010de6484f23308000000000008e343672d4c5800000000000000000382255

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4029` pass. -/
theorem node4029_first : firstCheck 4029 node4029 = true := by
  cega

/-- The fields `13` to `24` of the node `4029` pass. -/
theorem node4029_second : fieldsCheck 13 12 4029 node4029 = true := by
  cega

/-- The stored value of the node `4030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4030 : ℕ :=
  consChunk 288 0x7fffffffffffffed8bc9326c7fffffffffffffec3304a12180000000000000133140fa4e <|
  consChunk 288 0x7ffffffffffffff4585ce427800000000000000d4e2beaad800000000000000f708d69de <|
  consChunk 288 0x800000000000000836298edf7ffffffffffffffcbb3c019c8000000000000009868bb732 <|
  consChunk 288 0x7ffffffffffffffd003d1678800000000000000507853ed87ffffffffffffff9515842ac <|
  consChunk 288 0x80000000000000037632679180000000000000010034e99f7ffffffffffffffc05a226ea <|
  consChunk 288 0x8000000000000001d3269af37ffffffffffffffd6ab8c08580000000000000007bacd533 <|
  consChunk 288 0x7fffffffffffffffde1f5d937ffffffffffffffdd08163ab8000000000000001470418de <|
  consChunk 288 0x80000000000000016f8acf2b7fffffffffffffffced6ebb78000000000000001f2dcf2dc <|
  consChunk 288 0x8000000016948a7d2d0ad5fc80000000153658471f8d238a80000000000000001aed5bec <|
  consChunk 288 0x800000000a305002cd28058e800000000db860e6d81b44f0800000001398ced1114bc885 <|
  consChunk 288 0x80000000009d72ed5f9ee582800000000538d74037d72d798000000007d14347c88669aa <|
  consChunk 288 0x800000000174b0a62fee4ccf800000000291ecaae5f6e00e8000000003e174d2ef1954f1 <|
  consChunk 288 0x80000000000ec2d0192c79308000000000e92f14961be0918000000000848afcd0543e07 <|
  consChunk 288 0x80000000006253addfc2b6b680000000000372c11dad7e288000000000b0969689fd992d <|
  consChunk 288 0x80000000004669329ca9c9418000000000180a2873af8c7980000000003116f47a9991bd <|
  consChunk 288 0x8000000000008f1eac1f2f62800000000037f815693bcc6580000000000044fad85f3327 <|
  consChunk 288 0x800000000000000000458b628000000000002d4a3bfc46ec80000000001e626861a6bf93 <|
  0x80000000000118354c95becf80000000000099463ba9dfc6800000000000000000381ca8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4030` pass. -/
theorem node4030_first : firstCheck 4030 node4030 = true := by
  cega

/-- The fields `13` to `24` of the node `4030` pass. -/
theorem node4030_second : fieldsCheck 13 12 4030 node4030 = true := by
  cega

/-- The stored value of the node `4031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4031 : ℕ :=
  consChunk 288 0x7fffffffffffffead685273c7fffffffffffffe94afc15e7800000000000001602847bba <|
  consChunk 288 0x7ffffffffffffff2a308ff60800000000000000f41a96ad78000000000000011b463f2d9 <|
  consChunk 288 0x800000000000000969e7e2677ffffffffffffffc40ae9391800000000000000aebc6a9cd <|
  consChunk 288 0x7ffffffffffffffc90154ae78000000000000005c3bc0a487ffffffffffffff8571b1075 <|
  consChunk 288 0x8000000000000003f79c3ce88000000000000001260514d97ffffffffffffffb70e75af6 <|
  consChunk 288 0x8000000000000002171f390b7ffffffffffffffd09fb00a380000000000000008d68e8c5 <|
  consChunk 288 0x7fffffffffffffffd9784a547ffffffffffffffd7ee469c380000000000000017719afd0 <|
  consChunk 288 0x8000000000000001a558216e7fffffffffffffffc7e3897280000000000000023bcf2ff3 <|
  consChunk 288 0x8000000019e5f70af76b3afe8000000018547efb99e137cf80000000000000001ebb9001 <|
  consChunk 288 0x800000000baee72cb1441346800000000fbbf549094d7b73800000001679ad63b1a4c737 <|
  consChunk 288 0x8000000000b47d51e49ab3088000000005fc8d9e913534918000000008f68e3cace523f8 <|
  consChunk 288 0x8000000001ab0a11910b8b708000000002f1fcbd29edb6c4800000000472b69d968d7c2a <|
  consChunk 288 0x800000000010f41de787a12c80000000010b223f16d6585e800000000097d8d6333506c9 <|
  consChunk 288 0x800000000070b0676c587267800000000003ef9111239ecc8000000000ca4bab999435dc <|
  consChunk 288 0x800000000050a5be0e64b16980000000001b95892b2ea244800000000038317da5a5e0a0 <|
  consChunk 288 0x800000000000a433474aa2718000000000402445f6dba9178000000000004efb9b4b4b95 <|
  consChunk 288 0x8000000000000000004fbfec80000000000034cf208669ce800000000022d5092e6e91c0 <|
  0x80000000000122196c69f85b800000000000a4494ef6e604800000000000000000381e25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4031` pass. -/
theorem node4031_first : firstCheck 4031 node4031 = true := by
  cega

/-- The fields `13` to `24` of the node `4031` pass. -/
theorem node4031_second : fieldsCheck 13 12 4031 node4031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
