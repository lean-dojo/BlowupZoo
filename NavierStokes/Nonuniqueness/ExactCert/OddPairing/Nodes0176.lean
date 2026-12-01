/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0164
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1408` to `1415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1408` to `1415`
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

* `node1408` to `node1415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1408_first`, `_second` to `node1415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1408 : ℕ :=
  consChunk 288 0x80000000000000010fb89b758000000000000005cd01f3307ffffffffffffffad53ee37c <|
  consChunk 288 0x8000000000000000dd37e09e7ffffffffffffffed27179e47ffffffffffffffe60c9126b <|
  consChunk 288 0x7fffffffffffffff7fba71b780000000000000007726ef707fffffffffffffff523151be <|
  consChunk 288 0x80000000000000003d16ca967fffffffffffffffbe9d4a8d80000000000000007a99d9f2 <|
  consChunk 288 0x7fffffffffffffffcdf538df7fffffffffffffffd114229480000000000000003cb40141 <|
  consChunk 288 0x7ffffffffffffffff0cc7bd7800000000000000037b78f977fffffffffffffffff88e7ce <|
  consChunk 288 0x7ffffffffffffffff94357c0800000000000000021a081b37fffffffffffffffe367b2a8 <|
  consChunk 288 0x7fffffffffffffffe7499ca57ffffffffffffffff8db71fd7fffffffffffffffdca394b2 <|
  consChunk 288 0x8000000000000000961a90848000000000000000870287777ffffffffffffffffed21991 <|
  consChunk 288 0x80000000000000005979759380000000000000006bbaef9280000000000000008b53702b <|
  consChunk 288 0x800000000000000006fe022880000000000000003b1ed2f080000000000000004cec8369 <|
  consChunk 288 0x800000000000000017e07a73800000000000000024df50408000000000000000303eb5db <|
  consChunk 288 0x8000000000000000003eb77d8000000000000000111e5a2d8000000000000000090da9b0 <|
  consChunk 288 0x8000000000000000047fb0238000000000000000021b7b2480000000000000000ca5289d <|
  consChunk 288 0x8000000000000000061551dc8000000000000000005383d880000000000000000672a416 <|
  consChunk 288 0x800000000000000001b65aa780000000000000000261b790800000000000000001981e99 <|
  consChunk 288 0x80000000000000009971464e8000000000000000011923c7800000000000000000f28daf <|
  0x800000000000015f8a6d946380000000000003bb3d7601208000000000000001a78c16e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1408` pass. -/
theorem node1408_first : firstCheck 1408 node1408 = true := by
  cega

/-- The fields `13` to `24` of the node `1408` pass. -/
theorem node1408_second : fieldsCheck 13 12 1408 node1408 = true := by
  cega

/-- The stored value of the node `1409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1409 : ℕ :=
  consChunk 288 0x80000000000000010bbe1d6f8000000000000005b707d8037ffffffffffffffae8d3f3b0 <|
  consChunk 288 0x8000000000000000d9fa89007ffffffffffffffed6df601e7ffffffffffffffe66e53587 <|
  consChunk 288 0x7fffffffffffffff81992c1b80000000000000007565f16d7fffffffffffffff54bba162 <|
  consChunk 288 0x80000000000000003c32439b7fffffffffffffffbf8f7690800000000000000078d0497d <|
  consChunk 288 0x7fffffffffffffffceaeb56a7fffffffffffffffd1c678ca80000000000000003bd31e80 <|
  consChunk 288 0x7ffffffffffffffff102d821800000000000000036e67ab47fffffffffffffffff890123 <|
  consChunk 288 0x7ffffffffffffffff95e6d03800000000000000021241e6c7fffffffffffffffe3d4598b <|
  consChunk 288 0x7fffffffffffffffe7a66dec7ffffffffffffffff8f847e27fffffffffffffffdd281b9a <|
  consChunk 288 0x800000000000000068c5693c80000000000000005c951f7e7ffffffffffffffffed52d29 <|
  consChunk 288 0x800000000000000043d00f7280000000000000004f43c5a28000000000000000633bd354 <|
  consChunk 288 0x800000000000000005a1afa880000000000000002f7f67a080000000000000003c0616be <|
  consChunk 288 0x800000000000000014526f6d80000000000000001edec67b80000000000000002785e80b <|
  consChunk 288 0x800000000000000000159d4780000000000000000ec16924800000000000000007c75414 <|
  consChunk 288 0x80000000000000000366fca480000000000000000213ac6580000000000000000ac8158f <|
  consChunk 288 0x8000000000000000052be3d88000000000000000001a028c800000000000000005e143f4 <|
  consChunk 288 0x800000000000000001b28dc1800000000000000001a3184b80000000000000000199acf2 <|
  consChunk 288 0x8000000000000000972a4103800000000000000001170d838000000000000000007fc347 <|
  0x80000000000001596257a97d80000000000003b3f8c35ccd8000000000000001a7955166

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1409` pass. -/
theorem node1409_first : firstCheck 1409 node1409 = true := by
  cega

/-- The fields `13` to `24` of the node `1409` pass. -/
theorem node1409_second : fieldsCheck 13 12 1409 node1409 = true := by
  cega

/-- The stored value of the node `1410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1410 : ℕ :=
  consChunk 288 0x8000000000000001076869248000000000000005a0f589927ffffffffffffffafc82f0c2 <|
  consChunk 288 0x8000000000000000d6753d1a7ffffffffffffffedb9571a07ffffffffffffffe6d49ee2f <|
  consChunk 288 0x7fffffffffffffff83b71156800000000000000073912c907fffffffffffffff57872090 <|
  consChunk 288 0x80000000000000003b31e1267fffffffffffffffc0b03d9a800000000000000076cf858f <|
  consChunk 288 0x7fffffffffffffffcf8a0c037fffffffffffffffd274618480000000000000003acab52c <|
  consChunk 288 0x7ffffffffffffffff1540cd18000000000000000360479ba7fffffffffffffffff99dbe9 <|
  consChunk 288 0x7ffffffffffffffff96a48fb8000000000000000209089f17fffffffffffffffe43de1fa <|
  consChunk 288 0x7fffffffffffffffe808358a7ffffffffffffffff905c3147fffffffffffffffddb83aa4 <|
  consChunk 288 0x8000000000000000374dd2078000000000000000305e7e217ffffffffffffffffee47b52 <|
  consChunk 288 0x800000000000000025d91de880000000000000002b477d0b800000000000000035061008 <|
  consChunk 288 0x8000000000000000033797ca80000000000000001bb1c0fe8000000000000000221b2c42 <|
  consChunk 288 0x80000000000000000c1ccc608000000000000000121af864800000000000000016ca2055 <|
  consChunk 288 0x8000000000000000000468eb800000000000000008d79d468000000000000000049c98dd <|
  consChunk 288 0x800000000000000001e3afac8000000000000000014deafd8000000000000000066cb589 <|
  consChunk 288 0x8000000000000000031b8c24800000000000000000033061800000000000000003968f3c <|
  consChunk 288 0x80000000000000000116b52c800000000000000000dac4c180000000000000000102eeda <|
  consChunk 288 0x800000000000000094ec03e0800000000000000000aecccd8000000000000000003657ca <|
  0x800000000000012fdec0704a80000000000003ace31f91d28000000000000001a7900b73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1410` pass. -/
theorem node1410_first : firstCheck 1410 node1410 = true := by
  cega

/-- The fields `13` to `24` of the node `1410` pass. -/
theorem node1410_second : fieldsCheck 13 12 1410 node1410 = true := by
  cega

/-- The stored value of the node `1411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1411 : ℕ :=
  consChunk 288 0x800000000000000102ce422c80000000000000058ae0c20c7ffffffffffffffb1037116e <|
  consChunk 288 0x8000000000000000d2ba05897ffffffffffffffee080b3297ffffffffffffffe73e30b2d <|
  consChunk 288 0x7fffffffffffffff8604edef800000000000000071ae2feb7fffffffffffffff5a83c939 <|
  consChunk 288 0x80000000000000003a1c75157fffffffffffffffc1f4bcaa800000000000000074a4d694 <|
  consChunk 288 0x7fffffffffffffffd07f51ed7fffffffffffffffd31e5285800000000000000039a3f8ee <|
  consChunk 288 0x7ffffffffffffffff1ba157b80000000000000003515d6b57fffffffffffffffffb7bb8f <|
  consChunk 288 0x7ffffffffffffffff96a3a8980000000000000001feb250a7fffffffffffffffe4a4afd4 <|
  consChunk 288 0x7fffffffffffffffe86da7347ffffffffffffffff9072f247fffffffffffffffde510d86 <|
  consChunk 288 0x800000000000000029ca2ff580000000000000002630296d7ffffffffffffffffefd5244 <|
  consChunk 288 0x800000000000000017cc542b80000000000000001ced61c380000000000000002624af05 <|
  consChunk 288 0x800000000000000001b8611c80000000000000000fab42e88000000000000000141ebee5 <|
  consChunk 288 0x800000000000000005e3758a800000000000000008ee9acc80000000000000000ba92b5c <|
  consChunk 288 0x80000000000000000019177d8000000000000000042a31b38000000000000000021ff8d0 <|
  consChunk 288 0x8000000000000000012f54148000000000000000006ba17380000000000000000319b6a2 <|
  consChunk 288 0x8000000000000000018e872d800000000000000000217d408000000000000000016f78b3 <|
  consChunk 288 0x800000000000000000616b4b800000000000000000aafb088000000000000000004f211c <|
  consChunk 288 0x800000000000000092b66b4680000000000000000035c665800000000000000000513da1 <|
  0x8000000000000132ee56adef80000000000003a5e1c7ef148000000000000001a788037b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1411` pass. -/
theorem node1411_first : firstCheck 1411 node1411 = true := by
  cega

/-- The fields `13` to `24` of the node `1411` pass. -/
theorem node1411_second : fieldsCheck 13 12 1411 node1411 = true := by
  cega

/-- The stored value of the node `1412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1412 : ℕ :=
  consChunk 288 0x8000000000000000fe18300f800000000000000574f187867ffffffffffffffb23caa415 <|
  consChunk 288 0x8000000000000000cee8ff787ffffffffffffffee57f46af7ffffffffffffffe7a8c466b <|
  consChunk 288 0x7fffffffffffffff8867da6080000000000000006fc6fbbb7fffffffffffffff5d95144a <|
  consChunk 288 0x800000000000000038fe01c97fffffffffffffffc349b64480000000000000007267e041 <|
  consChunk 288 0x7fffffffffffffffd18083a87fffffffffffffffd3c508ff8000000000000000386f45a3 <|
  consChunk 288 0x7ffffffffffffffff22a54bf80000000000000003422340e7fffffffffffffffffdc2002 <|
  consChunk 288 0x7ffffffffffffffff964023180000000000000001f3d7e8a7fffffffffffffffe509633a <|
  consChunk 288 0x7fffffffffffffffe8d463a27ffffffffffffffff9024ffd7fffffffffffffffdeed6b3e <|
  consChunk 288 0x80000000000000004aef87768000000000000000460b09067fffffffffffffffff1af74a <|
  consChunk 288 0x800000000000000024df545680000000000000002fae7ef48000000000000000426fc5fb <|
  consChunk 288 0x8000000000000000025cc55a80000000000000001504db2180000000000000001d42ab85 <|
  consChunk 288 0x800000000000000006aa24da80000000000000000ac44a4280000000000000000f2ba8f4 <|
  consChunk 288 0x80000000000000000042a90a8000000000000000047f4ab7800000000000000002557217 <|
  consChunk 288 0x800000000000000001da5138800000000000000000256b178000000000000000037d536b <|
  consChunk 288 0x800000000000000001c38b618000000000000000005bed418000000000000000012b985e <|
  consChunk 288 0x80000000000000000025e9de80000000000000000139537680000000000000000011252d <|
  consChunk 288 0x80000000000000009089542f8000000000000000000f08e3800000000000000000b971d9 <|
  0x80000000000001358322b97e800000000000039ee9671ffe8000000000000001a78247d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1412` pass. -/
theorem node1412_first : firstCheck 1412 node1412 = true := by
  cega

/-- The fields `13` to `24` of the node `1412` pass. -/
theorem node1412_second : fieldsCheck 13 12 1412 node1412 = true := by
  cega

/-- The stored value of the node `1413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1413 : ℕ :=
  consChunk 288 0x8000000000000000f977734280000000000000055f58fecc7ffffffffffffffb370fadeb <|
  consChunk 288 0x8000000000000000cb2931f87ffffffffffffffeea67fdc77ffffffffffffffe81196628 <|
  consChunk 288 0x7fffffffffffffff8abf38ec80000000000000006de7c34f7fffffffffffffff60985657 <|
  consChunk 288 0x800000000000000037e50d837fffffffffffffffc497d9fe800000000000000070355d09 <|
  consChunk 288 0x7fffffffffffffffd27ca3157fffffffffffffffd4696211800000000000000037407b62 <|
  consChunk 288 0x7ffffffffffffffff297ef9980000000000000003332d8387fffffffffffffffffff3682 <|
  consChunk 288 0x7ffffffffffffffff95e8c1a80000000000000001e9332e27fffffffffffffffe56cb691 <|
  consChunk 288 0x7fffffffffffffffe93980917ffffffffffffffff8fe1b177fffffffffffffffdf870ce9 <|
  consChunk 288 0x80000000000000007f4c57ea80000000000000007592535e7fffffffffffffffff37b341 <|
  consChunk 288 0x8000000000000000421aa985800000000000000053f0321b8000000000000000727169ac <|
  consChunk 288 0x8000000000000000049c8a18800000000000000027236f7a800000000000000035cf1484 <|
  consChunk 288 0x80000000000000000db991b980000000000000001602a64680000000000000001e5b6c07 <|
  consChunk 288 0x8000000000000000005f0dab80000000000000000982dad08000000000000000050b7a02 <|
  consChunk 288 0x80000000000000000355b2e1800000000000000000b39a558000000000000000073b7496 <|
  consChunk 288 0x80000000000000000389207c800000000000000000829575800000000000000002fe2ebd <|
  consChunk 288 0x8000000000000000009361a28000000000000000020ffc338000000000000000007af3aa <|
  consChunk 288 0x80000000000000008e649c2880000000000000000059f4a980000000000000000118f573 <|
  0x80000000000001377c3917de8000000000000397f4ad643c8000000000000001a78147da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1413` pass. -/
theorem node1413_first : firstCheck 1413 node1413 = true := by
  cega

/-- The fields `13` to `24` of the node `1413` pass. -/
theorem node1413_second : fieldsCheck 13 12 1413 node1413 = true := by
  cega

/-- The stored value of the node `1414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1414 : ℕ :=
  consChunk 288 0x8000000000000000f51b36a480000000000000054a4666257ffffffffffffffb49da35ee <|
  consChunk 288 0x8000000000000000c79ffd887ffffffffffffffeef1366867ffffffffffffffe875ffa0b <|
  consChunk 288 0x7fffffffffffffff8cebdadb80000000000000006c1c3cfd7fffffffffffffff636c5a3d <|
  consChunk 288 0x800000000000000036df73c27fffffffffffffffc5c8deba80000000000000006e28d21d <|
  consChunk 288 0x7fffffffffffffffd3636faa7fffffffffffffffd50c2ce58000000000000000362aa46b <|
  consChunk 288 0x7ffffffffffffffff2f69ca480000000000000003250a47e800000000000000000198eaa <|
  consChunk 288 0x7ffffffffffffffff9606dab80000000000000001df761647fffffffffffffffe5cf574f <|
  consChunk 288 0x7fffffffffffffffe99a2d157ffffffffffffffff90132f77fffffffffffffffe017ee66 <|
  consChunk 288 0x80000000000000009bc2df5580000000000000008da34ace7fffffffffffffffff4e1208 <|
  consChunk 288 0x8000000000000000575b74bc80000000000000006bcef8b780000000000000008e9e2b62 <|
  consChunk 288 0x8000000000000000069de2c88000000000000000370580f08000000000000000497b2330 <|
  consChunk 288 0x800000000000000015388f1b8000000000000000215e81dc80000000000000002cb1d69f <|
  consChunk 288 0x80000000000000000056feaf80000000000000000f0d93f480000000000000000804443c <|
  consChunk 288 0x8000000000000000046877ca800000000000000001a04e2c80000000000000000b3a9f78 <|
  consChunk 288 0x80000000000000000567125780000000000000000075cafd80000000000000000564d36f <|
  consChunk 288 0x8000000000000000014ea0e98000000000000000027e399380000000000000000134d4e2 <|
  consChunk 288 0x80000000000000008c48214d800000000000000000d8989680000000000000000121392d <|
  0x800000000000014ad7cb5e4280000000000003910281857d8000000000000001a78591ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1414` pass. -/
theorem node1414_first : firstCheck 1414 node1414 = true := by
  cega

/-- The fields `13` to `24` of the node `1414` pass. -/
theorem node1414_second : fieldsCheck 13 12 1414 node1414 = true := by
  cega

/-- The stored value of the node `1415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1415 : ℕ :=
  consChunk 288 0x8000000000000000f126593e800000000000000535dc9ff27ffffffffffffffb5c09fcca <|
  consChunk 288 0x8000000000000000c46904237ffffffffffffffef36459557ffffffffffffffe8d4093fb <|
  consChunk 288 0x7fffffffffffffff8ed6be0480000000000000006a6d16547fffffffffffffff65f890df <|
  consChunk 288 0x800000000000000035f7665a7fffffffffffffffc6cc529380000000000000006c569bb5 <|
  consChunk 288 0x7fffffffffffffffd428e9087fffffffffffffffd5ae006b8000000000000000353bd81a <|
  consChunk 288 0x7ffffffffffffffff33d4a4f8000000000000000318228a080000000000000000025b473 <|
  consChunk 288 0x7ffffffffffffffff96e7b0580000000000000001d7245447fffffffffffffffe631c217 <|
  consChunk 288 0x7fffffffffffffffe9f44e397ffffffffffffffff91079c27fffffffffffffffe09b9bd4 <|
  consChunk 288 0x800000000000000088e44c4a80000000000000007a6bf4c07fffffffffffffffff5a0f37 <|
  consChunk 288 0x80000000000000005325001a800000000000000063a537c180000000000000007fc49621 <|
  consChunk 288 0x800000000000000006ba5df88000000000000000379980b180000000000000004816e623 <|
  consChunk 288 0x800000000000000016fbd71a8000000000000000237eed9480000000000000002e62269c <|
  consChunk 288 0x80000000000000000031013e8000000000000000108fdf4b800000000000000008cdad13 <|
  consChunk 288 0x8000000000000000043086fe80000000000000000228a74c80000000000000000c30c4c3 <|
  consChunk 288 0x800000000000000005d40ce38000000000000000003ffdac80000000000000000665a242 <|
  consChunk 288 0x800000000000000001bd616f800000000000000002294d26800000000000000001a5bc52 <|
  consChunk 288 0x80000000000000008a33c24780000000000000000122bea7800000000000000000cb6a0b <|
  0x800000000000017611746029800000000000038a1853eeed8000000000000001a78caa17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1415` pass. -/
theorem node1415_first : firstCheck 1415 node1415 = true := by
  cega

/-- The fields `13` to `24` of the node `1415` pass. -/
theorem node1415_second : fieldsCheck 13 12 1415 node1415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
