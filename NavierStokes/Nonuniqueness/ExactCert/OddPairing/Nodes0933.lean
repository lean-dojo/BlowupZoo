/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0921
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7464` to `7471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7464` to `7471`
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

* `node7464` to `node7471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7464_first`, `_second` to `node7471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7464 : ℕ :=
  consChunk 288 0x7ffffffffffff6db79b913687ffffffffffff444dc93aedc8000000000000bb9b61a31ff <|
  consChunk 288 0x7ffffffffffffc40d86bd4dd80000000000003f798e4558680000000000005b2b5bebb15 <|
  consChunk 288 0x8000000000000237acc61ab87ffffffffffffee62a0a7053800000000000033756608e0d <|
  consChunk 288 0x7fffffffffffff3960fccce8800000000000014e82430e0a7ffffffffffffe982576980f <|
  consChunk 288 0x80000000000000dccd564ac180000000000000c6efbcf1647ffffffffffffeca749b0cdd <|
  consChunk 288 0x8000000000000034311c75987fffffffffffff7ca93422af7fffffffffffffe61d1dbd1f <|
  consChunk 288 0x800000000000001a5b5377e47fffffffffffff796cef58a480000000000000947aa7a52e <|
  consChunk 288 0x80000000000000419c6fae008000000000000000acbdcbc680000000000000c165ed3949 <|
  consChunk 288 0x80000003d749db5796f99fdc800000048b7428f2475f15477ffffffffffffffff37eea18 <|
  consChunk 288 0x8000000081a7390bf0a73d8480000000f1d3caabf01bfb6f8000000243cf9764ee485d9d <|
  consChunk 288 0x8000000006f172a46223964d800000004308cd67656eabe1800000006749451cfb35f585 <|
  consChunk 288 0x800000000c69c4c5107a42188000000012ff465430b5f28680000000244cbd2966804cf5 <|
  consChunk 288 0x8000000004263d9538611146800000000827039ff3caaff0800000000410fc0c7261bc24 <|
  consChunk 288 0x80000000033e559c8fc45c7c80000000001b301fbb6faf1580000000053ad6ce013642bd <|
  consChunk 288 0x800000000236e87ee70045ad8000000001ed2f901edfb50380000000009ef0c493c52399 <|
  consChunk 288 0x800000000014677c9b95c938800000000308ec2c399e43f080000000002f8c3d80a6050d <|
  consChunk 288 0x80000000000000057afb15e9800000000009d7453826e19b8000000000e86b8b9fe82c14 <|
  0x800000000009bbe6da826e0b800000000009b9803196a011800000000000000011e56ccd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7464` pass. -/
theorem node7464_first : firstCheck 7464 node7464 = true := by
  cega

/-- The fields `13` to `24` of the node `7464` pass. -/
theorem node7464_second : fieldsCheck 13 12 7464 node7464 = true := by
  cega

/-- The stored value of the node `7465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7465 : ℕ :=
  consChunk 288 0x7ffffffffffff6ed273416f47ffffffffffff462262928208000000000000b9663c75c75 <|
  consChunk 288 0x7ffffffffffffc49fc3b00e180000000000003f05bc08d7780000000000005aa3f664258 <|
  consChunk 288 0x8000000000000235666546717ffffffffffffee7f94de240800000000000033100f4736b <|
  consChunk 288 0x7fffffffffffff3b852981cd800000000000014a30a821107ffffffffffffe9ace1fef0e <|
  consChunk 288 0x80000000000000dcfd1a5d1a80000000000000c544257f747ffffffffffffecc97e2b03e <|
  consChunk 288 0x80000000000000338bbe89fa7fffffffffffff7d1782760c7fffffffffffffe6aa92afa1 <|
  consChunk 288 0x800000000000001aa9acb6137fffffffffffff7c582aea378000000000000092bc85594d <|
  consChunk 288 0x8000000000000042f0f555f780000000000000006159318780000000000000c0578433e1 <|
  consChunk 288 0x80000003db1c941b7d85e68680000004908399d3ad77608d8000000000000000b8f358da <|
  consChunk 288 0x800000008251d99ad0dfcbff80000000f367f3321314685d8000000246cb7b10e3561d32 <|
  consChunk 288 0x8000000006fd03a03409e0fd800000004361872ec14cdac2800000006792ebe7275bad0e <|
  consChunk 288 0x800000000c6a7708d725edc68000000013136401c315698880000000249b5bb0e6af0cca <|
  consChunk 288 0x80000000042bcbc4f3bae068800000000835e768ff184b96800000000413189b21d3173f <|
  consChunk 288 0x800000000341ebd4bc3e867880000000001aeee532240af780000000054b2a509ff28d98 <|
  consChunk 288 0x800000000232f4b41111279f8000000001ed875657a8dfcc80000000009f797ead3c073b <|
  consChunk 288 0x800000000014b1eb93d63a64800000000310a1bd0008163280000000002fea50faca826a <|
  consChunk 288 0x8000000000000005610c9115800000000009a13bf8c268dc8000000000ec2c81e7d3e084 <|
  0x800000000009b8af9a30a872800000000009b6509c7a1d19800000000000000011b498d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7465` pass. -/
theorem node7465_first : firstCheck 7465 node7465 = true := by
  cega

/-- The fields `13` to `24` of the node `7465` pass. -/
theorem node7465_second : fieldsCheck 13 12 7465 node7465 = true := by
  cega

/-- The stored value of the node `7466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7466 : ℕ :=
  consChunk 288 0x7ffffffffffff6fef64ff2107ffffffffffff47f734cd49a8000000000000b7334ef5f76 <|
  consChunk 288 0x7ffffffffffffc53234a474480000000000003e91130cc7580000000000005a1a87f0add <|
  consChunk 288 0x80000000000002330e6487007ffffffffffffee9cfdef8d9800000000000032a9b9d448c <|
  consChunk 288 0x7fffffffffffff3dae1c04e48000000000000145e424e4247ffffffffffffe9d735bbebb <|
  consChunk 288 0x80000000000000dd1f5f7c9480000000000000c39770ae317ffffffffffffececa72a3e8 <|
  consChunk 288 0x8000000000000032f28e73637fffffffffffff7d825e84d67fffffffffffffe73a59ee85 <|
  consChunk 288 0x800000000000001afac6777c7fffffffffffff7f3bc8fab1800000000000009100314f0a <|
  consChunk 288 0x800000000000004440c26e6a80000000000000001f1e0d2580000000000000bf34d3ee8c <|
  consChunk 288 0x80000003def906deb9c30f1780000004959446ed4923083b80000000000000017e1c01c6 <|
  consChunk 288 0x8000000082ff45aaccf8a29580000000f5006a0d3b69358c8000000249ce471146d76bc8 <|
  consChunk 288 0x800000000708a1bdf23e92338000000043ba4517d871e9868000000067dda8ee851baf2b <|
  consChunk 288 0x800000000c6b3cda195adc9680000000132853f8335322348000000024ead5fbc5cc7f35 <|
  consChunk 288 0x8000000004316a7493c741ce800000000844922d96495e8d8000000004151799b8c7e360 <|
  consChunk 288 0x800000000345bfcd1725f50f80000000001aac01faecff2680000000055bb52d519b38e1 <|
  consChunk 288 0x80000000022efaaace707a8e8000000001eddcd16d4b15e28000000000a01a0380320bd9 <|
  consChunk 288 0x80000000001501a197ff525e8000000003182263aba4f8f68000000000304df950dada3c <|
  consChunk 288 0x8000000000000005479ca5e08000000000096cebefdfa52d8000000000f01542350e932f <|
  0x800000000009b56ebce23148800000000009b3174b727f5f8000000000000000118433e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7466` pass. -/
theorem node7466_first : firstCheck 7466 node7466 = true := by
  cega

/-- The fields `13` to `24` of the node `7466` pass. -/
theorem node7466_second : fieldsCheck 13 12 7466 node7466 = true := by
  cega

/-- The stored value of the node `7467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7467 : ℕ :=
  consChunk 288 0x7ffffffffffff710e64619077ffffffffffff49cc36731b88000000000000b5029a1d8f7 <|
  consChunk 288 0x7ffffffffffffc5c4d780f5d80000000000003e1b95c5d5d8000000000000598f17e5572 <|
  consChunk 288 0x8000000000000230a4c206da7ffffffffffffeebada0d7e1800000000000032426a43632 <|
  consChunk 288 0x7fffffffffffff3fdb9b07d780000000000001419cd1e02c7ffffffffffffea01571ebcc <|
  consChunk 288 0x80000000000000dd33ed6c6b80000000000000c1e9b941687ffffffffffffed10c080149 <|
  consChunk 288 0x8000000000000032653353fc7fffffffffffff7dea1a55557fffffffffffffe7cc1de5a9 <|
  consChunk 288 0x800000000000001b4e618b887fffffffffffff82175bb127800000000000008f45bc4b07 <|
  consChunk 288 0x80000000000000458b3098e67fffffffffffffffe625efe880000000000000bdfe5c66ca <|
  consChunk 288 0x80000003e2deb3f02d9c08d5800000049aa5c09917fb12e0800000000000000242783495 <|
  consChunk 288 0x8000000083af686fd5679e7380000000f69d0e6aadc02487800000024cd7b4878f53dcd0 <|
  consChunk 288 0x8000000007144b2e62cc988b800000004412f8fffb29de8e8000000068296cf9a95340ba <|
  consChunk 288 0x800000000c6c16b6c18cace780000000133e12475244cb7e80000000253b21a6ddde9004 <|
  consChunk 288 0x80000000043719905fc662d1800000000852ff8ad3eba168800000000416f8baa8522d83 <|
  consChunk 288 0x800000000349d0c95c52f8b080000000001a67d24df9d89980000000056c74182d45d6e5 <|
  consChunk 288 0x80000000022afcf9881ed0e08000000001ee2ff2462b23d78000000000a0d1cf02edd732 <|
  consChunk 288 0x800000000015564464c1453880000000031f6b3fccb50347800000000030b756f527da42 <|
  consChunk 288 0x80000000000000052ea8b9f98000000000093ad7e70743588000000000f4257bb7eeedc3 <|
  0x800000000009b223c64c0785800000000009afd3c2f720dc800000000000000011543d1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7467` pass. -/
theorem node7467_first : firstCheck 7467 node7467 = true := by
  cega

/-- The fields `13` to `24` of the node `7467` pass. -/
theorem node7467_second : fieldsCheck 13 12 7467 node7467 = true := by
  cega

/-- The stored value of the node `7468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7468 : ℕ :=
  consChunk 288 0x7ffffffffffff722f638dbbf7ffffffffffff4ba15c80d8b8000000000000b2d4206295f <|
  consChunk 288 0x7ffffffffffffc657a8f9a4280000000000003da547e77ec80000000000005901aedfe36 <|
  consChunk 288 0x800000000000022e298d620c7ffffffffffffeed92712dcb800000000000031da2635193 <|
  consChunk 288 0x7fffffffffffff420d665a06800000000000013d5ad203ab7ffffffffffffea2b49bc25b <|
  consChunk 288 0x80000000000000dd3a97d3db80000000000000c03b18c41b7ffffffffffffed35c5507da <|
  consChunk 288 0x8000000000000031e358a7c47fffffffffffff7e4f0304107fffffffffffffe85f8ed921 <|
  consChunk 288 0x800000000000001ba43a9e427fffffffffffff84ea74a6b2800000000000008d8d35b991 <|
  consChunk 288 0x8000000000000046cf9f59b77fffffffffffffffb68105b180000000000000bcb4a41382 <|
  consChunk 288 0x80000003e6cd282627d94d8d800000049fb7a16b37b2b9748000000000000003058c4182 <|
  consChunk 288 0x80000000846231802472f3d080000000f83dc5c59efbafbb800000024fe7861687f3fb33 <|
  consChunk 288 0x80000000071ffe60c559ccc880000000446b96c65c4eaf0b8000000068762be6b7672043 <|
  consChunk 288 0x800000000c6d05b5cdde580d8000000013549c12ceec76ed80000000258c35cda9018704 <|
  consChunk 288 0x80000000043cd907ebd539e98000000008612b8c117df516800000000418bbe90b3412e1 <|
  consChunk 288 0x80000000034e1e30d9181c6e80000000001a22b2d08b8da680000000057d63f53b24d351 <|
  consChunk 288 0x800000000226fe4d8f5ea7ec8000000001ee80adf62891368000000000a1a07568f54e7e <|
  consChunk 288 0x800000000015af6c4027098d80000000032679aa90bf05a3800000000031268a073d2c93 <|
  consChunk 288 0x8000000000000005162e42818000000000090b7c9b65761c8000000000f85cd56672ba43 <|
  0x800000000009aece3a024304800000000009ac857f1aed1780000000000000001124b3ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7468` pass. -/
theorem node7468_first : firstCheck 7468 node7468 = true := by
  cega

/-- The fields `13` to `24` of the node `7468` pass. -/
theorem node7468_second : fieldsCheck 13 12 7468 node7468 = true := by
  cega

/-- The stored value of the node `7469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7469 : ℕ :=
  consChunk 288 0x7ffffffffffff735252e76627ffffffffffff4d769a2c90b8000000000000b0a7e5f7815 <|
  consChunk 288 0x7ffffffffffffc6eaa42d64b80000000000003d2e2ebefa280000000000005872571c3df <|
  consChunk 288 0x800000000000022b9cedff4a7ffffffffffffeef7e26123080000000000003170f4b9c17 <|
  consChunk 288 0x7fffffffffffff444333611380000000000001391e579b997ffffffffffffea550fde595 <|
  consChunk 288 0x80000000000000dd3341ef7f80000000000000be8ba62f8d7ffffffffffffed5bafc9929 <|
  consChunk 288 0x80000000000000316cb1f3837fffffffffffff7eb15f68f87fffffffffffffe8f465c110 <|
  consChunk 288 0x800000000000001bfc07b0947fffffffffffff87b4a269cc800000000000008bd6aa1b8c <|
  consChunk 288 0x80000000000000480d73dbbc7fffffffffffffff90338a2480000000000000bb58381f59 <|
  consChunk 288 0x80000003eac40705edb7387f80000004a4c9980c551d70018000000000000003c6e3ae88 <|
  consChunk 288 0x8000000085179760e676221480000000f9e27fde549f2c568000000252fd8f8a0de1a648 <|
  consChunk 288 0x80000000072bba2f13de52dc8000000044c416071305c6e38000000068c3df0913d2a987 <|
  consChunk 288 0x800000000c6e0bf232159a6580000000136bf01a47cb442d8000000025de0bfcc678131b <|
  consChunk 288 0x800000000442a8d2fb1ad53c80000000086f13013c01a5bb80000000041a6175cf36b89d <|
  consChunk 288 0x800000000352a7a3d6ff8ee9800000000019dcfdb60f1e1f80000000058e8207206ac144 <|
  consChunk 288 0x8000000002230180cc8d17eb8000000001eecf0132bb00ef8000000000a285a6a615fe63 <|
  consChunk 288 0x8000000000160ca8be89f7f180000000032d4b4be22125548000000000319bb0f44c5958 <|
  consChunk 288 0x8000000000000004fe2ac3a4800000000008df504200098d8000000000fcbaf1fadbb490 <|
  0x800000000009ab6ddc73d5ff800000000009a92c4dede886800000000000000010f596c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7469` pass. -/
theorem node7469_first : firstCheck 7469 node7469 = true := by
  cega

/-- The fields `13` to `24` of the node `7469` pass. -/
theorem node7469_second : fieldsCheck 13 12 7469 node7469 = true := by
  cega

/-- The stored value of the node `7470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7470 : ℕ :=
  consChunk 288 0x7ffffffffffff7477212e0357ffffffffffff4f4be10f6b38000000000000ae7df0aadeb <|
  consChunk 288 0x7ffffffffffffc77dc2a34fc80000000000003cb6512cc50800000000000057e11c65460 <|
  consChunk 288 0x8000000000000228ff23f8697ffffffffffffef1708dc20080000000000003106de5b67d <|
  consChunk 288 0x7fffffffffffff467cac3b458000000000000134e7a5450c7ffffffffffffea7eaa717bf <|
  consChunk 288 0x80000000000000dd1ddf4cd380000000000000bcdb7517037ffffffffffffed827912920 <|
  consChunk 288 0x800000000000003100fbfd777fffffffffffff7f11701f4e7fffffffffffffe98a656d4c <|
  consChunk 288 0x800000000000001c557720af7fffffffffffff8a756ffe42800000000000008a22220f4e <|
  consChunk 288 0x800000000000004944188b337fffffffffffffff7334d3ce80000000000000b9e9abd1da <|
  consChunk 288 0x80000003eec310180ac3171880000004a9db6cd6078419d78000000000000004861233b2 <|
  consChunk 288 0x8000000085cf9894f65079af80000000fb8b387896e05066800000025619b9c4be27d547 <|
  consChunk 288 0x8000000007377df3b160e93280000000451c730d4a0d8d47800000006912865931903f83 <|
  consChunk 288 0x800000000c6f2cbb39c5c8828000000013840ee4f50c4fdd800000002630a09cfed0935d <|
  consChunk 288 0x80000000044888f46796044380000000087cb3b133f4ba5b80000000041bea3188a0f160 <|
  consChunk 288 0x8000000003576d0369baff4c80000000001997090271ec9f80000000059fcc06965c23f1 <|
  consChunk 288 0x80000000021f09a2315bb5c18000000001ef1af241bc81738000000000a3812b59f9e66f <|
  consChunk 288 0x8000000000166d867bf53aca800000000333de2716bb01c280000000003216e75b4687ab <|
  consChunk 288 0x8000000000000004e69bd03a800000000008b6c34625f0d88000000001013f70a70994d4 <|
  0x800000000009a8022bd5eaa9800000000009a5c7b5a7f1a1800000000000000010c6e58d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7470` pass. -/
theorem node7470_first : firstCheck 7470 node7470 = true := by
  cega

/-- The fields `13` to `24` of the node `7470` pass. -/
theorem node7470_second : fieldsCheck 13 12 7470 node7470 = true := by
  cega

/-- The stored value of the node `7471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7471 : ℕ :=
  consChunk 288 0x7ffffffffffff759dbbfa77d7ffffffffffff512121a7d8a8000000000000ac564771785 <|
  consChunk 288 0x7ffffffffffffc810fca545f80000000000003c3db741f708000000000000574e0ba979d <|
  consChunk 288 0x800000000000022650838f8c7ffffffffffffef3697039118000000000000309becd04a8 <|
  consChunk 288 0x7fffffffffffff48b971a5938000000000000130b70ac3a47ffffffffffffeaa8193f566 <|
  consChunk 288 0x80000000000000dcfa717ef380000000000000bb2a9587617ffffffffffffedaa19744ed <|
  consChunk 288 0x80000000000000309ffb63067fffffffffffff7f6f70dce07fffffffffffffea2159bd1e <|
  consChunk 288 0x800000000000001cb03078607fffffffffffff8d2c66663980000000000000886fa22981 <|
  consChunk 288 0x800000000000004a72fcab4c7fffffffffffffff5f70251380000000000000b86997472a <|
  consChunk 288 0x80000003f2ca1e3aa0f4b65580000004aeed01f232bb1a03800000000000000542b35870 <|
  consChunk 288 0x80000000868a3aefa4c2ff7d80000000fd37f67aae525d5d80000002593c02111e88e01c <|
  consChunk 288 0x80000000074349838d2e3797800000004574aec5f488197c800000006962283257ade24d <|
  consChunk 288 0x800000000c706c7f72432f2580000000139cfa870f8315e5800000002683f2bde2751581 <|
  consChunk 288 0x80000000044e797a68ca291e80000000088a0c5ce6c8552880000000041d576d07968f92 <|
  consChunk 288 0x80000000035c6e69dfa6f1e580000000001951263efbfee68000000005b1401d28a68d82 <|
  consChunk 288 0x80000000021b19eeac9be8c88000000001ef6490f172715c8000000000a492dc21ef9ea7 <|
  consChunk 288 0x800000000016d194aacbb5bd80000000033a309ca62cea1a80000000003298455d677700 <|
  consChunk 288 0x8000000000000004cf7f09658000000000089241d525d020800000000105e9ea093b796c <|
  0x800000000009a48b19ad7a65800000000009a257a07d672a800000000000000010989f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7471` pass. -/
theorem node7471_first : firstCheck 7471 node7471 = true := by
  cega

/-- The fields `13` to `24` of the node `7471` pass. -/
theorem node7471_second : fieldsCheck 13 12 7471 node7471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
