/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0035
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `376` to `383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `376` to `383`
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

* `node0376` to `node0383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0376_first`, `_second` to `node0383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0376 : ℕ :=
  consChunk 288 0x8000000000000003bf2047c3800000000000000064b3701f800000000000000328acf219 <|
  consChunk 288 0x7ffffffffffffffd9f4155847ffffffffffffffeb3d08f787ffffffffffffffba14c4950 <|
  consChunk 288 0x8000000000000000fba538cc7fffffffffffffff50527e178000000000000003570dbd6d <|
  consChunk 288 0x80000000000000019838cd8e7ffffffffffffffcf2087b1c80000000000000023e87cfa9 <|
  consChunk 288 0x8000000000000001ba08f87c8000000000000002d74c859d80000000000000016e1d0686 <|
  consChunk 288 0x8000000000000002f87b6ee67ffffffffffffffee9233f8d7fffffffffffffffb1a3d789 <|
  consChunk 288 0x7ffffffffffffffdf393b8397fffffffffffffff09ad3f547ffffffffffffffdbfd5a57c <|
  consChunk 288 0x7fffffffffffffff33f1397d8000000000000000edb745ee7ffffffffffffffe747a505a <|
  consChunk 288 0x800000000147f73722e05cf18000000004705ff84ced04c17ffffffffffffffd7c791338 <|
  consChunk 288 0x800000000048c735feac14588000000000d22e4851a62a8280000000003760e8ad89b7ef <|
  consChunk 288 0x8000000000084e408fc6e07c800000000052853f1b7ad1cf80000000000fc5f1465c648e <|
  consChunk 288 0x80000000002388ca48c544d6800000000007869197f133858000000000261d748167dca5 <|
  consChunk 288 0x80000000000fc30765a23bc0800000000015c06127d318d180000000000fe02341e373e5 <|
  consChunk 288 0x800000000004189f68e5c010800000000008b93758f01f3d800000000005bbfb8559f85f <|
  consChunk 288 0x80000000000e26311d4b1cec80000000000d7672db1db7a680000000001e1df2627b8e3c <|
  consChunk 288 0x80000000000688afa316f489800000000006f059b226346280000000000aea2d062b000b <|
  consChunk 288 0x80000000000000003642ff6e8000000000124b3aa7a0f8a7800000000003db5d4bfce813 <|
  0x800000000000793be708e13080000000000078a2b43b11d58000000000000000033592c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `376` pass. -/
theorem node0376_first : firstCheck 376 node0376 = true := by
  cega

/-- The fields `13` to `24` of the node `376` pass. -/
theorem node0376_second : fieldsCheck 13 12 376 node0376 = true := by
  cega

/-- The stored value of the node `377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0377 : ℕ :=
  consChunk 288 0x8000000000000003f69ffb757fffffffffffffffd79e456680000000000000043d19c55e <|
  consChunk 288 0x7ffffffffffffffd7fd329617ffffffffffffffe7ce5a4f87ffffffffffffffb331a4a8f <|
  consChunk 288 0x8000000000000001165b38e87fffffffffffffff3cdddc95800000000000000394f94cf8 <|
  consChunk 288 0x8000000000000001b2b92df77ffffffffffffffcc9d2d9bb80000000000000025bf362ae <|
  consChunk 288 0x8000000000000001cc2c46588000000000000002e7510ed380000000000000017895bb0b <|
  consChunk 288 0x8000000000000003202d73ff7ffffffffffffffee8213b007fffffffffffffffd00e1beb <|
  consChunk 288 0x7ffffffffffffffdff1813657ffffffffffffffeff793b377ffffffffffffffdaca0a621 <|
  consChunk 288 0x7fffffffffffffff2e10072b800000000000000114aa93a57ffffffffffffffe71078602 <|
  consChunk 288 0x800000000144cb747e1417c9800000000470e8c7ac04a72e7ffffffffffffffd5bc2092f <|
  consChunk 288 0x800000000046ced49f10f38e8000000000d2d1787b2c850480000000003936a2e473848f <|
  consChunk 288 0x8000000000084838917258c58000000000534486372c7857800000000010cd8781acc27f <|
  consChunk 288 0x8000000000243505b3af0edb8000000000083920d3cc74a080000000002496a8d98c9fea <|
  consChunk 288 0x80000000000f9daaeaf4a6fb800000000014b6c9fd1409b180000000000fcc5978d76f3a <|
  consChunk 288 0x8000000000042717b026a3b8800000000008cb83d2b625af8000000000060e71d5c505e6 <|
  consChunk 288 0x80000000000da11192902e2d80000000000d7a7ae2ed4c5480000000001eb42c1af8025a <|
  consChunk 288 0x800000000007218c14003451800000000006d680fd78670780000000000a55a3609326d1 <|
  consChunk 288 0x800000000000000036d6a8e480000000001293337de80ab480000000000417d584751cf8 <|
  0x80000000000079729e8d263c80000000000078d53b96efd3800000000000000003363a1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `377` pass. -/
theorem node0377_first : firstCheck 377 node0377 = true := by
  cega

/-- The fields `13` to `24` of the node `377` pass. -/
theorem node0377_second : fieldsCheck 13 12 377 node0377 = true := by
  cega

/-- The stored value of the node `378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0378 : ℕ :=
  consChunk 288 0x80000000000000042f941ab77fffffffffffffff499facf780000000000000055505101d <|
  consChunk 288 0x7ffffffffffffffd5cf0758f7ffffffffffffffe4846e8407ffffffffffffffac4ad728e <|
  consChunk 288 0x80000000000000012fff9caf7fffffffffffffff291ef4298000000000000003d4a0795a <|
  consChunk 288 0x8000000000000001ccc642c47ffffffffffffffca13d7b4180000000000000027b59a0f7 <|
  consChunk 288 0x8000000000000001e0ad92088000000000000002f6ed5308800000000000000180f1a735 <|
  consChunk 288 0x8000000000000003486975ce7ffffffffffffffee658fc2d7fffffffffffffffeff50ccc <|
  consChunk 288 0x7ffffffffffffffe0c8fbbfb7ffffffffffffffef67ea9dc7ffffffffffffffd99fe5ef3 <|
  consChunk 288 0x7fffffffffffffff27b3d5de80000000000000013d1de6277ffffffffffffffe6c5fd4cc <|
  consChunk 288 0x8000000001419f5f1e09c5e38000000004716aca0a8aec607ffffffffffffffd3b69853c <|
  consChunk 288 0x800000000044d91fa13cba008000000000d36adee3f2807880000000003b16532e2e144c <|
  consChunk 288 0x800000000008405ebc54ed99800000000053f5aad42454ae800000000011e0f6e7887069 <|
  consChunk 288 0x800000000024d6e9b67ca4f2800000000008fac639f7e89c80000000002310b3c200ca0e <|
  consChunk 288 0x80000000000f78786ee9f431800000000013ad9c544043b080000000000fb264a39c9647 <|
  consChunk 288 0x8000000000043601995e5b61800000000008e3773cabb0d28000000000066cca6db9b0cd <|
  consChunk 288 0x80000000000d15bda7efa21180000000000d7dcbf848c5f480000000001f3bf2cd45e134 <|
  consChunk 288 0x800000000007c16f7313504a800000000006c2888e2ae17c800000000009c7e6d518bf41 <|
  consChunk 288 0x8000000000000000376df32f800000000012cefcb181c8d080000000000454ffa0639bba <|
  0x80000000000079a9019ff81f80000000000079076585f0e080000000000000000336d560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `378` pass. -/
theorem node0378_first : firstCheck 378 node0378 = true := by
  cega

/-- The fields `13` to `24` of the node `378` pass. -/
theorem node0378_second : fieldsCheck 13 12 378 node0378 = true := by
  cega

/-- The stored value of the node `379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0379 : ℕ :=
  consChunk 288 0x80000000000000046a4321027ffffffffffffffebb02ce8a8000000000000006702d823e <|
  consChunk 288 0x7ffffffffffffffd36c1d1367ffffffffffffffe15d0e6967ffffffffffffffa55d546c7 <|
  consChunk 288 0x8000000000000001485d74f17fffffffffffffff1529be23800000000000000415cf6b52 <|
  consChunk 288 0x8000000000000001e65b32c07ffffffffffffffc7847898880000000000000029cd66ceb <|
  consChunk 288 0x8000000000000001f77fa6478000000000000003061c137d8000000000000001872bac36 <|
  consChunk 288 0x8000000000000003710918c87ffffffffffffffee3e11b2a8000000000000000114e4b49 <|
  consChunk 288 0x7ffffffffffffffe1c05336b7ffffffffffffffeeee718737ffffffffffffffd87ef560b <|
  consChunk 288 0x7fffffffffffffff20ec93588000000000000001670368de7ffffffffffffffe6677b5da <|
  consChunk 288 0x80000000013e75a54645ea80800000000471eb0fc8d238c77ffffffffffffffd1b8d44e4 <|
  consChunk 288 0x800000000042e54d8da9abc98000000000d3f8078352725880000000003cfe486a122eda <|
  consChunk 288 0x80000000000836d67ef818fd80000000005499a4a9443566800000000013008e18dcb31e <|
  consChunk 288 0x8000000000256d7058e13fed800000000009cad2c86510a88000000000218d092db3d4c7 <|
  consChunk 288 0x80000000000f5375a2759850800000000012a56ccb69a17d80000000000f922b615d26a5 <|
  consChunk 288 0x8000000000044538c5553b8880000000000900c0d6a22c61800000000006d6ea759e5d3a <|
  consChunk 288 0x80000000000c855df63f302780000000000d8061be32684580000000001fb4e94e0d0a5a <|
  consChunk 288 0x80000000000867644bf5592a800000000006b48a76bb329b800000000009418c4b56e81e <|
  consChunk 288 0x80000000000000003808f1a9800000000012fe199bb99b93800000000004924cfca2a0a0 <|
  0x80000000000079df73c101c68000000000007939957c91cb800000000000000003376473

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `379` pass. -/
theorem node0379_first : firstCheck 379 node0379 = true := by
  cega

/-- The fields `13` to `24` of the node `379` pass. -/
theorem node0379_second : fieldsCheck 13 12 379 node0379 = true := by
  cega

/-- The stored value of the node `380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0380 : ℕ :=
  consChunk 288 0x8000000000000004a72b74e17ffffffffffffffe2c4dd52f80000000000000078e1956ce <|
  consChunk 288 0x7ffffffffffffffd0d967afa7ffffffffffffffde535b4b17ffffffffffffff9e6316f52 <|
  consChunk 288 0x80000000000000015f231e177fffffffffffffff011d8ce3800000000000000458319332 <|
  consChunk 288 0x8000000000000001ff7ea17d7ffffffffffffffc4eddcf0c8000000000000002c09d41d5 <|
  consChunk 288 0x800000000000000210863aa4800000000000000314d5a98180000000000000018b4efb72 <|
  consChunk 288 0x800000000000000399dc86187ffffffffffffffee0da81238000000000000000340b1701 <|
  consChunk 288 0x7ffffffffffffffe2d8485907ffffffffffffffee8e517bf7ffffffffffffffd7670ee8a <|
  consChunk 288 0x7fffffffffffffff19c5f2e38000000000000001924ebf2a7ffffffffffffffe5f3dbc70 <|
  consChunk 288 0x80000000013b50a7bf786d6c8000000004726e3fc9b825487ffffffffffffffcfc491c57 <|
  consChunk 288 0x800000000040f2b862fe45428000000000d476a02ce5b58580000000003eecc7a640da22 <|
  consChunk 288 0x8000000000082bc0d59eb96f8000000000553161d85a05e98000000000142ca4a132a681 <|
  consChunk 288 0x800000000025f7a0456b8ecd80000000000aa882987e288d8000000000200d01d03e1990 <|
  consChunk 288 0x80000000000f2ea83d07a6238000000000119edbbd051a8780000000000f6ba020718a11 <|
  consChunk 288 0x800000000004549b962a8deb800000000009230c32da065f8000000000074cb199c4a537 <|
  consChunk 288 0x80000000000bf11e152b076d80000000000d823847edb3358000000000201ebfeeb645e6 <|
  consChunk 288 0x8000000000091269157fe9c1800000000006ac90daec3631800000000008c31a74dc2d40 <|
  consChunk 288 0x800000000000000038a7b8078000000000132023683b77a3800000000004cf33cb2fa8b1 <|
  0x8000000000007a164ba23796800000000000796c22218e5180000000000000000337e735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `380` pass. -/
theorem node0380_first : firstCheck 380 node0380 = true := by
  cega

/-- The fields `13` to `24` of the node `380` pass. -/
theorem node0380_second : fieldsCheck 13 12 380 node0380 = true := by
  cega

/-- The stored value of the node `381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0381 : ℕ :=
  consChunk 288 0x8000000000000004e6e94a247ffffffffffffffd9e2652858000000000000008ae30c108 <|
  consChunk 288 0x7ffffffffffffffce1d2b0a07ffffffffffffffdb61099307ffffffffffffff975480a70 <|
  consChunk 288 0x800000000000000173ef79387ffffffffffffffeed1fe1de80000000000000049b608171 <|
  consChunk 288 0x8000000000000002183d72e27ffffffffffffffc24e355688000000000000002e6ee12d1 <|
  consChunk 288 0x80000000000000022b9c35de80000000000000032311522380000000000000018d6ff89b <|
  consChunk 288 0x8000000000000003c2ae55de7ffffffffffffffedd6bf5b080000000000000005819d32e <|
  consChunk 288 0x7ffffffffffffffe411a315b7ffffffffffffffee4afc7117ffffffffffffffd657ef3ae <|
  consChunk 288 0x7fffffffffffffff1249e76d8000000000000001bef3c29e7ffffffffffffffe569e1fc6 <|
  consChunk 288 0x80000000013831f859920f43800000000472f791775658a07ffffffffffffffcddb7ebc9 <|
  consChunk 288 0x80000000003f011414d411f18000000000d4e4f784caa558800000000040e06785dab6e5 <|
  consChunk 288 0x8000000000081f35e7cba74f800000000055bd8384eacb6f8000000000156574823aefe9 <|
  consChunk 288 0x80000000002674ab4304194480000000000b930e81f5adb280000000001e91b91c5980c2 <|
  consChunk 288 0x80000000000f0a163151aa308000000000109aa5215083be80000000000f3eca985a3cd8 <|
  consChunk 288 0x800000000004640715c4c0d78000000000094a0258d789f4800000000007cdf2715f697f <|
  consChunk 288 0x80000000000b5a2399588fae80000000000d834bf6205d698000000000207926f5bc5d18 <|
  consChunk 288 0x800000000009c1751c681a61800000000006aa967efd22a58000000000084d06c8020c83 <|
  consChunk 288 0x8000000000000000394a5a5180000000001334cdbe44c5768000000000050b31c8edcf48 <|
  0x8000000000007a4dc3d1a4d3800000000000799f45f7a7c1800000000000000003385d84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `381` pass. -/
theorem node0381_first : firstCheck 381 node0381 = true := by
  cega

/-- The fields `13` to `24` of the node `381` pass. -/
theorem node0381_second : fieldsCheck 13 12 381 node0381 = true := by
  cega

/-- The stored value of the node `382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0382 : ℕ :=
  consChunk 288 0x80000000000000052a15f5f97ffffffffffffffd112ebef58000000000000009cfdef00b <|
  consChunk 288 0x7ffffffffffffffcb3d97d8b7ffffffffffffffd87feb9707ffffffffffffff902a1a510 <|
  consChunk 288 0x8000000000000001866297f57ffffffffffffffed955ed488000000000000004def69717 <|
  consChunk 288 0x800000000000000230a427227ffffffffffffffbfa3c4cac800000000000000310073bf3 <|
  consChunk 288 0x8000000000000002489b9a5e800000000000000330c6bfb980000000000000018da3330a <|
  consChunk 288 0x8000000000000003eb488a2f7ffffffffffffffed9bc8b1980000000000000007d68037d <|
  consChunk 288 0x7ffffffffffffffe56d1b9647ffffffffffffffee27d389c7ffffffffffffffd55157843 <|
  consChunk 288 0x7fffffffffffffff0a83b79b8000000000000001ece4dd937ffffffffffffffe4c872246 <|
  consChunk 288 0x8000000001351a086ac0448e800000000473881919571ff47ffffffffffffffcbff4e658 <|
  consChunk 288 0x80000000003d108f7bda12ed8000000000d54258bebe9641800000000042d85bbc3997dc <|
  consChunk 288 0x8000000000081140e9b052048000000000563e2d11cde7f0800000000016aaf83e6a8cff <|
  consChunk 288 0x800000000026e4053eb9592b80000000000c89be5172fee780000000001d1bfab7da1bf9 <|
  consChunk 288 0x80000000000ee5c5ccfee20680000000000f99a8f4f65ef380000000000f0bcd8a20b9fb <|
  consChunk 288 0x800000000004735364ae608e800000000009754a5f4260958000000000085a69f9af5a57 <|
  consChunk 288 0x80000000000ac188afe8e60080000000000d8399558c0913800000000020c3c4e815650d <|
  consChunk 288 0x80000000000a737d5aa388c8800000000006ae883292375f800000000007dfb43b4464e4 <|
  consChunk 288 0x800000000000000039f0ece28000000000133bea03378b8680000000000545cebe6eb620 <|
  0x8000000000007a85e9db637c80000000000079d30e7f976c80000000000000000338c742

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `382` pass. -/
theorem node0382_first : firstCheck 382 node0382 = true := by
  cega

/-- The fields `13` to `24` of the node `382` pass. -/
theorem node0382_second : fieldsCheck 13 12 382 node0382 = true := by
  cega

/-- The stored value of the node `383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0383 : ℕ :=
  consChunk 288 0x80000000000000057127c3f17ffffffffffffffc85e48be0800000000000000af2b2865d <|
  consChunk 288 0x7ffffffffffffffc83f6c9d87ffffffffffffffd5ab775067ffffffffffffff88de4cdef <|
  consChunk 288 0x8000000000000001962e44b57ffffffffffffffec5de1de1800000000000000522a186da <|
  consChunk 288 0x800000000000000248b83e337ffffffffffffffbced8e1ac80000000000000033c178bfa <|
  consChunk 288 0x80000000000000026765671b80000000000000033def997a80000000000000018bf469b2 <|
  consChunk 288 0x800000000000000413798c277ffffffffffffffed5ee1cb28000000000000000a3e4548f <|
  consChunk 288 0x7ffffffffffffffe6eb4280f7ffffffffffffffee27cdf5e7ffffffffffffffd4532a179 <|
  consChunk 288 0x7fffffffffffffff0282fcc880000000000000021c115ccc7ffffffffffffffe40ed63c3 <|
  consChunk 288 0x8000000001320818876eace98000000004741e8dcdd187397ffffffffffffffca31ce027 <|
  consChunk 288 0x80000000003b21d9373e09d78000000000d58f30009bc861800000000044d49f3865fc4a <|
  consChunk 288 0x80000000000801df22f48133800000000056b2f0db131458800000000017fcd5b5991a02 <|
  consChunk 288 0x800000000027456e9e04e05080000000000d8bf6c0d4bf6d80000000001bac42a0b9a1f8 <|
  consChunk 288 0x80000000000ec1bdbc637de680000000000e9cea74435bdb80000000000ed2e77935abfd <|
  consChunk 288 0x8000000000048251a59d0272800000000009a489935a8b87800000000008f1b87d83dc07 <|
  consChunk 288 0x80000000000a285b06ddf36480000000000d831d0767a897800000000020fe330dceb408 <|
  consChunk 288 0x80000000000b277851d5c2a4800000000006b846ac58c4c48000000000077b73c726b569 <|
  consChunk 288 0x80000000000000003a9b846880000000001335688bcd6de08000000000057e9e6c402c0e <|
  0x8000000000007abe9fdad66a8000000000007a075dc945e180000000000000000339244e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `383` pass. -/
theorem node0383_first : firstCheck 383 node0383 = true := by
  cega

/-- The fields `13` to `24` of the node `383` pass. -/
theorem node0383_second : fieldsCheck 13 12 383 node0383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
