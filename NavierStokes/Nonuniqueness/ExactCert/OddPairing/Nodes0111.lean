/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0099
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `888` to `895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `888` to `895`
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

* `node0888` to `node0895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0888_first`, `_second` to `node0895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0888 : ℕ :=
  consChunk 288 0x8000000000007d9f7f8eb57980000000000188eae0f9de057ffffffffffe1625d3b37f2a <|
  consChunk 288 0x8000000000005448d43aca687fffffffffffa21f70edcfdc7fffffffffff951dda6b11be <|
  consChunk 288 0x7fffffffffffbb0043a9828b8000000000001c3cd624a5967fffffffffffe21355384c7c <|
  consChunk 288 0x8000000000001b86951caee27fffffffffffdbfd78ebe29c8000000000000ab107969cc2 <|
  consChunk 288 0x7ffffffffffff80bd00286837fffffffffffefc5bbc158d38000000000000a0007b95aaa <|
  consChunk 288 0x7ffffffffffff3406566353e8000000000001ad24f20bb077ffffffffffffb6009534438 <|
  consChunk 288 0x7ffffffffffffe84480c5c847ffffffffffffb061f6806497ffffffffffff691539f69dd <|
  consChunk 288 0x7ffffffffffffe26e98a945080000000000005476e52bd227fffffffffffeb3235b1e6b2 <|
  consChunk 288 0x800000000229074444630c4b8000000002fb725359c703a0800000000000075305bd0d08 <|
  consChunk 288 0x80000000000a092ba26c5dd9800000000034b429ecd0892c8000000000c6145c86f5deda <|
  consChunk 288 0x800000000033f504c27e2ff2800000000040ecbd4afcfae08000000000288ca5ca00cd18 <|
  consChunk 288 0x8000000000222d88822a65ca80000000005551c0487f04ae80000000006a62b05eadd4e3 <|
  consChunk 288 0x8000000000012457625d3fda80000000000ac99fd1c1f5e780000000000e8be9ce5ffeb8 <|
  consChunk 288 0x80000000000db4bdae4d5504800000000002f9bbfa73829f80000000000898ba399c85f9 <|
  consChunk 288 0x80000000001babf3afd3b4148000000000061fb3b810f1c6800000000009d1e1bcd29488 <|
  consChunk 288 0x800000000006ca54222b877d80000000001277c04df970ab800000000000976205db9629 <|
  consChunk 288 0x8000000000002fb0e0a245278000000000073c3e3deca09d80000000000fcbdd62cca5d2 <|
  0x800000000000c9e85d832d0e80000000000439ade2e57916800000000000000695112638

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `888` pass. -/
theorem node0888_first : firstCheck 888 node0888 = true := by
  cega

/-- The fields `13` to `24` of the node `888` pass. -/
theorem node0888_second : fieldsCheck 13 12 888 node0888 = true := by
  cega

/-- The stored value of the node `889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0889 : ℕ :=
  consChunk 288 0x80000000000080a65d16a3cf800000000001955e4f07e7197ffffffffffe09750297cefc <|
  consChunk 288 0x80000000000055f6e4be6a4f7fffffffffff9eff72c037057fffffffffff91f64b0ff319 <|
  consChunk 288 0x7fffffffffffb996383337578000000000001ce8c27951fd7fffffffffffe05f57abadf7 <|
  consChunk 288 0x8000000000001bfba0d59cbf7fffffffffffdaa8892026fa8000000000000b3de84ee5d2 <|
  consChunk 288 0x7ffffffffffff71f01fb555a7fffffffffffef55844ca14a80000000000009d3324ac025 <|
  consChunk 288 0x7ffffffffffff37ac89b29c08000000000001b603be358c17ffffffffffffb085505481c <|
  consChunk 288 0x7ffffffffffffedcda02bbae7ffffffffffffb1ecb7560837ffffffffffff63d306b5409 <|
  consChunk 288 0x7ffffffffffffe65c005c38a80000000000005125f157d5a7fffffffffffea8027bdbdda <|
  consChunk 288 0x80000000021e85f74c2639228000000002eb222fee81377c800000000000079b6476d2b1 <|
  consChunk 288 0x8000000000098981950f940b8000000000353cb717e7b3a78000000000c3e7cc22497535 <|
  consChunk 288 0x800000000033e522de8b7fe980000000003da3f9d043ec3f800000000025d47bca038137 <|
  consChunk 288 0x800000000023b7473c0c07578000000000555f2807f5b0f480000000006846795755d0a9 <|
  consChunk 288 0x800000000001209797e3026a80000000000bc81f4a73023a80000000000df53ee3cd4199 <|
  consChunk 288 0x80000000000d3e959767d7d980000000000341b2c2f4de5c800000000007a554012e49ef <|
  consChunk 288 0x80000000001b4f071d746011800000000005f71ce9b4ce6c800000000008e8140d9d694a <|
  consChunk 288 0x8000000000064aeda11fb5318000000000128b6972f5bc3d800000000000aaa82e54b515 <|
  consChunk 288 0x80000000000031101606896780000000000775505621a52f80000000000fe5521b216aac <|
  0x800000000000c8ba9b2aaaa980000000000446d46256f6998000000000000006ae78cc82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `889` pass. -/
theorem node0889_first : firstCheck 889 node0889 = true := by
  cega

/-- The fields `13` to `24` of the node `889` pass. -/
theorem node0889_second : fieldsCheck 13 12 889 node0889 = true := by
  cega

/-- The stored value of the node `890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0890 : ℕ :=
  consChunk 288 0x80000000000083b4906ba96a800000000001a21d10ce476c7ffffffffffdfc93e1169da0 <|
  consChunk 288 0x80000000000057a9fee040347fffffffffff9bd0044cf2647fffffffffff8ebac4a30f7a <|
  consChunk 288 0x7fffffffffffb82c22b03f598000000000001d977cb0a1e87fffffffffffde9cba81884b <|
  consChunk 288 0x8000000000001c6cfa7a153d7fffffffffffd95034383d128000000000000bd4b383fb64 <|
  consChunk 288 0x7ffffffffffff629503ff4ba7fffffffffffeee469ddf20680000000000009a8efa21379 <|
  consChunk 288 0x7ffffffffffff3bb36ed81448000000000001bec28f017457ffffffffffffab1b534002e <|
  consChunk 288 0x7fffffffffffff36ea6b795c7ffffffffffffb410d9a0bb87ffffffffffff5e8696406d0 <|
  consChunk 288 0x7ffffffffffffea2ae24857a80000000000004d627d8297e7fffffffffffe9d0631a353a <|
  consChunk 288 0x8000000002141ee0c8a858428000000002db0c7915cbd29780000000000007deaff81732 <|
  consChunk 288 0x8000000000091adedc1385fb800000000035bd3e293792d58000000000c1b2ed873ac8e3 <|
  consChunk 288 0x800000000033d7324e58d53180000000003a70af1dc56db28000000000233bcaf8874dae <|
  consChunk 288 0x80000000002541e3c6b4001d800000000055552f6736eaaa8000000000662136fbb6ae3f <|
  consChunk 288 0x8000000000011c7c5e85916480000000000cccfdccbfb71180000000000d5d10ce84b550 <|
  consChunk 288 0x80000000000cc4d00ede66898000000000038992750dcbbd800000000006c718592fc6b0 <|
  consChunk 288 0x80000000001addf42bc6e7d4800000000005cf1dedf195d18000000000080ae6bf58cdcc <|
  consChunk 288 0x800000000005cbe994edbe0180000000001296216623ee02800000000000c7b3809943be <|
  consChunk 288 0x80000000000032762d81414e800000000007a71101cbc1ab80000000000ffead2372a66d <|
  0x800000000000c78c00d38b7e80000000000453e5c43d1fca8000000000000006c7d05122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `890` pass. -/
theorem node0890_first : firstCheck 890 node0890 = true := by
  cega

/-- The fields `13` to `24` of the node `890` pass. -/
theorem node0890_second : fieldsCheck 13 12 890 node0890 = true := by
  cega

/-- The stored value of the node `891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0891 : ℕ :=
  consChunk 288 0x80000000000086c9b77eb086800000000001af23ef46be447ffffffffffdef849d36362e <|
  consChunk 288 0x8000000000005961dace4aae7fffffffffff9891d4ab63c97fffffffffff8b6c26b41abd <|
  consChunk 288 0x7fffffffffffb6c22d9899f58000000000001e48dd00719f7fffffffffffdccc0c16bdc7 <|
  consChunk 288 0x8000000000001cda74fc5f027fffffffffffd7f4bef2df648000000000000c752a9c6003 <|
  consChunk 288 0x7ffffffffffff52b0ab833c37fffffffffffee728f1ce2e1800000000000098169f3d59c <|
  consChunk 288 0x7ffffffffffff401809662988000000000001c75ef770cfc7ffffffffffffa5c6905fad0 <|
  consChunk 288 0x7fffffffffffff9224781ccd7ffffffffffffb6cf9b229807ffffffffffff59323324696 <|
  consChunk 288 0x7ffffffffffffedd684235df8000000000000492edb61eb47fffffffffffe9233ff90423 <|
  consChunk 288 0x800000000209d8767a569f288000000002cb37ccd6b212a2800000000000081caa9955da <|
  consChunk 288 0x800000000008bc785d35e6f680000000003636a3da3f97818000000000bf77ebb4522b4f <|
  consChunk 288 0x800000000033cbc0e23b5ccf80000000003754179b831194800000000020c206d9a7333d <|
  consChunk 288 0x800000000026ccc1451d115e8000000000553574f7876f6a800000000063f4bef65f34c4 <|
  consChunk 288 0x800000000001180e3b8b9cbb80000000000dd6b50f0bccb980000000000cc45ecc45ab34 <|
  consChunk 288 0x80000000000c47fcd65a61a7800000000003d0c41ad3e657800000000005fe9342eeccdd <|
  consChunk 288 0x80000000001a5a04043618a4800000000005a7c0cd15510a8000000000073b38362674e6 <|
  consChunk 288 0x8000000000054e69b30ee55480000000001297a2968e07c7800000000000ede18d266c7b <|
  consChunk 288 0x80000000000033e2db12ff0d800000000007d12243a606188000000000101751099f2162 <|
  0x800000000000c65ac536cb7680000000000460dfc80e45cc8000000000000006e112fb30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `891` pass. -/
theorem node0891_first : firstCheck 891 node0891 = true := by
  cega

/-- The fields `13` to `24` of the node `891` pass. -/
theorem node0891_second : fieldsCheck 13 12 891 node0891 = true := by
  cega

/-- The stored value of the node `892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0892 : ℕ :=
  consChunk 288 0x80000000000089e5641bfb04800000000001bc6f4caed43a7ffffffffffde249b491cb70 <|
  consChunk 288 0x8000000000005b1e225a5ab67fffffffffff9545a2d8c6817fffffffffff880b6e1de972 <|
  consChunk 288 0x7fffffffffffb558891fe34b8000000000001efcb61f49467fffffffffffdaede5c0a6e4 <|
  consChunk 288 0x8000000000001d43e0ea34ed7fffffffffffd6966e7252ae8000000000000d1f04fc2043 <|
  consChunk 288 0x7ffffffffffff42484d491127fffffffffffee0019951db5800000000000095cc5c9e82e <|
  consChunk 288 0x7ffffffffffff44d743e17fd8000000000001cfd67c261857ffffffffffffa08ae23f921 <|
  consChunk 288 0x7fffffffffffffee33674cd57ffffffffffffba29cfcf1367ffffffffffff53d847d431f <|
  consChunk 288 0x7fffffffffffff15a5805c648000000000000448db808fe07fffffffffffe879154a3d07 <|
  consChunk 288 0x8000000001ffb8717543b8b78000000002bbaa430ceac21d80000000000008551c319213 <|
  consChunk 288 0x8000000000086d87fe85d237800000000036a9bbc88a389f8000000000bd38e4e2170b98 <|
  consChunk 288 0x800000000033c3622650ee4e8000000000344f2f7ca8fb2380000000001e669e07c3856a <|
  consChunk 288 0x800000000028575e04a1951580000000005501846835f36e800000000061c2d80cfddef9 <|
  consChunk 288 0x80000000000113569107376080000000000ee3ce442b373d80000000000c2c2939032827 <|
  consChunk 288 0x80000000000bc8abf5dc237580000000000416b94ebd5fa08000000000054c2d09ab8abf <|
  consChunk 288 0x800000000019c48e383dd85d80000000000581106419826f80000000000679c69994cbc0 <|
  consChunk 288 0x800000000004d3805f2e1f3d8000000000128fbbf460a8498000000000011c83e668bc01 <|
  consChunk 288 0x8000000000003555c87f3b87800000000007f3429153645b8000000000102ea37a045acb <|
  0x800000000000c520717eefbf8000000000046dc05bfead078000000000000006fa3bea49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `892` pass. -/
theorem node0892_first : firstCheck 892 node0892 = true := by
  cega

/-- The fields `13` to `24` of the node `892` pass. -/
theorem node0892_second : fieldsCheck 13 12 892 node0892 = true := by
  cega

/-- The stored value of the node `893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0893 : ℕ :=
  consChunk 288 0x8000000000008d0717c19e8a800000000001c9fb2ad268187ffffffffffdd4e5fe64a3e3 <|
  consChunk 288 0x8000000000005cde718a52747fffffffffff91ec3ee61dde7fffffffffff8499b0dfdb40 <|
  consChunk 288 0x7fffffffffffb3ef6cd2880a8000000000001fb2d447db237fffffffffffd902e9362e05 <|
  consChunk 288 0x8000000000001da90c21cede7fffffffffffd5358a21e3268000000000000dd1f383b2e2 <|
  consChunk 288 0x7ffffffffffff316153861697fffffffffffed8d31c4891e800000000000093b2439405a <|
  consChunk 288 0x7ffffffffffff49eded5b1968000000000001d826830819a7ffffffffffff9b6c10d7384 <|
  consChunk 288 0x800000000000004ac2c70cf47ffffffffffffbe1ffe07f257ffffffffffff4e7b58acb00 <|
  consChunk 288 0x7fffffffffffff4b1e67e52280000000000003f82100c9e37fffffffffffe7d23a21393c <|
  consChunk 288 0x8000000001f5c3b3d9ab6ca38000000002ac698573142e448000000000000887d0bada88 <|
  consChunk 288 0x8000000000082d4cfa305d6b800000000037173b741098268000000000baf7f7864921cd <|
  consChunk 288 0x800000000033beadd01086aa80000000003162b350f620c880000000001c28ff41ef22cb <|
  consChunk 288 0x800000000029e15446857125800000000054bacd6efaf2d980000000005f8d40030376c9 <|
  consChunk 288 0x8000000000010e5f9690c1ac80000000000ff2dfde80aaf380000000000b9572befe1839 <|
  consChunk 288 0x80000000000b476cfef8e36e8000000000045aed718dd030800000000004b02c7856bb60 <|
  consChunk 288 0x8000000000191ef40d22a6c38000000000055b185d6e9bb4800000000005c73118b1a5bd <|
  consChunk 288 0x8000000000045c2fa90aa4f68000000000127e4fc0d171ee80000000000152e2c5b82484 <|
  consChunk 288 0x80000000000036ce9504ea2e8000000000080d4ad08ac044800000000010440d935aa1e0 <|
  0x800000000000c3eb9ade215e8000000000047a8591de1c2f800000000000000713461515

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `893` pass. -/
theorem node0893_first : firstCheck 893 node0893 = true := by
  cega

/-- The fields `13` to `24` of the node `893` pass. -/
theorem node0893_second : fieldsCheck 13 12 893 node0893 = true := by
  cega

/-- The stored value of the node `894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0894 : ℕ :=
  consChunk 288 0x800000000000902e3fd27eb0800000000001d7c32fcf95257ffffffffffdc75cb421b63d <|
  consChunk 288 0x8000000000005ea256fe0d557fffffffffff8e868b67ebe97fffffffffff81181ae01ffd <|
  consChunk 288 0x7fffffffffffb28719106126800000000000206afc59b4037fffffffffffd70bbed2d792 <|
  consChunk 288 0x8000000000001e09c1b5a7367fffffffffffd3d25da9542d8000000000000e8da34c7c98 <|
  consChunk 288 0x7ffffffffffff20015cc21e67fffffffffffed1a031a0d3a800000000000091ca4b6398d <|
  consChunk 288 0x7ffffffffffff4f58b56ec858000000000001e04c457badb7ffffffffffff966dd6fc8e1 <|
  consChunk 288 0x80000000000000a77e896f7f7ffffffffffffc2b272c2b9d7ffffffffffff491dfe2b894 <|
  consChunk 288 0x7fffffffffffff7d8bbc28e580000000000003a0f27820937fffffffffffe72f06e8e012 <|
  consChunk 288 0x8000000001ebfe4a59bfdac280000000029d7ae3113e9f3f80000000000008b497460958 <|
  consChunk 288 0x800000000007fb0cedefe3c78000000000377fb5078db14a8000000000b8b749af63e1a3 <|
  consChunk 288 0x800000000033be3e5645ff3180000000002e8f236dfeb12d80000000001a089a4cca6fc3 <|
  consChunk 288 0x80000000002b6a59ef0e9d1680000000005462a1131f1d7480000000005d55acb214a961 <|
  consChunk 288 0x80000000000109344804a4b6800000000011028cc51c14bb80000000000b0140a76a22ea <|
  consChunk 288 0x80000000000ac4ce17b7bcfa8000000000049ce69d1e0f098000000000042ab9dd5e9723 <|
  consChunk 288 0x8000000000186a9d8d8028a280000000000535e4fe0a495780000000000523f8b0984b30 <|
  consChunk 288 0x800000000003e96852ccbdfe800000000012635268ed7d50800000000001903f88953d06 <|
  consChunk 288 0x800000000000384cd521788e8000000000081f2cbdbb13b080000000001056fc887f3c62 <|
  0x800000000000c2b23df720fd800000000004872d9053846380000000000000072c2c4cb0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `894` pass. -/
theorem node0894_first : firstCheck 894 node0894 = true := by
  cega

/-- The fields `13` to `24` of the node `894` pass. -/
theorem node0894_second : fieldsCheck 13 12 894 node0894 = true := by
  cega

/-- The stored value of the node `895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0895 : ℕ :=
  consChunk 288 0x800000000000935a326f1fce800000000001e5c2a85520507ffffffffffdb9b177e3917d <|
  consChunk 288 0x800000000000606953e952a57fffffffffff8b157f1c88a27fffffffffff7d87ec3a6b8a <|
  consChunk 288 0x7fffffffffffb11fd85cf3b18000000000002124eb2577877fffffffffffd5091502c6ce <|
  consChunk 288 0x8000000000001e65c9eee0107fffffffffffd26d3abe4d288000000000000f51bf31f0ff <|
  consChunk 288 0x7ffffffffffff0e2e4372f727fffffffffffeca6bbe70b208000000000000901663030e0 <|
  consChunk 288 0x7ffffffffffff551428c2f838000000000001e844c6364467ffffffffffff9193e750934 <|
  consChunk 288 0x800000000000010412efa9657ffffffffffffc7e14a95d827ffffffffffff43c2e0226af <|
  consChunk 288 0x7fffffffffffffaca5b740708000000000000343885f26fb7fffffffffffe68fd63f795a <|
  consChunk 288 0x8000000001e26b85fc735c8580000000028ee35919b222c180000000000008db416b774a <|
  consChunk 288 0x800000000007d6153c9fd7f6800000000037e39a34d646728000000000b67908743c48c6 <|
  consChunk 288 0x800000000033c2afe1be39c480000000002bd4cb7c0abf1380000000001804dd5c6e14ec <|
  consChunk 288 0x80000000002cf23eb08fbc68800000000053fa34de81115f80000000005b1dc81c1c68ba <|
  consChunk 288 0x80000000000103e04c3b6b12800000000012118539ef95f480000000000a709a490f5983 <|
  consChunk 288 0x80000000000a415ac865bdd9800000000004dc363079af1f800000000003bbe29ca1e632 <|
  consChunk 288 0x800000000017a8f81861ec398000000000051182d08ad9048000000000049080b49cc764 <|
  consChunk 288 0x8000000000037c08ccfd40e18000000000123ec9591f6e44800000000001d3d6e746907d <|
  consChunk 288 0x80000000000039d0125f68e980000000000828f1c06b8bf580000000001066e2905078d7 <|
  0x800000000000c173cc42e88180000000000493ce90b5284d800000000000000744e93baf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `895` pass. -/
theorem node0895_first : firstCheck 895 node0895 = true := by
  cega

/-- The fields `13` to `24` of the node `895` pass. -/
theorem node0895_second : fieldsCheck 13 12 895 node0895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
