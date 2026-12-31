# Notices

The files `index.mjs` and `index.cjs` of this package hold a WebAssembly module and the JavaScript
that calls it. Their code comes from two sources.

## fvdep

The programs and their proofs, the WebAssembly runtime, the JavaScript and the types are parts of
[fvdep](https://github.com/veriformatics/fvdep). Their licence is Apache-2.0 with the LLVM exceptions.
The file `LICENSE` holds its text.

## Lean

The module also holds code that is compiled from the library of
[Lean](https://github.com/leanprover/lean4) 4.37.1 (its parts `Init` and `Std`) and from Lean's header
file `lean.h`. fvdep changed none of these sources. Lean's compiler and clang turned them into
WebAssembly. Their licence is Apache-2.0. The LLVM exceptions of fvdep's licence do not cover them.

These are the copyright lines of the sources of `Init`, `Std` and `lean.h`. A module holds code from some
of these files.

```text
Copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation. All rights reserved.
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Copyright (c) 2014 Mario Carneiro. All rights reserved.
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Copyright (c) 2021 Eric Rodriguez. All rights reserved.
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Copyright (c) 2021 Gabriel Ebner. All rights reserved.
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Copyright (c) 2022 Henrik Böving. All rights reserved.
Copyright (c) 2022 Lars König. All rights reserved.
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Copyright (c) 2023 F. G. Dorais. No rights reserved.
Copyright (c) 2023 François G. Dorais. All rights reserved.
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Copyright (c) 2023 Lean FRO. All rights reserved.
Copyright (c) 2023 Mario Carneiro. All rights reserved.
Copyright (c) 2023 Miyahara Kō. All rights reserved.
Copyright (c) 2023 Siddharth Bhat. All rights reserved.
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Copyright (c) 2024 François G. Dorais. All rights reserved.
Copyright (c) 2024 Kim Morrison. All rights reserved.
Copyright (c) 2024 Lean FRO All rights reserved.
Copyright (c) 2024 Lean FRO, LLC. All Rights Reserved.
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Copyright (c) 2024 Lean FRO. All rights reserved.
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Copyright (c) 2025 Lean FRO, LLC All rights reserved.
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Copyright (c) 2025 Lean FRO. All rights reserved.
Copyright (c) 2025 Quang Dao. All rights reserved.
Copyright (c) 2025 Robin Arnez, LLC. All rights reserved.
Copyright (c) 2025 Robin Arnez. All Rights Reserved.
Copyright (c) 2025 Robin Arnez. All rights reserved.
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Copyright (c) 2026 George Rennie. All rights reserved.
Copyright (c) 2026 Lean FRO LLC or its affiliates. All Rights Reserved.
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Copyright (c) 2026 Lean FRO, LLC. All Rights Reserved.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Copyright (c) 2026 Lean FRO. All rights reserved.
Copyright (c) 2026 University of Cambridge. All rights reserved.
Copyright (c) Leonardo de Moura. All rights reserved.
Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
```

The text of Lean's licence:

```text
Apache License 2.0 (Apache)
Apache License
Version 2.0, January 2004
http://www.apache.org/licenses/

TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

1. Definitions.

"License" shall mean the terms and conditions for use, reproduction, and distribution as defined by Sections 1 through 9 of this document.

"Licensor" shall mean the copyright owner or entity authorized by the copyright owner that is granting the License.

"Legal Entity" shall mean the union of the acting entity and all other entities that control, are controlled by, or are under common control with that entity. For the purposes of this definition, "control" means (i) the power, direct or indirect, to cause the direction or management of such entity, whether by contract or otherwise, or (ii) ownership of fifty percent (50%) or more of the outstanding shares, or (iii) beneficial ownership of such entity.

"You" (or "Your") shall mean an individual or Legal Entity exercising permissions granted by this License.

"Source" form shall mean the preferred form for making modifications, including but not limited to software source code, documentation source, and configuration files.

"Object" form shall mean any form resulting from mechanical transformation or translation of a Source form, including but not limited to compiled object code, generated documentation, and conversions to other media types.

"Work" shall mean the work of authorship, whether in Source or Object form, made available under the License, as indicated by a copyright notice that is included in or attached to the work (an example is provided in the Appendix below).

"Derivative Works" shall mean any work, whether in Source or Object form, that is based on (or derived from) the Work and for which the editorial revisions, annotations, elaborations, or other modifications represent, as a whole, an original work of authorship. For the purposes of this License, Derivative Works shall not include works that remain separable from, or merely link (or bind by name) to the interfaces of, the Work and Derivative Works thereof.

"Contribution" shall mean any work of authorship, including the original version of the Work and any modifications or additions to that Work or Derivative Works thereof, that is intentionally submitted to Licensor for inclusion in the Work by the copyright owner or by an individual or Legal Entity authorized to submit on behalf of the copyright owner. For the purposes of this definition, "submitted" means any form of electronic, verbal, or written communication sent to the Licensor or its representatives, including but not limited to communication on electronic mailing lists, source code control systems, and issue tracking systems that are managed by, or on behalf of, the Licensor for the purpose of discussing and improving the Work, but excluding communication that is conspicuously marked or otherwise designated in writing by the copyright owner as "Not a Contribution."

"Contributor" shall mean Licensor and any individual or Legal Entity on behalf of whom a Contribution has been received by Licensor and subsequently incorporated within the Work.

2. Grant of Copyright License.

Subject to the terms and conditions of this License, each Contributor hereby grants to You a perpetual, worldwide, non-exclusive, no-charge, royalty-free, irrevocable copyright license to reproduce, prepare Derivative Works of, publicly display, publicly perform, sublicense, and distribute the Work and such Derivative Works in Source or Object form.

3. Grant of Patent License.

Subject to the terms and conditions of this License, each Contributor hereby grants to You a perpetual, worldwide, non-exclusive, no-charge, royalty-free, irrevocable (except as stated in this section) patent license to make, have made, use, offer to sell, sell, import, and otherwise transfer the Work, where such license applies only to those patent claims licensable by such Contributor that are necessarily infringed by their Contribution(s) alone or by combination of their Contribution(s) with the Work to which such Contribution(s) was submitted. If You institute patent litigation against any entity (including a cross-claim or counterclaim in a lawsuit) alleging that the Work or a Contribution incorporated within the Work constitutes direct or contributory patent infringement, then any patent licenses granted to You under this License for that Work shall terminate as of the date such litigation is filed.

4. Redistribution.

You may reproduce and distribute copies of the Work or Derivative Works thereof in any medium, with or without modifications, and in Source or Object form, provided that You meet the following conditions:

1. You must give any other recipients of the Work or Derivative Works a copy of this License; and

2. You must cause any modified files to carry prominent notices stating that You changed the files; and

3. You must retain, in the Source form of any Derivative Works that You distribute, all copyright, patent, trademark, and attribution notices from the Source form of the Work, excluding those notices that do not pertain to any part of the Derivative Works; and

4. If the Work includes a "NOTICE" text file as part of its distribution, then any Derivative Works that You distribute must include a readable copy of the attribution notices contained within such NOTICE file, excluding those notices that do not pertain to any part of the Derivative Works, in at least one of the following places: within a NOTICE text file distributed as part of the Derivative Works; within the Source form or documentation, if provided along with the Derivative Works; or, within a display generated by the Derivative Works, if and wherever such third-party notices normally appear. The contents of the NOTICE file are for informational purposes only and do not modify the License. You may add Your own attribution notices within Derivative Works that You distribute, alongside or as an addendum to the NOTICE text from the Work, provided that such additional attribution notices cannot be construed as modifying the License.

You may add Your own copyright statement to Your modifications and may provide additional or different license terms and conditions for use, reproduction, or distribution of Your modifications, or for any such Derivative Works as a whole, provided Your use, reproduction, and distribution of the Work otherwise complies with the conditions stated in this License.

5. Submission of Contributions.

Unless You explicitly state otherwise, any Contribution intentionally submitted for inclusion in the Work by You to the Licensor shall be under the terms and conditions of this License, without any additional terms or conditions. Notwithstanding the above, nothing herein shall supersede or modify the terms of any separate license agreement you may have executed with Licensor regarding such Contributions.

6. Trademarks.

This License does not grant permission to use the trade names, trademarks, service marks, or product names of the Licensor, except as required for reasonable and customary use in describing the origin of the Work and reproducing the content of the NOTICE file.

7. Disclaimer of Warranty.

Unless required by applicable law or agreed to in writing, Licensor provides the Work (and each Contributor provides its Contributions) on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied, including, without limitation, any warranties or conditions of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A PARTICULAR PURPOSE. You are solely responsible for determining the appropriateness of using or redistributing the Work and assume any risks associated with Your exercise of permissions under this License.

8. Limitation of Liability.

In no event and under no legal theory, whether in tort (including negligence), contract, or otherwise, unless required by applicable law (such as deliberate and grossly negligent acts) or agreed to in writing, shall any Contributor be liable to You for damages, including any direct, indirect, special, incidental, or consequential damages of any character arising as a result of this License or out of the use or inability to use the Work (including but not limited to damages for loss of goodwill, work stoppage, computer failure or malfunction, or any and all other commercial damages or losses), even if such Contributor has been advised of the possibility of such damages.

9. Accepting Warranty or Additional Liability.

While redistributing the Work or Derivative Works thereof, You may choose to offer, and charge a fee for, acceptance of support, warranty, indemnity, or other liability obligations and/or rights consistent with this License. However, in accepting such obligations, You may act only on Your own behalf and on Your sole responsibility, not on behalf of any other Contributor, and only if You agree to indemnify, defend, and hold each Contributor harmless for any liability incurred by, or claims asserted against, such Contributor by reason of your accepting any such warranty or additional liability.
```
