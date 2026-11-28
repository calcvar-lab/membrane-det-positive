# Provenance of the Lean files

Copyright (c) 2026 O. Anza Hafsa, J.-P. Mandallena. The Lean files of this folder are licensed under
the Apache License, Version 2.0 (see `LICENSE`), the license of Mathlib.

* `MembraneDetPos/` — written for this project: statement of the main theorem (`Statement.lean`),
  the lemma `hasLipschitzBoundary_of_isLipschitzDomainN` (`Lipschitz.lean`), and the final assembly
  (`Proof.lean`, the declarations of `Det3D2D/Final.lean` of the source formalization that are used
  for ThMemb2, moved to the namespace `MembraneDetPos`), the correspondence with the numbered
  statements of the paper (`Article.lean`), and Propositions 13 and 14 along the route of the paper
  (`GammaPiArticle.lean`).
* `BenBelgacemBennequin/`, `Det3D2D/` — copied unchanged from the Lean formalization of
  arXiv:0901.3688 (O. Anza Hafsa, J.-P. Mandallena); the formalization of chapters 3 and 5
  (`Det3D2D`) is due to Jean-Philippe Mandallena. Only the modules needed for the main theorem are
  included.
* `Homogenization/`, `Homogenization.lean` — copied unchanged from the Lean formalization of
  “Homogenization of nonconvex unbounded integrals beyond convex growth” (only the modules needed).
  They are compiled with that project's options (see `lakefile.toml`).

`VENDORED_MODULES.json` lists the 355 copied modules. No file contains `sorry`, `admit`,
`native_decide` or a new axiom.
