# The 3D–2D passage under the constraint det ∇u > 0

Article, Lean 4 formalization and visual companion for the theorem: if `W : 𝕄³ˣ³ → [0,∞]` is
continuous, `p`-coercive, equal to `+∞` exactly on `{det F ≤ 0}` and bounded by `c_δ(1+|F|ᵖ)` on
`{det F ≥ δ}`, then the thin-layer energies `Γ(π)`-converge to the membrane energy with density
`𝒬W₀ = 𝒵W₀`, where `W₀(ξ) = inf_ζ W(ξ | ζ)`.

Authors: Omar Anza Hafsa, Jean-Philippe Mandallena.

**Visual paper online:** https://calcvar-lab.github.io/membrane-det-positive/visual-paper/

| Folder | Content |
| --- | --- |
| [`paper/`](paper/) | The article [`main.pdf`](paper/main.pdf), its sections ([`sections/`](paper/sections/), [`references.bib`](paper/references.bib)) and the companion document on the Lean correspondence |
| [`lean/`](lean/) | Lean 4 / Mathlib project; main theorem `MembraneDetPos.mainTheorem` ([`Statement.lean`](lean/MembraneDetPos/Statement.lean), [`Main.lean`](lean/MembraneDetPos/Main.lean)) |
| [`visual-paper/`](visual-paper/) | Visual companion: open [`visual-paper/index.html`](visual-paper/index.html) |

## Compile the article

```sh
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
pdflatex lean-correspondence && bibtex lean-correspondence && pdflatex lean-correspondence
```

## Check the Lean formalization

Requires [elan](https://github.com/leanprover/elan); the toolchain (`leanprover/lean4:v4.33.0`) and
Mathlib (`v4.33.0`) are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get        # downloads the compiled Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/CheckArticle.lean
```

The last two commands must print only the axioms `propext`, `Classical.choice` and `Quot.sound`:
for `MembraneDetPos.mainTheorem`, and for each of the 45 declarations that prove the numbered
statements of the article. Every numbered statement of the article is proved in Lean;
[`lean/REGISTRY.md`](lean/REGISTRY.md) and the companion document
[`paper/lean-correspondence.tex`](paper/lean-correspondence.tex) give the correspondence.

### Independent check with nanoda

The script [`lean/scripts/check_nanoda.sh`](lean/scripts/check_nanoda.sh) exports `MembraneDetPos.mainTheorem`,
the 45 declarations of the article and all their dependencies (Mathlib included) with
[lean4export](https://github.com/leanprover/lean4export) (tag `v4.33.0`), and checks the export with the
external type checker [nanoda](https://github.com/ammkrn/nanoda_lib), allowing only the axioms `propext`,
`Classical.choice` and `Quot.sound`:

```sh
cd lean
scripts/check_nanoda.sh <path to lean4export> <path to nanoda_bin>
```

It prints the three axioms and `Checked 77536 declarations with no errors`.

## View the visual paper

Open `visual-paper/index.html` in a browser (no server and no network access are needed). It is a
reading edition of the article in the format of the other visual papers of the authors: the text
at three depths, previews of the cross-references, interactive figures, the dependency atlas, the
hypotheses (H1)–(H3) and the Lean status of each result (from [`lean/REGISTRY.md`](lean/REGISTRY.md)).
After recompiling the article, `cd visual-paper/build && python3 -I build.py` regenerates
`visual-paper/data.js`; see [`visual-paper/README.md`](visual-paper/README.md).

## Use of AI-assisted tools

AI-assisted tools were used to correct the proof of the theorem of Ben Belgacem and Bennequin, and to
support its verification and its formalization in Lean 4. The resulting formal proof was checked by the
Lean kernel; see the paragraph *Availability of data and materials* of the article. The authors take
full responsibility for the content of the article.

## Licenses

* `paper/`: CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
* `lean/`: Apache License 2.0 ([`lean/LICENSE`](lean/LICENSE)); provenance of the files in
  [`lean/NOTICE.md`](lean/NOTICE.md).
* `visual-paper/`: CC BY 4.0 ([`visual-paper/LICENSE`](visual-paper/LICENSE)); KaTeX is
  redistributed under the MIT license.
