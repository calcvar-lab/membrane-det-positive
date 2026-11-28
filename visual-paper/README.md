# Visual Paper

An interactive reading of “The 3D–2D passage under the constraint det ∇u > 0”
(the article: [`../paper/main.pdf`](../paper/main.pdf)), in the format of the visual papers of
“Homogenization beyond convex growth” and of the companion projects. It is generated from the
LaTeX source of the article and from the registry of the Lean formalization
([`../lean/REGISTRY.md`](../lean/REGISTRY.md)).

Open `index.html` in a browser. No server and no network are needed.

## What it offers

* **The article as one continuous text**, in the order of the source, set in the face of its
  formulas (Computer Modern, through the KaTeX fonts), at three depths: *Statements*, *Proof
  outline* (adds the steps of each proof, each with the results it cites) and *Full text*.
* **Previews of every cross-reference**, citation and hypothesis in the margin, with “Go to” and a
  return button.
* **A margin for each result**: its editorial name, its Lean status (with the declarations and the
  files), the hypotheses it mentions, what it uses and what uses it.
* **Five interactive figures**, placed in the text next to the results they illustrate: the thin
  layer and the recovery sequence ψ + t h (after Theorem 1), the half-space of admissible third
  columns imposed by det > 0 (after Lemma 1), folds and the common admissible field (after the
  recovery proposition for immersions), the architecture of the proof with the Lean declarations of
  each result (end of the section proving Theorem 1), and the smoothing of edges and vertices (end of
  the subsection on edges). Their controls are in the margin. The figures illustrate the text; they
  are not part of the article, and they assert nothing that the article does not prove. They are
  shown at the depths *Proof outline* and *Full text*.
* **Atlas**: the dependency graph read from the references of the text.
* **Hypotheses**: a table of the results against (H1)–(H3).
* **Lean**: the declarations that prove each numbered statement (all of them are proved), with
  their files.
* Search, keys (`?` lists them), light and dark themes, text size, phone layout.

The links to the Lean files (`../lean/`) are relative: keep the folders of the repository side by
side.

## Rebuilding

    cd build && ./figures.sh && python3 -I build.py && rm -rf tmp

`build/build.py` reads `../paper/main.tex` (with the files it inputs), `../paper/main.aux` and
`../paper/main.bbl` (compile the article first), and `../lean/REGISTRY.md`, and writes `data.js`.
The placement, titles and captions of the interactive figures are the list `FIGURES` of
`build/build.py`; their drawing is `js/figures.js`. Formulas are rendered with KaTeX through Node, or
through macOS JavaScriptCore when Node is absent; the script prints the number of KaTeX errors,
which should be 0.

## Checks

`tests/check.js` runs inside the page (paste it in the browser console). It checks that every
cross-reference and citation has a target, that every result, prose piece and proof step of the
source is in the text, that the statements match the source, that no formula failed, that
Theorem 1 refers to (H1)–(H3), that the five interactive figures are drawn, and that the Lean marks
agree with the registry.

## Files

| File | Content |
|---|---|
| `index.html`, `css/vp.css` | page, typography and themes (shared with the other visual papers) |
| `css/figures.css`, `js/figures.js` | the interactive figures |
| `js/core.js` | indexes of the data: order, references, hypotheses, Lean status |
| `js/text.js` | the continuous text, margin notes, contents |
| `js/peek.js` | previews of references and citations |
| `js/atlas.js` | the layered dependency drawing (SVG, no library) |
| `js/ledgers.js` | the hypotheses and Lean ledgers |
| `js/app.js` | routes, depth, reading position, search, keys |
| `data.js` | generated content |
| `build/` | generator |
| `tests/check.js` | checks run in the page |
| `vendor/` | KaTeX 0.16.11 (MIT license, see `vendor/THIRD_PARTY_LICENSES`) |

This folder is under CC BY 4.0 (`LICENSE`).
