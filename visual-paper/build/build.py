#!/usr/bin/env python3
"""Build the visual companion of `paper/main.tex` ("The 3D-2D passage under the constraint
det > 0").

Reads the source of the paper in ../../paper (main.tex and the files it inputs, main.aux for the
numbers, main.bbl for the bibliography), and ../../lean/REGISTRY.md (Lean status). Writes ../data.js,
consumed by ../js/*.js. All formulas are rendered ahead of time with KaTeX, run by Node or, if Node
is absent, by macOS's JavaScriptCore (`jsc`); rendering errors are reported. The interactive figures
(js/figures.js) are placed in the text by FIGURES below; their captions are LaTeX, converted here.
"""
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.dirname(HERE)
ROOT = os.path.dirname(SITE)  # the folder holding paper/ (or paper-public/), visual-paper/ and lean/
PROJECT = os.path.join(ROOT, "paper")
if not os.path.isdir(PROJECT):
    PROJECT = os.path.join(ROOT, "paper-public")
PAPER = "main"  # basename of the paper source
TEX = os.path.join(PROJECT, PAPER + ".tex")
AUX = os.path.join(PROJECT, PAPER + ".aux")
LEAN_PROJECT = os.path.join(ROOT, "lean")
REGISTRY = os.path.join(LEAN_PROJECT, "REGISTRY.md")
LEAN_DIR = "../lean"  # relative to index.html; registry paths include the library directory
BBL = os.path.join(PROJECT, PAPER + ".bbl")
HYP_SECTION = "subsec:main"  # the subsection holding the hypcond list (H1)-(H3)
JSC = "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"


def js_engine():
    """The JavaScript engine that runs render.js: $VP_JS if set, else Node, else macOS jsc."""
    engine = os.environ.get("VP_JS") or shutil.which("node")
    if engine:
        return engine
    if os.path.exists(JSC):
        return JSC
    sys.exit("build.py needs Node (https://nodejs.org) or macOS JavaScriptCore to run KaTeX")

STMT_ENVS = ["theorem", "proposition", "corollary", "lemma", "definition", "remark"]
ENV_NAME = {"theorem": "Theorem", "proposition": "Proposition", "corollary": "Corollary",
            "lemma": "Lemma", "definition": "Definition", "remark": "Remark"}
LIST_LABELS = {  # enumitem lists of the preamble: (kind, math template)
    "hyproman": "roman", "hypabc": "alpha", "hypbullet": "bullet",
    "hypcond": r"\mathrm{H}_{%d}", "hypU": r"\mathrm{A}_{%d}", "hypG": r"\mathrm{G}_{%d}",
    "hypZ": r"\mathrm{C}_{%d}", "hypB": r"\mathrm{B}_{%d}", "hypHtheta": r"\mathrm{H}_{%d}^\theta",
    "hypConv": r"\mathrm{B}_{%d}", "hypConv1": r"\mathrm{Z}_{%d}", "hypD": r"\mathrm{D}_{%d}",
    "enumerate": "arabic", "itemize": "bullet",
}
NICK = {
    "H1": "p-coercivity", "H2": "W = +∞ exactly when det F ≤ 0", "H3": "p-growth on {det F ≥ δ}",
    "th:main": "Main theorem", "def:qc": "Quasiconvexity", "def:Z": "The cell envelope 𝒵",
    "def:gammapi": "Γ(π)-convergence", "rem:example": "An example",
    "lem:W0": "Properties of W₀", "prop:Zfacts": "Properties of 𝒵f [AHM]",
    "lem:affapprox": "Affine approximation of Lipschitz tests", "prop:Z": "Finite 𝒵f: 𝒬f = 𝒵f",
    "prop:ZW0growth": "𝒵W₀ has p-growth", "cor:ZW0": "𝒬W₀ = 𝒵W₀",
    "th:relax": "Relaxation theorem", "th:reduced": "Γ-convergence of the reduced functionals",
    "prop:liminfseq": "Lower bound along sequences", "prop:liminf": "Lower bound",
    "prop:Ibar": "Ī = ∫ 𝒵W₀(∇·)", "th:michael": "Michael selection theorem",
    "th:interchange": "Interchange of infimum and integral", "prop:W0interchange": "Interchange for W₀",
    "prop:immersion": "Recovery on immersions", "prop:limsupdiff": "Γ-limsup ≤ Ī_diff",
    "th:bbb": "Ben Belgacem–Bennequin", "th:density": "Density of locally injective maps",
    "lem:bbbtransfer": "From piecewise affine maps to immersions", "prop:diffaff": "Ī_diff ≤ Ī_aff",
    "prop:RW0": "Rank-one envelope ℛW₀", "lem:lamdata": "Lamination data",
    "lem:lamstep": "One lamination step", "prop:laminate": "Ī_aff ≤ ∫ ℛW₀(∇·)",
    "th:equality": "Ī = Ī_diff", "lem:rescale": "Rescaling the layer",
    "prop:gpliminf": "Γ(π) lower bound", "prop:gplimsup": "Γ(π) recovery sequences",
    "def:typical": "Typical maps", "th:whitney": "Whitney density theorem",
    "lem:stability": "Stability of immersions", "lem:cutoff": "Capacity cut-off",
    "prop:transversal": "Transversality along folds", "th:GE": "Approximation by immersions",
    "prop:FE": "Finite elements", "lem:timesmooth": "Smoothing in time",
    "lem:equator": "Regular homotopy from the equator", "lem:conical": "Interpolation in the radius",
    "th:cone": "Smoothing a conical vertex", "rem:linkC": "On the link of a vertex",
}
MAIN_RESULTS = ["th:main", "th:reduced", "th:equality", "cor:ZW0", "th:density", "th:bbb"]

# Interactive figures (js/figures.js), placed after a statement ("after": its label) or at the end
# of a section ("end": its label). Captions and notes are LaTeX with the macros of the paper.
FIGURES = [
    {"id": "layer", "after": "th:main", "title": "From a thin layer to a membrane",
     "caption": r"""Schematic cross-section. Left: the reference layer $\Sigma_\eps$. Right: the deformation
$\phi_\eps(x,t)=\psi(x)+t\,h(x)$ of the proof of Proposition~\ref{prop:immersion}, where $\psi$ is an
immersion (the dark curve) and $h$ a smooth field (the arrows) with $\det(\nabla\psi\mid h)$ bounded from below by a
positive constant.
Its thickness average is $\pi_\eps\phi_\eps=\psi$ for every $\eps$.""",
     "note": r"""The substitution $y_3=\eps t$ turns the energy into an integral on the fixed layer
$\Sigma\times\left]-\frac12,\frac12\right[$ (Lemma~\ref{lem:rescale}). The third column of the gradient is
multiplied by $\eps^{-1}$: bounded energies force $\partial_3\hat\phi\to0$, and the third column
becomes a free variable $\zeta$, over which the infimum defining $W_0$ is taken."""},
    {"id": "det", "after": "lem:W0", "title": "What the constraint $\det>0$ does to $W_0$",
     "caption": r"""By $\det(\xi\mid\zeta)=\langle\xi_1\land\xi_2,\zeta\rangle$ and \ref{H2},
$W(\xi\mid\zeta)<\infty$ exactly on the open half-space $\{\langle\xi_1\land\xi_2,\zeta\rangle>0\}$
(green). When $\xi_1$ and $\xi_2$ become parallel, the normal vanishes, the half-space is empty and
$W_0(\xi)=+\infty$ (Lemma~\ref{lem:W0}). On $\{\vert\xi_1\land\xi_2\vert\ge\delta\}$, the choice
$\zeta=\frac{\xi_1\land\xi_2}{\vert\xi_1\land\xi_2\vert^2}$ gives $\det(\xi\mid\zeta)=1$ and the growth
bound of Lemma~\ref{lem:W0}.""",
     "note": r"""The function $W_0$ is infinite on the matrices of rank less than two. The cell envelope
$\Z W_0$ is nevertheless finite, with $p$-growth (Proposition~\ref{prop:ZW0growth}): rank-one
laminations in a direction orthogonal to $\xi_1$ and $\xi_2$ reach matrices with
$\vert\xi_1\land\xi_2\vert\ge1$. Hence $\Q W_0=\Z W_0$ (Corollary~\ref{cor:ZW0})."""},
    {"id": "fold", "after": "prop:immersion", "title": "Why the recovery sequences are built from immersions",
     "caption": r"""Section perpendicular to a common edge of two triangles. The two rays are the images
of the triangles, $n^\pm$ their normals. A continuous field $g$ with $\det(\nabla\psi\mid g)>0$ on
both triangles needs directions in both half-spaces near the edge (green sector). At a fold
($180^\circ$), $n^-=-\kappa n^+$ and the sector is empty. Local injectivity excludes folds, and then
$\nu=\frac{n^+}{\vert n^+\vert}+\frac{n^-}{\vert n^-\vert}$ is admissible on both sides.""",
     "note": r"""The recovery sequence $\psi(x)+x_3g(x)$ of Proposition~\ref{prop:immersion} needs a continuous
field $g$ with $\det(\nabla\psi\mid g)\ge d>0$; it exists when $\psi$ is a $C^1$ immersion.
Theorem~\ref{th:bbb} approximates a locally injective piecewise affine map by $C^1$ immersions with a
Jacobian bound uniform in $k$, which transfers the estimate to such maps
(Lemma~\ref{lem:bbbtransfer})."""},
    {"id": "dag", "end": "sec:proofmain", "title": "Architecture of the proof",
     "caption": r"""Select a result to see its role and the corresponding Lean declarations. Arrows go
from a result to the results that use it. Dashed boxes are classical theorems cited in the article.
The complete dependency graph, read from the references of the text, is the Atlas.""",
     "note": ""},
    {"id": "edge", "end": "subsec:edges", "title": "Smoothing edges and vertices",
     "caption": r"""Around every common edge, the map is replaced inside a band (blue) by a $C^1$ profile
equal to the original map outside the band, whose Jacobian stays above a positive constant
(Section~\ref{subsec:edges}). Near each vertex the result is conical and injective. In the disks (orange), the cone is replaced by a rescaled copy of a $C^1$
immersion equal to the cone near the boundary of the disk (Theorem~\ref{th:cone}). The bands and the
disks shrink as $n$ grows; the Jacobian bound does not depend on $n$.""",
     "note": r"""The smoothing of a conical vertex uses only the injectivity of the cone: its link is a
simple regular curve on the sphere, regularly homotopic to the equator by the theorems of Hopf and of
Whitney and Graustein (Lemma~\ref{lem:equator}), and a logarithmic interpolation in the radius turns
the homotopy into a $C^1$ immersion (Lemma~\ref{lem:conical}). The cone need not be a graph above a
plane (Remark~\ref{rem:linkC})."""},
]

warnings = []


def warn(msg):
    warnings.append(msg)


# ---------------------------------------------------------------- low-level parsing helpers

def strip_comments(s):
    out = []
    for line in s.split("\n"):
        i = 0
        cut = None
        while i < len(line):
            c = line[i]
            if c == "\\":
                i += 2
                continue
            if c == "%":
                cut = i
                break
            i += 1
        out.append(line if cut is None else line[:cut])
    return "\n".join(out)


def match_brace(s, i, open_="{", close="}"):
    """s[i] == open_; return index of the matching close."""
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == open_:
            depth += 1
        elif c == close:
            depth -= 1
            if depth == 0:
                return j
        elif open_ == "[" and c == "{":
            j = match_brace(s, j) + 1
            continue
        j += 1
    raise ValueError("unbalanced %s at %d: %r" % (open_, i, s[i:i + 80]))


def read_group(s, i):
    """Skip spaces; if s[i] == '{' return (content, end_index_after)."""
    while i < len(s) and s[i] in " \t\n":
        i += 1
    if i < len(s) and s[i] == "{":
        j = match_brace(s, i)
        return s[i + 1:j], j + 1
    # single token argument
    if i < len(s) and s[i] == "\\":
        m = re.match(r"\\[A-Za-z]+|\\.", s[i:])
        return m.group(0), i + len(m.group(0))
    return s[i:i + 1], i + 1


def read_opt(s, i):
    j = i
    while j < len(s) and s[j] in " \t":
        j += 1
    if j < len(s) and s[j] == "[":
        k = match_brace(s, j, "[", "]")
        return s[j + 1:k], k + 1
    return None, i


def find_env_end(s, name, start):
    """start is just after \\begin{name}; return (end_of_body, after_end)."""
    pat = re.compile(r"\\(begin|end)\{" + re.escape(name) + r"\}")
    depth = 1
    for m in pat.finditer(s, start):
        depth += 1 if m.group(1) == "begin" else -1
        if depth == 0:
            return m.start(), m.end()
    raise ValueError("unterminated env " + name)


# ---------------------------------------------------------------- aux, bbl, macros

def parse_aux():
    if not os.path.exists(AUX):
        sys.exit("no " + AUX + ": compile the article in ../paper first (pdflatex, bibtex, pdflatex)")
    labels = {}
    for line in open(AUX, encoding="utf-8", errors="replace"):
        if not line.startswith("\\newlabel{"):
            continue
        i = len("\\newlabel")
        key, i = read_group(line, i)
        body, _ = read_group(line, i)
        parts = []
        j = 0
        while j < len(body):
            if body[j] == "{":
                k = match_brace(body, j)
                parts.append(body[j + 1:k])
                j = k + 1
            else:
                j += 1
        if len(parts) >= 4:
            labels[key] = {"num": parts[0], "page": parts[1], "anchor": parts[3]}
    return labels


def parse_bbl():
    """The bibliography is the `thebibliography` environment of main.bbl, made by BibTeX."""
    if not os.path.exists(BBL):
        sys.exit("no " + BBL + ": run pdflatex and bibtex in ../paper first")
    s = strip_comments(open(BBL, encoding="utf-8", errors="replace").read())
    items = {}
    for m in re.finditer(r"\\bibitem\[([^\]]*)\]\{([^}]*)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})",
                         s, re.S):
        alpha, key, text = m.group(1), m.group(2), m.group(3)
        alpha = re.sub(r"\{\\`([A-Za-z])\}", lambda x: {"E": "È", "e": "è"}.get(x.group(1), x.group(1)), alpha)
        items[key] = {"alpha": alpha.replace("{", "").replace("}", ""), "tex": text.strip()}
    return items


def expand_inputs(tex, folder):
    """Replace each \\input{file} by the content of folder/file.tex."""
    def one(m):
        f = os.path.join(folder, m.group(1))
        if not f.endswith(".tex"):
            f += ".tex"
        return open(f, encoding="utf-8").read()
    return re.sub(r"^\\input\{([^}]*)\}", one, tex, flags=re.M)


def parse_macros(pre):
    macros = {}
    for m in re.finditer(r"\\def\\([A-Za-z]+)\s*\{", pre):
        j = match_brace(pre, m.end() - 1)
        macros["\\" + m.group(1)] = pre[m.end():j]
    for m in re.finditer(r"\\(?:newcommand|renewcommand|DeclareRobustCommand)\*?\s*\{?\\([A-Za-z]+)\}?"
                         r"(?:\[(\d)\])?\s*\{", pre):
        j = match_brace(pre, m.end() - 1)
        macros["\\" + m.group(1)] = pre[m.end():j]
    for m in re.finditer(r"\\DeclareMathOperator\{\\([A-Za-z]+)\}\{(.*?)\}\s*$", pre, re.M):
        macros["\\" + m.group(1)] = r"\operatorname{" + m.group(2).strip("{}") + "}"
    # KaTeX-specific replacements and removals
    for k in ["\\rouge", "\\bleu", "\\com", "\\reallywidehat", "\\bfseries", "\\qedsymbol",
              "\\liminf", "\\limsup", "\\mlongmapsto", "\\medcup", "\\medcap"]:
        macros.pop(k, None)
    macros.update({
        "\\mathds": "\\mathbb", "\\mathbbm": "\\mathbb", "\\reallywidehat": "\\widehat",
        "\\fint": "\\mathop{\\rlap{\\hspace{0.18em}\\raisebox{0.05em}{$-$}}\\int}\\nolimits",
        "\\ind": "\\mathbf{1}", "\\mlongmapsto": "\\longmapsto", "\\phi": "\\varphi",
        "\\medcup": "\\bigcup", "\\medcap": "\\bigcap", "\\qedhere": "",
        "\\BM": "{\\mathcal{H}_{\\rm om}}", "\\swto": "\\overset{*}{\\rightharpoonup}",
        "\\niton": "\\not\\ni", "\\jk": "\\operatorname{P_k}",
    })
    return macros


# ---------------------------------------------------------------- registry (Lean status)

STATUS_MAP = [  # prefixes of the status column of REGISTRY.md
    ("counterpart proved", "partial"),
    ("proved", "proved"),
    ("not formalized", "none"),
]
STATUS_OVERRIDE = {}
STATUS_TEXT = {
    "proved": "Proved in Lean",
    "conditional": "Proved in Lean under cited results",
    "partial": "Lean counterpart proved (statement differs)",
    "started": "Statements formalized; proofs in progress",
    "cited": "Cited hypothesis",
    "none": "Not formalized in this form",
}


def parse_registry():
    rows = []
    for line in open(REGISTRY, encoding="utf-8"):
        if not line.startswith("| ") or line.startswith("| Label") or line.startswith("| ---"):
            continue
        cols = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cols) < 4:
            continue
        cols += [""] * (5 - len(cols))  # tolerate a row with a missing cost column
        rows.append(cols)
    return rows


def status_of(text):
    for key, val in STATUS_MAP:
        if text.startswith(key):
            return val
    return None


def decls_of(col):
    names = re.findall(r"`([^`]+)`", col)
    links = re.findall(r"\[`([A-Za-z0-9]+\.lean)`\]\(((?:MembraneDetPos|BenBelgacemBennequin|Det3D2D|Homogenization)/[^)]+)\)", col)
    files = [base for base, _ in links]
    names = [n for n in names if not n.endswith(".lean") and n not in files
             and not re.match(r"^[a-z]+:[A-Za-z-]+$", n)]
    return names[:14], sorted(set(path for _, path in links))


# ---------------------------------------------------------------- LaTeX -> HTML

class Converter:
    def __init__(self, labels, bib, owner_of):
        self.labels = labels
        self.bib = bib
        self.owner_of = owner_of  # label -> (kind, id)
        self.math = []  # list of [tex, display]

    # --- refs
    def ref_tex(self, key):
        """Return the math (KaTeX) form of a reference number, or None for plain text."""
        lab = self.labels.get(key)
        if not lab:
            warn("unknown ref " + key)
            return None, "??"
        raw = lab["num"]
        if "$" in raw:
            t = raw.replace("$", "")
            return t, None
        txt = re.sub(r"\\rm\s*", "", raw)
        txt = txt.replace("{", "").replace("}", "").strip()
        return None, txt

    def mathspan(self, tex, display=False):
        self.math.append([tex, display])
        return "\x00M%d\x00" % (len(self.math) - 1)

    def ref_html(self, key, paren=False):
        t, txt = self.ref_tex(key)
        inner = self.mathspan(t) if t is not None else esc(txt)
        if paren:
            inner = "(" + inner + ")"
        kind, target = self.owner_of.get(key, ("none", ""))
        return ('<a class="ref" href="#" data-goto="%s" data-kind="%s" data-label="%s">%s</a>'
                % (esc(target), kind, esc(key), inner))

    def ref_in_math(self, key, paren=False):
        t, txt = self.ref_tex(key)
        s = t if t is not None else r"\text{%s}" % txt
        return "(" + s + ")" if paren else s

    def cite_html(self, keys, opt):
        parts = []
        for k in [k.strip() for k in keys.split(",")]:
            b = self.bib.get(k)
            if not b:
                warn("unknown cite " + k)
                parts.append(esc(k))
                continue
            parts.append('<a class="cite" href="#" data-bib="%s">%s</a>' % (esc(k), esc(b["alpha"])))
        s = ", ".join(parts)
        if opt:
            s += ", " + self.text(opt)
        return "[" + s + "]"

    # --- math
    def prep_math(self, m):
        m = re.sub(r"\\eqref\{([^}]*)\}", lambda x: self.ref_in_math(x.group(1), True), m)
        m = re.sub(r"\\ref\{([^}]*)\}", lambda x: self.ref_in_math(x.group(1)), m)
        m = re.sub(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",
                   lambda x: r"\text{[%s]}" % ", ".join(self.bib.get(k.strip(), {"alpha": k})["alpha"]
                                                        for k in x.group(1).split(",")), m)
        m = m.replace(r"\nonumber", r"\notag").replace(r"\qedhere", "").replace(r"\mbox{}", "")
        m = re.sub(r"\\(rouge|bleu)\{", "{", m)
        return m

    def display(self, env, body):
        """Return HTML for a display environment."""
        star = env.endswith("*")
        base = env.rstrip("*")
        labels_here = re.findall(r"\\label\{([^}]*)\}", body)
        anchor = ' id="lbl-%s"' % esc(labels_here[0]) if labels_here else ""
        if base in ("equation", "displaymath", "bracket"):
            tex = body
            if not star and base == "equation":
                if labels_here and r"\tag" not in tex:
                    num = self.labels.get(labels_here[0], {}).get("num", "")
                    tex = re.sub(r"\\label\{[^}]*\}", "", tex) + r"\tag{%s}" % num
                else:
                    tex = re.sub(r"\\label\{[^}]*\}", "", tex)
            else:
                tex = re.sub(r"\\label\{[^}]*\}", "", tex)
            tex = self.prep_math(tex.strip())
        else:  # align / gather families
            rows = re.split(r"\\\\", body)
            out_rows = []
            for r in rows:
                labs = re.findall(r"\\label\{([^}]*)\}", r)
                r = re.sub(r"\\label\{[^}]*\}", "", r)
                if not star and r.strip():
                    if labs and r"\tag" not in r:
                        r += r"\tag{%s}" % self.labels.get(labs[0], {}).get("num", "")
                    elif r"\tag" not in r and r"\notag" not in r and r"\nonumber" not in r:
                        r += r"\notag"
                out_rows.append(r)
            inner = "\\\\".join(out_rows)
            tex = self.prep_math(r"\begin{%s*}%s\end{%s*}" % (base, inner, base) if star or True else "")
            if not star:
                tex = self.prep_math(r"\begin{%s}%s\end{%s}" % (base, inner, base))
        # every label of a multi-line display gets an anchor, not only the first one
        extra = "".join('<span class="anchor" id="lbl-%s"></span>' % esc(l) for l in labels_here[1:])
        return '<div class="dmath"%s>%s%s</div>' % (anchor, extra, self.mathspan(tex, True))

    # --- text
    def text(self, s):
        """Convert a LaTeX text fragment (may contain math, lists, displays) to HTML."""
        out = []
        i = 0
        n = len(s)
        buf = []

        def flush():
            if buf:
                out.append(esc_text("".join(buf)))
                buf.clear()

        while i < n:
            c = s[i]
            if c == "$":
                flush()
                if s.startswith("$$", i):
                    j = s.index("$$", i + 2)
                    out.append(self.display("bracket", s[i + 2:j]))
                    i = j + 2
                else:
                    j = i + 1
                    while s[j] != "$":
                        j += 2 if s[j] == "\\" else 1
                    out.append(self.mathspan(self.prep_math(s[i + 1:j])))
                    i = j + 1
                continue
            if c == "\\":
                m = re.match(r"\\([A-Za-z]+\*?|.)", s[i:])
                cmd = m.group(1)
                j = i + len(m.group(0))
                if cmd == "[":
                    flush()
                    k = s.index("\\]", j)
                    out.append(self.display("bracket", s[j:k]))
                    i = k + 2
                    continue
                if cmd == "(":
                    flush()
                    k = s.index("\\)", j)
                    out.append(self.mathspan(self.prep_math(s[j:k])))
                    i = k + 2
                    continue
                if cmd == "begin":
                    flush()
                    env, j = read_group(s, j)
                    if env in ("equation", "equation*", "align", "align*", "gather", "gather*",
                               "multline", "multline*", "alignat", "alignat*"):
                        a, b = find_env_end(s, env, j)
                        out.append(self.display(env, s[j:a]))
                        i = b
                        continue
                    if env in STMT_ENVS:
                        # a statement stated inside a proof: its own paragraph, without its
                        # optional title, so that the page can rebuild it as a statement block
                        a, b = find_env_end(s, env, j)
                        _, k = read_opt(s, j)
                        out.append("\n\n" + self.text(s[k:a]) + "\n\n")
                        i = b
                        continue
                    if env == "lstlisting":
                        a, b = find_env_end(s, env, j)
                        out.append('<pre class="code"><code>%s</code></pre>' % esc_text(s[j:a].strip("\n")))
                        i = b
                        continue
                    if env in LIST_LABELS:
                        a, b = find_env_end(s, env, j)
                        out.append(self.list_html(env, s[j:a]))
                        i = b
                        continue
                    if env == "cases":
                        warn("text-mode cases")
                    a, b = find_env_end(s, env, j)
                    out.append(self.text(s[j:a]))
                    i = b
                    continue
                if cmd in ("ref", "eqref"):
                    flush()
                    key, j = read_group(s, j)
                    out.append(self.ref_html(key, paren=(cmd == "eqref")))
                    i = j
                    continue
                if cmd == "cite":
                    flush()
                    opt, j = read_opt(s, j)
                    keys, j = read_group(s, j)
                    out.append(self.cite_html(keys, opt))
                    i = j
                    continue
                if cmd == "label":
                    flush()
                    key, j = read_group(s, j)
                    out.append('<span class="anchor" id="lbl-%s"></span>' % esc(key))
                    i = j
                    continue
                if cmd in ("emph", "textit", "em"):
                    flush()
                    if cmd == "em":
                        i = j
                        continue
                    arg, j = read_group(s, j)
                    out.append("<em>" + self.text(arg) + "</em>")
                    i = j
                    continue
                if cmd == "url":
                    flush()
                    arg, j = read_group(s, j)
                    out.append('<a class="url" href="%s" rel="noopener">%s</a>' % (esc(arg), esc(arg)))
                    i = j
                    continue
                if cmd == "lean":
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<code>" + esc_text(arg) + "</code>")
                    i = j
                    continue
                if cmd == "texttt":
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<code>" + self.text(arg) + "</code>")
                    i = j
                    continue
                if cmd in ("textbf",):
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<strong>" + self.text(arg) + "</strong>")
                    i = j
                    continue
                if cmd in ("textrm", "text", "mbox", "textsf", "textup", "textnormal", "rouge",
                           "bleu", "ensuremath"):
                    flush()
                    arg, j = read_group(s, j)
                    out.append(self.text(arg))
                    i = j
                    continue
                if cmd == "texorpdfstring":
                    flush()
                    a1, j = read_group(s, j)
                    _, j = read_group(s, j)
                    out.append(self.text(a1))
                    i = j
                    continue
                if cmd in ("com", "footnote"):
                    flush()
                    arg, j = read_group(s, j)
                    if cmd == "footnote":
                        out.append('<span class="fn">(' + self.text(arg) + ")</span>")
                    i = j
                    continue
                if cmd in ("textcolor", "color"):
                    _, j = read_group(s, j)
                    i = j
                    continue
                if cmd in ("rm", "bf", "noindent", "medskip", "smallskip", "bigskip", "qedhere",
                           "newblock", "maketitle", "it", "small", "footnotesize", "normalsize",
                           "centering", "hfill", "par", "relax", "indent", "allowbreak",
                           "nobreak", "newline", "linebreak", "displaystyle", "appendix",
                           "begingroup", "endgroup", "raggedright", "sloppy"):
                    if cmd in ("medskip", "bigskip", "par"):
                        buf.append("\n\n")
                    i = j
                    continue
                if cmd == "S":
                    buf.append("§")
                    i = j
                    continue
                if cmd in ("dots", "ldots"):
                    buf.append("…")
                    i = j
                    continue
                if cmd == "item":
                    i = j
                    continue
                if cmd == "qed":
                    buf.append(" ∎")
                    i = j
                    continue
                if cmd in ("'", '"', "^", "`", "~", "v"):
                    arg, j = read_group(s, j)
                    buf.append({"'": {"e": "é", "E": "É", "a": "á", "o": "ó", "i": "í"},
                                '"': {"o": "ö", "u": "ü", "a": "ä", "e": "ë"},
                                "^": {"i": "î", "\\i": "î", "e": "ê", "o": "ô", "a": "â"},
                                "`": {"e": "è", "a": "à", "E": "È"}, "v": {"s": "š", "c": "č", "z": "ž"},
                                "~": {"n": "ñ"}}[cmd].get(arg.strip("{}"), arg))
                    i = j
                    continue
                if cmd in ("&", "%", "_", "#", "{", "}", "$"):
                    buf.append(cmd)
                    i = j
                    continue
                if cmd == ",":
                    buf.append("\u2009")
                    i = j
                    continue
                if cmd in (" ", "\\"):
                    buf.append(" ")
                    i = j
                    continue
                if cmd == "Gamma":
                    buf.append("Γ")
                    i = j
                    continue
                warn("text command \\" + cmd)
                i = j
                continue
            if c == "~":
                buf.append("\u00a0")
                i += 1
                continue
            if c in "{}":
                i += 1
                continue
            if s.startswith("---", i):
                buf.append("—")
                i += 3
                continue
            if s.startswith("--", i):
                buf.append("–")
                i += 2
                continue
            if s.startswith("``", i):
                buf.append("“")
                i += 2
                continue
            if s.startswith("''", i):
                buf.append("”")
                i += 2
                continue
            buf.append(c)
            i += 1
        flush()
        return "".join(out)

    def list_html(self, env, body):
        kind = LIST_LABELS[env]
        start = 1
        opt, k = read_opt(body, 0)
        if opt:
            m = re.search(r"start=(\d+)", opt)
            if m:
                start = int(m.group(1))
            body = body[k:]
        items = re.split(r"\\item\b", body)[1:]
        lis = []
        for idx, it in enumerate(items, start):
            if kind == "roman":
                lab = "(" + roman(idx) + ")"
                lab_html = esc(lab)
            elif kind == "alpha":
                lab_html = "(" + "abcdefghij"[idx - 1] + ")"
            elif kind == "bullet":
                lab_html = "•"
            elif kind == "arabic":
                lab_html = "%d." % idx
            else:
                lab_html = self.mathspan("(" + kind % idx + ")")
            labs = re.findall(r"\\label\{([^}]*)\}", it)
            aid = ' id="lbl-%s"' % esc(labs[0]) if labs else ""
            body_html = self.text(re.sub(r"\\label\{[^}]*\}", "", it, count=1) if labs else it)
            lis.append('<li%s><span class="li-label">%s</span><div class="li-body">%s</div></li>'
                       % (aid, lab_html, paragraphs(body_html, inline=True)))
        return '<ol class="tlist">' + "".join(lis) + "</ol>"


def roman(n):
    return ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii"][n]


def esc(s):
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            .replace('"', "&quot;"))


def esc_text(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def paragraphs(html, inline=False):
    parts = [p.strip() for p in re.split(r"\n\s*\n", html) if p.strip()]
    if inline and len(parts) <= 1:
        return parts[0] if parts else ""
    return "".join("<p>%s</p>" % p for p in parts)


# ---------------------------------------------------------------- document structure

def main():
    raw = expand_inputs(open(TEX, encoding="utf-8").read(), PROJECT)
    pre, rest = raw.split("\\begin{document}", 1)
    body = rest.split("\\end{document}", 1)[0]
    # the bibliography is included in the .tex (arXiv source); it is rendered from parse_bbl()
    body = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", "", body, flags=re.S)
    body = strip_comments(body)
    # TikZ figures cannot be rendered by KaTeX: each is replaced by a marker, and by the image that
    # build/figures.sh makes from the same TikZ code (figures/<label>.png), with its caption.
    figs = {}

    def figure_marker(m):
        env = m.group(0)
        lab = re.search(r"\\label\{([^}]*)\}", env)
        cap = re.search(r"\\caption\{", env)
        if not lab:
            return ""
        figs[lab.group(1)] = env[cap.end():match_brace(env, cap.end() - 1)] if cap else ""
        return "\n\n@@VPFIG:%s@@\n\n" % lab.group(1)
    body = re.sub(r"\\begin\{figure\}.*?\\end\{figure\}", figure_marker, body, flags=re.S)
    body = re.sub(r"\\bibliographystyle\{[^}]*\}|\\bibliography\{[^}]*\}|\\tableofcontents|"
                  r"\\setcounter\{[^}]*\}\{[^}]*\}|\\maketitle", "", body)
    pre_nc = strip_comments(pre)
    macros = parse_macros(pre_nc)
    labels = parse_aux()
    bib = parse_bbl()

    # abstract
    abstract = ""
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, re.S)
    if m:
        abstract = m.group(1)
        body = body[:m.start()] + body[m.end():]

    # ---- pass 1: locate sections, statements, proofs
    events = []  # (pos, kind, data)
    appendix_pos = body.find("\\appendix")
    for m in re.finditer(r"\\(section|subsection)\*?\{", body):
        j = match_brace(body, m.end() - 1)
        title = body[m.end():j]
        k = j + 1
        lab = None
        mm = re.match(r"\s*\\label\{([^}]*)\}", body[k:])
        if mm:
            lab = mm.group(1)
            k += mm.end()
        events.append((m.start(), m.group(1), {"title": title, "label": lab, "end": k}))
    for env in STMT_ENVS + ["proof"]:
        for m in re.finditer(r"\\begin\{" + env + r"\}", body):
            a, b = find_env_end(body, env, m.end())
            opt, k = read_opt(body, m.end())
            content = body[k:a]
            lab = None
            mm = re.match(r"\s*\\label\{([^}]*)\}", content)
            if mm:
                lab = mm.group(1)
                content = content[mm.end():]
            events.append((m.start(), env, {"opt": opt, "label": lab, "body": content, "end": b}))
    events.sort(key=lambda e: e[0])

    # numbering
    counters = {e: 0 for e in STMT_ENVS}
    sec_n = 0
    sub_n = 0
    in_app = False
    sections = []
    nodes = {}
    order = []
    cur_sec = None
    cur_sub = None
    last_stmt = None
    blocks = []  # (start, end, kind, id) top-level spans for prose extraction
    for pos, kind, d in events:
        if kind == "section":
            if appendix_pos != -1 and pos > appendix_pos and not in_app:
                in_app = True
                sec_n = 0
            sec_n += 1
            sub_n = 0
            num = chr(64 + sec_n) if in_app else str(sec_n)
            sid = d["label"] or "sec-%s" % num
            cur_sec = {"id": sid, "num": num, "title": d["title"], "level": 1, "start": d["end"],
                       "pos": pos, "parent": None}
            sections.append(cur_sec)
            cur_sub = None
            continue
        if kind == "subsection":
            sub_n += 1
            num = "%s.%d" % (cur_sec["num"], sub_n)
            sid = d["label"] or "sec-%s" % num
            cur_sub = {"id": sid, "num": num, "title": d["title"], "level": 2, "start": d["end"],
                       "pos": pos, "parent": cur_sec["id"]}
            sections.append(cur_sub)
            continue
        sec_here = (cur_sub or cur_sec)["id"]
        if kind == "proof":
            target = None
            if d["opt"]:
                r = re.search(r"\\ref\{([^}]*)\}", d["opt"])
                if r:
                    target = r.group(1)
            d["target_label"] = target
            d["fallback"] = last_stmt
            d["section"] = sec_here
            d["pos"] = pos
            pid = "proof-%d" % pos
            nodes[pid] = {"id": pid, "kind": "proof", **d}
            blocks.append((pos, d["end"], "proof", pid))
            continue
        counters[kind] += 1
        num = str(counters[kind])
        nid = d["label"] or "%s-%s" % (kind, num)
        if d["label"] and d["label"] in labels and labels[d["label"]]["num"] != num:
            warn("numbering mismatch %s: aux %s vs %s" % (nid, labels[d["label"]]["num"], num))
        nodes[nid] = {"id": nid, "kind": kind, "num": num, "opt": d["opt"], "label": d["label"],
                      "body": d["body"], "section": sec_here, "pos": pos, "end": d["end"]}
        order.append(nid)
        last_stmt = nid
        blocks.append((pos, d["end"], "stmt", nid))

    # hypotheses H1-H8 as nodes (the hypcond list of the hypotheses subsection)
    hyp_ids = []
    m = re.search(r"\\begin\{hypcond\}", body)
    if m:
        a, b = find_env_end(body, "hypcond", m.end())
        items = re.split(r"\\item\b", body[m.end():a])[1:]
        for idx, it in enumerate(items, 1):
            lab = re.match(r"\s*\\label\{([^}]*)\}", it)
            hid = lab.group(1) if lab else "H%d" % idx
            nodes[hid] = {"id": hid, "kind": "hypothesis", "num": str(idx), "opt": None,
                          "label": hid, "body": it[lab.end():] if lab else it,
                          "section": HYP_SECTION, "pos": m.start(), "end": b}
            hyp_ids.append(hid)
        hyp_span = (m.start(), b)
    else:
        hyp_span = (0, 0)

    # attach proofs
    proofs = [n for n in nodes.values() if n["kind"] == "proof"]

    # label owners
    label_pos = [(m.start(), m.group(1)) for m in re.finditer(r"\\label\{([^}]*)\}", body)]
    sec_spans = sorted(sections, key=lambda s: s["pos"])

    def section_at(p):
        cur = None
        for s in sec_spans:
            if s["pos"] <= p:
                cur = s
        return cur["id"] if cur else None

    stmt_spans = [(n["pos"], n["end"], n["id"]) for n in nodes.values()
                  if n["kind"] in STMT_ENVS]
    owner_of = {}
    for p, lab in label_pos:
        own = None
        if hyp_span[0] <= p < hyp_span[1]:
            for h in hyp_ids:
                if lab == h:
                    own = ("node", h)
        if not own:
            for a, b, nid in stmt_spans:
                if a <= p < b:
                    own = ("node", nid)
        if not own:
            for pr in proofs:
                if pr["pos"] <= p < pr["end"]:
                    own = ("proofof", pr["id"])
        if not own:
            own = ("section", section_at(p))
        owner_of[lab] = own
    for s in sections:
        owner_of[s["id"]] = ("section", s["id"])

    # resolve proof parents
    for pr in proofs:
        t = pr["target_label"]
        parent = None
        if t:
            k, v = owner_of.get(t, (None, None))
            parent = v if k == "node" else None
        if not parent:
            parent = pr["fallback"]
        pr["parent"] = parent
        nodes[parent].setdefault("proofs", []).append(pr["id"])
    for lab, (k, v) in list(owner_of.items()):
        if k == "proofof":
            owner_of[lab] = ("node", nodes[v]["parent"])

    conv = Converter(labels, bib, {k: (("node" if a == "node" else "section"), v)
                                   for k, (a, v) in owner_of.items()})
    fig_caps = {k: conv.text(v) for k, v in figs.items()}

    # ---- dependencies
    def refs_in(s):
        out = []
        for m in re.finditer(r"\\(?:eq)?ref\{([^}]*)\}", s):
            k, v = owner_of.get(m.group(1), (None, None))
            if k == "node" and v not in out:
                out.append(v)
        return out

    def cites_in(s):
        out = []
        for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", s):
            for k in m.group(1).split(","):
                k = k.strip()
                if k not in out:
                    out.append(k)
        return out

    edges = []
    graph_nodes = [nid for nid, n in nodes.items() if n["kind"] != "proof"]
    for nid in graph_nodes:
        n = nodes[nid]
        st = refs_in(n["body"] + (n["opt"] or ""))
        pf = []
        for pid in n.get("proofs", []):
            pf += [r for r in refs_in(nodes[pid]["body"]) if r not in pf]
        n["uses_stmt"] = [r for r in st if r != nid]
        n["uses_proof"] = [r for r in pf if r != nid and r not in st]
        n["cites"] = cites_in(n["body"] + (n["opt"] or "") +
                              "".join(nodes[p]["body"] for p in n.get("proofs", [])))
        for r in n["uses_stmt"]:
            edges.append({"source": r, "target": nid, "via": "statement"})
        for r in n["uses_proof"]:
            edges.append({"source": r, "target": nid, "via": "proof"})

    # ---- registry
    reg = parse_registry()
    lean = {}

    def row_info(cols):
        names, files = decls_of(cols[1])
        ov = next((v for k, v in STATUS_OVERRIDE.items() if cols[0].startswith(k)), None)
        return {"status": ov or status_of(cols[2]), "decls": names, "files": files,
                "cost": re.sub(r"`", "", cols[4]) if len(cols) > 4 else ""}

    for cols in reg:
        head = cols[0]
        m = re.match(r"`([^`]+)`(\s*\((i|ii)\))?$", head)
        if m and m.group(1) in nodes:
            info = row_info(cols)
            key = m.group(1)
            if key in lean:  # second part of the same statement
                lean[key]["parts"].append({"part": m.group(3), **info})
            else:
                lean[key] = {**info, "parts": ([{"part": m.group(3), **info}] if m.group(3) else [])}
    for cols in reg:
        m = re.match(r"`([^`]+)`$", cols[0])
        if m and m.group(1) in lean and cols[3] not in ("", "—"):
            lean[m.group(1)]["note"] = cols[3]
    for key, info in lean.items():
        info["status_text"] = STATUS_TEXT.get(info["status"], "")

    # ---- HTML conversion
    def title_html(n):
        opt = n.get("opt")
        if not opt:
            return ""
        return conv.text(opt)

    out_nodes = {}
    for nid in graph_nodes:
        n = nodes[nid]
        kind = n["kind"]
        name = ENV_NAME.get(kind, "Hypothesis")
        if kind == "hypothesis":
            display = conv.mathspan(r"(\mathrm{H}_{%s})" % n["num"])
            short = "(H%s)" % n["num"]
        else:
            display = "%s %s" % (name, n["num"])
            short = display
        proofs_html = []
        for pid in n.get("proofs", []):
            p = nodes[pid]
            proofs_html.append({"id": pid, "title": conv.text(p["opt"]) if p["opt"] else "Proof",
                                "steps": split_steps(conv, p["body"]),
                                "section": p["section"]})
        cited = bool(n.get("opt") and "\\cite" in n["opt"])
        out_nodes[nid] = {
            "id": nid, "kind": kind, "num": n["num"], "name": display, "short": short,
            "nick": NICK.get(nid, ""),
            "title": title_html(n), "title_plain": plain(n.get("opt") or "", bib),
            "body": paragraphs(conv.text(n["body"])), "section": n["section"],
            "proofs": proofs_html, "uses_stmt": n["uses_stmt"], "uses_proof": n["uses_proof"],
            "cites": n["cites"], "external": cited, "lean": lean.get(nid),
            "main": nid in MAIN_RESULTS, "search": plain(n["body"], bib)[:600],
        }

    # sections: prose with statement placeholders
    sec_sorted = sorted(sections, key=lambda s: s["pos"])
    out_sections = []
    top_blocks = sorted([b for b in blocks], key=lambda b: b[0])
    for idx, s in enumerate(sec_sorted):
        end = sec_sorted[idx + 1]["pos"] if idx + 1 < len(sec_sorted) else len(body)
        start = s["start"]
        pieces = []
        cur = start
        for a, b, kind, bid in top_blocks:
            if a < start or a >= end:
                continue
            if a < cur:
                continue
            seg = body[cur:a]
            if seg.strip():
                pieces.append({"t": "prose", "html": prose_with_hyp(conv, seg, hyp_ids, nodes)})
            if kind == "stmt":
                pieces.append({"t": "stmt", "id": bid})
            else:
                pieces.append({"t": "proof", "id": bid, "parent": nodes[bid]["parent"]})
            cur = b
        seg = body[cur:end]
        if seg.strip():
            pieces.append({"t": "prose", "html": prose_with_hyp(conv, seg, hyp_ids, nodes)})
        # interactive figures: after a statement (and its proofs), or at the end of the section
        for f in FIGURES:
            if f.get("end") == s["id"]:
                pieces.append({"t": "fig", "id": f["id"]})
            elif f.get("after"):
                for k, pc in enumerate(pieces):
                    if pc["t"] == "stmt" and pc["id"] == f["after"]:
                        k2 = k + 1
                        while k2 < len(pieces) and pieces[k2]["t"] == "proof" and pieces[k2].get("parent") == f["after"]:
                            k2 += 1
                        pieces.insert(k2, {"t": "fig", "id": f["id"]})
                        break
        out_sections.append({"id": s["id"], "num": s["num"], "level": s["level"],
                             "parent": s["parent"], "title": conv.text(s["title"]),
                             "title_plain": plain(s["title"], bib), "pieces": pieces})

    placed = {pc["id"] for sec in out_sections for pc in sec["pieces"] if pc["t"] == "fig"}
    for f in FIGURES:
        if f["id"] not in placed:
            warn("figure not placed: " + f["id"])
    out_figs = {f["id"]: {"title": conv.text(f["title"]), "caption": paragraphs(conv.text(f["caption"])),
                          "note": paragraphs(conv.text(f["note"])) if f["note"] else ""} for f in FIGURES}
    out_labels = {k: v["num"] for k, v in labels.items()}
    out_bib = {k: {"alpha": v["alpha"], "html": conv.text(v["tex"])} for k, v in bib.items()}
    abstract_html = paragraphs(conv.text(abstract))
    title_tex = re.search(r"\\title\{(.*?)\}\s*$", pre_nc, re.M).group(1)
    title = plain(title_tex.replace("--", "–").replace(r"\det\nabla u>0", "det ∇u > 0"), bib)
    title_html = conv.text(title_tex)

    # ---- render math with KaTeX (jsc)
    os.makedirs(os.path.join(HERE, "tmp"), exist_ok=True)
    mpath = os.path.join(HERE, "tmp", "math.json")
    json.dump(conv.math, open(mpath, "w"))
    json.dump(macros, open(os.path.join(HERE, "tmp", "macros.json"), "w"))
    res = subprocess.run([js_engine(), os.path.join(HERE, "render.js")], cwd=HERE,
                         capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stderr, file=sys.stderr)
        sys.exit(1)
    rendered = json.loads(res.stdout)
    errors = [(conv.math[i][0], r["err"]) for i, r in enumerate(rendered) if not r["ok"]]

    def figure_html(lab):
        num = labels.get(lab, {}).get("num", "")
        img = "figures/%s.png" % re.sub(r"[^A-Za-z0-9]+", "-", lab)
        return ('<figure class="fig" id="lbl-%s"><img src="%s" alt="Figure %s of the paper">'
                '<figcaption><span class="fig-n">Figure %s.</span> %s</figcaption></figure>'
                % (esc(lab), img, num, num, fig_caps.get(lab, "")))

    def fill(html):
        html = re.sub(r"(?:<p>\s*)?@@VPFIG:([^@]+)@@(?:\s*</p>)?", lambda m: figure_html(m.group(1)), html)
        return re.sub("\x00M(\\d+)\x00", lambda m: rendered[int(m.group(1))]["html"], html)

    def fill_obj(o):
        if isinstance(o, str):
            return fill(o)
        if isinstance(o, list):
            return [fill_obj(x) for x in o]
        if isinstance(o, dict):
            return {k: fill_obj(v) for k, v in o.items()}
        return o

    data = fill_obj({
        "title": title, "titleHtml": title_html, "figures": out_figs, "labels": out_labels,
        "pdf": "../paper/main.pdf", "hypSection": HYP_SECTION, "authors": ", ".join(re.findall(r"\\author(?:\[[^\]]*\])?\{([^{}]*)\}", pre_nc)),
        "abstract": abstract_html, "sections": out_sections, "nodes": out_nodes,
        "order": [o for o in order] + hyp_ids, "edges": edges, "bib": out_bib,
        "main": MAIN_RESULTS, "leanDir": LEAN_DIR, "statusText": STATUS_TEXT,
    })
    with open(os.path.join(SITE, "data.js"), "w", encoding="utf-8") as f:
        f.write("window.PAPER = ")
        json.dump(data, f, ensure_ascii=False)
        f.write(";\n")

    print("sections %d, nodes %d, edges %d, formulas %d, katex errors %d, warnings %d"
          % (len(out_sections), len(out_nodes), len(edges), len(conv.math), len(errors),
             len(warnings)))
    for t, e in errors[:40]:
        print("KATEX:", e[:160], "|", t[:160].replace("\n", " "))
    seen = set()
    for w in warnings:
        if w not in seen:
            print("WARN:", w)
            seen.add(w)


def prose_with_hyp(conv, seg, hyp_ids, nodes):
    return paragraphs(conv.text(seg))


def split_steps(conv, body):
    """Split a proof body at `\\emph{Step k...}` headers."""
    pat = re.compile(r"(?:\\(?:med|small|big)skip\s*)?(?:\\noindent\s*)?\\emph\{\s*Step")
    starts = [m.start() for m in pat.finditer(body)]
    if not starts:
        return [{"title": "", "html": paragraphs(conv.text(body))}]
    steps = []
    if body[:starts[0]].strip():
        steps.append({"title": "", "html": paragraphs(conv.text(body[:starts[0]]))})
    for k, a in enumerate(starts):
        b = starts[k + 1] if k + 1 < len(starts) else len(body)
        seg = body[a:b]
        m = re.search(r"\\emph\{", seg)
        j = match_brace(seg, m.end() - 1)
        head = seg[m.end():j]
        rest = seg[j + 1:]
        # a short descriptive sentence right after the header becomes the subtitle
        sub = ""
        mm = re.match(r"\s*([^\n]{3,120}?\.)\s*\n", rest)
        if mm and "\\[" not in mm.group(1) and "\\begin" not in mm.group(1):
            sub = mm.group(1)
            rest = rest[mm.end():]
        steps.append({"title": conv.text(head.strip()), "sub": conv.text(sub) if sub else "",
                      "html": paragraphs(conv.text(rest))})
    return steps


def plain(s, bib):
    s = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]*)\}",
               lambda m: "[" + ", ".join(bib.get(k.strip(), {"alpha": k})["alpha"]
                                         for k in m.group(2).split(",")) +
               (", " + m.group(1) if m.group(1) else "") + "]", s)
    s = re.sub(r"\\label\{[^}]*\}", "", s)
    s = re.sub(r"\\(?:eq)?ref\{([^}]*)\}", "", s)
    s = re.sub(r"\\[A-Za-z]+", " ", s)
    s = re.sub(r"[{}$\\]", "", s)
    return re.sub(r"\s+", " ", s).strip()


if __name__ == "__main__":
    main()
