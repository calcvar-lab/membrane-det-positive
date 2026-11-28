/* Visual Paper — the interactive figures of "The 3D–2D passage under the constraint det ∇u > 0".
   Each figure is a block of the text (placed by build/build.py, FIGURES), drawn in SVG with no
   library. The figures illustrate the text; they are not part of the article. */
(function () {
  "use strict";
  var VP = window.VP, P = VP.P, esc = VP.esc;
  var NS = "http://www.w3.org/2000/svg";
  function refText(key, word) {
    var n = (P.labels || {})[key];
    n = n === undefined ? "?" : String(n).replace(/[{}$]/g, "");
    return word ? word + " " + n : n;
  }

  /* ---------- SVG helpers ---------- */
  function el(name, attrs, parent) {
    var e = document.createElementNS(NS, name);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(e);
    return e;
  }
  function clear(svg) { while (svg.firstChild) svg.removeChild(svg.firstChild); }
  function defs(svg) {
    var d = el("defs", {}, svg);
    [["arrow", "var(--fg)"], ["arrowAcc", "var(--accent)"], ["arrowOk", "var(--ok)"], ["arrowMuted", "var(--muted)"]].forEach(function (a) {
      var m = el("marker", { id: a[0] + svg.id, viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, d);
      el("path", { d: "M0,0 L10,5 L0,10 z", style: "fill:" + a[1] }, m);
    });
  }
  function arrow(svg, x1, y1, x2, y2, kind, width) {
    return el("line", { x1: x1, y1: y1, x2: x2, y2: y2, style: "stroke:" + ({ arrowAcc: "var(--accent)", arrowOk: "var(--ok)", arrowMuted: "var(--muted)" }[kind] || "var(--fg)") + ";stroke-width:" + (width || 1.6),
      "marker-end": "url(#" + (kind || "arrow") + svg.id + ")" }, svg);
  }
  function text(svg, x, y, s, extra) {
    var t = el("text", Object.assign({ x: x, y: y }, extra || {}), svg);
    t.textContent = s;
    return t;
  }

  /* ---------- Figure 1: the thin layer ---------- */
  function figLayer() {
    var svg = document.getElementById("fig-layer");
    var eps = parseFloat(document.getElementById("eps").value);
    document.getElementById("eps-out").textContent = "ε = " + eps.toFixed(2);
    clear(svg); defs(svg);
    var H = 260;
    // reference layer
    var x0 = 30, x1 = 320, yc = 150, th = eps * H;
    el("rect", { x: x0, y: yc - th / 2, width: x1 - x0, height: th, class: "bandfill" }, svg);
    el("line", { x1: x0, y1: yc, x2: x1, y2: yc, class: "muted-ink", "stroke-dasharray": "4 4" }, svg);
    text(svg, x0, yc + th / 2 + 22, "S × ]−ε/2, ε/2[  (section)", { style: "font-size:13px" });
    text(svg, x0, 40, "reference layer", { style: "font-size:13px;fill:var(--muted)" });
    // deformed layer
    function psi(s) { return [400 + 290 * s, 175 - 85 * Math.sin(Math.PI * s) + 25 * Math.sin(3 * Math.PI * s)]; }
    function dpsi(s) { return [290, -85 * Math.PI * Math.cos(Math.PI * s) + 75 * Math.PI * Math.cos(3 * Math.PI * s)]; }
    function h(s) { // unit normal turned by a smooth angle: transverse to the curve
      var d = dpsi(s), n = Math.hypot(d[0], d[1]); var a = 0.35 * Math.sin(2 * Math.PI * s);
      var nx = -d[1] / n, ny = d[0] / n; // rotate tangent by +90 (screen coordinates)
      return [Math.cos(a) * nx - Math.sin(a) * ny, Math.sin(a) * nx + Math.cos(a) * ny];
    }
    var top = [], bot = [], mid = [];
    for (var i = 0; i <= 80; i++) {
      var s = i / 80, P = psi(s), v = h(s);
      top.push([P[0] + v[0] * th / 2, P[1] + v[1] * th / 2]);
      bot.push([P[0] - v[0] * th / 2, P[1] - v[1] * th / 2]);
      mid.push(P);
    }
    var poly = top.concat(bot.reverse()).map(function (p) { return p[0].toFixed(1) + "," + p[1].toFixed(1); }).join(" ");
    el("polygon", { points: poly, class: "bandfill" }, svg);
    el("polyline", { points: mid.map(function (p) { return p[0].toFixed(1) + "," + p[1].toFixed(1); }).join(" "), class: "ink", "stroke-width": 2.4 }, svg);
    for (var k = 1; k < 8; k++) {
      var s2 = k / 8, Q = psi(s2), w = h(s2);
      arrow(svg, Q[0], Q[1], Q[0] + 34 * w[0], Q[1] + 34 * w[1], "arrowAcc", 1.4);
    }
    text(svg, 400, 40, "φε(x,t) = ψ(x) + t h(x)", { style: "font-size:13px;fill:var(--muted)" });
    text(svg, 600, 285, "ψ = πε φε (dark curve), h (arrows)", { style: "font-size:12px;fill:var(--muted)", "text-anchor": "middle" });
    arrow(svg, 335, 150, 385, 150, "arrowMuted", 1.2);
  }

  /* ---------- Figure 2: the half-space of admissible third columns ---------- */
  function figDet() {
    var svg = document.getElementById("fig-det");
    var g = parseFloat(document.getElementById("gap").value) * Math.PI / 180;
    var a = parseFloat(document.getElementById("zeta").value) * Math.PI / 180;
    clear(svg); defs(svg);
    var cx = 210, cy = 200, sc = 120;
    function P(v) { // oblique projection of R^3
      return [cx + sc * (0.94 * v[0] - 0.55 * v[1]), cy - sc * (v[2] - 0.0 * v[0] - 0.32 * v[1] - 0.18 * v[0])];
    }
    var x1 = [1, 0, 0], x2 = [Math.cos(g), Math.sin(g), 0];
    var n = [0, 0, Math.sin(g)];
    var b = [x1[0] + x2[0], x1[1] + x2[1], 0], bl = Math.hypot(b[0], b[1]); b = [b[0] / bl, b[1] / bl, 0];
    // plane spanned by xi1, xi2 (a patch)
    var perp = [-b[1], b[0], 0];
    var corners = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(function (q) {
      return P([q[0] * b[0] + q[1] * perp[0], q[0] * b[1] + q[1] * perp[1], 0]);
    });
    el("polygon", { points: corners.map(function (p) { return p.join(","); }).join(" "), style: "fill:var(--accent-soft);stroke:var(--line)" }, svg);
    // circle of directions of zeta, in the plane spanned by b and e3
    var up = [], down = [];
    for (var i = 0; i <= 60; i++) {
      var t = Math.PI * i / 60;
      up.push(P([Math.cos(t) * b[0], Math.cos(t) * b[1], Math.sin(t)]));
      down.push(P([Math.cos(t) * b[0], Math.cos(t) * b[1], -Math.sin(t)]));
    }
    var O = P([0, 0, 0]);
    var good = Math.sin(g) > 1e-9;
    el("polygon", { points: [O].concat(up).map(function (p) { return p.join(","); }).join(" "), class: good ? "okfill" : "badfill" }, svg);
    el("polygon", { points: [O].concat(down).map(function (p) { return p.join(","); }).join(" "), class: "badfill" }, svg);
    var X1 = P(x1), X2 = P(x2);
    arrow(svg, O[0], O[1], X1[0], X1[1], "arrow", 2);
    arrow(svg, O[0], O[1], X2[0], X2[1], "arrow", 2);
    text(svg, X1[0] + 6, X1[1] + 14, "ξ₁");
    text(svg, X2[0] + 6, X2[1] - 6, "ξ₂");
    if (good) {
      var N = P([0, 0, 0.9 * Math.sin(g) + 0.0001]);
      arrow(svg, O[0], O[1], N[0], N[1], "arrowAcc", 2);
      text(svg, N[0] + 6, N[1], "ξ₁∧ξ₂", { style: "fill:var(--accent);font-size:13px" });
    }
    var z = [Math.cos(a) * b[0] * 0.85, Math.cos(a) * b[1] * 0.85, Math.sin(a) * 0.85];
    var Z = P(z);
    var det = Math.sin(g) * Math.sin(a) * 0.85;
    arrow(svg, O[0], O[1], Z[0], Z[1], det > 1e-9 ? "arrowOk" : "arrow", 2.4);
    text(svg, Z[0] + 6, Z[1] - 4, "ζ", { style: "font-weight:600" });
    var out = "det(ξ | ζ) = ⟨ξ₁∧ξ₂, ζ⟩ = " + det.toFixed(3) + "\n";
    out += det > 1e-9 ? "W(ξ | ζ) < +∞" : "W(ξ | ζ) = +∞ by (H₂)";
    out += "\n" + (good ? "W₀(ξ) < +∞  (rank ξ = 2)" : "ξ₁ ∥ ξ₂: W₀(ξ) = +∞  (Lemma " + refText("lem:W0") + " (iii))");
    var r = document.getElementById("det-readout");
    r.textContent = out; r.style.whiteSpace = "pre-line";
  }

  /* ---------- Figure 3: folds ---------- */
  function figFold() {
    var svg = document.getElementById("fig-fold");
    var th = parseFloat(document.getElementById("hinge").value) * Math.PI / 180;
    clear(svg); defs(svg);
    var cx = 210, cy = 210, R = 150;
    function S(v, r) { return [cx + r * v[0], cy - r * v[1]]; } // math -> screen
    // admissible sector: directions phi in ]0, pi - th[
    var open = Math.PI - th;
    if (open > 1e-6) {
      var pts = [[cx, cy]];
      for (var i = 0; i <= 50; i++) { var f = open * i / 50; pts.push(S([Math.cos(f), Math.sin(f)], 120)); }
      el("polygon", { points: pts.map(function (p) { return p.join(","); }).join(" "), class: "okfill" }, svg);
    }
    // images of the two triangles
    var ri = [1, 0], rj = [-Math.cos(th), Math.sin(th)];
    var A = S(ri, R), B = S(rj, R);
    el("line", { x1: cx, y1: cy, x2: A[0], y2: A[1], class: "ink", "stroke-width": 4 }, svg);
    el("line", { x1: cx, y1: cy, x2: B[0], y2: B[1], class: "ink", "stroke-width": 4 }, svg);
    text(svg, A[0] - 30, A[1] + 22, "ψ(Tᵢ)");
    text(svg, B[0] + (th < Math.PI / 2 ? 0 : -10), B[1] + (th < 2.6 ? -10 : 26), "ψ(Tⱼ)");
    el("circle", { cx: cx, cy: cy, r: 4, style: "fill:var(--fg)" }, svg);
    // normals: n+ = rot90(xi2_i) with xi2_i = ri; n- = rot90(xi2_j) with xi2_j = -rj
    var np = [0, 1], nm = [Math.sin(th), Math.cos(th)];
    var M1 = S(ri, 85), M2 = S(rj, 85);
    arrow(svg, M1[0], M1[1], M1[0] + 55 * np[0], M1[1] - 55 * np[1], "arrowAcc", 2);
    text(svg, M1[0] + 6, M1[1] - 58, "n⁺", { style: "fill:var(--accent)" });
    arrow(svg, M2[0], M2[1], M2[0] + 55 * nm[0], M2[1] - 55 * nm[1], "arrowAcc", 2);
    text(svg, M2[0] + 55 * nm[0] + 4, M2[1] - 55 * nm[1] - 4, "n⁻", { style: "fill:var(--accent)" });
    var nu = [np[0] + nm[0], np[1] + nm[1]], nl = Math.hypot(nu[0], nu[1]);
    var out;
    if (nl > 1e-6) {
      var Nu = S([nu[0] / nl, nu[1] / nl], 110);
      arrow(svg, cx, cy, Nu[0], Nu[1], "arrowOk", 2.6);
      text(svg, Nu[0] + 6, Nu[1] - 4, "ν", { style: "fill:var(--ok);font-weight:600" });
      out = "hinge angle " + Math.round(th * 180 / Math.PI) + "°\nopening of the admissible sector " + Math.round(open * 180 / Math.PI) + "°\nν = n⁺/|n⁺| + n⁻/|n⁻| ≠ 0";
    } else {
      out = "hinge angle 180°: fold\nn⁻ = −n⁺, the admissible sector is empty\nno continuous field g with det(∇ψ | g) > 0";
    }
    var r = document.getElementById("fold-readout");
    r.textContent = out; r.style.whiteSpace = "pre-line";
    text(svg, 12, 24, "section perpendicular to the common edge", { style: "font-size:12px;fill:var(--muted)" });
  }

  /* ---------- Figure 4: proof map ---------- */
  var NODES = [
    { id: "HWG", x: 80, y: 40, cited: true, label: "Hopf, Whitney–Graustein", info: "Rotation index of simple closed curves and classification of regular closed plane curves, cited and used in Lemma " + refText("lem:equator") + ". Formalized in Lean.", lean: ["BenBelgacemBennequin.hopf_umlaufsatz", "BenBelgacemBennequin.whitney_graustein"] },
    { id: "WHIT", x: 260, y: 40, ref: "th:whitney", word: "Theorem", label: "Whitney: typical maps", info: "Typical maps of the plane are dense for the C¹ convergence on compact sets.", lean: ["BenBelgacemBennequin.whitneyTypicalDensity_proof"] },
    { id: "ZF", x: 450, y: 40, ref: "prop:Zfacts", word: "Proposition", label: "properties of 𝒵f", info: "Rank-one inequality and local Lipschitz continuity in the interior of the domain, mean-value inequality, finiteness from the finiteness on injective matrices. Quoted from the Homogenization paper and formalized there.", lean: ["Homogenization.Zenvelopefacts_i_paper", "Homogenization.meanZaff", "Homogenization.lemmaree"] },
    { id: "REL", x: 660, y: 40, ref: "th:relax", word: "Theorem", label: "relaxation theorem", info: "The weak relaxation of ∫ f(∇u) is ∫ 𝒵f(∇u) when f is p-coercive and 𝒵f has p-growth. Its formal proof uses the theorems of Acerbi–Fusco and Dacorogna, formalized for m = 3, N = 2.", lean: ["Det3D2D.Bridge.citedGeneralThRelax_3x2_proof"] },
    { id: "MICH", x: 880, y: 40, ref: "th:michael", word: "Theorem", label: "Michael selection", info: "A lower semicontinuous multifunction with nonempty closed convex values on a compact metric space has a continuous selection through every point.", lean: ["Det3D2D.Michael.exists_selection_through"] },
    { id: "CONE", x: 80, y: 150, ref: "th:cone", word: "Theorem", label: "smoothing a conical vertex", info: "An injective cone with positive Jacobian away from its vertex is equal, far from the vertex, to a C¹ immersion which is linear near the vertex, with Jacobian and gradient bounds independent of the radius.", lean: ["BenBelgacemBennequin.exists_vertex_smoothing"] },
    { id: "GE", x: 260, y: 150, ref: "th:GE", word: "Theorem", label: "approximation by immersions", info: "Every C¹ map is a W^{1,p}(S)-limit of C¹ immersions on the closure of S (Gromov–Eliashberg).", lean: ["BenBelgacemBennequin.gromovEliashbergBis_proof"] },
    { id: "Z", x: 450, y: 150, ref: "prop:Z", word: "Proposition", label: "finite 𝒵f: 𝒬f = 𝒵f", info: "If 𝒵f is finite, it is continuous, quasiconvex and rank-one convex, and 𝒬f = 𝒵f.", lean: ["MembraneDetPos.Article.prop_Z"] },
    { id: "W0", x: 660, y: 150, ref: "lem:W0", word: "Lemma", label: "properties of W₀", info: "W₀ is p-coercive and continuous, infinite exactly where ξ₁∧ξ₂ = 0, and has p-growth on {|ξ₁∧ξ₂| ≥ α}.", lean: ["MembraneDetPos.Article.lem_W0"] },
    { id: "INT", x: 880, y: 150, ref: "prop:W0interchange", word: "Proposition", label: "interchange for W₀", info: "∫ W₀(F) is the infimum of ∫ W(F | φ) over continuous fields φ with det(F | φ) ≥ 1/(j+1).", lean: ["Det3D2D.Sec3.lintegral_W0_eq_iInf", "Det3D2D.iInf_lintegral_contSelAE_eq_iUnion"] },
    { id: "BBB", x: 80, y: 260, ref: "th:bbb", word: "Theorem", label: "Ben Belgacem–Bennequin", info: "A locally injective piecewise affine map is a W^{1,p}-limit of C¹ immersions with Jacobian ≥ δ on the closure of S, δ independent of n.", lean: ["Det3D2D.Bridge.citedBenBelgacemBennequin_proof"] },
    { id: "DEN", x: 260, y: 260, ref: "th:density", word: "Theorem", label: "density of Aff_li", info: "Locally injective piecewise affine maps are strongly dense in W^{1,p}(S;ℝ³) for a Lipschitz domain S.", lean: ["Det3D2D.Bridge.citedTh43_of_local_proof"] },
    { id: "ZG", x: 450, y: 260, ref: "cor:ZW0", word: "Corollary", label: "𝒬W₀ = 𝒵W₀", info: "Under (H₃), 𝒵W₀ has p-growth (Proposition " + refText("prop:ZW0growth") + "), is finite, continuous, quasiconvex and rank-one convex, and 𝒬W₀ = 𝒵W₀.", lean: ["MembraneDetPos.Article.cor_ZW0", "BenBelgacemBennequin.thExample_mNplus1_membrane_of_Hyp3"] },
    { id: "IBAR", x: 660, y: 260, ref: "prop:Ibar", word: "Proposition", label: "Ī = ∫ 𝒵W₀(∇·)", info: "The relaxation of ψ ↦ ∫ W₀(∇ψ) for the Lᵖ convergence is ∫ 𝒵W₀(∇ψ).", lean: ["Det3D2D.Sec3.Ibar_eq_integral_ZW"] },
    { id: "IMM", x: 880, y: 260, ref: "prop:immersion", word: "Proposition", label: "recovery on immersions", info: "For a C¹ immersion ψ, limsup 𝓘_ε(ψ) ≤ ∫ W₀(∇ψ), with recovery sequences ψ(x) + εt g(x).", lean: ["Det3D2D.Sec3.limsup_energyRed_le_I0"] },
    { id: "DIFF", x: 80, y: 370, ref: "prop:diffaff", word: "Proposition", label: "Ī_diff ≤ Ī_aff", info: "Theorem " + refText("th:bbb") + " and dominated convergence transfer the bounds from immersions to locally injective piecewise affine maps.", lean: ["Det3D2D.Sec3.IdiffStar_le_IAffLi", "Det3D2D.Sec3.exists_Cstar_near_of_AffLi"] },
    { id: "LAM", x: 260, y: 370, ref: "prop:laminate", word: "Proposition", label: "laminations, ℛW₀", info: "Laminations inside the triangles keep the local injectivity and give Ī_aff(ψ) ≤ ∫ ℛW₀(∇ψ).", lean: ["Det3D2D.Sec3.IAffLi_le_Renv", "Det3D2D.Sec3.exists_lam_step"] },
    { id: "LIM", x: 660, y: 370, ref: "prop:liminf", word: "Proposition", label: "lower bound", info: "Ī ≤ Γ-liminf 𝓘_ε: slices of the rescaled maps converge in Lᵖ and W₀ ≤ W(∇'u | ε⁻¹∂₃u).", lean: ["Det3D2D.Sec3.Ibar_le_GammaLiminf"] },
    { id: "LS", x: 880, y: 370, ref: "prop:limsupdiff", word: "Proposition", label: "Γ-limsup ≤ Ī_diff", info: "The Γ-upper limit is lower semicontinuous and bounded by 𝓘 on immersions.", lean: ["Det3D2D.Sec3.gammaLimsup_energyRed_le_IdiffStar"] },
    { id: "EQ", x: 170, y: 460, ref: "th:equality", word: "Theorem", label: "Ī = Ī_diff", info: "Ī ≤ Ī_diff ≤ Ī_aff ≤ relaxation of ∫ ℛW₀ ≤ Ī, by density and ℛW₀ ≤ W₀.", lean: ["Det3D2D.Sec3.Ibar_eq_IdiffStar"] },
    { id: "RED", x: 660, y: 460, ref: "th:reduced", word: "Theorem", label: "reduced Γ-convergence", info: "𝓘_ε Γ-converges to ∫ 𝒵W₀(∇·) for the Lᵖ topology.", lean: ["MembraneDetPos.Article.th_reduced"] },
    { id: "MAIN", x: 420, y: 530, ref: "th:main", word: "Theorem", main: true, label: "Γ(π)-limit and 𝒬W₀ = 𝒵W₀", info: "Rescaling (Lemma " + refText("lem:rescale") + "), Propositions " + refText("prop:gpliminf") + " and " + refText("prop:gplimsup") + ", and Corollary " + refText("cor:ZW0") + ".", lean: ["MembraneDetPos.mainTheorem"] }
  ];
  var EDGES = [["HWG", "CONE"], ["CONE", "BBB"], ["WHIT", "GE"], ["GE", "DEN"], ["ZF", "Z"], ["Z", "ZG"], ["W0", "ZG"], ["ZG", "IBAR"], ["REL", "IBAR"], ["W0", "IBAR"],
    ["MICH", "INT"], ["INT", "IMM"], ["IMM", "LS"], ["BBB", "DIFF"], ["W0", "DIFF"], ["DIFF", "EQ"], ["LAM", "EQ"], ["DEN", "EQ"], ["W0", "LAM"],
    ["IBAR", "RED"], ["LIM", "RED"], ["LS", "RED"], ["EQ", "RED"], ["RED", "MAIN"], ["ZG", "MAIN"]];
  function figDag() {
    var svg = document.getElementById("fig-dag");
    clear(svg); defs(svg);
    var byId = {};
    NODES.forEach(function (n) { byId[n.id] = n; });
    var W = 150, Hh = 44;
    var edgeEls = [];
    EDGES.forEach(function (e) {
      var a = byId[e[0]], b = byId[e[1]];
      var x1 = a.x, y1 = a.y + Hh / 2, x2 = b.x, y2 = b.y - Hh / 2;
      if (b.y <= a.y) { y1 = a.y; y2 = b.y; x1 = a.x + (b.x > a.x ? W / 2 : -W / 2); x2 = b.x + (b.x > a.x ? -W / 2 : W / 2); }
      var my = (y1 + y2) / 2;
      var p = el("path", { d: "M" + x1 + "," + y1 + " C" + x1 + "," + my + " " + x2 + "," + my + " " + x2 + "," + y2, class: "edge", "marker-end": "url(#arrowMuted" + svg.id + ")" }, svg);
      p.dataset.from = e[0]; p.dataset.to = e[1];
      edgeEls.push(p);
    });
    NODES.forEach(function (n) {
      var g = el("g", { class: "node" + (n.cited ? " cited" : "") + (n.main ? " main" : ""), tabindex: 0, role: "button" }, svg);
      el("rect", { x: n.x - W / 2, y: n.y - Hh / 2, width: W, height: Hh }, g);
      var title = n.ref ? refText(n.ref, n.word) : "cited";
      var t1 = el("text", { x: n.x, y: n.y - 8, style: "font-weight:600" }, g); t1.textContent = title;
      var t2 = el("text", { x: n.x, y: n.y + 10, style: "font-size:10.5px" }, g); t2.textContent = n.label;
      function select() {
        var all = svg.querySelectorAll(".node"); for (var i = 0; i < all.length; i++) all[i].classList.remove("sel");
        g.classList.add("sel");
        edgeEls.forEach(function (p) { p.classList.toggle("hl", p.dataset.from === n.id || p.dataset.to === n.id); });
        var box = document.getElementById("dag-info");
        var html = "<h3>" + (n.ref ? refText(n.ref, n.word) + ". " : "") + n.label + "</h3><p>" + n.info + "</p>";
        if (n.ref) html += '<p class="small">' + VP.refLink(n.ref, esc(refText(n.ref, n.word))) + ' in the text.</p>';
        if (n.lean) html += '<p class="small">Lean:</p><p class="lean">' + n.lean.map(function (d) { return "<code>" + esc(d) + "</code>"; }).join("<br>") + "</p>";
        if (n.cited) html += '<p class="small">Classical result cited in the article.</p>';
        box.innerHTML = html;
      }
      g.addEventListener("click", select);
      g.addEventListener("keydown", function (ev) { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); select(); } });
    });
  }

  /* ---------- Figure 5: edge bands and vertex disks ---------- */
  function figEdge() {
    var svg = document.getElementById("fig-edge");
    var n = parseInt(document.getElementById("nstep").value, 10);
    clear(svg); defs(svg);
    var sm = [60, 160], sp = [360, 160], L = 300, top = [210, 30], bot = [230, 290];
    el("polygon", { points: [sm, sp, top].map(function (p) { return p.join(","); }).join(" "), style: "fill:none;stroke:var(--muted)" }, svg);
    el("polygon", { points: [sm, sp, bot].map(function (p) { return p.join(","); }).join(" "), style: "fill:none;stroke:var(--muted)" }, svg);
    var c = 0.32, e1 = L / 8, en = e1 / n;
    function rho(s) { return s <= 1 ? s : (s <= 2 ? s - (s - 1) * (s - 1) / 2 : 1.5); }
    // rhombus
    el("polygon", { points: [sm, [sm[0] + L / 2, sm[1] - c * L / 2], sp, [sm[0] + L / 2, sm[1] + c * L / 2]].map(function (p) { return p.join(","); }).join(" "), style: "fill:none;stroke:var(--accent);stroke-dasharray:3 3" }, svg);
    var up = [], lo = [];
    for (var i = 0; i <= 120; i++) {
      var x1 = L * i / 120, d = Math.min(x1, L - x1), f = c * en * rho(d / en);
      up.push([sm[0] + x1, sm[1] - f]); lo.push([sm[0] + x1, sm[1] + f]);
    }
    el("polygon", { points: up.concat(lo.reverse()).map(function (p) { return p[0].toFixed(1) + "," + p[1].toFixed(1); }).join(" "), class: "bandfill" }, svg);
    el("line", { x1: sm[0], y1: sm[1], x2: sp[0], y2: sp[1], class: "ink", "stroke-width": 1.6 }, svg);
    el("circle", { cx: sm[0], cy: sm[1], r: en, class: "diskfill" }, svg);
    el("circle", { cx: sp[0], cy: sp[1], r: en, class: "diskfill" }, svg);
    text(svg, sm[0] - 30, sm[1] + 5, "s⁻"); text(svg, sp[0] + 10, sp[1] + 5, "s⁺");
    text(svg, top[0] - 10, top[1] + 30, "Tᵢ"); text(svg, bot[0] - 6, bot[1] - 30, "Tⱼ");
    text(svg, 12, 20, "n = " + n + ":  band width ≤ 2c εₙ, disks of radius εₙ = ε₁/n", { style: "font-size:12px;fill:var(--muted)" });
  }


  /* ---------- blocks of the text ---------- */
  var CONTROLS = {
    layer: '<div class="ifig-ctl"><label>thickness ε<input type="range" id="eps" min="0.02" max="0.45" step="0.01" value="0.3"></label><output id="eps-out"></output></div>',
    det: '<div class="ifig-ctl"><label>angle between ξ₁ and ξ₂<input type="range" id="gap" min="0" max="90" step="1" value="70"></label>' +
      '<label>direction of ζ<input type="range" id="zeta" min="0" max="360" step="1" value="40"></label></div><p class="ifig-out" id="det-readout"></p>',
    fold: '<div class="ifig-ctl"><label>hinge angle between the images of two adjacent triangles<input type="range" id="hinge" min="0" max="180" step="1" value="60"></label></div><p class="ifig-out" id="fold-readout"></p>',
    dag: '',
    edge: '<div class="ifig-ctl"><label>step n of the construction<input type="range" id="nstep" min="1" max="8" step="1" value="1"></label></div>'
  };
  var SVG = {
    layer: '<svg id="fig-layer" viewBox="0 0 720 300" role="img" aria-label="Cross-section of a thin layer and of its deformation"></svg>',
    det: '<svg id="fig-det" viewBox="0 0 420 340" role="img" aria-label="The half-space of admissible third columns"></svg>',
    fold: '<svg id="fig-fold" viewBox="0 0 420 340" role="img" aria-label="Two adjacent triangles, their normals and the common admissible directions"></svg>',
    dag: '<svg id="fig-dag" viewBox="0 0 980 560" role="img" aria-label="Dependency graph of the proof"></svg>',
    edge: '<svg id="fig-edge" viewBox="0 0 420 300" role="img" aria-label="Bands around an edge and disks around its endpoints"></svg>'
  };
  function block(id) {
    var f = P.figures[id];
    if (!f || !SVG[id]) return "";
    var wide = id === "dag";
    var fig = '<figure class="ifig" id="ifig-' + id + '"><p class="ifig-k sc">Interactive figure</p>' +
      '<p class="ifig-t">' + f.title + '</p>' + SVG[id] +
      (wide ? '<div class="ifig-info" id="dag-info" aria-live="polite"><p class="small">Select a result.</p></div>' : "") +
      '<figcaption>' + f.caption + '</figcaption></figure>' + (f.note ? '<div class="ifig-note">' + f.note + '</div>' : "");
    return '<div class="blk ifig-blk' + (wide ? " wide" : "") + '" id="fig-' + id + '-blk" data-fig="' + id + '">' +
      '<div class="tx">' + fig + '</div><aside class="mg">' + CONTROLS[id] + '</aside></div>';
  }
  function on(id, f) { var e = document.getElementById(id); if (e) e.addEventListener("input", f); }
  function mount() {
    var draw = { layer: figLayer, det: figDet, fold: figFold, dag: figDag, edge: figEdge };
    Object.keys(draw).forEach(function (k) { if (document.getElementById("fig-" + k)) draw[k](); });
    on("eps", figLayer); on("gap", figDet); on("zeta", figDet); on("hinge", figFold); on("nstep", figEdge);
  }
  VP.figures = { block: block, mount: mount };
})();
