# Affine Diameters Near Centers

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/grunbaum-affine-diameters-conjecture
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the `GrunbaumAffineDiametersConjecture` Lean 4.35 + Mathlib library (`2` core theorems — `theoremA` and `theoremB_local` — plus `4` supporting statements: Minkowski center existence and the global and dimensional corollaries, giving `6` of `6` tracked interfaces proved unconditionally in pure-kernel Lean 4, `0` external barriers; zero `sorry` in `Solution.lean` and the audited proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the `6` Palomar Comparator `sorry` placeholders):

1. `exists_minkowskiCenter` (C1): Every compact convex body $K \subset \mathbb{R}^d$ with nonempty interior admits a Minkowski center $p \in K$.
2. `theoremA` (C2, Theorem A): For every $d \ge 3$, every convex body $K \subset \mathbb{R}^d$, and every Minkowski center $p$ of $K$, $p \in \operatorname{int} K$ and $p$ lies on at least $4$ distinct affine diameters.
3. `grunbaumConjecture3` (C3): Grünbaum's interior-point affine diameters conjecture holds for $d = 3$.
4. `theoremB_local` (C4, Theorem B local): For every $d \ge 3$, every convex body $K \subset \mathbb{R}^d$, every Minkowski center $p$ of $K$, and every open neighborhood $U \ni p$, there exists $q \in U \cap \operatorname{int} K$ lying on at least $5$ distinct affine diameters.
5. `theoremB` (C5, Theorem B): For every $d \ge 3$ and every convex body $K \subset \mathbb{R}^d$, there exists $q \in \operatorname{int} K$ lying on at least $5$ distinct affine diameters.
6. `grunbaumConjecture4` (C6): Grünbaum's interior-point affine diameters conjecture holds for $d = 4$.

The general conjecture for $d \ge 5$ remains open and is not claimed.

## Prior Work

- B. Grünbaum, *Measures of symmetry for convex sets*, in *Convexity*, Proc. Sympos. Pure Math. **7** (1963), Section 6.5 (origin of the affine-diameters conjecture, cited via Karasev arXiv:1106.6176 Remark 2.5; original 1963 volume not consulted directly).
- V. L. Klee, *The Critical Set of a Convex Body*, Amer. J. Math. **75** (1953), 178, doi:10.2307/2372627 (https://doi.org/10.2307/2372627; critical set and $r > d - 1 \Rightarrow \ge d + 1$ implication summarized in the Guo–Toth 2018 abstract; Crossref metadata verified). The bound $m \ge r + 1$ on the number of chords divided in the critical ratio is used in Lemma A2 of sources/proof.md, as quoted in Soltan, Result 5.3 (the bound is in the sentence before it, p. 54); original not read. The written proof and the Lean derive the bound by an argument of their own.
- V. P. Soltan and M. C. Nguyen, *On Grünbaum's problem on affine diameters*, Soobshch. Akad. Nauk Gruz. SSR **132** (1988), no. 1, 33–35, Zbl 0674.52002 (https://zbmath.org/4103862; unrestricted general-body continuum-or-three-diameters alternative; zbMATH Open review verified). Its persistence argument for the maximizing diameters is used in Lemma B1 of sources/proof.md (Step 5 of the companion paper), as quoted in Soltan, Result 6.3 (with its proof, pp. 55–56); original not read.
- H. Martini and V. Soltan, *A theorem on affine diameters of convex polytopes*, Acta Sci. Math. (Szeged) **69** (2003), nos. 1–2, 431–440, [Zbl 1049.52003](https://zbmath.org/2099000). [Theorem 1](https://www.acta.hu/download.phtml?id=2728#page=2) assumes that every point of the polytope lies on only finitely many affine diameters. The set of points on an even number then has measure zero. Pages 431–432 were read for this comparison.
- V. Soltan, *Affine diameters of convex bodies—a survey*, Expo. Math. **23** (2005), 47–63, doi:10.1016/j.exmath.2005.01.019 (https://doi.org/10.1016/j.exmath.2005.01.019; Sections 1 and 5–6 and the reference list read in full text). Problem 6.2 (Grünbaum's question listed as open); Section 5 and Result 5.3 (Klee's bound $m \ge r + 1$, used in Lemma A2 of sources/proof.md, in the sentence before Result 5.3, p. 54; three affine diameters at a critical point, p. 54); the p. 54 example of a critical point dividing exactly three chords in the critical ratio, of which the paper's bipyramid is the $d = 3$ case; Result 6.3 with proof (Soltan–Nguyên alternative and the persistence argument used in Lemma B1 of sources/proof.md, Step 5 of the companion paper, pp. 55–56); Problem 6.4 (p. 56).
- M. H. Nguyên, Ph.D. thesis, State University of Moldova, 1990 (in Russian), as reported in Soltan's 2005 survey (p. 56, reference [60]): For $d\ge 3$, every convex $d$-polytope has a continuum of points each on at least five affine diameters. `theoremB` proves, by an argument that does not use the thesis, that for $d \ge 3$ every convex body in $\mathbb{R}^d$, polytopes included, has an interior point on at least five affine diameters. It gives one such point; the continuum of points is not formalized. The thesis itself was not read; the paper uses the report only for $d \ge 3$, as a comparison for polytopes.
- V. V. Makeev, *A kinematic formula for affine diameters and affine medians of a convex set*, J. Math. Sci. **119** (2004), 257–259, doi:10.1023/B:JOTH.0000008767.34024.40 (transl. from Zap. Nauchn. Sem. POMI **280** (2001), 234–238, https://www.mathnet.ru/eng/znsl1482). Theorem 1.1(1): for a convex body with $C^2$ boundary of everywhere positive Gaussian curvature, almost every point of the body lies on a finite odd number of affine diameters. The proof, written out for $n = 2$, uses the disk bundle of the tautological line, a boundary homeomorphism and Sard's theorem. Lemma B10 in sources/proof.md is stated under the standing assumption $d \ge 3$ of that file. The Lean version `parity_of_isolated_local_homeos` on the same disk bundle holds for $d \ge 2$: a continuous map to $\mathbb{R}^d$ that takes the boundary homeomorphically onto the unit sphere and has finitely many zeros, with disjoint open neighborhoods each mapped homeomorphically onto one ball about $0$, has an odd number of zeros. The Lean proves it by an argument of its own in mod 2 singular homology; Theorem 1.1(1) itself is not formalized.
- V. V. Makeev, *Affine diameters and chords of convex compacta*, J. Math. Sci. **131** (2005), no. 1, 5401–5405, doi:10.1007/s10958-005-0413-7 (transl. from Zap. Nauchn. Sem. POMI **299** (2003), https://www.mathnet.ru/eng/znsl1127). For a smooth convex body in $\mathbb{R}^3$, Theorem 2 (p. 254 of the Russian original) gives at least three concurrent affine diameters through the contacts of a circumscribed box. Theorem 3 (p. 255) covers the interior of a topological ball by chords joining boundary points paired by a fixed-point-free involution. Neither theorem bounds the number of concurrent affine diameters from above.
- R. N. Karasev, *Geometric coincidence results from multiplicity of continuous maps*, arXiv:1106.6176 (https://arxiv.org/abs/1106.6176; Remark 2.5 and Theorem 2.4 for strictly convex bodies).
- I. Bárány, D. Hug, and R. Schneider, *Affine diameters of convex bodies*, Proc. Amer. Math. Soc. (2016), arXiv:1403.7158 (https://arxiv.org/abs/1403.7158; affine diameter definition and average counts for polytopes). The polytope case of Grünbaum's conjecture follows from the Introduction and Theorem 1.1: for every $d \ge 2$, every convex polytope with nonempty interior in $\mathbb{R}^d$ has an interior point on at least $d + 1$ affine diameters. For $d = 3$ and $d = 4$, `grunbaumConjecture3` and `grunbaumConjecture4` prove this consequence for every convex body, polytopes included, by another argument; for $d \ge 4$ it also contains the polytope case of `theoremB`. The average count of Theorem 1.1 and the polytope case of the conjecture for $d \ge 5$ are not formalized.
- Q. Guo and G. Toth, *Dual mean Minkowski measures and the Grünbaum conjecture for affine diameters*, Pacific J. Math. **292** (2018), doi:10.2140/pjm.2018.292.117 (https://doi.org/10.2140/pjm.2018.292.117; abstract reviewed in prior-work log, full journal text not consulted).

## Build and Check

```bash
lake build
lake env lean GrunbaumAffineDiametersConjecture/Verify.lean
lake env lean GrunbaumAffineDiametersConjecture/Sanity.lean
```

`lake build` compiles the default Lake targets (`GrunbaumAffineDiametersConjecture`, `Challenge`, and `Solution`). `Verify.lean` prints axioms for the `28` explicitly listed declarations (`6` compared theorems and `22` `Sanity.lean` declarations), and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar Comparator against `comparator.json` after submission.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline after submission.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
