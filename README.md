---
license: other
license_name: polyform-noncommercial-1.0.0
license_link: LICENSE
---

# `ym4d-all13` — Constructive Existence and Positive Mass Gap of Four-Dimensional Quantum Yang–Mills Theory Across All Compact Simple Lie Groups

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.1.0` (22 December 2026)  
**DOI:** [`10.5281/zenodo.25534755`](https://doi.org/10.5281/zenodo.25534755) (Concept DOI: [`10.5281/zenodo.25492461`](https://doi.org/10.5281/zenodo.25492461))  
**Update (22 December 2026 — v2.1.0):** The **second four-dimensional Yang–Mills problem** — constructive linear quark confinement and a strictly positive continuum Wilson-loop string tension $\sigma_{\mathrm{phys}}(G)/\Lambda_{\mathrm{YM}}(G)^2 \ge \kappa_*(G) > 0$ for every compact simple Lie group and center quotient with nontrivial residual center $|Z(\tilde G / C)| \ge 2$, versus dynamical adjoint-gluon perimeter screening for centerless quotients $|Z(\tilde G / C)| = 1$ — is now proved and formally verified alongside two `E172`-independent mass-gap proof routes (`W1` and `W2`) and the self-contained Heatbath-projector Rayleigh closure of `E172` (`175/175` Pure `Lean 4.36.0` theorems across `7` modules, `17` `SMT-LIB 2.6` suites with `125/125` `UNSAT` and `13/13` non-vacuity `SAT` checks).  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` (see [`LICENSE`](LICENSE); all commercial, derivative, and patent rights reserved to Wirkung Inc.)  
**Paper (compiled PDF):** [`paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf`](paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf)  
**LaTeX Source & Markdown Mirror:** [`paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex`](paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex) | [`paper/WIRKUNG_4D_YANG_MILLS_EXISTENCE_AND_MASS_GAP_ALL13_2026.md`](paper/WIRKUNG_4D_YANG_MILLS_EXISTENCE_AND_MASS_GAP_ALL13_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json)

---

## 1. Main Theorem

For **every** compact simple Lie group $G = \tilde G / C$ — all four infinite classical Killing–Cartan series $A_r = \mathrm{SU}(r+1)$ ($r \ge 1$), $B_r = \mathrm{Spin}(2r+1)$ ($r \ge 2$), $C_r = \mathrm{Sp}(r)$ ($r \ge 1$), and $D_r = \mathrm{Spin}(2r)$ ($r \ge 4$), all five exceptional simple Lie groups $G_2, F_4, E_6, E_7, E_8$, and every finite center quotient $G = \tilde G / C$ ($C \le Z(\tilde G)$, including $\mathrm{PSU}(N)$, $\mathrm{SU}(N)/\mathbb{Z}_d$, $\mathrm{SO}(2r+1)$, $\mathrm{PSp}(r)$, $\mathrm{SO}(2r)$, $\mathrm{Ss}(4m)$, $\mathrm{PSO}(2r)$, $E_6/\mathbb{Z}_3$, $E_7/\mathbb{Z}_2$, and $\mathrm{Ad}(\tilde G)$) — the continuum limit $a_N = 2^{-N} \to 0$ of the unshifted four-dimensional Euclidean Wilson lattice gauge theory satisfies all five continuum Osterwalder–Schrader axioms $\mathrm{OS0}$–$\mathrm{OS4}$ with full Euclidean $\mathrm{SO}(4)$ invariance, reconstructs a non-trivial relativistic Wightman quantum field theory on $\mathbb{R}^{1,3}$, and exhibits a strictly positive physical mass gap:

```math
\operatorname{spec}\bigl(H^2 - \mathbf{P}^2\bigr) \subset \{0\} \cup \bigl[m_{\mathrm{phys}}(G)^2,\,\infty\bigr), \qquad \frac{m_{\mathrm{phys}}(G)}{\Lambda_{\mathrm{YM}}(G)} \ge c_*(G) > 0.
```

For the **second four-dimensional Yang–Mills problem** (linear quark confinement and Wilson-loop area law vs. adjoint string breaking across all $G = \tilde G / C$ with $|Z(G)| = |Z(\tilde G)| / |C|$): whenever $|Z(G)| \ge 2$ (nontrivial center $N$-ality, including $10/13$ groups of $\mathcal{G}_{13}$ under mask `0x0DDF = 3551`), $4^K$ surface-area renormalization telescoping and the universal two-loop invariant $b_1(G)/b_0(G)^2 \equiv 102/121$ establish a strictly positive continuum string tension:

```math
\frac{\sigma_{\mathrm{phys}}(G)}{\Lambda_{\mathrm{YM}}(G)^2} \ge \kappa_*(G) > 0,
```

whereas centerless quotients $|Z(G)| = 1$ ($G_2, F_4, E_8$, and every $\mathrm{Ad}(\tilde G) = \tilde G / Z(\tilde G)$) exhibit dynamical adjoint-gluon perimeter screening while preserving $m_{\mathrm{phys}}(G) > 0$. Two independent `E172`-free crossover-to-continuum proof routes (`W1`: $K_{2,2,2} \to \mathrm{PVM}(2) \to \mathrm{P35} \to \text{Shifted-Hankel}$; `W2`: unpinned O'Neill `GeoFull` $\ge 20/81$, defective Bakry–Émery, $Q_8$ holonomy, and lifted-Cheeger amplification) provide orthogonal constructive closures of the mass gap.

---

## 2. Origin & Clean-Room Verification Archive

All theorems, algebraic reductions, exact rational witnesses, and supporting mathematical and computational libraries originate exclusively from **Wirkung Inc.** (`https://wirku.ng`), authored by David Tom Foss. Proprietary internal discovery software and architecture remain private and are not disclosed in this repository.

Following the clean-room kernel-replay standard of [`wirkung-research/formal-math`](https://github.com/wirkung-research/formal-math), this repository contains strictly the self-contained mathematical paper and independently replayable formal proof artifacts (Pure `Lean 4.36.0` `Init`-core modules with zero Mathlib, zero `Classical.choice`, zero `sorry`, plus standalone `SMT-LIB 2.6` `UNSAT` proof obligations and zero-float JSON certificates):

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled publication PDF (`Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf`), complete AMS LaTeX source (`14/14` clean references), and Markdown mirror. |
| [`proofs/`](proofs/) | Zero-Choice Pure `Lean 4.36.0` `Init`-core formal proof packages (`Ym4dTrue4dWilsonCore.lean` `42` theorems, `Ym4dAll13AkltCore.lean` `43` theorems, `QrsiFr05TheoremUCore.lean` `10` theorems, `Ym4dAllCompactSimpleLieCore.lean` `24` theorems, `Ym4dCartanGramAndQuotientSubspectrumCore.lean` `31` theorems, `Ym4dConfinementAreaLawAndAltPathsCore.lean` `12` theorems, `Ym4dConfinementAndAltPathsCore.lean` `13` theorems; `175/175` public theorems across `7` modules with `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` Mathlib) verified by `leanchecker-paranoid` (`lean-toolchain: leanprover/lean4:v4.36.0`). |
| [`smt2/`](smt2/) | `17` standalone `SMT-LIB 2.6` `UNSAT` proof suites replayed by `Z3 4.15.4` (`121` `UNSAT` checks + non-vacuity `SAT` checks) and `Bitwuzla` (`4` exhaustive `QF_BV` `UNSAT` checks), totaling `125/125` `UNSAT` obligations. |
| [`certs/`](certs/) | `6` clean zero-float JSON theorem certificates (including the `131`-group rank-`1024` all-compact-simple $G$ and center-quotient dossier) and unified verification manifest. |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`scripts/verify_catalog.py`](scripts/verify_catalog.py) | End-to-end replay script (`lean` + `leanchecker-paranoid`, `z3` + `bitwuzla`, clean-room `engine_files === 0` and SHA-256 Merkle root audit). |

---

## 3. Independent Replay

```sh
# Replay all 7 Pure Lean 4.36.0 Init-core modules (175 theorems), all 17 SMT-LIB 2.6 UNSAT suites (125 checks), and CATALOG.json Merkle root
./verify_all.sh
```

To recompile the PDF directly from source:

```sh
pdflatex -interaction=nonstopmode paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex
pdflatex -interaction=nonstopmode paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex
```

---

## 4. Citation

```bibtex
@misc{foss2026ym4dallg,
  author       = {Foss, David Tom},
  title        = {Constructive Existence and Positive Mass Gap of Four-Dimensional Quantum Yang--Mills Theory Across All Compact Simple Lie Groups},
  howpublished = {Wirkung Inc.},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25534755},
  url          = {https://doi.org/10.5281/zenodo.25534755}
}
```
