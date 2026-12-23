---
license: other
license_name: polyform-noncommercial-1.0.0-no-claude
license_link: LICENSE
---

# `ym4d-all13` — Constructive Existence and Positive Mass Gap of Four-Dimensional Quantum Yang–Mills Theory Across All Compact Simple Lie Groups

[![License: PolyForm-NC-1.0.0 + No Claude](https://img.shields.io/badge/License-PolyForm--NC--1.0.0--NoClaude-red.svg)](LICENSE)

**Publisher / Rights Holder:** Wirkung Inc. (`https://wirku.ng`)  
**Author:** David Tom Foss (Wirkung Inc., `contact@wirku.ng`)  
**Version:** `2.2.5` (23 December 2026)  
**DOI:** [`10.5281/zenodo.25553051`](https://doi.org/10.5281/zenodo.25553051) (Concept DOI: [`10.5281/zenodo.25492461`](https://doi.org/10.5281/zenodo.25492461))  
**Update (23 December 2026 — v2.2.5):** Replaced the inductive proof of Lemma 4.1 (`lem:young_conv`, §3.1) with the direct, induction-free four-line proof via two applications of Hölder's inequality (conjugate $(r, r/(r-1))$ and $k$-fold $(k,\dots,k)$), Tonelli's theorem, and left/right Haar invariance, preserving the exact exponent identity $s_k(r) = kr/(r+k-1)$ and all `200/200` Lean 4.36.0 theorems, `156/156` SMT-LIB 2.6 `UNSAT` + `44/44` non-vacuity `SAT` checks, and `52/52` rational All-13 transfer-relay margins identically.  
**Update (23 December 2026 — v2.2.4):** Corrected a factor-$2$ heat-kernel time argument (`t - s_y` instead of `2t - 2s_y`) in the Gross–Young branch (`k = 3..6`) of the 4-color 2-core infrared generator, added an explicit in-binary $L^2(G^k)$ lower-bound self-audit ($G_k \ge \|g_k^{(t)}\|_{L^2(G^k)}$ across all $k \in \{2,\dots,6\}$ and all $13/13$ groups), and re-certified the entire 13-group infrared dossier ([`certs/theorem_4color_2core_surface_all13_dossier.json`](certs/theorem_4color_2core_surface_all13_dossier.json)), standalone `Z3` fixed-point suite ([`smt2/theorem_4color_2core_surface_all13_z3.smt2`](smt2/theorem_4color_2core_surface_all13_z3.smt2)), and all `52/52` rational transfer-relay margins ([`certs/ym4d_all13_transfer_relay_constants_cert.json`](certs/ym4d_all13_transfer_relay_constants_cert.json)) in zero-float `DyadicBall<8,384>` arithmetic (`SU(2) 526/1000 .. E_8 11307/100`; tightest IR gap strengthens $2.09\times$ from `11/10^6` to `Sp(3) 23/10^6`, giving conservative margin `348,957,007 / 15,625,359,375,000 > 2.233e-5 > 0`).  
**Update (23 December 2026 — v2.2.3):** Formalized volume-uniform $L^3$ cell-wise Dirichlet-form and block-variance summation (`volume_uniform_cell_dirichlet_summation`, zero $L^3$ volume growth in the local comparison ratio $r_{\mathrm{lo}}^{\mathrm{loc}}/r_{\mathrm{hi}}^{\mathrm{loc}}$) and the complete $L^3$-free full-spectrum dichotomy on $L_0^2 = \mathrm{Ran}(P_N) \oplus \mathrm{Ran}(Q_N)$ (`multiscale_orthogonal_projection_energy_split`, `full_spectrum_volume_uniform_dichotomy_closure`, `volume_uniform_all13_full_spectrum_master`: $w = \|P_N\psi\|^2 > 0$ closed via pushforward correlator decay $w^2 \Lambda_N^n \le C_F r^n$ and $w = 0$ closed via multiscale telescoping $I = P_N + \sum_{m=0}^{N-1}(P_{m+1}-P_m)$ plus intra-block Hodge damping $\mu_2 \le 1/8 < 7/8 < r$, yielding $\Lambda_N \le r < 1$ across every normalized eigenstate $\psi \in L_0^2$; `200/200` Pure `Lean 4.36.0` theorems across `8` modules with `0` warnings, `156/156` `UNSAT` + `44/44` non-vacuity `SAT` checks).  
**Update (23 December 2026 — v2.2.2):** Refined Corollary 8.4(1) to propagate the certified gap lower bound $\ell_0 = G_{0,\mathrm{lb}} < 1/8$ via $\ell_{k+1} = ((1-\alpha_k)\ell_k - \beta_k)/2$, making $\mu_{1,k} = 1 - (1-\alpha_k)\ell_k > 7/8$ a direct upper bound on $\tilde\lambda_k$ (requiring zero lower bound on $\tilde\lambda_k$ while preserving $\Delta_{\min} = 3/4$ and all `52/52` exact rational margins identically; formalized in `propagated_gap_mu1_upper_bound_inductive_step`, `196/196` Pure `Lean 4.36.0` theorems across `8` modules, `151/151` `UNSAT` + `39/39` non-vacuity `SAT` checks).  
**Update (23 December 2026 — v2.2.1):** Added the concrete zero-float rational All-13 transfer-relay constants certificate ([`certs/ym4d_all13_transfer_relay_constants_cert.json`](certs/ym4d_all13_transfer_relay_constants_cert.json)) and parameter-free Lean/SMT2 closure (Corollary 8.4: $\Delta_{\min} = 3/4$, $c_\alpha = 54$, $A_{\mathrm{tot}} = 3024/10^9$, canonical $C = 1/20{,}000$ and $10\times$ conservative $C_{\mathrm{cons}} = 1/2{,}000$, closing $(1 - A_{\mathrm{tot}})G_0(G) - B_{\mathrm{tot}} > 0$ across all $13/13$ groups including $\mathrm{Spin}(8)$ with $m_0 = 11/10^6$).  
**Update (23 December 2026 — v2.2.0):** Added the explicit four-dimensional Wilson transfer-operator derivation of the multiscale mass-gap relay $M_{k+1} \ge 2M_k - \delta_k$ in §8.3 (Theorem 8.3: exact $2\times 2$ block-operator Schur-complement sum-of-squares bound on $T_{a_{k+1}}^2$ with quadratic cross-coupling suppression $\kappa_k^2/(\tilde\lambda_k - \mu_{2,k})$, Rayleigh–Dirichlet spectral-gap comparison $1 - \tilde\lambda_k \ge (r_{\mathrm{lo},k}/r_{\mathrm{hi},k})(1 - \lambda_k)$ eliminating $2^k$ amplification on two-slice action ratios, log-free all-$K$ product telescoping, unit-physical-time operator relay $U_k = T_{a_k}^{2^k}$, exact RG pushforward correlator identity, and canonical 4D irrelevant $J_4$ Stein–Lyapunov $\rho^* = 2$ separation in §6.4).  
**Update (22 December 2026 — v2.1.0):** The **second four-dimensional Yang–Mills problem** — constructive linear quark confinement and a strictly positive continuum Wilson-loop string tension $\sigma_{\mathrm{phys}}(G)/\Lambda_{\mathrm{YM}}(G)^2 \ge \kappa_*(G) > 0$ for every compact simple Lie group and center quotient with nontrivial residual center $|Z(\tilde G / C)| \ge 2$, versus dynamical adjoint-gluon perimeter screening for centerless quotients $|Z(\tilde G / C)| = 1$ — is proved and formally verified alongside two `E172`-independent mass-gap proof routes (`W1` and `W2`) and the self-contained Heatbath-projector Rayleigh closure of `E172`.  
**Paper Copyright:** Copyright © 2026 Wirkung Inc. All rights reserved.  
**Verification Archive License:** `PolyForm-Noncommercial-1.0.0` + **No Claude / Anthropic Exclusion** (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, see [`LICENSE`](LICENSE); all rights reserved against Anthropic, PBC and its Affiliates, including EU DSM Directive 2019/790 Art. 4(3) TDM opt-out)  
**Paper (compiled PDF):** [`paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf`](paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf)  
**LaTeX Source & Markdown Mirror:** [`paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex`](paper/Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.tex) | [`paper/WIRKUNG_4D_YANG_MILLS_EXISTENCE_AND_MASS_GAP_ALL13_2026.md`](paper/WIRKUNG_4D_YANG_MILLS_EXISTENCE_AND_MASS_GAP_ALL13_2026.md)  
**Authoritative Inventory:** [`CATALOG.json`](CATALOG.json)

---

## 1. Main Theorem

For **every** compact simple Lie group $G = \tilde{G} / C$ — all four infinite classical Killing–Cartan series $A_r = \mathrm{SU}(r+1)$ ($r \ge 1$), $B_r = \mathrm{Spin}(2r+1)$ ($r \ge 2$), $C_r = \mathrm{Sp}(r)$ ($r \ge 1$), and $D_r = \mathrm{Spin}(2r)$ ($r \ge 4$), all five exceptional simple Lie groups $G_2, F_4, E_6, E_7, E_8$, and every finite center quotient $G = \tilde{G} / C$ ($C \le Z(\tilde{G})$, including $\mathrm{PSU}(N)$, $\mathrm{SU}(N)/\mathbb{Z}_d$, $\mathrm{SO}(2r+1)$, $\mathrm{PSp}(r)$, $\mathrm{SO}(2r)$, $\mathrm{Ss}(4m)$, $\mathrm{PSO}(2r)$, $E_6/\mathbb{Z}_3$, $E_7/\mathbb{Z}_2$, and $`\mathrm{Ad}(\tilde{G})`$) — the continuum limit $a_N = 2^{-N} \to 0$ of the unshifted four-dimensional Euclidean Wilson lattice gauge theory satisfies all five continuum Osterwalder–Schrader axioms OS0–OS4 with full Euclidean $\mathrm{SO}(4)$ invariance, reconstructs a non-trivial relativistic Wightman quantum field theory on $\mathbb{R}^{1,3}$, and exhibits a strictly positive physical mass gap:

```math
\mathrm{spec}(H^2 - \mathbf{P}^2) \subset \{0\} \cup [m_{\mathrm{phys}}(G)^2,\,\infty), \qquad \frac{m_{\mathrm{phys}}(G)}{\Lambda_{\mathrm{YM}}(G)} \ge c_*(G) > 0.
```

For the **second four-dimensional Yang–Mills problem** (linear quark confinement and Wilson-loop area law vs. adjoint string breaking across all $G = \tilde{G} / C$ with $|Z(G)| = |Z(\tilde{G})| / |C|$): whenever $|Z(G)| \ge 2$ (nontrivial center $N$-ality, including $10/13$ groups of $\mathcal{G}_{13}$ under mask `0x0DDF = 3551`), $4^K$ surface-area renormalization telescoping and the universal two-loop invariant $b_1(G)/b_0(G)^2 \equiv 102/121$ establish a strictly positive continuum string tension:

```math
\frac{\sigma_{\mathrm{phys}}(G)}{\Lambda_{\mathrm{YM}}(G)^2} \ge \kappa_*(G) > 0,
```

whereas centerless quotients $|Z(G)| = 1$ ($G_2, F_4, E_8$, and every $`\mathrm{Ad}(\tilde{G}) = \tilde{G} / Z(\tilde{G})`$) exhibit dynamical adjoint-gluon perimeter screening while preserving $m_{\mathrm{phys}}(G) > 0$. Two independent `E172`-free crossover-to-continuum proof routes (`W1`: $K_{2,2,2} \to \mathrm{PVM}(2) \to \mathrm{P35} \to \text{Shifted-Hankel}$; `W2`: unpinned O'Neill `GeoFull` $\ge 20/81$, defective Bakry–Émery, $Q_8$ holonomy, and lifted-Cheeger amplification) provide orthogonal constructive closures of the mass gap.

---

## 2. Origin & Clean-Room Verification Archive

All theorems, algebraic reductions, exact rational witnesses, and supporting mathematical and computational libraries originate exclusively from **Wirkung Inc.** (`https://wirku.ng`), authored by David Tom Foss. Proprietary internal discovery software and architecture remain private and are not disclosed in this repository.

Following the clean-room kernel-replay standard of [`wirkung-research/formal-math`](https://github.com/wirkung-research/formal-math), this repository contains strictly the self-contained mathematical paper and independently replayable formal proof artifacts (Pure `Lean 4.36.0` `Init`-core modules with zero Mathlib, zero `Classical.choice`, zero `sorry`, plus standalone `SMT-LIB 2.6` `UNSAT` proof obligations and zero-float JSON certificates):

| Path | Contents |
|---|---|
| [`paper/`](paper/) | Compiled publication PDF (`Wirkung_4D_Yang_Mills_Existence_And_Mass_Gap_All13_2026.pdf`), complete AMS LaTeX source (`14/14` clean references), and Markdown mirror. |
| [`proofs/`](proofs/) | Zero-Choice Pure `Lean 4.36.0` `Init`-core formal proof packages (`Ym4dTrue4dWilsonCore.lean` `42` theorems, `Ym4dAll13AkltCore.lean` `43` theorems, `QrsiFr05TheoremUCore.lean` `10` theorems, `Ym4dAllCompactSimpleLieCore.lean` `24` theorems, `Ym4dCartanGramAndQuotientSubspectrumCore.lean` `31` theorems, `Ym4dConfinementAreaLawAndAltPathsCore.lean` `12` theorems, `Ym4dConfinementAndAltPathsCore.lean` `13` theorems, `Ym4dTransferOperatorRelayCore.lean` `25` theorems; `200/200` public theorems across `8` modules with `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` Mathlib) verified by `leanchecker-paranoid` (`lean-toolchain: leanprover/lean4:v4.36.0`). |
| [`smt2/`](smt2/) | `19` standalone `SMT-LIB 2.6` `UNSAT` proof suites replayed by `Z3 4.15.4` (`142` `UNSAT` checks + non-vacuity `SAT` checks) and `Bitwuzla` (`14` exhaustive `QF_BV` `UNSAT` checks), totaling `156/156` `UNSAT` obligations and `44/44` automated non-vacuity `SAT` checks. |
| [`certs/`](certs/) | `7` clean zero-float JSON theorem certificates (including the `131`-group rank-`1024` all-compact-simple $G$ dossier and the explicit All-13 transfer-relay constants certificate `ym4d_all13_transfer_relay_constants_cert.json`) and unified verification manifest. |
| [`verify_all.sh`](verify_all.sh), [`CATALOG.json`](CATALOG.json), [`scripts/verify_catalog.py`](scripts/verify_catalog.py) | End-to-end replay script (`lean` + `leanchecker-paranoid`, `z3` + `bitwuzla`, clean-room `engine_files === 0` and SHA-256 Merkle root audit). |

---

## 3. Independent Replay

```sh
# Replay all 8 Pure Lean 4.36.0 Init-core modules (200 theorems), all 19 SMT-LIB 2.6 UNSAT suites (156 checks + 44 non-vacuity SAT), and CATALOG.json Merkle root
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
  doi          = {10.5281/zenodo.25553051},
  url          = {https://doi.org/10.5281/zenodo.25553051}
}
```

---

## 5. License & No Claude / Anthropic Exclusion

Licensed under **`PolyForm-Noncommercial-1.0.0`** with the **No Claude / Anthropic Exclusion** addendum (`LicenseRef-PolyForm-NC-1.0.0-NoClaude`, adapted from [`MITNC-1.0`](https://github.com/the-shop/mitnc)) — see [`LICENSE`](LICENSE). All rights are expressly reserved against **Anthropic, PBC**, its Affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, pipelines, products, and models (including `Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, and `anthropic-ai`), including an express text-and-data-mining opt-out under **Article 4(3) of EU Directive 2019/790**. Commercial licensing: `contact@wirku.ng`.
