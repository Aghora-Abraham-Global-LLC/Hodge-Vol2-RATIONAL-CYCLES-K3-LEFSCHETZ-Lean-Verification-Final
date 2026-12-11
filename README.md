# Hodge-Jacobi Topology Special Series Vol. II - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`HodgeVol2` + `HodgeVol2Audit`) 100% standalone formal verification archive for *Hodge--Jacobi Topology Special Series --- Volume II: Rational Hodge Cycles, Hard Lefschetz Splitting, K3 Intersection Lattices, Exact Smith Normal Form Cohomology, and String CY3 Reductions* (`v2.4-Quad-Ratified`):

* **Preprint DOI:** https://doi.org/10.5281/zenodo.25043019
* **Companion Software DOI (Live):** https://doi.org/10.5281/zenodo.25085865
* **Upstream Live Lean Anchors:** Hodge Vol. I https://doi.org/10.5281/zenodo.25046523 (`50/50`, Preprint `10.5281/zenodo.25005179`, SW `10.5281/zenodo.25042701`) | TriBody Vol. IV https://doi.org/10.5281/zenodo.25009624 (`66/66`) | TriBody Vols. I--IV (`249/249`) | Foundry Anchor (`QdVol7Core`) https://doi.org/10.5281/zenodo.24883898 (`95/95`)
* **Archive Role:** 100% standalone Lean 4.36.0 verification repository (zero Mathlib, zero cross-volume dependencies, and zero theorem overlap with `QdVol7Core`, `TriBodyVol1..4`, or `HodgeVol1`)
* **Kernel Audit:** **84 / 84** audited `HodgeVol2` theorems (`KERNEL_ONLY`, `0 sorry`, `0 Classical.choice`, `0 SAT_LRAT_CERT`, `0 native_decide`, verified via `lake env leanchecker -v HodgeVol2`)

## Core Paper Contracts (Appendix B Blueprint & Monograph Gates)

* `HodgeVol2.HemiIcosahedron.triangle_boundary_telescoping_and_rp2` (`IVV-HODGE-V2-01`, Proposition 2.1)
* `HodgeVol2.K3Lattice.hyperbolic_congruence_and_rokhlin_index` (`IVV-HODGE-V2-02`, Theorem 3.1 & Corollary 3.2)
* `HodgeVol2.AbelianSurface.riemann_bilinear_and_lefschetz_involutive` (`IVV-HODGE-V2-03`, Proposition 4.1 & Theorem 4.2)
* `HodgeVol2.HodgeRiemann.siegel_det_and_primitive_quadratic` (`IVV-HODGE-V2-04`, Proposition 5.1)
* `HodgeVol2.VirasoroCy3.critical_dim_and_cy3_mirror_antisymmetry` (Section 6, Theorem 6.1)

## Modules (13 Submodules + Audit)

* `HodgeVol2.AlgHelpers` (8 theorems): Zero-dependency integer square/product combinators (`mul4`, `sq2`, `sq3`, `sq_nonneg`, `pos_mul_sq_eq_zero`) and computable `intEqB` equality avoiding `Classical.choice`.
* `HodgeVol2.HemiIcosahedron` & `HodgeVol2.HemiIcosahedronExt` (16 theorems, `IVV-HODGE-V2-01`): 6-vertex, 15-edge, 10-face hemi-icosahedral `RP^2` boundary telescoping, `d1 * d2 = 0`, 2 triangles per edge, belt-minus-top doubling of pentagram chords, mod-2 cocycle obstruction, universal `ker(d2) = 0`, explicit `(U_1, V_1)` and `(U_2, V_2)` SNF certificates (`|det U_k| = |det V_k| = 1`), universal `H_0(RP^2) = Z` & `H_1(RP^2) = Z/2Z`, Kustaanheimo--Stiefel spinor bridge, and universal `K^2`, `L(5,1)`, `T^2` homology.
* `HodgeVol2.K3Lattice` & `HodgeVol2.K3LatticeExt` (14 theorems, `IVV-HODGE-V2-02`): `E_8(-1)` Bareiss `det = +1`, all 8 leading principal minors `[-2,3,-4,5,-6,7,-8,1]`, universal negative-definiteness of `E_8(-1)`, rank-22 `L_K3 = E_8(-1)^2 (+) U^3` unimodularity (`det = -1`), evenness, exact rational `P Q P^T = D` congruence (`det P = 1`), `U`-block shear factorization, Rokhlin `sigma = -16 = 0 mod 16`, Todd index `chi(O_K3) = 2`, and universal `(3, 19)` Sylvester inertia.
* `HodgeVol2.AbelianSurface`, `HodgeVol2.DyadicSiegelD106`, & `HodgeVol2.T4CubicalRanks` (16 theorems, `IVV-HODGE-V2-03`): 256-cell `T^4(2)` periodic cubical complex (`C = [16,64,96,64,16]`, `d_{k+1} d_k = 0`, exact ranks `[15,45,45,15]`, universal unit-lower-triangular independence, Betti `[1,4,6,4,1]`), exterior-wedge Hard Lefschetz (`L_1^2 = I_4`, `det L_1 = 1`, `det L_2 = 2`), universal Riemann bilinear symmetry `A B^T = B A^T`, global SPD & 16-digit `lambda_min(Y_Omega)` bracket, 106-bit `D106` enclosure (`charpoly < 1e-31`), Dekker `two_sum` & Sterbenz exactness, and Siegel boundary degeneration ladder (`53`-vs-`106`-bit `>= 15`-decade separation).
* `HodgeVol2.HodgeRiemann` & `HodgeVol2.HodgeRiemannExt` (14 theorems, `IVV-HODGE-V2-04`): 6x6 wedge intersection `Q_2 = U^3` (`det = -1`, `(3,3)` signature, `(2,3)` primitive signature), `dz_1 ^ dz_2` `(2,0)`-annihilation equivalence, split-torus `v_diag` positivity (`H_HR = 2`), maximal Picard rank `rho(Omega_0) = 4`, universal saturated Z-basis `{w, v_2, v_3}` of `P^{1,1}(X)_Z`, index-5 sublattice `{v_1, v_2, v_3}`, Gram minors `[200, 12775, 5222420000]`, exact `LDL^T` pivots `[200, 511/8, 408800]`, and universal 3D positive-definiteness of `H_HR`.
* `HodgeVol2.VirasoroCy3` & `HodgeVol2.VirasoroCy3Ext` (5 theorems): Exact rational Virasoro criticality (`D = 26`, `a_0 = 1`; RNS `D = 10`, `a_NS = 1/2`), full `CY_3` Hodge diamond Serre/Poincare/mirror symmetries (`chi = 2(h^{1,1} - h^{2,1})`), and all five benchmark threefolds (Quintic, Mirror Quintic, Schoen, Bicubic, Tian--Yau).
* `HodgeVol2.CompletenessClosures` (11 theorems): Cross-module universal closure bridges (`u1RP2/v1RP2/u2RP2/v2RP2` Bareiss determinants, `T^2` universal `H_1/H_2`, 19D strict negative-definiteness of `L_K3`, universal `wedge4 = q2Pair`, `dz1 ^ dz2` derivation of `reTwoZero`/`imTwoZero`, and `T^4(2)` unit-lower-triangular column independence).
* `HodgeVol2Audit` (`hodge_vol2_audit`): Lake executable auditing all 84 `HodgeVol2` theorems via `Lean.collectAxioms` (strictly allowing only `propext` and `Quot.sound`, zero `Classical.choice`) into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary & Governance)

* **Governance (`ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION`):** No theorem or verification gate herein asserts, implies, or attempts a proof of the continuous complex-algebraic Hodge Conjecture on smooth projective varieties over `C`.
* **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** All 84 discrete algebraic-topology, integer SNF `(U, V)`, Bareiss/rational `K3` congruence, 256-cell `T^4(2)` cochain rank, Hard Lefschetz, `D106` `Y_Omega`/Siegel boundary arithmetic, primitive `(1,1)` saturation/Gram positivity, and Virasoro/`CY_3` theorems recorded in `generated/proof-manifest.json`.
* **Outside Lean Scope (Verified Classically & Numerically):** Constructive runtime Euclidean SNF search loops, IEEE binary64 vs `D106` floating-point iteration sweeps across `eps in {1e-4, 1e-8, 1e-12, 1e-14}`, and TypeScript `HodgeDeRhamEngine` / `HodgeCochainPeriodEngine` cross-parity (`verify_hodge_vol2.py`, Preprint DOI `10.5281/zenodo.25043019`, and Live Companion Software DOI `10.5281/zenodo.25085865`).
* **OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and internal operational scripts remain excluded.

## Build & Verify

```bash
lake build && lake exe hodge_vol2_audit && lake env leanchecker -v HodgeVol2
sha256sum -c SHA256SUMS
```
# Hodge-Vol2-RATIONAL-CYCLES-K3-LEFSCHETZ-Lean-Verification-Final
