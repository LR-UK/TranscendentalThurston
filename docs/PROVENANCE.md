# Provenance of imported and ported material

Policy (maintainer, 2026-11-25): Lean v4.36.0 stable. Use Mathlib and Tau Ceti definitions and theorems wherever possible. Port other donor material only when it is actually needed, one declaration at a time, and record it here.

## Lake dependencies (`lakefile.toml`, `lake-manifest.json`)

| Package | Pin | Role |
|---|---|---|
| Lean | `leanprover/lean4:v4.36.0` | toolchain |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | foundations |
| Tau Ceti | tag `v4.36.0`, commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (its manifest pins the same Mathlib commit) | canonical Tau Ceti |

Mathlib's transitive dependencies are fixed by `lake-manifest.json`. The Mathlib cache is fetched with `lake exe cache get`. Tau Ceti modules are compiled locally, and only those actually imported.

## Tau Ceti declarations used

| Declaration | Module | Used in |
|---|---|---|
| `Matrix.exists_mulVec_eq_smul_of_nonneg` (Perron–Frobenius for nonnegative matrices) | `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative` | `Thurston/Obstruction/Perron.lean` |
| `TauCeti.HasWeakFDerivOn` (weak Fréchet derivative), `ContDiffOn.hasWeakFDerivOn_fderiv` | `TauCeti.Analysis.Sobolev.WeakDeriv.Basic` | `Thurston/Teichmuller/QC.lean` (definition of quasiconformal maps) |
| `ContinuousLinearMap.complexLinearPart`, `complexAntilinearPart`, `complexAntilinearPart_restrictScalars` | `TauCeti.Analysis.Normed.Operator.ComplexLinearPart` | `QC.lean` (`∂`, `∂̄` of the weak derivative) |
| `TauCeti.AmbientIsotopy` with `refl`, `trans`, `symm`, `final`, `isHomeomorph_apply` and their lemmas | `TauCeti.Topology.Homotopy.Isotopy.Basic` | `Thurston/Teichmuller/Isotopy.lean`, `Pullback.lean` |
| `TauCeti.PoincareDisc` metric, `existsUnique_dist_eq_of_mem_Icc` (unique geodesic segments) | `TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness`, `.Topology` | `Thurston/MS/PoincareGeodesic.lean` |
| `TauCeti.instIsManifoldAddQuotient`, `Submodule.instCompactSpaceOrbitRelQuotient`, `Submodule.instIsTopologicalAddGroupOrbitRelQuotient` (complex structure on `ℂ/Λ`) | `TauCeti.Geometry.Manifold.Algebra.Quotient` | `Thurston/Teichmuller/TorusCheck.lean` |

Mathlib declarations used for the model include `Diffeomorph` (biholomorphisms, class `ω` over `ℂ`), `MDifferentiableOn`, `IsCoveringMap.liftHomotopy`, `AddAction.instChartedSpaceQuotient`, and the `ZSpan` lattice instances.

## Ported donor declarations

### `Thurston/Donor/LocalMap.lean`

- **Source:** BoundedWandering (Lasse Rempe, Apache-2.0), commit `6e306deb8169e834e9cc6662160c70231a7e2a83`, from `reference/BoundedWandering-source.zip` via `reference/prepare-offline.py`.
- **Ported to Mathlib `v4.36.0`**, with `Filter` opened and the original names and namespaces retained:
  - `EremenkoLyubichConstant/CoveringSections.lean`: `FunctionTheory.isCoveringMap_of_global_sections`, `isLocalHomeomorph_restrictPreimage`, `isEvenlyCovered_of_sections`.
  - `BoundedWanderingDomains/Surfaces/MapSingularValues.lean`: `SurfaceDynamics.Map.regularValues`, `singularValues`, `singularValues_subset_closure_range`, `mem_range_of_regular_of_mem_closure`.
  - `BoundedWanderingDomains/Surfaces/LocalDynamics.lean`: `SurfaceDynamics.LocalMap` (`source`, `map`), `step`, `iterate`, `iterate_zero`, `iterate_succ`, `regularValues`, `singularValues`, `isOpen_regularValues`, `isClosed_singularValues`, `singularValues_subset_closure_range`, `mem_range_of_regular_of_mem_closure`. The normality material in that file (`trapped`, `omega`, …) is not used and was not copied.
  - `BoundedWanderingDomains/Surfaces/SurfaceSingularCovering.lean`: `isCoveringMapOn_compl_singularValues`, `isCoveringMap_restrictPreimage_regular`.
  - `BoundedWanderingDomains/Surfaces/LocalMapTotalization.lean`: `totalize`, `totalize_eq`, `continuousOn_totalize`.
- **Dependencies:** Mathlib only.

### `Donor/LiZhong/` — Li–Zhong QC library, §§1–10 core

- **Source:** Li–Zhong QC formalization, commit `83cec765e1e18fc0d435e0f5535460c683ebc7a5` (`reference/archives/LiZhongQC-83cec765-source.zip`).
  - Licence: Apache-2.0 (`Donor/LiZhong/upstream-meta/LICENSE`).
  - The bundled Jordan curve theorem is from epfl-lara `jordan-curve-theorem` `e442525a`, Apache-2.0 (`upstream-meta/JordanCurveTheorem_LICENSE`, `JordanCurveTheorem_PROVENANCE.md`, including the upstream `Graph → HolGraph` rename).
- **Selection (maintainer decision, 2026-11-25):** exactly the import closure of `LiZhongQC.Ch01.S10_AnalyticDefinition`, 66 modules: 35 `LiZhongQC.*` and 31 `JordanCurveTheorem.*`. Module names are unchanged. Lake libraries `LiZhongQC` and `JordanCurveTheorem` (`srcDir = "Donor/LiZhong"`) use the upstream options.
- **Port from Lean 4.36.0-rc2 to 4.36.0:**
  1. All 66 files converted to the `module` system: `module` header, `public import`, `@[expose] public section`.
  2. `JordanCurveTheorem/SectionY_GridCells.lean`: `e1`, `e2` made non-private, because they appear in public statements. Also `Finset.sortedLT_sort S h` → `(Finset.sortedLT_sort S).strictMono_get h` (`SortedLT` is now a `def`, not a function).
  3. `LiZhongQC/Lemmas/Caratheodory.lean` (`lintegral_Ioo_indicator_eq_arc`): `ae_eq_set_inter Ioo_ae_eq_Ioc (ae_eq_refl _)` → an explicit `show` followed by `Ioo_ae_eq_Ioc.inter .rfl` (a.e.-equality of sets is now separate from that of functions).
  4. `LiZhongQC/Ch01/S06_C1Quasiconformal.lean` (`isOpen_image_of_jacobian_pos`): `hcda.hasStrictFDerivAt (by norm_num)` → `hcda.hasStrictFDerivAt hfd.hasFDerivAt (by norm_num)` (new signature).
  - No statement or definition was changed. A comment-stripped scan of `Donor/` finds no `sorry`, `admit`, `axiom` or `native_decide`.
- **Used:**
  - `LiZhongQC.IsKQC` (geometric definition), `isKQC_one_of_conformal`, `thm7_1_comp`, `thm7_2_inv`, `thm7_3_one_qc_conformal`, `HasGenPartials`, `genDz`, `genDzbar`;
  - `thm10_2_genHomeoSolution_of_isKQC` (geometric ⇒ generalized-derivative analytic).
- **§13 closure, ported 2026-11-25** (for Royden's glueing lemma in geometric form): 18 more modules, 84 in total.
  - Modules: `Ch02.S13_Representation`, `Ch02.S12_Existence`, `Ch02.S11_IntegralOperators`, `Ch02.S11b_HilbertNorm`, `Ch01.S05_ExtremalProblems`, `Ch03.S14_PoincareMetric`; `Lemmas.Koebe`, `WeierstrassValues`, `Pompeiu`, `LpDuality`, `CZDecomposition`, `HilbertInterp`, `HilbertInterpPair`, `HilbertNormWiring`, `KrausNehari`, `GreenPolar`, `GreenDisc`, `GreenRect`.
  - Converted as before. Fixes (API drift only, no statement changed):
    5. `Lemmas/Koebe.lean` (`kb_kb_hasDerivAt_odd`, `'`, `''`): `hqd.comp z hsq` and the like → `hqd.comp (h := fun z : ℂ => z ^ 2) z hsq` (unification now unfolds `z ^ 2` to `npowRec`).
    6. `Ch02/S12_Existence.lean`: `hw.contDiffAt.hasStrictFDerivAt one_ne_zero` → `hw.contDiffAt.hasStrictFDerivAt (hw.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)`.
    7. `Ch02/S13_Representation.lean`: `QuasiMeasurePreserving` now takes `AEMeasurable`, so add `.aemeasurable` in `t1_quasiMeasurePreserving` and at two later `refine`s. In `t1_ae_transport`, an explicit `Measurable g₀` (`ContinuousOn.measurable_piecewise`) replaces `hqmp.measurable`.
  - Upstream comments in S11/S11b/S12/`HilbertNormWiring` mention "one sorry" in `zygmund_calderon`. In this snapshot those are only comments: no `sorry` token appears, and the audit is clean.
  - Also used: `thm10_2_isKQC_of_genHomeoSolution`, `IsBeltramiCoeff`, `IsGenHomeoSolution`, and from S09 `lemma92Approx`, `contDiff_lemma92Approx`, `tendstoLocallyUniformlyOn_lemma92Approx`, `lemma92_eventually`, `fderiv_lemma92Approx_eq`, `lemma92Bump_normed_eq_zero`, `tendsto_eLpNorm_convolution_normed_sub`.
- **§15, ported 2026-11-25:** `Ch03.S15_Distortion` (Mori, Teichmüller, Hölder), 85 modules in total. Converted as before, with no source fixes.
- **Deferred** until a theorem needs them: §§16–17 and the surface library §§22–23.

### `Thurston/MS/DiscSolutionDonor.lean` — individual Li–Zhong declarations (2026-11-25)

- **Source:** Li–Zhong `83cec765`. Individual declarations were ported into namespace `Thurston.MS.LZ`. The file header lists the source file and line of each.
- **Modules copied from** (none is ported as a whole):
  - S21 `normalizedSolution` (l.33) and `isOpen_lowerHalf`;
  - S17 `HasQCExtensionH` and `b4_*`, eight declarations in all;
  - S22 `s35a_x_isConformalOnto_cayleyInv`;
  - S23 `s23_deriv_ne_zero`, `s23_wirtinger_comp_left/right`, `s23_dilatation_comp_left/right`, `s23_c2_ae_pullback`;
  - S24 `k24_ae_of_halves`;
  - S27 `s27u_symExt`, `s27u_fSym`, `s27u_b_s_*`, `s27u_sym_spec`, `s27u_b_dilatation_conj`, `s27u_fSym_upperHalf`, `s27v_dmap`, `s27v_dinv`, `s27v_discCoeff`, `s27v_*_mem/_dmap/_conformal`, `s27v_b_*`, `s27v_fSym_disc`.
- **Changes:** namespace only; one section-heading comment dropped. About 800 lines.
- **Why not port S27:** its import closure is 349 modules.

### `Donor/LiZhong/DouadyEarle/` — Douady–Earle extension

- **Source:** the same archive (Li–Zhong commit `83cec765`), where it is vendored. Its upstream provenance is in `Donor/LiZhong/DouadyEarle/PROVENANCE.md`. Licence: Apache-2.0 (the archive licence).
- **Selection:** `DouadyEarle.Basic` and `DouadyEarle.Extension`, as Lake library `DouadyEarle` (`srcDir = "Donor/LiZhong"`). The trivial root module `DouadyEarle.lean` is not copied.
- **Port to the module system:**
  - `import` lines removed; `module`, `public import Mathlib` (+ `DouadyEarle.Basic`) and `@[expose] public section` put at the top.
  - `Basic.lean`: `simp [… poissonKernel …]` → `simp [… poissonKernel_def …]` (two places; Mathlib's `poissonKernel` body is not exposed).
  - `Basic.lean`: `conformalBarycenter_aux` made non-private.
  - `Extension.lean`: `extension_aux` made non-private (both are used in public definitions).
- No `sorry` occurs. The docstring of `extension_naturality` still mentions a cited `sorry` for `harmonicMeasureAvg_naturality`; that is stale (`Basic.lean` proves it, and its header says it contains no `sorry`).
- **Used:** `extension`, `extension_naturality`, `extension_eq_boundary`, `IsDiskAut`, `isDiskAutPlus_id` (in `Thurston/MS/DECorrection.lean`). To be used next: `extension_continuousOn_pair`, `extension_isHomeomorphOn`, `extension_id`.

### `Donor/MCWD/` — RiemannDynamics uniformisation (2026-11-26)

- **Source:** the MCWD project's copy of RiemannDynamics (Lean 4.35-rc2), from `MCWDClassificationPalomar-source.zip`. The source archive has SHA-256 `447945ec4c125bb4d3e22715a04e7b221ae55d7047decb766c5c8390c0f6953a`.
- **Selection:** the import closure of `RiemannDynamics.Uniformization.HyperbolicSurface` and `.Trichotomy` beyond canonical Tau Ceti v4.36.0: 42 `RiemannDynamics.*`, 3 `FunctionTheory.*` (`Conformal.RiemannMapping`, `Holomorphic`, `RiemannSphere.Basic`), 2 `RMT4.*` (`has_sqrt`, `cindex`). Libraries `RiemannDynamics`, `FunctionTheory`, `RMT4` (`srcDir = "Donor/MCWD"`).
- The files already use the module system and were ported with the changes listed below. The donor scan checks for `sorry`, `admit`, `axiom` and `native_decide`. The release axiom audit checks the public theorem endpoints separately.
- The only Tau Ceti modules imported directly (`Conformal.RiemannMapping.Conformal`, `RiemannMapping.Normalization`, `Reflection.Principle`) are in canonical v4.36.0. The snapshot-only `ZeroCount` and `PiecewiseC1On` are not needed, so no `MCWDTauCeti.*` module is vendored.
- **Fix 1:** `RiemannDynamics/Analysis/Winding/GridPrimitives/Basic.lean`, line 54: `def gridPathTrace` → `noncomputable def gridPathTrace` (the v4.36.0 compiler rejects compiling this `Set`-valued recursive definition). Statement unchanged.
- **Fix 2 (noncomputable):** the same compiler check required `noncomputable` on `discOpens` (`Perron/GreenSymmetry/Transport.lean`), `closedCarrier`, `shrink`, `compl` (`Perron/BipolarGreen/Pieces.lean`) and `unitDiscOpens` (`Trichotomy.lean`). Statements unchanged.
- **Fix 3 (sphere atlas):** `Perron/BipolarGreen/DipoleMap.lean`, lines 197 and 199. Canonical FunctionTheory defines the sphere atlas as `{e | e = … ∨ e = …}`, so `Set.mem_insert _ _` → `Or.inl rfl` and `Set.mem_insert_of_mem _ rfl` → `Or.inr rfl`.
- **Fix 4 (elaboration):** `Perron/BipolarGreen/Assembly.lean`, line 780. `fun u hu ↦ hBDρ hu.1` → `fun u (hu : u ∈ Bimg \ (DN n).closedCarrier) ↦ hBDρ hu.1` (type ascription only).
- **Build:** `bash tools/build1.sh RiemannDynamics.Uniformization.Trichotomy RiemannDynamics.Uniformization.HyperbolicSurface` succeeds on v4.36.0 (all 47 modules).
- **Axioms** (`audit/AxiomsUniformization.lean`, `bash tools/build1.sh --env audit/AxiomsUniformization.lean`): `exists_hyperbolicMetric`, `uniformization_trichotomy`, `planar_dichotomy`, `sphere_domain_trichotomy` and `isHyperbolic_of_hasGreenFunction` depend only on `[propext, Classical.choice, Quot.sound]`.

### Li–Zhong ch. 6–9 closure (2026-11-26; finite-type Teichmüller space)

- **Purpose:** open point 8(i) via the bridge to Li–Zhong's finite-type model (`docs/BRIDGE-PLAN.md`, `docs/STAGE3-TEICHMULLER-ROADMAP.md`). This gives distance separation, properness, and the extremal map with its equality clause.
- **Source:** the same archive (`83cec765`).
- **Selection:** the import closure of these modules, 574 modules in total:
  - `LiZhongQC.Lemmas.FiniteTypeTeichMetric`, `Thm321`, `SchottkyDirectFinal`, `FiniteTypeTeichSpace`, `S32wThm324`;
  - `Ch07.S26_TeichmullerUniqueness` and the bridge anchors.

  447 of them are new: 194 `Jacobians.*`, 37 `LiZhongExternal.*`, 207 `LiZhongQC.*`, 9 `RMT4.*`. The 127 modules already present were kept as ported. In particular `Donor/MCWD` stays the single copy of `RiemannDynamics.*`, and the archive's vendored RiemannDynamics copy is not used.
- **Libraries:** new `Jacobians` and `LiZhongExternal` (`srcDir = "Donor/LiZhong"`). `RMT4` gains the upstream options (`maxHeartbeats = 2000000`). All use the upstream options from the archive's `lakefile.toml`. Licence and provenance files of `Jacobians/` and `LiZhongExternal/` were copied alongside.
- **Port to v4.36.0:** automatic conversion to the module system (`module`, `public import`, `@[expose] public section`), then these fixes. No statement or definition changed.
  8. `Jacobians/Dbar/DbarDisk.lean`, `Jacobians/Forms/Cover.lean`: `private` removed from all declarations, because public definitions refer to them under the module system.
  9. `Jacobians/Surface/ManifoldIFT.lean`: `.contDiffAt` → `.contDiffAt (n := ω)` (elaboration of the order).
  10. `LiZhongQC/Lemmas/PoissonExtension.lean`: `unfold herglotzRieszKernel` → `simp only [herglotzRieszKernel_def]`, twice (Mathlib's definition is no longer exposed).
  11. `LiZhongQC/Lemmas/SchottkyBranchedCover2.lean`: add `public import Mathlib.GroupTheory.IndexNormal` (`Subgroup.normal_of_index_eq_two` moved).
  12. `LiZhongQC/Ch04/S17_BoundaryValues.lean`: `hf.hasStrictFDerivAt one_ne_zero` → `hf.hasStrictFDerivAt (hf.differentiableAt (by norm_num)).hasFDerivAt one_ne_zero` (new signature, as in fix 6).
  13. `LiZhongExternal/Classification/SchottkyClassification02.lean`: two trailing `rfl` removed after `simp` (now "no goals").
  14. `Jacobians/Surface/ManifoldIFT.lean`: add `public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace` (home of `ContDiffAt.contMDiffAt`), and write that lemma explicitly at line 110.
  18. `Jacobians/ProjectiveLine.lean`: add `public import Mathlib.LinearAlgebra.Complex.FiniteDimensional` (`Complex.finrank_real_complex`).
  19. `LiZhongExternal/Classification/SchottkyClassification05.lean`, `SchottkyClassification06.lean`: `private` removed (their private declarations are used where they are no longer visible).
  20. `Jacobians/DolbeaultComparison/LerayCoverExists.lean` (`chartDiskCover`): the placeholder argument `chartDiskRadius _` is written explicitly as `chartDiskRadius (chartDiskCenter i)` (no longer inferred). The definition's value is unchanged.
  21. `LiZhongExternal/Classification/SchottkyClassification12.lean`, `…13.lean`: `A.exists_trimActive_vertex k` → `exists_trimActive_vertex (A := A) k` (dot notation no longer resolves private declarations).
  22. `…SchottkyClassification12.lean`, lines 2347 and 2957: induction alternative `| h n ih` → `| ind n ih` (`Nat.strong_induction_on` renamed its case).
  23. `LiZhongQC/Ch06/S22_RiemannSurfaces.lean` (`k22_ratio_inv`, case `y = 0`): after `simp`, the goal `OnePoint.elim 0 0 f = extInf` is closed by `show (if (0:ℂ) = 0 then … ) = extInf; simp` (the coercion of `0` now normalises to the literal `0 : OnePoint ℂ`).
  24. `…SchottkyClassification12.lean`, `…13.lean`: `exists_trimActive_vertex` made non-private, since exposed definitions use it (the two copies live in different namespaces).
  25. `LiZhongQC/Ch06/S24_QuasiFuchsian.lean`, `Ch07/S25_QuadraticDifferentials.lean`: `Polynomial.coeff · k` / `Polynomial.coeff q i` → `fun q : Polynomial ℂ => q.coeff k` / `q.coeff i` (`Polynomial` is now an abbreviation of `AddMonoidAlgebra`, so `Polynomial.coeff` no longer exists).
  26. `…S24_QuasiFuchsian.lean` (encard step): `by simp [hne01, hne02]` → `simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hne01, hne02⟩` (`simp` now normalises `↑0` to `0`).
  27. `LiZhongExternal/Classification/SchottkyClassification16.lean`: `private` removed (the abbreviation `ControlledAdaptiveComplex.L` appears in public statements).
  28. `LiZhongQC/Ch11/S35_DiscTeichmullerMaps.lean`: `apply propext` removed twice (a.e.-equality of sets is now an `↔`, as in fix 3).
  29. Preemptive, from the patterns of fixes 19–27: `private` removed in `SchottkyClassification14`, `15`, `17`–`20` and `24`–`28` (`21` and `22` share a private name and are left alone). `Polynomial.coeff` rewritten as in fix 25 in `Ch11/S36_Hamilton.lean`. Any resulting name clash is reverted individually.
      Attribute-prefixed `@[reducible] private def` were also made non-private (three, in `SchottkyClassification18` and `19`).
  30. `…SchottkyClassification19.lean` (`wordEdgeOccurrences_card_eq_count_edgeName`) and twice in `…SchottkyClassification20.lean`: `Fin.card_filter_univ_eq_vector_get_eq_count e v` → `(…).symm` (Mathlib swapped the sides).
  31. `…SchottkyClassification26.lean` (line 1007): `all_goals omega` appended to a `decreasing_by` block (the termination goal `fuel - 1 < fuel` was left open by the new elaboration).
  15. `Jacobians/Forms/Compactness.lean`: one trailing `rfl` removed after `simp`.
  16. `LiZhongExternal/Classification/SchottkyClassification04.lean` (`edgeParameter`, `edgePath_edgeParameter`): the existential passed to `Classical.choose`/`choose_spec` is given its type with `show ∃ t, K.edgePath e t = p` (no longer inferred). The definition's value is unchanged.
  17. `LiZhongQC/Lemmas/BoundaryJensen.lean`:
      - `hG.circleAverage_log_norm hr.ne' hG0` → `hG.circleAverage_log_norm hG0` (Jensen's formula lost the `R ≠ 0` argument);
      - `simp only [poissonKernel, …]` → `simp only [poissonKernel_def, …]` (definition no longer exposed);
      - `hsub.eventuallyLE` → `ae_of_all _ hsub` (`setIntegral_mono_set` now takes an a.e. inclusion).

## EremenkoLyubichConstant exterior-cover classification and punctured-disc covers (2026-11-26)

Source: `reference/BoundedWandering-source.zip`. These are the EremenkoLyubichConstant and `BoundedWanderingDomains/Surfaces/BKL` modules, Lean 4.35.0-rc2, author Lasse Rempe, Apache 2.0. A slim extract in `Thurston/Donor/ELC/` avoids the full closure (65 modules, about 15k lines, through the Ray library's Koebe theory).

- `Base.lean`: `rightHalfPlane`, `isOpen_rightHalfPlane`, `exponentialExterior`, `exp_preimage_exponentialExterior` and `isCoveringMap_exp_rightHalfPlane`, from `Expansion`, `Tract` and `LogarithmicTransform`.
- `UniversalCover.lean`, `CoveringNaturality.lean`, `ExteriorPowerCover.lean`, `ExteriorCoverClassification.lean`: copied.
- `ExteriorFundamentalGroup.lean`: copied without its last theorem `exists_tractEquiv_of_trivial_covering_subgroup` (tract-specific).
- `PuncturedDisc.lean`: `puncturedUnitDisc`, `puncturedDiscExterior`, `simplyConnected_of_exterior_covering_subgroup_bot`, `puncturedDisc_covering_dichotomy` (namespace `SurfaceDynamics.BKL`).

Fixes for Mathlib `v4.36.0`, where `FundamentalGroup` is now `End` of the groupoid object with `.of`/`.asHom` and is no longer definitionally a path class:
1. `castEquiv_apply`: right-hand side wrapped in `FundamentalGroup.fromPath`. The proofs of `mapOfEq_rfl`, `castEquiv_comp_mapOfEq` and `range_mapOfEq_le_iff` were rewritten: `simp [mapOfEq]`; `subst; rfl`; a generalised basepoint, then `subst`. `FundamentalGroup.map_apply` no longer exists.
2. `ExteriorFundamentalGroup.fundamentalGroupEquivInt_eq_iff` and `ExteriorPowerCover.fundamentalGroup_powerCover`: `monodromy γ` → `monodromy γ.toPath`.
3. `exterior_covering_dichotomy` (trivial-subgroup case): the final `simpa [… map_apply]` replaced by the identity `castEquiv hw (P a) = map p e₀ a`, via `castEquiv_comp_mapOfEq` and `mapOfEq_rfl`.
4. `puncturedUnitDisc` marked `noncomputable`.

## Superseded

- `archive/lean-4.35.0-rc2/ported/`: the local backport of the Tau Ceti Perron–Frobenius slice (commit `71f683a4`) to the 4.35.0-rc2 pin, replaced by canonical Tau Ceti `v4.36.0`.
- The full vendored BoundedWandering closure (about 175 modules compiled for the 4.35.0-rc2 build) is no longer a dependency.

### 2026-11-28: deduplication against Tau Ceti

- `FundamentalGroup.mapOfEq_rfl` was removed from `Thurston/Donor/ELC/CoveringNaturality.lean`. The identical lemma in Tau Ceti's `TauCeti.AlgebraicTopology.FundamentalGroup.Basic` (basepoint implicit) is used instead. The clash appeared once the Tau Ceti Schoenflies import entered the build.
