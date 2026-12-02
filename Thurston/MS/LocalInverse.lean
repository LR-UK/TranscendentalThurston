module

public import Thurston.Teichmuller.QCCalculus
public import Thurston.MS.FinalQC

@[expose] public section

/-! # Holomorphic local inverses, and chart independence for two-chart expressions

* **Holomorphic local inverses** (`exists_holomorphic_localInverse`). A map `g : Y → X` of
  Riemann surfaces which is holomorphic and injective near `u` has a holomorphic local inverse
  `s` near `g u`: `s ∘ g = id` near `u` and `g ∘ s = id` near `g u`. In charts this is the planar
  statement that an injective holomorphic map of an open set is open with holomorphic inverse
  (Li–Zhong `IsConformalOnto.symm`, `IsConformalOnto.isOpen`). The form used by `hloc` in
  `D2.lean` / `ExtendIsotopy.lean` is `exists_localInverse_of_isOpen`.
* **Chart independence for `pairExpr`** (`isKQuasiconformal_iff_pairExpr`): `f` is `K`-q.c. iff
  every two-chart expression `pairExpr f a b` is `K`-q.c. on `pairDomain f a b`.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.MS

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 X]

/-- **Chart independence**: `f` is `K`-quasiconformal iff every two-chart expression
`φ_b ∘ f ∘ φ_a⁻¹` is `K`-q.c. on its natural domain. -/
theorem isKQuasiconformal_iff_pairExpr {K : ℝ} {f : Y ≃ₜ X} :
    IsKQuasiconformal K f ↔ 1 ≤ K ∧ ∀ (a : Y) (b : X),
      IsKQC (pairExpr f a b) (pairDomain f a b) K :=
  isKQuasiconformal_iff_chartAt

/-- **Holomorphic local inverse.** If `g` is holomorphic near `u` and injective on a neighbourhood
of `u`, there is `s : X → Y`, holomorphic near `g u`, with `s ∘ g = id` near `u` and
`g ∘ s = id` near `g u`. -/
theorem exists_holomorphic_localInverse {g : Y → X} {u : Y}
    (hg : ∀ᶠ v in 𝓝 u, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g v) (hinj : ∃ N ∈ 𝓝 u, InjOn g N) :
    ∃ s : X → Y, (∀ᶠ x in 𝓝 (g u), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x) ∧
      (∀ᶠ v in 𝓝 u, s (g v) = v) ∧ (∀ᶠ x in 𝓝 (g u), g (s x) = x) := by
  obtain ⟨S, -, hSo, huS, hSd, hSi⟩ := exists_open_mdiff_injOn hg hinj univ_mem
  set a := chartAt ℂ u
  set b := chartAt ℂ (g u)
  set ψ := chartExpr a b g
  set V := chartDomain a b g ∩ a.symm ⁻¹' S
  have hVo : IsOpen V := isOpen_pairDomain_inter hSo
    (fun v hv => (hSd v hv).continuousAt.continuousWithinAt) u (g u)
  have hψ : IsConformalOnto ψ V (ψ '' V) := isConformalOnto_chartExpr hSd hSi
    (IsManifold.chart_mem_maximalAtlas u) (IsManifold.chart_mem_maximalAtlas (g u))
  have hinv := hψ.symm hVo
  have hWo : IsOpen (ψ '' V) := hψ.isOpen hVo
  have hau : a.symm (a u) = u := a.left_inv (mem_chart_source ℂ u)
  have hz0 : a u ∈ V := by
    refine ⟨⟨a.map_source (mem_chart_source ℂ u), ?_⟩, ?_⟩
    · show g (a.symm (a u)) ∈ b.source
      rw [hau]; exact mem_chart_source ℂ (g u)
    · show a.symm (a u) ∈ S
      rw [hau]; exact huS
  have hψ0 : ψ (a u) = b (g u) := by
    show b (g (a.symm (a u))) = b (g u)
    rw [hau]
  set N := b.source ∩ b ⁻¹' (ψ '' V)
  have hNo : IsOpen N := b.isOpen_inter_preimage hWo
  have hgN : g u ∈ N := ⟨mem_chart_source ℂ (g u), a u, hz0, hψ0⟩
  set s : X → Y := fun x => a.symm (Function.invFunOn ψ V (b x))
  have hmem : ∀ x ∈ N, Function.invFunOn ψ V (b x) ∈ V := fun x hx =>
    Function.invFunOn_mem hx.2
  have heq : ∀ x ∈ N, ψ (Function.invFunOn ψ V (b x)) = b x := fun x hx =>
    Function.invFunOn_eq hx.2
  refine ⟨s, ?_, ?_, ?_⟩
  · filter_upwards [hNo.mem_nhds hgN] with x hx
    have hw := hmem x hx
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn ψ V) (b x) :=
      mdifferentiableAt_iff_differentiableAt.2
        ((hinv.1 (b x) hx.2).differentiableAt (hWo.mem_nhds hx.2))
    exact (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ u) hw.1.1).comp x
      (h1.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ (g u)) hx.1))
  · have hM : S ∩ a.source ∩ g ⁻¹' b.source ∈ 𝓝 u :=
      inter_mem (inter_mem (hSo.mem_nhds huS) (a.open_source.mem_nhds (mem_chart_source ℂ u)))
        ((hSd u huS).continuousAt.preimage_mem_nhds
          (b.open_source.mem_nhds (mem_chart_source ℂ (g u))))
    filter_upwards [hM] with v hv
    have hva : a.symm (a v) = v := a.left_inv hv.1.2
    have hz : a v ∈ V := by
      refine ⟨⟨a.map_source hv.1.2, ?_⟩, ?_⟩
      · show g (a.symm (a v)) ∈ b.source
        rw [hva]; exact hv.2
      · show a.symm (a v) ∈ S
        rw [hva]; exact hv.1.1
    have hψv : b (g v) = ψ (a v) := by
      show b (g v) = b (g (a.symm (a v)))
      rw [hva]
    show a.symm (Function.invFunOn ψ V (b (g v))) = v
    rw [hψv, hψ.2.1.leftInvOn_invFunOn hz, hva]
  · filter_upwards [hNo.mem_nhds hgN] with x hx
    have hw := hmem x hx
    have h1 : b (g (a.symm (Function.invFunOn ψ V (b x)))) = b x := heq x hx
    exact b.injOn hw.1.2 hx.1 h1

/-- **Holomorphic local inverses** on an open set where `g` is holomorphic and locally injective,
in the form of the hypothesis `hloc` of `D2.lean` / `ExtendIsotopy.lean`. -/
theorem exists_localInverse_of_isOpen {g : Y → X} {U : Set Y} (hU : IsOpen U)
    (hgd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g u) (hgi : ∀ u ∈ U, ∃ N ∈ 𝓝 u, InjOn g N) :
    ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧ ∀ᶠ v in 𝓝 u, s (g v) = v := by
  intro u hu
  obtain ⟨s, hs, hsg, -⟩ := exists_holomorphic_localInverse
    (Filter.mem_of_superset (hU.mem_nhds hu) fun w hw => hgd w hw) (hgi u hu)
  exact ⟨s, hs.self_of_nhds, hsg⟩

end Thurston.MS
