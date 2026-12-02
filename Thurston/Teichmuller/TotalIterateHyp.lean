module

public import Thurston.PartialMap.SurfaceIterateCovering
public import Thurston.Teichmuller.DescentDischarge

@[expose] public section

/-! # Pullback hypotheses for iterates of a total finite-to-one map -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u v w

section Composition

variable {S : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- Compose local quasiconformal maps where the first map lands in
the open set on which the second has the local dilatation bound. -/
theorem IsLocallyKQCOn.comp_of_mapsTo
    {g : S → X} {f : X → Y} {U : Set S} {V : Set X} {K L : ℝ}
    (hg : IsLocallyKQCOn K g U) (hf : IsLocallyKQCOn L f V) (hUV : MapsTo g U V) :
    IsLocallyKQCOn (K * L) (f ∘ g) U := by
  intro x hx
  obtain ⟨D, hDo, hxD, hDdom, hDU, hD⟩ := hg x hx
  obtain ⟨E, hEo, hgxE, hEdom, _, hE⟩ := hf (g x) (hUV hx)
  let ex := chartAt ℂ x
  let eg := chartAt ℂ (g x)
  let ef := chartAt ℂ (f (g x))
  let F := chartExpr ex eg g
  let W := D ∩ F ⁻¹' E
  have hWo : IsOpen W := hD.2.2.1.1.isOpen_inter_preimage hDo hEo
  have hback (z : ℂ) (hz : z ∈ D) : eg.symm (F z) = g (ex.symm z) :=
    eg.left_inv (hDdom hz).2
  refine ⟨W, hWo, ⟨hxD, ?_⟩, ?_, ?_, ?_⟩
  · change eg (g (ex.symm (ex x))) ∈ E
    rwa [ex.left_inv (mem_chart_source ℂ x)]
  · intro z hz
    refine ⟨(hDdom hz.1).1, ?_⟩
    have hs := (hEdom hz.2).2
    change f (eg.symm (F z)) ∈ ef.source at hs
    change f (g (ex.symm z)) ∈ ef.source
    rwa [hback z hz.1] at hs
  · exact (image_mono inter_subset_left).trans hDU
  · have hFW : IsKQC F W K := t3b_isKQC_restrict hD hWo inter_subset_left
    have h := thm7_1_comp hFW hE (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)
    refine ad_isKQC_congr h fun z hz => ?_
    change ef (f (g (ex.symm z))) = ef (f (eg.symm (F z)))
    rw [hback z hz.1]

end Composition

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- The honest partial iterate, here applied to a map defined on the whole surface. -/
def iterateLocalMap (f : LocalMap S) (hf : Continuous f.map) (n : ℕ) : LocalMap S :=
  ⟨⟨f.iterateDomain n, f.isOpen_iterateDomain hf n⟩, f.iterateMap n⟩

theorem iterateLocalMap_source_eq_univ {n : ℕ} (hf : (f.source : Set S) = univ)
    (hc : Continuous f.map) : ((iterateLocalMap f hc n).source : Set S) = univ := by
  change f.iterateDomain n = univ
  induction n with
  | zero => exact f.iterateDomain_zero
  | succ n ih =>
      rw [f.iterateDomain_succ, hf, ih, preimage_univ, inter_self]

theorem iterateLocalMap_totalize {n : ℕ} (hf : (f.source : Set S) = univ)
    (hc : Continuous f.map) : (iterateLocalMap f hc n).totalize = f.totalize^[n] := by
  funext x
  have hx : x ∈ (iterateLocalMap f hc n).source := by
    change x ∈ ((iterateLocalMap f hc n).source : Set S)
    rw [iterateLocalMap_source_eq_univ hf hc]
    exact mem_univ x
  exact (LocalMap.totalize_eq _ hx).trans rfl

/-- Finite fibres persist under finite iteration. -/
theorem finite_preimage_iterate_of_finite_fibres {g : S → S}
    (hf : ∀ y, (g ⁻¹' {y}).Finite) {E : Set S} (hE : E.Finite) (n : ℕ) :
    (g^[n] ⁻¹' E).Finite := by
  induction n with
  | zero => simpa using hE
  | succ n ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact ih.preimage' (fun y _ => hf y)

/-- The pullback hypotheses for a total finite-to-one marked map hold
for every iterate of the map, with the same marking. -/
theorem PullbackHyp.iterate_total
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0) (h : PullbackHyp (A : Set S) f)
    (hf : (f.source : Set S) = univ) (hfib : ∀ y, (f.totalize ⁻¹' {y}).Finite) (n : ℕ) :
    PullbackHyp (A : Set S) (iterateLocalMap f h.continuous n) := by
  let F := iterateLocalMap f h.continuous n
  have hF : (F.source : Set S) = univ := iterateLocalMap_source_eq_univ hf h.continuous
  have hFt : F.totalize = f.totalize^[n] := iterateLocalMap_totalize hf h.continuous
  have hfc : Continuous f.totalize := by
    have hh := f.continuousOn_totalize h.continuous
    rwa [hf, continuousOn_univ] at hh
  have hFo : IsOpenMap F.map := by
    have hfo : IsOpenMap f.totalize := by
      let toSource : S → f.source := fun x => ⟨x, by
        change x ∈ (f.source : Set S)
        rw [hf]
        exact mem_univ x⟩
      have hto : IsOpenMap toSource := by
        intro U hU
        have he : toSource '' U = Subtype.val ⁻¹' U := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · exact fun hx => ⟨x, hx, Subtype.ext rfl⟩
        rw [he]
        exact hU.preimage continuous_subtype_val
      convert h.isOpenMap.comp hto using 1
      funext x
      exact f.totalize_eq (toSource x).2
    have hi (k : ℕ) : IsOpenMap (f.totalize^[k]) := by
      induction k with
      | zero => exact (Homeomorph.refl S).isOpenMap
      | succ k ih => rw [Function.iterate_succ]; exact ih.comp hfo
    exact (hi n).comp F.source.isOpen.isOpenMap_subtype_val
  have hfcF : Continuous F.map := (hfc.iterate n).comp continuous_subtype_val
  have hsing : F.singularValues ⊆ (A : Set S) := by
    have hcover := f.isCoveringMap_restrictPreimage_iterateMap_of_finite
      A.finite_toSet h.continuous h.singularValues h.forward n
    have hA := A.finite_toSet.isClosed.isOpen_compl
    have hOn : IsCoveringMapOn F.map (A : Set S)ᶜ :=
      IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hA (hA.preimage hfcF) hcover
    intro x hx
    by_contra hxA
    exact hx ⟨(A : Set S)ᶜ, hA, hxA, hOn⟩
  have hfwd : MapsTo f.totalize (A : Set S) (A : Set S) := by
    intro x hx
    have hxF : x ∈ f.source := by
      change x ∈ (f.source : Set S)
      rw [hf]
      exact mem_univ x
    rw [f.totalize_eq hxF]
    exact h.forward ⟨x, hxF⟩ hx
  have hR (k : ℕ) :
      ∃ K : ℝ, 1 ≤ K ∧ IsLocallyKQCOn K (f.totalize^[k]) ((f.totalize^[k]) ⁻¹' (A : Set S)ᶜ) := by
    obtain ⟨K, hK, hQC⟩ := h.qc
    have hQC' : IsLocallyKQCOn K f.totalize (f.totalize ⁻¹' (A : Set S)ᶜ) := by
      simpa [regDomain, hf] using hQC
    induction k with
    | zero =>
        refine ⟨1, le_rfl, ?_⟩
        change IsLocallyKQCOn 1 id (id ⁻¹' (A : Set S)ᶜ)
        intro x hx
        let E := chartAt ℂ x
        let U := E.target ∩ E.symm ⁻¹' ((A : Set S)ᶜ)
        have hU := E.isOpen_inter_preimage_symm A.finite_toSet.isClosed.isOpen_compl
        have hUsub : U ⊆ chartDomain E E id := fun z hz => ⟨hz.1, E.map_target hz.1⟩
        refine ⟨U, hU, ⟨E.map_source (mem_chart_source ℂ x), ?_⟩, hUsub, ?_, ?_⟩
        · rw [mem_preimage, E.left_inv (mem_chart_source ℂ x)]
          exact hx
        · rintro _ ⟨z, hz, rfl⟩
          exact hz.2
        · exact t3b_isKQC_restrict ((isKQuasiconformal_refl (X := S)).2 x) hU hUsub
    | succ k ih =>
        obtain ⟨L, hL, hLQC⟩ := ih
        rw [Function.iterate_succ]
        refine ⟨K * L, one_le_mul_of_one_le_of_one_le hK hL, ?_⟩
        let U := (f.totalize^[k] ∘ f.totalize) ⁻¹' (A : Set S)ᶜ
        have hUsub : U ⊆ f.totalize ⁻¹' (A : Set S)ᶜ := by
          intro x hx hfx
          exact hx (hfwd.iterate k hfx)
        apply IsLocallyKQCOn.comp_of_mapsTo (g := f.totalize) (U := U) _ hLQC (fun _ hx => hx)
        intro x hx
        obtain ⟨D, hDo, hxD, hDdom, hDV, hD⟩ := hQC' x (hUsub hx)
        let E := chartAt ℂ x
        let V := D ∩ E.symm ⁻¹' U
        have hUo : IsOpen U := A.finite_toSet.isClosed.isOpen_compl.preimage
          ((hfc.iterate k).comp hfc)
        have hVo : IsOpen V := by
          have he : V = D ∩ (E.target ∩ E.symm ⁻¹' U) := by
            ext z
            exact ⟨fun hz => ⟨hz.1, (hDdom hz.1).1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
          rw [he]
          exact hDo.inter (E.isOpen_inter_preimage_symm hUo)
        refine ⟨V, hVo, ⟨hxD, ?_⟩, fun _ hz => hDdom hz.1, ?_,
          t3b_isKQC_restrict hD hVo inter_subset_left⟩
        · change E.symm (E x) ∈ U
          rwa [E.left_inv (mem_chart_source ℂ x)]
        · rintro _ ⟨z, hz, rfl⟩
          exact hz.2
  apply PullbackHyp.of_nonexceptional hg hex hfcF hFo hsing
  · intro x hx
    exact hfwd.iterate n hx
  · obtain ⟨K, hK, hKQC⟩ := hR n
    exact ⟨K, hK, by simpa [regDomain, hF, hFt] using hKQC⟩
  · intro x _ _
    have hfin : ((f.totalize^[n]) ⁻¹' (A : Set S)).Finite :=
      finite_preimage_iterate_of_finite_fibres hfib A.finite_toSet n
    have hn : ((f.totalize^[n]) ⁻¹' (A : Set S) \ {x})ᶜ ∈ 𝓝 x :=
      (hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with y hy hyx
    refine ⟨by rw [hF]; exact mem_univ y, ?_⟩
    change F.totalize y ∉ (A : Set S)
    rw [hFt]
    exact fun h => hy ⟨h, hyx⟩

end Thurston
