module

public import Thurston.Teichmuller.Isotopy
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Extending an ambient isotopy that is fixed outside a compact set -/

open Set Function Topology Filter TauCeti unitInterval

noncomputable section
namespace Thurston

/-- A continuous family of bijections that is uniformly proper
extends to an ambient isotopy fixing infinity when it starts at the identity. -/
theorem exists_ambientIsotopy_onePoint_of_uniformly_proper
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (Φ : C(I × X, X)) (hzero : ∀ x : X, Φ (0, x) = x)
    (hBij : ∀ t : I, Bijective fun x : X => Φ (t, x))
    (hproper : ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧
      ∀ t : I, ∀ x : X, Φ (t, x) ∈ K → x ∈ L) :
    ∃ Ψ : AmbientIsotopy (OnePoint X),
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      ∀ t : I, ∀ x : X, Ψ.toContinuousMap (t, (x : OnePoint X)) =
        (Φ (t, x) : OnePoint X) := by
  let E (p : I × OnePoint X) : OnePoint X := OnePoint.rec OnePoint.infty
    (fun x => (Φ (p.1, x) : OnePoint X)) p.2
  have hinfty (t : I) : E (t, OnePoint.infty) = OnePoint.infty := rfl
  have hcoe (t : I) (x : X) : E (t, (x : OnePoint X)) =
      (Φ (t, x) : OnePoint X) := rfl
  have hEc : Continuous E := by
    apply continuous_iff_continuousAt.2
    rintro ⟨t, z⟩
    induction z using OnePoint.rec with
    | infty =>
      change Tendsto E (𝓝 (t, OnePoint.infty)) (𝓝 OnePoint.infty)
      apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2
      intro K hK
      obtain ⟨L, hL, hLΦ⟩ := hproper K hK.2
      let U := ((OnePoint.some : X → OnePoint X) '' L)ᶜ
      have ho : IsOpen U := (hL.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hmem : OnePoint.infty ∈ U := by
        rintro ⟨x, -, hx⟩
        exact OnePoint.coe_ne_infty x hx
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hmem)] with p hp
      rcases p with ⟨u, w⟩
      induction w using OnePoint.rec with
      | infty => rw [hinfty]; exact Or.inr (mem_singleton _)
      | coe w =>
        have hw : w ∉ L := fun h => hp (mem_image_of_mem _ h)
        rw [hcoe]
        exact Or.inl (mem_image_of_mem _ (fun h => hw (hLΦ u w h)))
    | coe z =>
      let j : I × X → I × OnePoint X :=
        Prod.map id (OnePoint.some : X → OnePoint X)
      have hj : IsOpenEmbedding j :=
        (IsOpenEmbedding.id : IsOpenEmbedding (id : I → I)).prodMap OnePoint.isOpenEmbedding_coe
      apply (hj.continuousAt_iff (g := E) (x := (t, z))).1
      change ContinuousAt (OnePoint.some ∘ Φ) (t, z)
      exact (OnePoint.continuous_coe.comp Φ.continuous).continuousAt
  have hslice (t : I) : Bijective fun z : OnePoint X => E (t, z) := by
    have hh := hBij t
    constructor
    · intro x y he
      induction x using OnePoint.rec <;> induction y using OnePoint.rec
      · rfl
      · exact (OnePoint.coe_ne_infty _ he.symm).elim
      · exact (OnePoint.coe_ne_infty _ he).elim
      · exact congrArg OnePoint.some (hh.injective (OnePoint.coe_injective he))
    · intro y
      induction y using OnePoint.rec with
      | infty => exact ⟨OnePoint.infty, hinfty t⟩
      | coe y =>
        obtain ⟨x, hx⟩ := hh.surjective y
        exact ⟨(x : OnePoint X), congrArg OnePoint.some hx⟩
  let F (p : I × OnePoint X) : I × OnePoint X := (p.1, E p)
  have hFc : Continuous F := continuous_fst.prodMk hEc
  have hFb : Bijective F := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      have hst : s = t := congrArg Prod.fst h
      subst t
      exact Prod.ext rfl ((hslice s).injective (congrArg Prod.snd h))
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (hslice t).surjective y
      exact ⟨(t, x), Prod.ext rfl hx⟩
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F hFb) (show Continuous (Equiv.ofBijective F hFb) from hFc)
  let Ψ : AmbientIsotopy (OnePoint X) :=
    { toFun := E
      continuous_toFun := hEc
      isHomeomorph_total' := e.isHomeomorph
      map_zero_left' := fun w => by
        induction w using OnePoint.rec with
        | infty => exact hinfty 0
        | coe w => rw [hcoe, hzero] }
  exact ⟨Ψ, hinfty, hcoe⟩

/-- An isotopy fixed off one compact set extends to the one-point
compactification, where it fixes infinity throughout. -/
theorem exists_ambientIsotopy_onePoint_of_fixed_off_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (Φ : AmbientIsotopy X) {K : Set X} (hK : IsCompact K)
    (hfix : ∀ t : I, ∀ x ∉ K, Φ.toContinuousMap (t, x) = x) :
    ∃ Ψ : AmbientIsotopy (OnePoint X),
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      ∀ t : I, ∀ x : X, Ψ.toContinuousMap (t, (x : OnePoint X)) =
        (Φ.toContinuousMap (t, x) : OnePoint X) :=
  exists_ambientIsotopy_onePoint_of_uniformly_proper Φ.toContinuousMap Φ.map_zero_left
    (fun t => (Φ.isHomeomorph_apply t).bijective) fun C hC => by
    refine ⟨K ∪ C, hK.union hC, fun t x hx => ?_⟩
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr (hfix t x hxK ▸ hx)

/-- A homeomorphism fixing infinity is the one-point extension of its
restriction to the complement of infinity. -/
theorem exists_planeHomeomorph_of_fixes_infty
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (h : OnePoint X ≃ₜ OnePoint X) (hinfty : h OnePoint.infty = OnePoint.infty) :
    ∃ f : X ≃ₜ X, f.onePointCongr = h := by
  let e := (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.toHomeomorph
  have hiff (z : OnePoint X) : z ∈ range (OnePoint.some : X → OnePoint X) ↔
      h z ∈ range (OnePoint.some : X → OnePoint X) := by
    apply not_iff_not.mp
    simp only [OnePoint.notMem_range_coe_iff]
    exact ⟨fun e => e ▸ hinfty, fun he => h.injective (he.trans hinfty.symm)⟩
  let H := h.subtype hiff
  let f : X ≃ₜ X := (e.trans H).trans e.symm
  refine ⟨f, Homeomorph.ext fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact hinfty.symm
  | coe z =>
    change OnePoint.some (f z) = h (OnePoint.some z)
    exact congrArg Subtype.val (e.apply_symm_apply (H (e z)))

end Thurston

