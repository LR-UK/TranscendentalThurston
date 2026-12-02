module

public import Thurston.Topology.BandAssembly
public import Thurston.Topology.ReflectAnnulus
public import Thurston.Cylinder.CylinderData

@[expose] public section

/-! # A common conformal annulus around compact parts of disjoint collars -/

open Set Function Metric Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A compact subset of an embedded conformal annulus is contained in
the image of a strictly trimmed subannulus. -/
theorem ConfAnnulus.exists_trim_of_compact_subset
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (A : ConfAnnulus X)
    {K : Set X} (hK : IsCompact K) (hKA : K ⊆ A.image) :
    ∃ p q : ℝ, A.r₁ < p ∧ p < q ∧ q < A.r₂ ∧ K ⊆ A.e '' annulus p q := by
  rcases K.eq_empty_or_nonempty with h | hNe
  · refine ⟨(2 * A.r₁ + A.r₂) / 3, (A.r₁ + 2 * A.r₂) / 3, ?_, ?_, ?_, ?_⟩
    · linarith [A.lt]
    · linarith [A.lt]
    · linarith [A.lt]
    · rw [h]; exact empty_subset _
  let J := invFunOn A.e A.dom
  have hJc : ContinuousOn J A.image :=
    continuousOn_invFunOn_of_injOn (isOpen_annulus _ _) A.continuousOn_e A.inj
  have hJm : MapsTo J K A.dom := fun _ hx => invFunOn_mem (hKA hx)
  have hK' : IsCompact (J '' K) := hK.image_of_continuousOn (hJc.mono hKA)
  have hNe' : (J '' K).Nonempty := hNe.image J
  obtain ⟨z, hz, hMin⟩ := hK'.exists_isMinOn hNe' continuous_norm.continuousOn
  obtain ⟨w, hw, hMax⟩ := hK'.exists_isMaxOn hNe' continuous_norm.continuousOn
  have hRange : J '' K ⊆ A.dom := image_subset_iff.2 hJm
  let p := (A.r₁ + ‖z‖) / 2
  let q := (‖w‖ + A.r₂) / 2
  have hp : A.r₁ < p := by dsimp [p]; linarith [(hRange hz).1]
  have hp' : p < ‖z‖ := by dsimp [p]; linarith [(hRange hz).1]
  have hq : q < A.r₂ := by dsimp [q]; linarith [(hRange hw).2]
  have hq' : ‖w‖ < q := by dsimp [q]; linarith [(hRange hw).2]
  refine ⟨p, q, hp, hp'.trans_le ((hMin hw).trans hq'.le), hq, ?_⟩
  intro x hx
  have hz' := mem_image_of_mem J hx
  exact ⟨J x, ⟨hp'.trans_le (hMin hz'), (hMax hz').trans_lt hq'⟩, invFunOn_eq (hKA hx)⟩

/-- Disjoint conformal annuli with the same essential nonperipheral
core class have a common conformal annulus around prescribed compact
parts of their images. -/
theorem exists_common_confAnnulus_containing_compact_parts
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {P : Finset X} {π : ℂ → X}
    (hπ : MS.IsHoloDiscCover (P : Set X) π) {ι : Type*} [Fintype ι] [Nonempty ι]
    {γ : C(Circle, puncturedOpens P)} (hEss : IsEssentialLoop γ) (hNon : ¬ IsPeripheralLoop P γ)
    (A : ι → ConfAnnulus (puncturedOpens P)) (K : ι → Set (puncturedOpens P))
    (hA : ∀ i, (A i).HasCore γ) (hDisj : Pairwise fun i j => Disjoint (A i).image (A j).image)
    (hK : ∀ i, IsCompact (K i)) (hKA : ∀ i, K i ⊆ (A i).image) :
    ∃ B : ConfAnnulus (puncturedOpens P), ∀ i, K i ⊆ B.image := by
  classical
  obtain ⟨w, hw, hwπ⟩ := hπ.surj (γ 1) (γ 1).2
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, k, hk, hk1, hkM⟩ :=
    hπ.exists_dilation_normal_form P.finite_toSet γ hEss hNon ⟨w, mem_ball_zero_iff.2 hw⟩ hwπ
  choose D hDmod hDimg hDcore using fun i => (A i).exists_core_homotopic (hA i)
  choose p q hp hpq hq hIK using fun i =>
    (D i).exists_trim_of_compact_subset (hK i) ((hDimg i).symm ▸ hKA i)
  let r₁ (i : ι) := (D i).r₁
  let r₂ (i : ι) := (D i).r₂
  let e (i : ι) (z : ℂ) := ((D i).e z : X)
  have heA (i : ι) (z : ℂ) (_ : z ∈ annulus (r₁ i) (r₂ i)) : e i z ∉ (P : Set X) :=
    ((D i).e z).2
  have hec (i : ι) : ContinuousOn (e i) (annulus (r₁ i) (r₂ i)) :=
    continuous_subtype_val.comp_continuousOn (D i).continuousOn_e
  have hed (i : ι) (z : ℂ) (hz : z ∈ annulus (r₁ i) (r₂ i)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z :=
    ((contMDiff_subtype_val (n := 1) (U := puncturedOpens P) _).mdifferentiableAt
      one_ne_zero).comp z ((D i).holo z hz)
  have hei (i : ι) : InjOn (e i) (annulus (r₁ i) (r₂ i)) := fun _ hz _ hw he =>
    (D i).inj hz hw (Subtype.ext he)
  have hde (i j : ι) (hij : i ≠ j) :
      Disjoint (e i '' annulus (r₁ i) (r₂ i)) (e j '' annulus (r₁ j) (r₂ j)) := by
    have h : Disjoint (A i).image (A j).image := hDisj hij
    rw [← hDimg i, ← hDimg j] at h
    have h' := (disjoint_image_iff Subtype.val_injective).2 h
    rw [ConfAnnulus.image, ConfAnnulus.image, image_image, image_image] at h'
    exact h'
  choose E hEc hEl hEG using fun i =>
    hπ.exists_planar_lift γ hΓ hG hGπ hGΓ (D i).pos (D i).lt
      (D i).coreRadius_mem (hec i) (heA i) (D i).core (fun _ => rfl) (hDcore i).symm
  obtain ⟨B, hBcover, hBavoid, -, -, -⟩ := hπ.exists_band_confAnnulus_with_images γ hΓ
    (isDiskAutPlus_mapsTo_disk G hG) hGπ hGΓ hζ hk1 hkM.1 hkM.2 r₁ r₂ p q
    (fun i => (D i).pos) hp hpq hq e hei hed heA hde E hEc hEl hEG
  let C := B.toOpens (puncturedOpens P) hBavoid
  refine ⟨C, ?_⟩
  intro i y hy
  obtain ⟨z, hz, rfl⟩ := hIK i hy
  obtain ⟨u, hu, he⟩ := hBcover i (mem_image_of_mem (e i) hz)
  exact ⟨u, hu, Subtype.ext ((B.val_toOpens_e (puncturedOpens P) hBavoid hu).trans he)⟩

end Thurston
