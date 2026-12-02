module

public import Thurston.Topology.TwoAnnularEnds
public import Thurston.Topology.AnnulusNearCore
public import Thurston.Topology.AnnulusSides

@[expose] public section

/-! # Analytic planar collars and radial end correspondence -/

open Set Function Metric Topology LiZhongQC
noncomputable section

namespace Thurston

/-- A collar of a boundary component whose exterior radial half lies on
the side of the annulus. -/
structure PlanarAnnularCollar (W C : Set ℂ) where
  low : ℝ
  high : ℝ
  low_pos : 0 < low
  low_lt_one : low < 1
  one_lt_high : 1 < high
  e : ℂ → ℂ
  holo : DifferentiableOn ℂ e (annulus low high)
  inj : InjOn e (annulus low high)
  image_circle : e '' sphere 0 1 = C
  interior_iff : ∀ z ∈ annulus low high, e z ∈ W ↔ 1 < ‖z‖

namespace PlanarAnnularCollar

variable {W C : Set ℂ} (D : PlanarAnnularCollar W C)

/-- A one-sided neighbourhood of the collared boundary within the annulus. -/
def innerNeighborhood (δ : ℝ) : Set ℂ :=
  D.e '' annulus 1 (min D.high (1 + δ))

private def openNeighborhood (δ : ℝ) : Set ℂ :=
  D.e '' annulus D.low (min D.high (1 + δ))

private theorem source_subset (δ : ℝ) :
    annulus 1 (min D.high (1 + δ)) ⊆ annulus D.low D.high :=
  annulus_subset_annulus D.low_lt_one.le (min_le_left _ _)

private theorem openNeighborhood_source_subset (δ : ℝ) :
    annulus D.low (min D.high (1 + δ)) ⊆ annulus D.low D.high :=
  annulus_subset_annulus le_rfl (min_le_left _ _)

theorem innerNeighborhood_subset (δ : ℝ) : D.innerNeighborhood δ ⊆ W := by
  rintro _ ⟨w, hw, rfl⟩
  exact (D.interior_iff _ (D.source_subset δ hw)).2 hw.1

theorem innerNeighborhood_mono {δ ε : ℝ} (h : δ ≤ ε) :
    D.innerNeighborhood δ ⊆ D.innerNeighborhood ε :=
  image_mono (annulus_subset_annulus le_rfl (min_le_min_left _ (add_le_add_right h _)))

private theorem circle_subset_openNeighborhood {δ : ℝ} (hδ : 0 < δ) :
    C ⊆ D.openNeighborhood δ := by
  have h : sphere (0 : ℂ) 1 ⊆ annulus D.low (min D.high (1 + δ)) := by
    intro z hz
    have hz₁ := mem_sphere_zero_iff_norm.1 hz
    change D.low < ‖z‖ ∧ ‖z‖ < min D.high (1 + δ)
    rw [hz₁]
    exact ⟨D.low_lt_one, lt_min D.one_lt_high (by linarith)⟩
  exact (D.image_circle.symm.subset).trans (image_mono h)

private theorem isOpen_openNeighborhood (δ : ℝ) : IsOpen (D.openNeighborhood δ) := by
  exact (isOpen_annulus _ _).image_of_continuousOn_of_injOn (M := ℂ) (E := ℂ) (F := ℂ)
    (D.holo.continuousOn.mono (D.openNeighborhood_source_subset δ))
    (D.inj.mono (D.openNeighborhood_source_subset δ)) rfl

private theorem inter_openNeighborhood (δ : ℝ) :
    W ∩ D.openNeighborhood δ = D.innerNeighborhood δ := by
  ext x
  constructor
  · rintro ⟨hw, z, hz, rfl⟩
    exact ⟨z, ⟨(D.interior_iff _ (D.openNeighborhood_source_subset δ hz)).1 hw, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(D.interior_iff _ (D.source_subset δ hz)).2 hz.1, z, ⟨D.low_lt_one.trans hz.1, hz.2⟩, rfl⟩

private theorem innerNeighborhood_nonempty {δ : ℝ} (hδ : 0 < δ) :
    (D.innerNeighborhood δ).Nonempty := by
  let b := min D.high (1 + δ)
  have hb : 1 < b := lt_min D.one_lt_high (by linarith)
  obtain ⟨x, hx, hxb⟩ := exists_between hb
  refine ⟨D.e (x : ℂ), (x : ℂ), ?_, rfl⟩
  show 1 < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < b
  rw [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hx).le]
  exact ⟨hx, hxb⟩

private theorem innerNeighborhood_preconnected {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (D.innerNeighborhood δ) :=
  isPreconnected_annulus_image one_pos (lt_min D.one_lt_high (by linarith))
    (D.holo.continuousOn.mono (D.source_subset δ))

private theorem disjoint_boundary {W C : Set ℂ} (D : PlanarAnnularCollar W C) : Disjoint W C := by
  rw [Set.disjoint_left]
  intro y hy hC
  obtain ⟨z, hz, rfl⟩ := D.image_circle.symm ▸ hC
  have hn := mem_sphere_zero_iff_norm.1 hz
  have hA : z ∈ annulus D.low D.high := ⟨hn ▸ D.low_lt_one, hn ▸ D.one_lt_high⟩
  exact (lt_irrefl 1) (hn ▸ (D.interior_iff _ hA).1 hy)

private theorem exists_innerNeighborhood_disjoint {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ δ > 0, Disjoint (D.innerNeighborhood δ) K := by
  let V := annulus D.low D.high ∩ D.e ⁻¹' Kᶜ
  have ho : IsOpen V := D.holo.continuousOn.isOpen_inter_preimage (isOpen_annulus _ _) hK.isClosed.isOpen_compl
  have hV : sphere (0 : ℂ) 1 ⊆ V := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.1 hz
    refine ⟨⟨hn ▸ D.low_lt_one, hn ▸ D.one_lt_high⟩, ?_⟩
    intro h
    exact disjoint_left.1 D.disjoint_boundary (hKW h) (D.image_circle.subset (mem_image_of_mem D.e hz))
  obtain ⟨a, b, -, ha, hb, hab⟩ :=
    exists_round_annulus_subset_open_of_sphere_subset ho one_pos hV
  refine ⟨b - 1, sub_pos.2 hb, disjoint_left.2 ?_⟩
  rintro y ⟨z, hz, rfl⟩ hy
  have hzb : ‖z‖ < b := by
    have h := hz.2.trans_le (min_le_right _ _)
    linarith
  exact (hab ⟨ha.trans hz.1, hzb⟩).2 hy

end PlanarAnnularCollar

/-- A conformal annulus with analytic collars has its two radial ends
in bijection with the chosen collars. -/
theorem exists_planar_collar_end_correspondence
    {W : Set ℂ} {C : Bool → Set ℂ} (D : ∀ i, PlanarAnnularCollar W (C i))
    (hW : IsCompact (W ∪ C false ∪ C true)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : IsHomeomorphOnto f W (annulus r R)) :
    ∃ p : Bool → Bool, Function.Injective p ∧
      (∀ i δ, 0 < δ → ∃ ε > 0, MapsTo f ((D i).innerNeighborhood ε) (roundAnnulusEnd r R (p i) δ)) ∧
      ∀ i δ, 0 < δ → ∃ ε > 0, roundAnnulusEnd r R (p i) ε ⊆ f '' (D i).innerNeighborhood δ := by
  apply exists_roundAnnulusEnd_correspondence hr hrR hf (fun i => (D i).innerNeighborhood)
    (fun i => (D i).innerNeighborhood_subset) (fun i => (D i).innerNeighborhood_mono)
    (fun i _ => (D i).innerNeighborhood_nonempty)
    (fun i _ => (D i).innerNeighborhood_preconnected) ?_ (fun i => (D i).exists_innerNeighborhood_disjoint)
  intro δ ε hδ hε
  let A := (D false).openNeighborhood δ
  let B := (D true).openNeighborhood ε
  have hAB : IsOpen (A ∪ B) :=
    ((D false).isOpen_openNeighborhood _).union ((D true).isOpen_openNeighborhood _)
  have hC₀ : C false ⊆ A := (D false).circle_subset_openNeighborhood hδ
  have hC₁ : C true ⊆ B := (D true).circle_subset_openNeighborhood hε
  have hEq : W \ ((D false).innerNeighborhood δ ∪ (D true).innerNeighborhood ε) =
      (W ∪ C false ∪ C true) \ (A ∪ B) := by
    rw [← (D false).inter_openNeighborhood, ← (D true).inter_openNeighborhood]
    ext z
    constructor
    · rintro ⟨hz, hNot⟩
      refine ⟨Or.inl (Or.inl hz), fun h => hNot ?_⟩
      rcases h with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro ⟨(hz | hz) | hz, hn⟩
      · exact ⟨hz, fun h => hn (h.elim (fun he => Or.inl he.2) (fun he => Or.inr he.2))⟩
      · exact (hn (Or.inl (hC₀ hz))).elim
      · exact (hn (Or.inr (hC₁ hz))).elim
  exact hEq.symm ▸ hW.diff hAB

end Thurston
