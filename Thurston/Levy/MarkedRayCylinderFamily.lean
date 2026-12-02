module

public import Thurston.Levy.ActualMarkedCylinderExit

@[expose] public section

/-! # Long cylinder families in the initial marking of the ray -/

open Set Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- Uniformly bounded finite families on the nonnegative ray give
families in its initial marking with the exact exit estimates. The
empty family is used at negative times only for the real-time notation. -/
theorem exists_longCylinderFamily_in_marking
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m₀ : MarkedStructure S) (m : ℝ≥0 → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (r : ∀ t, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A))
      q (r t) (teichRayParameter t))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {K₀ : ℝ} (hK₀ : 1 < K₀)
    {d : ℕ}
    [MeasurableSpace (puncturedOpens (m₀.markImage A))]
    [BorelSpace (puncturedOpens (m₀.markImage A))]
    (hPack : ∀ t, ∃ cyl : Finset (Set (puncturedOpens ((m t).markImage A))),
      cyl.card ≤ d ∧
      (∀ U ∈ cyl, ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ C : FlatCylChart (v • (b t • r t)),
        C.IsMaximal ∧ ENNReal.ofReal K₀ < C.annulus.mod ∧ C.annulus.image = U) ∧
      (⋃ U ∈ cyl, U) = longMaximalFlatCylinderRegion (b t • r t) (ENNReal.ofReal K₀)) :
    let X := puncturedOpens (m₀.markImage A)
    let T (t : ℝ≥0) := (m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)
    ∃ cyl : ℝ → Finset (Set X),
      (∀ t, (cyl t).card ≤ d) ∧ (∀ t C, C ∈ cyl t → MeasurableSet C) ∧
      (∀ t : ℝ≥0, (⋃ C ∈ cyl t, C) =
        (T t).symm '' longMaximalFlatCylinderRegion (b t • r t) (ENNReal.ofReal K₀)) ∧
      ∀ t, ∀ C ∈ cyl t, ∃ B a e : ℝ, 0 < B ∧ a ≠ 0 ∧ K₀ < tiltedMod B a e t ∧
        ∀ u, t < u → tiltedMod B a e u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C') := by
  classical
  intro X T
  choose F hCard hW hUnion using hPack
  let cyl (t : ℝ) : Finset (Set X) :=
    if ht : 0 ≤ t then (F ⟨t, ht⟩).image (Set.image (T ⟨t, ht⟩).symm) else ∅
  have hAt (t : ℝ≥0) : cyl t = (F t).image (Set.image (T t).symm) := dif_pos t.2
  have hImage (t : ℝ≥0) : (⋃ C ∈ cyl t, C) =
      (T t).symm '' longMaximalFlatCylinderRegion (b t • r t) (ENNReal.ofReal K₀) := by
    rw [hAt, ← hUnion, image_iUnion]
    ext x
    simp [image_iUnion, Finset.mem_image]
  refine ⟨cyl, ?_, ?_, hImage, ?_⟩
  · intro t
    by_cases ht : 0 ≤ t
    · rw [show cyl t = (F ⟨t, ht⟩).image (Set.image (T ⟨t, ht⟩).symm) from dif_pos ht]
      exact Finset.card_image_le.trans (hCard _)
    · simp [cyl, ht]
  · intro t C hC
    by_cases ht : 0 ≤ t
    · let u : ℝ≥0 := ⟨t, ht⟩
      have hu := hAt u
      change cyl t = _ at hu
      rw [hu] at hC
      obtain ⟨W, hW', rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨v, hv, D, hD, hM, rfl⟩ := hW u W hW'
      rw [D.image_annulus]
      exact ((T u).symm.isOpenMap _ D.isOpen_image).measurableSet
    · simp [cyl, ht] at hC
  · intro t C hC
    have ht : 0 ≤ t := by
      by_contra hn
      simp [cyl, hn] at hC
    let u : ℝ≥0 := ⟨t, ht⟩
    have hu := hAt u
    change cyl t = _ at hu
    rw [hu] at hC
    obtain ⟨W, hW', rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨v, hv, D, hD, hM, rfl⟩ := hW u W hW'
    obtain ⟨B, a, e, hB, ha, hmod, hSep⟩ :=
      exists_marked_ray_cylinder_threshold_separation hg hex m₀ m hNo r hT b hb hK₀ hv D hD hM
    refine ⟨B, a, e, hB, ha, hmod, fun s hs hms => ?_⟩
    let z : ℝ≥0 := ⟨s, ht.trans hs.le⟩
    have hU := hImage z
    change (⋃ C ∈ cyl s, C) = _ at hU
    rw [hU]
    exact hSep z hms

end Thurston