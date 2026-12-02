module

public import Thurston.Cylinder.MarkedCylinderLift
public import Thurston.Cylinder.MaximalDisjoint
public import Thurston.Cylinder.ClosedLiftImages
public import Thurston.Topology.ModFinite

@[expose] public section

/-! # The counted finite-degree lifts in one marked class -/

open Set Topology Filter TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal unitInterval

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- A finite-degree lift of a maximal vertical cylinder, with the two strip charts in the
same coordinate and the covering map defined on the open locus `V`. -/
structure LiftedMaximalCylinder (q : X → ℂ → ℂ) (G : Y → X) (V : Opens Y) where
  base : FlatCylChart q
  lift : FlatCylChart (liftQD q G)
  maximal : ∀ E : FlatCylChart q, base.F '' flatStrip base.w ⊆ E.F '' flatStrip E.w →
    E.F '' flatStrip E.w ⊆ base.F '' flatStrip base.w
  degree : ℕ
  degree_pos : 0 < degree
  width : lift.w = base.w
  circumference : lift.ℓ = degree * base.ℓ
  proj : ∀ z ∈ flatStrip lift.w, G (lift.F z) = base.F z
  in_locus : lift.F '' flatStrip lift.w ⊆ (V : Set Y) ∩ G ⁻¹' {y | IsRegularPoint q y}

namespace LiftedMaximalCylinder

variable {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y} (D : LiftedMaximalCylinder q G V)

/-- The open image of the lifted cylinder. -/
def image : Set Y := D.lift.F '' flatStrip D.lift.w

theorem isOpen_image : IsOpen D.image := D.lift.isOpen_image

theorem nonempty_image : D.image.Nonempty := by
  refine ⟨D.lift.F ((D.lift.w / 2 : ℝ) * Complex.I), _, ?_, rfl⟩
  have e : (((D.lift.w / 2 : ℝ) : ℂ) * Complex.I).im = D.lift.w / 2 := by
    simp [Complex.mul_im]
  rw [flatStrip, mem_setOf_eq, e]
  exact ⟨by linarith [D.lift.hw], by linarith [D.lift.hw]⟩

/-- The annulus in the marked punctured surface. -/
def annulus {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    ConfAnnulus (puncturedOpens A) :=
  D.lift.annulus.toOpens (puncturedOpens A) fun z hz => by
    have h : D.lift.annulus.e z ∈ D.lift.annulus.image := ⟨z, hz, rfl⟩
    rw [D.lift.image_annulus] at h
    exact hV (D.in_locus h).1

theorem annulus_image {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    Subtype.val '' (D.annulus hV).image = D.image :=
  (ConfAnnulus.toOpens_image _ _ _).trans D.lift.image_annulus

theorem annulus_mod {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    (D.annulus hV).mod = ENNReal.ofReal (D.lift.w / D.lift.ℓ) :=
  D.lift.mod_annulus

/-- The lifted strip chart with values in the punctured marked surface. -/
def puncturedStrip {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) (p : puncturedOpens A) :
    ℂ → puncturedOpens A :=
  codRestrictOpens (puncturedOpens A) D.lift.F p

theorem val_puncturedStrip {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    (p : puncturedOpens A) {z : ℂ} (hz : z ∈ flatStrip D.lift.w) :
    (D.puncturedStrip hV p z : Y) = D.lift.F z :=
  val_codRestrictOpens (hV (D.in_locus ⟨z, hz, rfl⟩).1)

theorem puncturedStrip_holo {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    (p : puncturedOpens A) (z : ℂ) (hz : z ∈ flatStrip D.lift.w) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.puncturedStrip hV p) z :=
  mdifferentiableAt_codRestrictOpens _ (isOpen_flatStrip _)
    (fun u hu => hV (D.in_locus ⟨u, hu, rfl⟩).1) hz (D.lift.vert.mdifferentiableAt hz)

theorem puncturedStrip_per {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    (p : puncturedOpens A) (z : ℂ) (hz : z ∈ flatStrip D.lift.w) :
    D.puncturedStrip hV p (z + D.lift.ℓ) = D.puncturedStrip hV p z := by
  apply Subtype.ext
  rw [D.val_puncturedStrip hV p (flatStrip_add_real hz D.lift.ℓ), D.val_puncturedStrip hV p hz,
    D.lift.per z hz]

theorem puncturedStrip_inj {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    (p : puncturedOpens A) (z : ℂ) (hz : z ∈ flatStrip D.lift.w)
    (z' : ℂ) (hz' : z' ∈ flatStrip D.lift.w)
    (h : D.puncturedStrip hV p z = D.puncturedStrip hV p z') :
    ∃ n : ℤ, z' = z + n * D.lift.ℓ := by
  apply D.lift.inj z hz z' hz'
  have he := congrArg Subtype.val h
  rwa [D.val_puncturedStrip hV p hz, D.val_puncturedStrip hV p hz'] at he

theorem puncturedStrip_core {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    (p : puncturedOpens A) :
    (ConfAnnulus.ofPeriodic D.lift.hw D.lift.hℓ (D.puncturedStrip_holo hV p)
      (D.puncturedStrip_per hV p) (D.puncturedStrip_inj hV p)).core = (D.annulus hV).core := by
  let E := D.lift.annulus
  let Z : Circle → ℂ := fun θ => (E.coreRadius : ℂ) * θ
  have hZ (θ : Circle) : Z θ ∈ E.dom := E.mem_dom_of_norm E.coreRadius_mem θ
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  change (D.puncturedStrip hV p (stripCoord D.lift.ℓ (Z θ)) : Y) =
    ((D.annulus hV).e (Z θ) : Y)
  rw [D.val_puncturedStrip hV p (stripCoord_mem D.lift.hℓ (hZ θ))]
  exact (ConfAnnulus.val_toOpens_e E (puncturedOpens A) _ (hZ θ)).symm

/-- A degree-`d` lift contributes exactly `m/d` to the series of moduli. -/
theorem mod_lift_eq {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    (D.annulus hV).mod = ENNReal.ofReal ((D.base.w / D.base.ℓ) / D.degree) := by
  rw [D.annulus_mod hV, D.width, D.circumference, div_div, mul_comm (D.base.ℓ)]

/-- Two such lift images that meet coincide. -/
theorem image_eq_of_inter (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False)
    (hcov : IsCoveringMap (fun v : V => G v))
    (E : LiftedMaximalCylinder q G V) (hinter : (D.image ∩ E.image).Nonempty) :
    D.image = E.image := by
  obtain ⟨p, ⟨z, hz, hzp⟩, ⟨w, hw, hwp⟩⟩ := hinter
  have hz₀ : z ∈ flatStrip D.base.w := D.width ▸ hz
  have hw₀ : w ∈ flatStrip E.base.w := E.width ▸ hw
  have hbase : D.base.F '' flatStrip D.base.w = E.base.F '' flatStrip E.base.w := by
    refine D.base.image_eq_of_nonempty_inter_of_maximal hq hno E.base D.maximal E.maximal
      ⟨G p, ⟨z, hz₀, ?_⟩, ⟨w, hw₀, ?_⟩⟩
    · rw [← D.proj z hz, hzp]
    · rw [← E.proj w hw, hwp]
  change D.lift.F '' flatStrip D.lift.w = E.lift.F '' flatStrip E.lift.w
  rw [D.width, E.width]
  apply image_eq_of_overlapping_strip_lifts hcov D.base E.base
  · intro z hz
    exact ((D.lift.vert z (D.width.symm ▸ hz)).1).continuousWithinAt
  · intro z hz
    exact ((E.lift.vert z (E.width.symm ▸ hz)).1).continuousWithinAt
  · intro z hz
    exact (D.in_locus ⟨z, D.width.symm ▸ hz, rfl⟩).1
  · intro z hz
    exact (E.in_locus ⟨z, E.width.symm ▸ hz, rfl⟩).1
  · intro z hz
    exact D.proj z (D.width.symm ▸ hz)
  · intro z hz
    exact E.proj z (E.width.symm ▸ hz)
  · exact hbase
  · refine ⟨p, ⟨z, hz₀, hzp⟩, ⟨w, hw₀, hwp⟩⟩

end LiftedMaximalCylinder

variable {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y} {A : Finset Y}

/-- Count the open images, so that changes of strip parametrisation create no duplicates. -/
def countedCylinderImages (q : X → ℂ → ℂ) (G : Y → X) (V : Opens Y)
    (hV : (V : Set Y) ⊆ puncturedOpens A) (α : C(Circle, puncturedOpens A)) : Set (Set Y) :=
  {W | ∃ D : LiftedMaximalCylinder q G V, D.image = W ∧ (D.annulus hV).HasCore α}

variable {hV : (V : Set Y) ⊆ puncturedOpens A} {α : C(Circle, puncturedOpens A)}

/-- One strip-chart representative of a counted image. -/
def countedCylinder (i : countedCylinderImages q G V hV α) : LiftedMaximalCylinder q G V :=
  Classical.choose i.2

theorem countedCylinder_image (i : countedCylinderImages q G V hV α) :
    (countedCylinder i).image = i.1 := (Classical.choose_spec i.2).1

theorem countedCylinder_core (i : countedCylinderImages q G V hV α) :
    ((countedCylinder i).annulus hV).HasCore α := (Classical.choose_spec i.2).2

theorem countedCylinderImages_pairwiseDisjoint (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False)
    (hcov : IsCoveringMap (fun y : V => G y)) :
    Pairwise fun i j : countedCylinderImages q G V hV α =>
      Disjoint (countedCylinder i).image (countedCylinder j).image := by
  intro i j hij
  apply disjoint_iff_inter_eq_empty.2
  by_contra! h
  have he := (countedCylinder i).image_eq_of_inter hq hno hcov (countedCylinder j) h
  rw [countedCylinder_image, countedCylinder_image] at he
  exact hij (Subtype.ext he)

/-- Second countability makes the family of distinct open lifted cylinder images countable. -/
theorem countedCylinderImages_countable [SecondCountableTopology Y] (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False)
    (hcov : IsCoveringMap (fun y : V => G y)) :
    Countable (countedCylinderImages q G V hV α) :=
  (countedCylinderImages_pairwiseDisjoint (hV := hV) (α := α) hq hno hcov).countable_of_isOpen_disjoint
    (fun i => (countedCylinder i).isOpen_image) (fun i => (countedCylinder i).nonempty_image)

/-- The punctured annuli of the counted family are pairwise disjoint. -/
theorem countedCylinderAnnuli_pairwiseDisjoint (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False)
    (hcov : IsCoveringMap (fun y : V => G y)) :
    Pairwise fun i j : countedCylinderImages q G V hV α =>
      Disjoint ((countedCylinder i).annulus hV).image ((countedCylinder j).annulus hV).image := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : (x : Y) ∈ (countedCylinder i).image :=
    (countedCylinder i).annulus_image hV ▸ mem_image_of_mem _ hxi
  have hj : (x : Y) ∈ (countedCylinder j).image :=
    (countedCylinder j).annulus_image hV ▸ mem_image_of_mem _ hxj
  exact Set.disjoint_left.1 (countedCylinderImages_pairwiseDisjoint hq hno hcov hij) hi hj

/-- The serial inequality bounds the entire sum by the modulus of the marked class. -/
theorem tsum_countedCylinder_mod_le [CompactSpace Y] (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False)
    (hcov : IsCoveringMap (fun y : V => G y))
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    (hess : IsEssentialLoop α) (hper : ¬ IsPeripheralLoop A α) :
    ∑' i : countedCylinderImages q G V hV α,
        ENNReal.ofReal ((countedCylinder i).lift.w / (countedCylinder i).lift.ℓ)
      ≤ curveMod α :=
  tsum_le_curveMod (fun i => (countedCylinder i).annulus hV)
    (serialHyp_puncturedOpens hπ α hess hper) countedCylinder_core
    (countedCylinderAnnuli_pairwiseDisjoint hq hno hcov)
    (fun i => ENNReal.ofReal ((countedCylinder i).lift.w / (countedCylinder i).lift.ℓ))
    (fun i => (countedCylinder i).annulus_mod hV)

end Thurston
