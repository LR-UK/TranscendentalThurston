module

public import Thurston.Levy.AnnularHolomorphicBoundary
public import Thurston.Levy.FlatCylinderBoundaryWinding
public import Thurston.Levy.PeripheralCylinderGaussBonnet
public import Thurston.Levy.QuadraticDiskBoundaryIndex
public import Thurston.Topology.DiscAnnulusSide

@[expose] public section

/-! # Excluding a one-marked disk from the bordered quadratic index -/

open Set Metric Topology LiZhongQC MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {A : Finset X} {q : puncturedOpens A → ℂ → ℂ}

private theorem false_of_one_marked_disc_with_flat_band
    {g : ℕ} (hX : HasGenus X g) (hIndex : HasBorderedQuadraticIndex X)
    (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) (D : FlatCylChart q)
    {r R : ℝ} (hr : D.annulus.r₁ < r) (h : r < R) (hR : R < D.annulus.r₂)
    (i : ULift.{u} Bool) (F : ℂ → X) (a : X)
    (hF : Continuous F) (hI : InjOn F (closedBall 0 1)) (hO : IsOpen (F '' ball 0 1))
    (hDis : Disjoint (F '' ball 0 1) (D.annulus.closedBand r R))
    (hB : F '' sphere 0 1 = D.annulus.intoSurface '' sphere 0 (if i.down then R else r))
    (hA : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ A → F z = a) : False := by
  let C := D.annulus
  let K := C.closedBandCore hr h hR
  let P := C.closedBandHolomorphicBoundary hr h hR
  choose u hu hDegree using fun j =>
    exists_degree_zero_tangentValue_of_radial_collar D hq (P j)
      (fun _ hz => C.closedBandHolomorphicBoundary_radial_chart hr h hR j hz)
  let x₀ := C.core 1
  let : MeasurableSpace (puncturedOpens A) := borel _
  let : BorelSpace (puncturedOpens A) := ⟨rfl⟩
  have hn : q ≠ 0 := by
    intro hzero
    exact (u i 1).2 (by
      simpa [hzero, HolomorphicCapBoundary.tangentValue, pbQD, pbLocal] using hu i 1)
  obtain ⟨Q, hQ, -⟩ := exists_divisor_of_finite_area_differential hX A x₀
    (show (puncturedOpens A : Set X) = (A : Set X)ᶜ from rfl) hq hFin hn
  have hComp : (puncturedOpens A : Set X)ᶜ.Finite := by
    change ((A : Set X)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact A.finite_toSet
  have hOrders := extendPuncturedQD_orders x₀ hComp hq hFin
  have hMin : -1 ≤ Q a := by
    have ha := (hOrders a).2.1
    rw [← hQ a] at ha
    exact_mod_cast ha
  have hPos (x : X) (hx : x ∈ F '' ball 0 1) (hne : x ≠ a) : 0 ≤ Q x := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hU : F z ∈ puncturedOpens A := fun hm => hne (hA z (ball_subset_closedBall hz) hm)
    have hl := (hOrders (F z)).2.2 hU
    rw [← hQ (F z)] at hl
    exact_mod_cast hl
  have hBd : F '' sphere 0 1 = range (fun z => (K.boundary i z : X)) :=
    hB.trans (C.range_intoSurface_closedBandBoundary hr h hR i).symm
  have hWind := (hIndex K P x₀ hq Q hQ (fun x => (hOrders x).1) u hu).2 i F hF.continuousOn hI hO hDis hBd
  have hgt := quadratic_disk_boundary_index_pos Q (F '' ball 0 1) a
    (nonzeroLoopDegree (u i)) hMin hPos hWind
  exact (lt_irrefl (0 : ℤ)) (hDegree i ▸ hgt)

/-- The disk case of the bordered index already excludes a regular
flat core bounding a disk with at most one mark. This discharges
the separate flat disk angle formula used by the cylinder proof. -/
theorem flatDiscAngleFormula_of_borderedQuadraticIndex
    {g : ℕ} (hX : HasGenus X g) (hIndex : HasBorderedQuadraticIndex X)
    (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) :
    FlatDiscAngleFormula q := by
  intro D F a hF hI hOpen hB hA
  exfalso
  let C := D.annulus
  let ρ := C.coreRadius
  have hρ : C.r₁ < ρ ∧ ρ < C.r₂ := C.coreRadius_mem
  have hB' : F '' sphere 0 1 = C.intoSurface '' sphere 0 ρ :=
    hB.trans (C.range_intoSurface_radialLoop hρ)
  have hMiss (x : X) (hx : x ∈ F '' ball 0 1) : x ∉ F '' sphere 0 1 := by
    rw [image_ball_eq_image_closedBall_sdiff_image_sphere hI] at hx
    exact hx.2
  rcases disjoint_disk_of_one_annulus_side C.pos hρ.1 hρ.2 hF hI
      C.continuousOn_intoSurface C.injOn_intoSurface hB' with hL | hR
  · obtain ⟨r, hr, h⟩ := exists_between hρ.1
    have hDis : Disjoint (F '' ball 0 1) (C.closedBand r ρ) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨z, hz, rfl⟩
      rcases hz.2.lt_or_eq with hl | he
      · exact Set.disjoint_left.mp hL ⟨z, ⟨hr.trans_le hz.1, hl⟩, rfl⟩ hx
      · exact hMiss _ hx (hB'.symm ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr he))
    exact false_of_one_marked_disc_with_flat_band hX hIndex hq hFin D hr h hρ.2
      ⟨true⟩ F a hF hI hOpen hDis hB' hA
  · obtain ⟨R, h, hR'⟩ := exists_between hρ.2
    have hDis : Disjoint (F '' ball 0 1) (C.closedBand ρ R) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨z, hz, rfl⟩
      rcases hz.1.eq_or_lt with he | hh
      · exact hMiss _ hx (hB'.symm ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr he.symm))
      · exact Set.disjoint_left.mp hR ⟨z, ⟨hh, hz.2.trans_lt hR'⟩, rfl⟩ hx
    exact false_of_one_marked_disc_with_flat_band hX hIndex hq hFin D hρ.1 h hR'
      ⟨false⟩ F a hF hI hOpen hDis hB' hA

end Thurston

