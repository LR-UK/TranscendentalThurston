module

public import Thurston.Levy.PunctureFillingInterior
public import Thurston.Levy.CapOrderCoordinateChange
public import Thurston.Levy.FiniteAreaSpherePoleCount
public import Thurston.Analysis.HolomorphicDifferentialTransport

@[expose] public section

/-! # Meromorphic cap coefficients of a finite-area limit on the punctured cover -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Totalize a punctured cap parametrisation away from its domain.
Its values outside the punctured disc do not change the coefficient germ. -/
def totalPuncturedCap {X I : Type*} (φ : I → 𝔻* → X) (x₀ : X) (i : I) (z : ℂ) : X := by
  classical
  exact if h : z ∈ ball (0 : ℂ) 1 \ {0} then φ i ⟨z, h⟩ else x₀

/-- The coefficient at each cap of a nonzero finite-area limit has
finite order at least minus one. On a filled sphere four distinct
caps have order minus one. -/
theorem exists_finite_meromorphic_cap_orders
    {X I : Type*} [Finite I] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφhol : ∀ i, puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    [T2Space (PunctureFilling φ)] {g : ℕ} (hGenus : HasGenus (PunctureFilling φ) g)
    (x₀ : X) [MeasurableSpace X] [BorelSpace X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) (hNe : q ≠ 0) :
    letI := Fintype.ofFinite I
    let f (i : I) (z : ℂ) := pbQD q (totalPuncturedCap φ x₀ i) z z
    ∃ m : I → ℤ, (∀ i, MeromorphicAt (f i) 0 ∧ meromorphicOrderAt (f i) 0 = (m i : WithTop ℤ) ∧
      -1 ≤ m i) ∧ (HasGenus (PunctureFilling φ) 0 → 4 ≤ (Finset.univ.filter fun i => m i = -1).card) := by
  classical
  letI := Fintype.ofFinite I
  let Z := PunctureFilling φ
  letI := punctureFillingChartedSpace φ hφ
  letI : IsManifold 𝓘(ℂ) ω Z := isManifold_punctureFilling φ hφ hsep hφhol
  letI : ConnectedSpace Z := PunctureFilling.connectedSpace
  letI : SecondCountableTopology Z := PunctureFilling.secondCountableTopology hφ
  let U := punctureFillingInterior φ hφ
  let e := punctureFillingInteriorEquiv φ hφ
  letI : Nonempty U := ⟨e x₀⟩
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  obtain ⟨he, hs⟩ := punctureFillingInteriorEquiv_holomorphic φ hφ hsep hφhol
  let q' := liftQDHol q (e.symm : U → X)
  have hq' : IsHolQuadDiff q' := isHolQuadDiff_liftQDHol hq hs
  have hEq := liftQDHol_homeomorph_norm_and_ne_zero e.symm hs he hq
  have hfin' : quadDiffNorm q' ≠ ⊤ := hEq.1.symm ▸ hFin
  have hne' : q' ≠ 0 := hEq.2.2 hNe
  let A : Finset Z := Finset.univ.image (PunctureFilling.center φ)
  have hU : (U : Set Z) = (A : Set Z)ᶜ := by
    change range (PunctureFilling.incl φ) = _
    have hA : (A : Set Z) = range (PunctureFilling.center φ) := by
      ext x
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    rw [hA]
    exact range_incl_eq_compl_range_centres φ
  have hUfin : (U : Set Z)ᶜ.Finite := by rw [hU, compl_compl]; exact A.finite_toSet
  let u₀ := e x₀
  have hO := extendPuncturedQD_orders u₀ hUfin hq' hfin'
  obtain ⟨D, hOrd, -⟩ := exists_divisor_of_finite_area_differential hGenus A u₀ hU hq' hfin' hne'
  let m (i : I) := D (PunctureFilling.center φ i)
  have hCap (i : I) :
      let f (z : ℂ) := pbQD q (totalPuncturedCap φ x₀ i) z z
      MeromorphicAt f 0 ∧ meromorphicOrderAt f 0 =
        meromorphicOrderAt (extendPuncturedQD u₀ q' (PunctureFilling.center φ i))
          (chartAt ℂ (PunctureFilling.center φ i) (PunctureFilling.center φ i)) := by
    intro f
    let C := (fillingDiscChart φ hφ i).symm
    let J := openInclusionInverse U u₀
    let V := ball (0 : ℂ) 1 \ {0}
    have hVo : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    have hC₀ : C 0 = PunctureFilling.center φ i :=
      (fillingDiscChart_symm φ hφ i (0 : ↥(ball (0 : ℂ) 1))).trans (PunctureFilling.disc_zero i)
    have hC (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C z :=
      fillingDiscChart_symm_holomorphic φ hφ hsep hφhol i hz
    have hi : InjOn C (ball (0 : ℂ) 1) := by
      rw [← fillingDiscChart_target φ hφ i]
      exact (fillingDiscChart φ hφ i).symm.injOn
    have hInc (z : ℂ) (hz : z ∈ V) : C z = PunctureFilling.incl φ (φ i ⟨z, hz⟩) := by
      have h := fillingDiscChart_symm φ hφ i (⟨z, hz.1⟩ : ball (0 : ℂ) 1)
      exact h.trans (PunctureFilling.disc_inclusion i (⟨z, hz⟩ : 𝔻*))
    have hReg (z : ℂ) (hz : z ∈ V) : C z ∈ U := ⟨φ i ⟨z, hz⟩, (hInc z hz).symm⟩
    have hV : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ V := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
        self_mem_nhdsWithin] with z hz hne
      exact ⟨hz, hne⟩
    have hm : MeromorphicAt (extendPuncturedQD u₀ q' (C 0)) (chartAt ℂ (C 0) (C 0)) :=
      (hO (C 0)).1
    obtain ⟨hm', ho⟩ := meromorphic_order_of_extendedQD_in_cap_coordinate u₀ hq' one_pos hC hi
      (hV.mono hReg) hm
    have heq : EqOn ((e.symm : U → X) ∘ J ∘ C) (totalPuncturedCap φ x₀ i) V := by
      intro z hz
      have h : J (C z) = e (φ i ⟨z, hz⟩) := by
        apply Subtype.ext
        exact (openInclusionInverse_val u₀ (hReg z hz)).trans (hInc z hz)
      change e.symm (J (C z)) = _
      rw [h, e.symm_apply_apply]
      simp [totalPuncturedCap, show z ∈ ball (0 : ℂ) 1 \ {0} from hz]
    have hF : (fun z => pbQD q' (J ∘ C) z z) =ᶠ[𝓝[≠] (0 : ℂ)] f := by
      filter_upwards [hV] with z hz
      have hMd := (openInclusionInverse_holomorphic u₀ (hReg z hz)).comp z (hC z hz.1)
      exact (pbQD_diagonal_liftQDHol hq hs hMd).trans
        (pbQD_diagonal_congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hz) heq))
    exact ⟨hm'.congr hF, (meromorphicOrderAt_congr hF).symm.trans (hC₀ ▸ ho)⟩
  refine ⟨m, fun i => ?_, fun hg => ?_⟩
  · have hx := (hO (PunctureFilling.center φ i)).2.1
    rw [← hOrd] at hx
    exact ⟨(hCap i).1, (hCap i).2.trans (hOrd _).symm, WithTop.coe_le_coe.mp hx⟩
  · have hp := four_le_simple_poles_of_finite_area_on_sphere hg A u₀ hU hq' hfin' hne'
    have h : (A.filter fun a => meromorphicOrderAt (extendPuncturedQD u₀ q' a) (chartAt ℂ a a) =
        ((-1 : ℤ) : WithTop ℤ)) = (Finset.univ.filter fun i => m i = -1).image (PunctureFilling.center φ) := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩
        exact ⟨i, WithTop.coe_injective ((hOrd _).trans h), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, (hOrd _).symm.trans (congrArg (fun k : ℤ => (k : WithTop ℤ)) hi)⟩
    rw [h] at hp
    exact hp.trans Finset.card_image_le

end Thurston
