module

public import Thurston.Proof.ChallengeQuadraticAmbient

@[expose] public section

open Set Filter Function Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal BigOperators

noncomputable section

namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] {V : Opens X} [Nonempty V]

/-- Any finite chart partition of the open surface computes the total
area of the native differential in the ambient coefficients. -/
theorem ambientDifferential_area_sum {q : V → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {n : ℕ} (a : Fin n → X) (E : Fin n → Set X)
    (hE : (letI : MeasurableSpace X := borel X
      ∀ i, MeasurableSet (E i) ∧ E i ⊆ (chartAt ℂ (a i)).source))
    (hDis : Pairwise fun i j => Disjoint (E i) (E j))
    (hCover : (⋃ i, E i) = V.carrier) :
    quadDiffNorm q =
      ∑ i, ∫⁻ z in chartAt ℂ (a i) '' E i, ENNReal.ofReal ‖ambientDifferential V q (a i) z‖ := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let F (i : Fin n) := (Subtype.val : V → X) ⁻¹' E i
  have hFV (i : Fin n) : E i ⊆ V.carrier := by
    rw [← hCover]
    exact subset_iUnion E i
  have hFu : (⋃ i, F i) = univ := by
    rw [← preimage_iUnion, hCover]
    exact eq_univ_of_forall fun z => z.2
  have hFd : Pairwise fun i j => Disjoint (F i) (F j) :=
    fun i j hij => (hDis hij).preimage _
  have hFm (i : Fin n) : MeasurableSet (F i) := (hE i).1.preimage measurable_subtype_coe
  have hValue (i : Fin n) :
      quadAreaMeasure q (F i) =
        ∫⁻ z in chartAt ℂ (a i) '' E i, ENNReal.ofReal ‖ambientDifferential V q (a i) z‖ := by
    let c := chartAt ℂ (a i)
    let W := c '' E i
    let e := differentialInverseChart V (a i)
    have hWsub : W ⊆ differentialChartDomain V (a i) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨c.map_source ((hE i).2 hx), ?_⟩
      change c.symm (c x) ∈ V.carrier
      rw [c.left_inv ((hE i).2 hx)]
      exact hFV i hx
    have hW : MeasurableSet W := by
      classical
      let g := c.target.piecewise c.symm (fun _ => a i)
      have hg : Measurable g :=
        c.continuousOn_symm.measurable_piecewise continuousOn_const c.open_target.measurableSet
      have hWread : W = c.target ∩ g ⁻¹' E i := by
        change c '' E i = _
        nth_rw 1 [← inter_eq_right.2 (hE i).2]
        rw [c.image_source_inter_eq']
        ext z
        simp only [mem_inter_iff, mem_preimage]
        exact and_congr_right fun hz => by simp only [g, piecewise_eq_of_mem _ _ _ hz]
      rw [hWread]
      exact c.open_target.measurableSet.inter ((hE i).1.preimage hg)
    have hImage : e '' W = F i := by
      ext x
      constructor
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        change (e (c y) : X) ∈ E i
        rw [val_differentialInverseChart V (a i) (hWsub ⟨y, hy, rfl⟩), c.left_inv ((hE i).2 hy)]
        exact hy
      · intro hx
        refine ⟨c x, ⟨x, hx, rfl⟩, Subtype.ext ?_⟩
        rw [val_differentialInverseChart V (a i) (hWsub ⟨x, hx, rfl⟩), c.left_inv ((hE i).2 hx)]
    have hArea := (quadAreaMeasure_image_eq_lintegral_pbQD hq (isOpen_differentialChartDomain V (a i))
      (fun _ hz => mdifferentiableAt_differentialInverseChart V (a i) hz)
      (injOn_differentialInverseChart V (a i)) hW hWsub).2
    change quadAreaMeasure q (F i) = ∫⁻ z in W, ENNReal.ofReal ‖ambientDifferential V q (a i) z‖
    rw [← hImage, hArea]
    apply setLIntegral_congr_fun hW
    intro z hz
    change ENNReal.ofReal ‖pbQD q e z z‖ =
      ENNReal.ofReal ‖(differentialChartDomain V (a i)).indicator (fun z => pbQD q e z z) z‖
    rw [indicator_of_mem (hWsub hz)]
  calc
    quadDiffNorm q = quadAreaMeasure q (⋃ i, F i) := by rw [hFu, quadAreaMeasure_univ hq]
    _ = ∑ i, quadAreaMeasure q (F i) := by rw [measure_iUnion hFd hFm, tsum_fintype]
    _ = _ := Finset.sum_congr rfl fun i _ => hValue i

variable [CompactSpace X]

/-- Compactness of the ambient surface gives the finite partition
required in the public area definition. -/
theorem hasQuadraticArea_ambient {q : V → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    HasQuadraticArea V.carrier (ambientDifferential V q) (quadDiffNorm q) := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(Classical.choice ‹Nonempty V› : V).1⟩
  obtain ⟨p, P, N, hP, _, hEmpty⟩ := s26_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  let a (i : Fin N) := p i
  let E (i : Fin N) := P i ∩ V.carrier
  have hE (i : Fin N) : MeasurableSet (E i) ∧ E i ⊆ (chartAt ℂ (a i)).source :=
    ⟨(measurableSet_of_measurable_chartImage (p i) (hP.1 i).1 (hP.1 i).2).inter V.isOpen.measurableSet,
      inter_subset_left.trans (hP.1 i).1⟩
  have hDis : Pairwise fun i j : Fin N => Disjoint (E i) (E j) :=
    fun i j hij => (hP.2.1 (Fin.val_injective.ne hij)).mono inter_subset_left inter_subset_left
  have hCover : (⋃ i, E i) = V.carrier := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_right)
    intro x hx
    have hp : x ∈ ⋃ i, P i := by rw [hP.2.2]; trivial
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have hlt : k < N := by
      by_contra! h
      rw [hEmpty _ h] at hk
      exact hk
    exact mem_iUnion.2 ⟨⟨k, hlt⟩, hk, hx⟩
  exact ⟨N, a, E, hE, hDis, hCover, ambientDifferential_area_sum hq a E hE hDis hCover⟩

end TranscendentalThurston


