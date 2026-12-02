module

public import Thurston.Topology.SimpleAxisRepresentative
public import Thurston.Topology.SphereNestedCurveClasses
public import Thurston.Topology.ThreeMarkedCurves
public import Thurston.Topology.GenusOfSphereFilling
public import Thurston.Obstruction.StableDescendantFamily

@[expose] public section

/-! # Simultaneously disjoint representatives and the sphere packing bound -/

open Set Metric Topology Function LiZhongQC

noncomputable section
namespace Thurston

/-- Choose the simultaneous disjoint simple axis representatives and retain
their projected axes for constructing conformal collars. -/
theorem exists_disjoint_representatives_with_axes
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Finset X} {p : ℂ → X} (hp : MS.IsHoloDiscCover (A : Set X) p)
    {I : Type*} (c : I → SimpleClass A) (hc : Injective c)
    (hzero : ∀ i j, i ≠ j → (c i).int (c j) = 0) :
    ∃ (d : I → CurveRep A) (L : (i : I) → DilationLift p (c i).out.loop),
      (∀ i, (Quotient.mk _ (d i) : SimpleClass A) = c i) ∧
      (∀ i j, i ≠ j → Disjoint (range (d i).loop) (range (d j).loop)) ∧
      ∀ i, Subtype.val '' range (d i).loop =
        p '' {z | ‖z‖ < 1 ∧ (cayleyAt (L i).upper z).re = (L i).centre} := by
  classical
  have hmodel (i : I) :
      ∃ d : CurveRep A, ∃ L : DilationLift p (c i).out.loop, ∃ K : DilationLift p d.loop,
        (c i).out.loop.Homotopic d.loop ∧
        (∀ s, (cayleyAt L.upper (K.lift s)).re = L.centre) ∧
        range (fun t : ℝ => (K.lift t : ℂ)) =
          {z | ‖z‖ < 1 ∧ (cayleyAt L.upper z).re = L.centre} := by
    let γ := (c i).out
    obtain ⟨w, hw, hProj⟩ := hp.surj (γ.loop 1) (γ.loop 1).2
    obtain ⟨L⟩ := hp.nonempty_dilationLift A.finite_toSet γ.loop γ.essential γ.nonperipheral
      ⟨w, mem_ball_zero_iff.2 hw⟩ hProj
    obtain ⟨δ, hδ, K, hU, hC, -, hM, hK, hRange⟩ := hp.exists_axis_representative_of_dilationLift γ.loop L
    have hAxis (s : ℝ) : (cayleyAt L.upper (K.lift s)).re = L.centre := by
      have hmem : (K.lift s : ℂ) ∈ range (fun t => (K.lift t : ℂ)) := mem_range_self s
      rw [hRange] at hmem
      exact hmem.2
    have hs : IsSimpleLoop δ := L.isSimpleLoop_of_axis hp γ.simple δ K hU hC hM hK hAxis
    have he : IsEssentialLoop δ := fun v hv => γ.essential v (hδ.trans hv)
    have hn : ¬ IsPeripheralLoop A δ := by
      rintro ⟨a, ha, hper⟩
      apply γ.nonperipheral
      refine ⟨a, ha, fun U hU => ?_⟩
      obtain ⟨β, hβ, hβU⟩ := hper U hU
      exact ⟨β, hβ.trans hδ.symm, hβU⟩
    exact ⟨⟨δ, hs, he, hn⟩, L, K, hδ, hAxis, hRange⟩
  choose d L K hhom hAxis hRange using hmodel
  refine ⟨d, L, (fun i => ?_), (fun i j hij => ?_), ?_⟩
  · exact (Quotient.sound (Or.inl (hhom i).symm)).trans (Quotient.out_eq (c i))
  · have hne : ¬ UnorientedHomotopic (c i).out.loop (c j).out.loop := by
      intro he
      exact hij (hc ((Quotient.out_eq (c i)).symm.trans ((Quotient.sound he).trans (Quotient.out_eq (c j)))))
    have hI : loopInt (c i).out.loop (c j).out.loop = 0 := by
      exact (congrArg₂ (fun a b : SimpleClass A => a.int b) (Quotient.out_eq (c i))
        (Quotient.out_eq (c j))).trans (hzero i j hij)
    exact (L i).disjoint_axis_representatives hp A.finite_toSet (L j)
      (c i).out.simple (c j).out.simple (c j).out.essential (c j).out.nonperipheral
      hne hI (K i) (K j) (hAxis i) (hAxis j)
  · intro i
    ext y
    constructor
    · rintro ⟨t, ⟨u, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := Circle.exp_surjective u
      have hπ : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      refine ⟨(K i).lift (s / (2 * Real.pi)), ?_, ?_⟩
      · rw [← hRange i]
        exact mem_range_self _
      · rw [(K i).projects, mul_div_cancel₀ _ hπ, hs] <;> rfl
    · rintro ⟨z, hz, hy⟩
      rw [← hRange i] at hz
      obtain ⟨s, hs⟩ := hz
      refine ⟨(d i).loop (Circle.exp (2 * Real.pi * s)), mem_range_self _, ?_⟩
      exact ((K i).projects s).symm.trans ((congrArg p hs).trans hy)

/-- Distinct simple classes with pairwise zero geometric intersection
admit simultaneous disjoint simple representatives. -/
theorem exists_disjoint_representatives_of_pairwise_int_eq_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Finset X} {p : ℂ → X} (hp : MS.IsHoloDiscCover (A : Set X) p)
    {I : Type*} (c : I → SimpleClass A) (hc : Injective c)
    (hzero : ∀ i j, i ≠ j → (c i).int (c j) = 0) :
    ∃ d : I → CurveRep A, (∀ i, (Quotient.mk _ (d i) : SimpleClass A) = c i) ∧
      ∀ i j, i ≠ j → Disjoint (range (d i).loop) (range (d j).loop) := by
  obtain ⟨d, _, hd, hDisj, _⟩ := exists_disjoint_representatives_with_axes hp c hc hzero
  exact ⟨d, hd, hDisj⟩

local instance sphereAxisPackingChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- The sharp genus-zero bound for pairwise zero intersection of
distinct essential nonperipheral classes. -/
theorem sphere_curveClassPackingBound_of_infty_mem
    {A : Finset (OnePoint ℂ)} (hinfty : OnePoint.infty ∈ A) :
    CurveClassPackingBound A (A.card - 3) := by
  classical
  intro n c hc hz
  have hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl (OnePoint ℂ))
  by_cases hsmall : A.card ≤ 3
  · have hne : 0 < A.card := Finset.card_pos.2 ⟨_, hinfty⟩
    have hEmpty := isEmpty_curveRep_of_genus_zero_at_most_three_marks hg hne hsmall
    by_contra! h
    have hn : 0 < n := by omega
    exact hEmpty.false ((c ⟨0, hn⟩).out)
  · have hex : ¬ IsExceptionalType 0 A.card 0 := by
      rintro (he | he | he | he | he | he | he) <;> simp only [Prod.mk.injEq] at he <;> omega
    obtain ⟨p, hp⟩ := exists_isHoloDiscCover_punctured
      (X := LZBridge.closedRS (OnePoint ℂ)) A hg rfl hex
    obtain ⟨d, hd, hdisj⟩ := exists_disjoint_representatives_of_pairwise_int_eq_zero hp c hc hz
    exact sphere_curvePacking_of_disjoint_marked_representatives hinfty d hdisj
      (fun i j h => hc ((hd i).symm.trans (h.trans (hd j))))

end Thurston

