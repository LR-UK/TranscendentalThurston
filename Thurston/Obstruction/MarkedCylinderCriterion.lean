module

public import Thurston.Obstruction.ActualQuasiregularCylinderRay
public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Modulus.MarkedModulusPositivity
public import Thurston.Teichmuller.CountFibres
public import LiZhongQC.Lemmas.FiniteTypeCover
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-! # The cylinder obstruction on the chosen marked pullbacks -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- The cylinder case for the actual marked pullbacks of the given
quasiregular map. Disc covers, chart partitions, positivity and
finiteness of the marked moduli are derived from finite type. -/
theorem hasThurstonObstruction_of_marked_cylinder_ray
    {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) (hqfin : quadDiffNorm q ≠ ⊤)
    (hnull : IsAreaNull (s26v_E (-q)))
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (m t).carrier)
      (T : puncturedOpens (m₀.markImage A) ≃ₜ U) (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : puncturedOpens (m₀.markImage A), ((T x : U) : (m t).carrier) =
        (m₀.marking.symm.trans (m t).marking) x) ∧
      IsTeichmullerMap T q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {τ : Type*} (D : OriginalCylinderFamily m₀ A q τ) (j₀ : τ)
    (hcore : Injective (fun j => (Quotient.mk _ (D.core j) : SimpleClass A)))
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    (w : τ → ℝ≥0) (hw : ∀ j, 0 < w j) (G : SimpleClass A → ℝ≥0∞)
    (hG : ∀ j γ, (w j : ℝ≥0∞) * weightedCurve A 1 (Quotient.mk _ (D.core j)) γ ≤ G γ)
    {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCfin : C ≠ ⊤)
    (hdual : ∀ (P : MarkedStructure S) (γ : SimpleClass A),
      normSq P (weightedCurve A 1 γ) * γ.mod P = 1)
    (hbound : ∀ k t, 0 ≤ t → normSq (h.pb^[k] (m t)) G ≤
      C * ENNReal.ofReal (Real.exp (-(2 * t)))) :
    HasThurstonObstruction h.forward := by
  let : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let M₀ (k : ℕ) := h.pb^[k] m₀
  let M (t : ℝ) (k : ℕ) := h.pb^[k] (m t)
  have hchain (P : MarkedStructure S) (k : ℕ) :
      IsPullbackChain f (fun j => h.pb^[j] P) k := by
    intro j hj
    change IsMarkedPullback f (h.pb^[j] P) (h.pb^[j + 1] P)
    rw [Function.iterate_succ_apply']
    exact h.isMarkedPullback_pb _
  have hcount := countable_source_inter_preimage_of_isOpenMap h.finite.countable h.isOpenMap
    (h.isMarkedPullback_pb m₀)
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked (M₀ 0) hg hex
  have hπ₀' : MS.IsHoloDiscCover ((M₀ 0).marking '' (A : Set S)) π₀ := by
    simpa only [MarkedStructure.markImage, Finset.coe_image] using hπ₀
  let p₀ : puncturedOpens ((M₀ 0).markImage A) :=
    ⟨π₀ 0, (mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  have hlocal (k : ℕ) : ∃ (x : ℕ → (M₀ k).carrier) (P : ℕ → Set (M₀ k).carrier)
      (ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier),
      IsChartPartition _ x P ∧ ψ.IsSubordinate fun i => (chartAt ℂ i).source := by
    let Y := (M₀ k).carrier
    let : SecondCountableTopology Y := (M₀ k).marking.symm.secondCountableTopology
    let : Nonempty Y := ⟨(M₀ k).marking (Classical.choice (inferInstance : Nonempty S))⟩
    let U (y : Y) := (chartAt ℂ y).source
    obtain ⟨x, P, hP, -⟩ := s82cmp_exists_chartPartition U
      (fun y => (chartAt ℂ y).open_source) (fun y => mem_chart_source ℂ y) (fun _ => subset_rfl)
    obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
      (fun y => (chartAt ℂ y).open_source) (fun y _ => mem_iUnion.2 ⟨y, mem_chart_source ℂ y⟩)
    exact ⟨x, P, ψ, hP, hψ⟩
  let Y := puncturedOpens (m₀.markImage A)
  let : SecondCountableTopology m₀.carrier := m₀.marking.symm.secondCountableTopology
  let : Nonempty Y := ⟨p₀⟩
  obtain ⟨x₀, P₀, hP₀, -⟩ := s82cmp_exists_chartPartition (fun y : Y => (chartAt ℂ y).source)
    (fun y => (chartAt ℂ y).open_source) (fun y => mem_chart_source ℂ y) (fun _ => subset_rfl)
  have hPos (β : CurveRep A) : markedMod A (M₀ 0) β.loop ≠ 0 :=
    (markedMod_mem_Ioo_of_curveRep hg hex (M₀ 0) β).1.ne'
  obtain ⟨F, -, hStable, hEntries, hRadius⟩ :=
    exists_ordinary_obstruction_of_actual_cylinder_ray_of_marked_chain
      h.continuous h.singularValues h.forward hcount M (hchain m₀) (fun k t _ => hchain (m t) k)
      p₀ hq hqne hqfin hnull hray hπ₀'
      (fun k => exists_isHoloDiscCover_marked (M₀ k) hg hex)
      (fun k t _ => exists_isHoloDiscCover_marked (M t k) hg hex)
      hlocal hP₀ D j₀ hcore hpack hPos w hw G hG hC₀ hCfin
      (fun k t γ => hdual (M t k) γ) hbound
      (fun k t γ => (γ.mod_mem_Ioo hg hex (M t k)).2.ne)
  exact ⟨_, F, Classical.decEq _, _, hStable, hEntries, hRadius⟩

end Thurston
