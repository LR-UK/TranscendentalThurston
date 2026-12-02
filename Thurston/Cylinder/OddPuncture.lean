module

public import Thurston.Teichmuller.RestrictQD
public import Thurston.Cylinder.CriticalSet

@[expose] public section

/-! # Step 3a for an odd number of punctures (ANSWER Q0013)

For `2n + 1` punctures, add an auxiliary puncture at a point `p` of `S₀` (and at `f₀ p` of `S`).
The finite-type structure of `S₀ ∖ {p}` has `2n + 2` punctures; the admissible representative of
the restricted differential takes the value `0` at the new puncture (`punctureQD`), with the
original analytic coefficient as remainder and zero principal part.

* `complPt`, `punctureQD`, `punctureQD_of_ne`, `isDiffFamily_punctureQD`.
* `ftPuncture`, `mem_range_puncture_iff`, `isAdmissibleQD_puncture`, `pullbackQD_puncture`,
  `punctureQD_pole_new`, `punctureQD_pole_old`, `punctureQD_differentiableOn`.
* `restrictQD_neg`, `s26v_IsTraj_of_restrict`, `s26v_E_subset_restrict`, `connectedSpace_complPt`.
* `isAreaNull_s26v_E_neg_of_admissible_odd` (odd case) and `isAreaNull_s26v_E_neg_of_admissible'`
  (any number of punctures, `g ≠ 0 ∨ N ≠ 0`).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

universe u

/-- The complement of a point, as an open subset. -/
def complPt {S : Type*} [TopologicalSpace S] [T1Space S] (p : S) : TopologicalSpace.Opens S :=
  ⟨{p}ᶜ, isOpen_compl_singleton⟩

section PunctureQD

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open Classical in
/-- The differential `q` with value `0` at the point `a`, in every chart. -/
def punctureQD (a : X) (q : X → ℂ → ℂ) (x : X) (z : ℂ) : ℂ :=
  if z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z = a then 0 else q x z

theorem punctureQD_of_ne {a : X} {q : X → ℂ → ℂ} {x : X} {z : ℂ}
    (h : (chartAt ℂ x).symm z ≠ a) : punctureQD a q x z = q x z := by
  unfold punctureQD
  rw [if_neg (fun h' => h h'.2)]

theorem punctureQD_chart {a : X} {q : X → ℂ → ℂ} {x : X} (ha : a ∈ (chartAt ℂ x).source) :
    punctureQD a q x (chartAt ℂ x a) = 0 := by
  unfold punctureQD
  rw [if_pos ⟨(chartAt ℂ x).map_source ha, (chartAt ℂ x).left_inv ha⟩]

/-- Changing a differential at one point (in every chart) keeps the transformation law. -/
theorem isDiffFamily_punctureQD {m n : ℤ} {q : X → ℂ → ℂ} (hq : IsDiffFamily m n q) (a : X) :
    IsDiffFamily m n (punctureQD a q) := by
  refine ⟨fun x z hz => ?_, fun x y z hz hzx => ?_⟩
  · unfold punctureQD
    split_ifs with h
    · rfl
    · exact hq.1 x z hz
  · have hT : chartTransition x y z ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hzx
    have hTs : (chartAt ℂ x).symm (chartTransition x y z) = (chartAt ℂ y).symm z :=
      (chartAt ℂ x).left_inv hzx
    unfold punctureQD
    by_cases ha : (chartAt ℂ y).symm z = a
    · rw [if_pos ⟨hz, ha⟩, if_pos ⟨hT, hTs.trans ha⟩]
      ring
    · rw [if_neg (fun h => ha h.2), if_neg (fun h => ha (hTs.symm.trans h.2))]
      exact hq.2 x y z hz hzx


/-- At the new puncture: value `0`, zero principal part, the original coefficient as remainder. -/
theorem punctureQD_pole_new {W : Set X} (hW : IsOpen W) {q : X → ℂ → ℂ}
    (hhol : ∀ x, DifferentiableOn ℂ (q x) ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W))
    {a : X} (haW : a ∈ W) (x : X) (hs : a ∈ (chartAt ℂ x).source) :
    punctureQD a q x (chartAt ℂ x a) = 0 ∧ ∃ c : ℂ, ∃ r : ℂ → ℂ, AnalyticAt ℂ r (chartAt ℂ x a) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ x a), punctureQD a q x z = c / (z - chartAt ℂ x a) + r z := by
  have hW' : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm hW
  refine ⟨punctureQD_chart hs, 0, q x, ?_, ?_⟩
  · exact (hhol x).analyticAt (hW'.mem_nhds ⟨(chartAt ℂ x).map_source hs, by
      rw [mem_preimage, (chartAt ℂ x).left_inv hs]; exact haW⟩)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hs))] with z hz hzt
    rw [punctureQD_of_ne, zero_div, zero_add]
    intro h
    apply hz
    rw [mem_singleton_iff, ← h, (chartAt ℂ x).right_inv hzt]

/-- At an old puncture `b ≠ a`, the pole condition is unchanged. -/
theorem punctureQD_pole_old [T1Space X] {q : X → ℂ → ℂ} {a b : X} (hba : b ≠ a) (x : X)
    (hs : b ∈ (chartAt ℂ x).source)
    (h : q x (chartAt ℂ x b) = 0 ∧ ∃ c : ℂ, ∃ r : ℂ → ℂ, AnalyticAt ℂ r (chartAt ℂ x b) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ x b), q x z = c / (z - chartAt ℂ x b) + r z) :
    punctureQD a q x (chartAt ℂ x b) = 0 ∧ ∃ c : ℂ, ∃ r : ℂ → ℂ, AnalyticAt ℂ r (chartAt ℂ x b) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ x b), punctureQD a q x z = c / (z - chartAt ℂ x b) + r z := by
  obtain ⟨h0, c, r, hr, hev⟩ := h
  have hO : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {a}ᶜ) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm isOpen_compl_singleton
  have hmem : chartAt ℂ x b ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {a}ᶜ :=
    ⟨(chartAt ℂ x).map_source hs, by rw [mem_preimage, (chartAt ℂ x).left_inv hs]; exact hba⟩
  refine ⟨by rw [punctureQD_of_ne hmem.2]; exact h0, c, r, hr, ?_⟩
  filter_upwards [hev, nhdsWithin_le_nhds (hO.mem_nhds hmem)] with z hz hzO
  rw [punctureQD_of_ne hzO.2]
  exact hz

/-- Off the new puncture the coefficient is unchanged, so holomorphy on a set avoiding `a`
transfers. -/
theorem punctureQD_differentiableOn {W W' : Set X} (hsub : W' ⊆ W) {a : X} (ha : a ∉ W')
    {q : X → ℂ → ℂ}
    (hhol : ∀ x, DifferentiableOn ℂ (q x) ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W))
    (x : X) :
    DifferentiableOn ℂ (punctureQD a q x) ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W') := by
  refine ((hhol x).mono ?_).congr ?_
  · exact fun z hz => ⟨hz.1, hsub hz.2⟩
  · intro z hz
    exact punctureQD_of_ne fun h => ha (h ▸ hz.2)
end PunctureQD

section Structure

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [T1Space S]
  [IsManifold 𝓘(ℂ) ω S] {g n m : ℕ}

theorem ftι_mem_compl (F : FiniteTypeStructure S g n m) (p : S) :
    F.ι p ∈ ((↑F.P : Set F.X.carrier) ∪ ⋃ j, F.D j)ᶜ :=
  F.range_ι ▸ mem_range_self p

theorem mem_range_puncture_iff (F : FiniteTypeStructure S g n m) (p : S) (y : F.X.carrier) :
    y ∈ range (F.ι ∘ Subtype.val : complPt p → F.X.carrier) ↔ y ∈ range F.ι ∧ y ≠ F.ι p := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_range_self _, fun h => x.2 (F.embedding.injective h)⟩
  · rintro ⟨⟨x, rfl⟩, hne⟩
    exact ⟨⟨x, fun h => hne (congrArg F.ι h)⟩, rfl⟩

open Classical in
/-- **The finite-type structure of `S ∖ {p}`**: the same closed surface and discs, the punctures
`P ∪ {ι p}`. -/
def ftPuncture (F : FiniteTypeStructure S g n m) (p : S) {n' : ℕ}
    (hn : n + 1 = n') : FiniteTypeStructure (complPt p) g n' m where
  X := F.X
  P := insert (F.ι p) F.P
  D := F.D
  ι := F.ι ∘ Subtype.val
  genus := F.genus
  card_P := by
    rw [Finset.card_insert_of_notMem (fun h => ftι_mem_compl F p (Or.inl h)), F.card_P, hn]
  disc := F.disc
  disjoint := F.disjoint
  disjoint_P j := by
    rw [Finset.coe_insert, disjoint_insert_right]
    exact ⟨fun h => ftι_mem_compl F p (Or.inr (mem_iUnion.2 ⟨j, h⟩)), F.disjoint_P j⟩
  embedding := F.embedding.comp (complPt p).isOpen.isOpenEmbedding_subtypeVal
  holomorphic := F.holomorphic.comp ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  range_ι := by
    ext y
    rw [mem_range_puncture_iff, F.range_ι]
    simp only [Finset.coe_insert, mem_compl_iff, mem_union, mem_insert_iff, Finset.mem_coe]
    tauto

/-- **The admissible representative at the auxiliary puncture**: value `0` there, zero principal
part, the original analytic coefficient as remainder. -/
theorem isAdmissibleQD_puncture (F : FiniteTypeStructure S g n 0) (p : S) {n' : ℕ}
    (hn : n + 1 = n') {q₀ : F.X.carrier → ℂ → ℂ} (hq : IsAdmissibleQD F q₀) :
    IsAdmissibleQD (ftPuncture F p hn) (punctureQD (F.ι p) q₀) := by
  classical
  obtain ⟨hdiff, hhol, hpole, -, -, -⟩ := hq
  unfold IsAdmissibleQD
  dsimp only [ftPuncture]
  refine ⟨isDiffFamily_punctureQD hdiff _, fun x => ?_, fun x a ha hs => ?_,
    fun _ j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0⟩
  · exact punctureQD_differentiableOn (fun y hy => ((mem_range_puncture_iff F p y).1 hy).1)
      (fun hy => ((mem_range_puncture_iff F p _).1 hy).2 rfl) hhol x
  · rcases Finset.mem_insert.1 ha with rfl | haP
    · exact punctureQD_pole_new F.embedding.isOpen_range hhol (mem_range_self p) x hs
    · exact punctureQD_pole_old (fun h => ftι_mem_compl F p (Or.inl (by rw [← h]; exact haP))) x hs
        (hpole x a haP hs)

/-- **The pull-back of the punctured representative is the restricted differential.** -/
theorem pullbackQD_puncture (F : FiniteTypeStructure S g n m) (p : S) {n' : ℕ}
    (hn : n + 1 = n') (q₀ : F.X.carrier → ℂ → ℂ) :
    pullbackQD (ftPuncture F p hn) (punctureQD (F.ι p) q₀) =
      restrictQD (complPt p) (pullbackQD F q₀) := by
  funext x z
  unfold restrictQD pullbackQD
  by_cases hz : z ∈ (chartAt ℂ x).target
  · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem (chart_subtype_target_subset x hz)]
    have hy := chart_subtype_symm_val x hz
    have hyp : ((chartAt ℂ x).symm z : S) ≠ p := ((chartAt ℂ x).symm z).2
    have hder : deriv (fun w => chartAt ℂ (F.ι ((chartAt ℂ x).symm z : S))
          (F.ι ((chartAt ℂ x).symm w : S))) z =
        deriv (fun w => chartAt ℂ (F.ι ((chartAt ℂ x).symm z : S))
          (F.ι ((chartAt ℂ (x : S)).symm w))) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with w hw
      rw [chart_subtype_symm_val x hw]
    show punctureQD (F.ι p) q₀ (F.ι ((chartAt ℂ x).symm z : S))
        (chartAt ℂ (F.ι ((chartAt ℂ x).symm z : S)) (F.ι ((chartAt ℂ x).symm z : S))) *
        deriv (fun w => chartAt ℂ (F.ι ((chartAt ℂ x).symm z : S))
          (F.ι ((chartAt ℂ x).symm w : S))) z ^ 2 = _
    rw [punctureQD_of_ne, hder, hy]
    rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
    exact fun h => hyp (F.embedding.injective h)
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

end Structure


section Assembly

theorem restrictQD_neg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (O : TopologicalSpace.Opens X) (q : X → ℂ → ℂ) :
    restrictQD O (-q) = -restrictQD O q := by
  funext x z
  show (chartAt ℂ x).target.indicator (fun w => -q x w) z =
    -((chartAt ℂ x).target.indicator (q x) z)
  by_cases hz : z ∈ (chartAt ℂ x).target
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, neg_zero]

/-- A trajectory of the restricted differential is a trajectory of `q`. -/
theorem s26v_IsTraj_of_restrict {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {O : TopologicalSpace.Opens X} {q : X → ℂ → ℂ} {c : C(ℝ, O)}
    (h : s26v_IsTraj (restrictQD O q) c) :
    s26v_IsTraj q ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp c) := by
  intro t
  obtain ⟨hc, v, hv, hq⟩ := h t
  refine ⟨continuous_subtype_val.continuousAt.comp hc, v, hv, ?_⟩
  rw [restrictQD_eq (mem_chart_target ℂ (c t))] at hq
  exact hq

/-- **Critical sets under restriction**: a point of the critical set of `q` in `O` is critical for
the restriction. -/
theorem s26v_E_subset_restrict {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (O : TopologicalSpace.Opens X) (q : X → ℂ → ℂ) :
    s26v_E q ⊆ Subtype.val '' s26v_E (restrictQD O q) ∪ (O : Set X)ᶜ := by
  intro y hy
  by_cases hyO : y ∈ O
  · refine Or.inl ⟨⟨y, hyO⟩, fun ⟨c, hc, hc0⟩ => hy ⟨_, s26v_IsTraj_of_restrict hc, ?_⟩, rfl⟩
    show (c 0 : X) = y
    rw [hc0]
  · exact Or.inr hyO

/-- The complement of a point of a connected surface is connected. -/
theorem connectedSpace_complPt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    [ConnectedSpace X] (p : X) : ConnectedSpace (complPt p) := by
  have hpre : IsPreconnected ({p}ᶜ : Set X) := s82lc_isPreconnected_compl isClosed_singleton
    fun b hb => ⟨univ, univ_mem, fun y hy => by rw [mem_singleton_iff.1 hb]; exact hy.2⟩
  have := Jacobians.Discharge.ContMDiff.Degree.infinite_of_chartedSpace_complex (Y := X)
  obtain ⟨y, hy⟩ := exists_ne p
  exact isConnected_iff_connectedSpace.1 ⟨⟨y, hy⟩, hpre⟩

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [TopologicalSpace S]
  [ChartedSpace ℂ S] [T2Space S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℂ) ω S₀]
  [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S]

/-- **Step 3a for an odd number of punctures** (ANSWER Q0013): the vertical critical set of the
initial differential of an admissible Teichmüller map is area-null. Auxiliary punctures at a point
`p` and at `f₀ p` reduce to the even case `isAreaNull_s26v_E_neg_of_admissible`. -/
theorem isAreaNull_s26v_E_neg_of_admissible_odd {g n : ℕ}
    (F₀ : FiniteTypeStructure S₀ g (2 * n + 1) 0) (F₁ : FiniteTypeStructure S g (2 * n + 1) 0)
    {f₀ : S₀ ≃ₜ S} {q : S₀ → ℂ → ℂ} {q' : S → ℂ → ℂ} {k : ℝ}
    (hf₀ : IsAdmissibleTeichmullerMap F₀ f₀ q q' k) : IsAreaNull (s26v_E (-q)) := by
  classical
  obtain ⟨q₀, hq₀, hqq⟩ := Submodule.mem_map.1 hf₀.1
  obtain ⟨x₀, z₀, hz₀⟩ : ∃ x₀ z₀, q x₀ z₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf₀.2.initial_ne (funext fun x => funext fun z => h x z)
  have hz₀t : z₀ ∈ (chartAt ℂ x₀).target := by
    by_contra h
    apply hz₀
    rw [← hqq]
    show pullbackQD F₀ q₀ x₀ z₀ = 0
    exact indicator_of_notMem h _
  haveI := Jacobians.Discharge.ContMDiff.Degree.infinite_of_chartedSpace_complex (Y := S₀)
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset ({x₀, (chartAt ℂ x₀).symm z₀} : Finset S₀)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨hpx, hpy⟩ := hp
  have hn : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
  haveI := connectedSpace_complPt p
  haveI := connectedSpace_complPt (f₀ p)
  let f' : complPt p ≃ₜ complPt (f₀ p) :=
    f₀.subtype fun x => show x ≠ p ↔ f₀ x ≠ f₀ p from f₀.injective.ne_iff.symm
  have hf' : ∀ x, (f' x : S) = f₀ x := fun x => rfl
  have hx₀ : x₀ ∈ complPt p := fun h => hpx h.symm
  have hz₀O : z₀ ∈ (chartAt ℂ (⟨x₀, hx₀⟩ : complPt p)).target := by
    have hy₀ : (chartAt ℂ x₀).symm z₀ ∈ (chartAt ℂ x₀).source := (chartAt ℂ x₀).map_target hz₀t
    have := (chartAt ℂ x₀).map_subtype_source (s := complPt p) (hs := ⟨⟨x₀, hx₀⟩⟩)
      (x := ⟨(chartAt ℂ x₀).symm z₀, fun h => hpy h.symm⟩) hy₀
    rw [(chartAt ℂ x₀).right_inv hz₀t] at this
    exact this
  have hne : restrictQD (complPt p) q ≠ 0 := fun h => hz₀ (by
    have := congrFun (congrFun h ⟨x₀, hx₀⟩) z₀
    rw [restrictQD_eq hz₀O] at this
    exact this)
  have hT' := isTeichmullerMap_restrict hf₀.2 hf' hne
  have hadm : restrictQD (complPt p) q ∈ admissibleQDInterior (ftPuncture F₀ p hn) :=
    Submodule.mem_map.2 ⟨punctureQD (F₀.ι p) q₀, isAdmissibleQD_puncture F₀ p hn hq₀, by
      rw [← hqq]; exact pullbackQD_puncture F₀ p hn q₀⟩
  have hnull := isAreaNull_s26v_E_neg_of_admissible (n := n + 1) (Or.inr (Nat.succ_ne_zero n))
    (ftPuncture F₀ p hn) (ftPuncture F₁ (f₀ p) hn) (f₀ := f') ⟨hadm, hT'⟩
  haveI : SecondCountableTopology F₀.X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  haveI : SecondCountableTopology S₀ := F₀.embedding.isEmbedding.secondCountableTopology
  have himg : IsAreaNull (Subtype.val '' s26v_E (-restrictQD (complPt p) q) : Set S₀) :=
    hnull.image (O := univ)
      (fun x _ => ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) x)
      (subset_univ _)
  refine (himg.union (Set.countable_singleton p).isAreaNull).mono fun y hy => ?_
  rcases s26v_E_subset_restrict (complPt p) (-q) hy with h | h
  · left
    rwa [restrictQD_neg] at h
  · right
    exact of_not_not h


/-- **Step 3a for any number of punctures**: the parity split of
`isAreaNull_s26v_E_neg_of_admissible` (even) and `isAreaNull_s26v_E_neg_of_admissible_odd`. -/
theorem isAreaNull_s26v_E_neg_of_admissible' {g N : ℕ} (hgN : g ≠ 0 ∨ N ≠ 0)
    (F₀ : FiniteTypeStructure S₀ g N 0) (F₁ : FiniteTypeStructure S g N 0)
    {f₀ : S₀ ≃ₜ S} {q : S₀ → ℂ → ℂ} {q' : S → ℂ → ℂ} {k : ℝ}
    (hf₀ : IsAdmissibleTeichmullerMap F₀ f₀ q q' k) : IsAreaNull (s26v_E (-q)) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · exact isAreaNull_s26v_E_neg_of_admissible (hgN.imp_right fun h hn => h (by omega)) F₀ F₁ hf₀
  · exact isAreaNull_s26v_E_neg_of_admissible_odd F₀ F₁ hf₀
end Assembly

end Thurston
