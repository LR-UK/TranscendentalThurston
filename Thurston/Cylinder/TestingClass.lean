module

public import Thurston.Cylinder.TestingLoop
public import Thurston.Cylinder.ShortLoops
public import Thurston.Cylinder.CloseLoops
public import Thurston.Cylinder.RayTeichBase
public import Thurston.Topology.SmallLoops
public import TauCeti.Topology.MappingSpace.FreeLoop

@[expose] public section

/-! # Free homotopy of parametrised testing circles

The circle parameter starts at angle `-π` when the testing loop is read on the unit interval.
Rotation and monotone reparametrisation preserve its free homotopy class.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X]

/-- Rotation of the circle is homotopic to the identity. -/
theorem circleRotation_homotopic_id (a : ℝ) :
    (⟨fun z : Circle => Circle.exp a * z, continuous_const.mul continuous_id⟩ : C(Circle, Circle)).Homotopic
      (ContinuousMap.id Circle) := by
  have h : Continuous (fun p : I × Circle => Circle.exp ((1 - (p.1 : ℝ)) * a) * p.2) :=
    (Circle.exp.continuous.comp (by fun_prop)).mul continuous_snd
  refine ⟨⟨⟨_, h⟩, ?_, ?_⟩⟩
  · intro z
    simp
  · intro z
    simp

/-- Closed interval loops related by an endpoint-preserving reparametrisation determine
freely homotopic circle loops. -/
theorem circle_homotopic_of_unit_comp {g g' : TauCeti.ClosedUnitPath X}
    {Φ : C(I, I)} (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) (hcomp : g'.1.comp Φ = g.1) :
    ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm g).Homotopic
      ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm g') := by
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)
  let p' : Path (g'.1 0) (g'.1 0) := ⟨g'.1, rfl, g'.2.symm⟩
  let p := p'.reparam Φ Φ.continuous h0 h1
  have hg : e p.toCircle = g := by
    apply Subtype.ext
    rw [TauCeti.coe_circleMapHomeomorphClosedUnitPath]
    ext t
    exact (p.toCircle_unitToCircle t).trans
      (congrArg (fun q : C(I, X) => q t) hcomp)
  have hg' : e p'.toCircle = g' := by
    apply Subtype.ext
    rw [TauCeti.coe_circleMapHomeomorphClosedUnitPath]
    ext t
    exact p'.toCircle_unitToCircle t
  have hjoined : Joined p'.toCircle p.toCircle :=
    Path.joined_toCircle_iff_homotopicWith p' p |>.2
      ⟨⟨(Path.Homotopy.reparam p' Φ Φ.continuous h0 h1).toHomotopy, fun t => by simp⟩⟩
  obtain ⟨k⟩ := hjoined.symm
  have hk : Continuous (fun p : I × Circle => k p.1 p.2) := by fun_prop
  have he : e.symm g = p.toCircle :=
    (congrArg e.symm hg.symm).trans (e.symm_apply_apply _)
  have he' : e.symm g' = p'.toCircle :=
    (congrArg e.symm hg'.symm).trans (e.symm_apply_apply _)
  change (e.symm g).Homotopic (e.symm g')
  rw [he, he']
  exact ⟨⟨⟨_, hk⟩, fun t => congrArg (fun m : C(Circle, X) => m t) k.source,
    fun t => congrArg (fun m : C(Circle, X) => m t) k.target⟩⟩

/-- A unit-interval reparametrisation of the principal-angle trace of a circle
represents the same free homotopy class. -/
theorem circle_homotopic_of_principal_angles (γ : C(Circle, X))
    (g : TauCeti.ClosedUnitPath X) {Φ : C(Icc (-Real.pi) Real.pi, I)}
    (hΦm : Monotone Φ) (hΦs : Function.Surjective Φ)
    (hcomp : ∀ t : Icc (-Real.pi) Real.pi, g.1 (Φ t) = γ (Circle.exp (t : ℝ))) :
    ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm g).Homotopic γ := by
  let rot : C(Circle, Circle) := ⟨fun z => Circle.exp (-Real.pi) * z,
    continuous_const.mul continuous_id⟩
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)
  let p := e (γ.comp rot)
  have hπ := Real.pi_pos
  have hm (s : I) : 2 * Real.pi * (s : ℝ) - Real.pi ∈ Icc (-Real.pi) Real.pi :=
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  let a : C(I, Icc (-Real.pi) Real.pi) :=
    ⟨fun s => ⟨_, hm s⟩,
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _⟩
  let Ψ := Φ.comp a
  have h0 : Ψ 0 = 0 := by
    obtain ⟨t, ht⟩ := hΦs 0
    apply Subtype.ext
    apply le_antisymm _ (Ψ 0).2.1
    have ha : a 0 ≤ t := by change 2 * Real.pi * (0 : ℝ) - Real.pi ≤ t; simpa using t.2.1
    have h : (Φ (a 0) : ℝ) ≤ (Φ t : ℝ) := hΦm ha
    rw [ht] at h
    exact h
  have h1 : Ψ 1 = 1 := by
    obtain ⟨t, ht⟩ := hΦs 1
    apply Subtype.ext
    apply le_antisymm (Ψ 1).2.2
    have ha : t ≤ a 1 := by
      change (t : ℝ) ≤ 2 * Real.pi * (1 : ℝ) - Real.pi
      linarith [t.2.2]
    have h : (Φ t : ℝ) ≤ (Φ (a 1) : ℝ) := hΦm ha
    rw [ht] at h
    exact h
  have heq : g.1.comp Ψ = p.1 := by
    ext s
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_apply]
    simp only [ContinuousMap.comp_apply, TauCeti.unitToCircle_apply]
    change g.1 (Φ (a s)) = γ (Circle.exp (-Real.pi) * Circle.exp (2 * Real.pi * (s : ℝ)))
    rw [hcomp, ← Circle.exp_add]
    congr 2
    change 2 * Real.pi * (s : ℝ) - Real.pi = -Real.pi + 2 * Real.pi * (s : ℝ)
    ring
  have h := (circle_homotopic_of_unit_comp h0 h1 heq).symm
  rw [show e.symm p = γ.comp rot from e.symm_apply_apply _] at h
  exact h.trans (by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl γ).comp (circleRotation_homotopic_id (-Real.pi)))

/-- A based contraction of a closed unit path would contract its circle loop. -/
theorem not_homotopicRel_const_of_essential {g : TauCeti.ClosedUnitPath X}
    (h : IsEssentialLoop ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm g)) :
    ¬ g.1.HomotopicRel (ContinuousMap.const I (g.1 0)) {0, 1} := by
  rintro ⟨H⟩
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)
  let p : C(I, C(I, X)) := ⟨fun u => ⟨fun t => H (u, t),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ H.continuous⟩
  have hp (u : I) : p u 0 = p u 1 := by
    change H (u, 0) = H (u, 1)
    exact (H.prop u 0 (Or.inl rfl)).trans
      (g.2.trans (H.prop u 1 (Or.inr rfl)).symm)
  let P : C(I, TauCeti.ClosedUnitPath X) := ⟨fun u => ⟨p u, hp u⟩,
    p.continuous.subtype_mk _⟩
  have hP0 : P 0 = g := by
    apply Subtype.ext
    ext t
    exact H.apply_zero t
  have hP1 : P 1 = e (ContinuousMap.const Circle (g.1 0)) := by
    apply Subtype.ext
    ext t
    refine (H.apply_one t).trans ?_
    exact (TauCeti.circleMapHomeomorphClosedUnitPath_apply (ContinuousMap.const Circle (g.1 0)) t).symm
  apply h (g.1 0)
  let K : C(I, C(Circle, X)) := (⟨e.symm, e.symm.continuous⟩ : C(TauCeti.ClosedUnitPath X, C(Circle, X))).comp P
  refine ⟨⟨⟨fun z => K z.1 z.2, by fun_prop⟩, ?_, ?_⟩⟩
  · intro z
    change e.symm (P 0) z = _
    rw [hP0]
  · intro z
    change e.symm (P 1) z = _
    rw [hP1, Homeomorph.symm_apply_apply]

/-- When reparametrised testing circles converge to a closed loop avoiding the marked points,
the limit represents the free homotopy class of one of the original testing circles. -/
theorem exists_homotopic_of_testing_limit {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {U : Set Y} (hU : IsOpen U) (Γ : ℕ → C(Circle, U))
    {g : ℕ → C(I, Y)} {γ : C(I, Y)} (hγ : ∀ t, γ t ∈ U) (hloop : γ 0 = γ 1)
    (hlim : Tendsto g atTop (𝓝 γ))
    (hg : ∀ n, ∃ Φ : C(Icc (-Real.pi) Real.pi, I), Monotone Φ ∧ Function.Surjective Φ ∧
      ∀ t : Icc (-Real.pi) Real.pi, g n (Φ t) = (Γ n (Circle.exp (t : ℝ)) : Y)) :
    let p : TauCeti.ClosedUnitPath U :=
      ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext hloop⟩
    ∃ n, ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := U)).symm p).Homotopic (Γ n) := by
  intro p
  choose Φ hΦm hΦs hΦg using hg
  have hmaps (n) (t : I) : g n t ∈ U := by
    obtain ⟨a, rfl⟩ := hΦs n t
    rw [hΦg]
    exact (Γ n _).2
  have hzero (n) : Φ n ⟨-Real.pi, left_mem_Icc.2 (by linarith [Real.pi_pos])⟩ = 0 := by
    obtain ⟨a, ha⟩ := hΦs n 0
    apply Subtype.ext
    apply le_antisymm _ (Φ n _).2.1
    have h : (Φ n ⟨-Real.pi, left_mem_Icc.2 (by linarith [Real.pi_pos])⟩ : ℝ) ≤ Φ n a :=
      hΦm n a.2.1
    rw [ha] at h
    exact h
  have hone (n) : Φ n ⟨Real.pi, right_mem_Icc.2 (by linarith [Real.pi_pos])⟩ = 1 := by
    obtain ⟨a, ha⟩ := hΦs n 1
    apply Subtype.ext
    apply le_antisymm (Φ n _).2.2
    have h : (Φ n a : ℝ) ≤ Φ n ⟨Real.pi, right_mem_Icc.2 (by linarith [Real.pi_pos])⟩ :=
      hΦm n a.2.2
    rw [ha] at h
    exact h
  have hclosed (n) : g n 0 = g n 1 := by
    rw [← hzero n, ← hone n, hΦg, hΦg]
    change (Γ n (Circle.exp (-Real.pi)) : Y) = (Γ n (Circle.exp Real.pi) : Y)
    have ha := Circle.exp_add_two_pi (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at ha
    rw [ha]
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := Y)
  let p₀ : TauCeti.ClosedUnitPath Y := ⟨γ, hloop⟩
  let p₁ : ℕ → TauCeti.ClosedUnitPath Y := fun n => ⟨g n, hclosed n⟩
  let pU : ℕ → TauCeti.ClosedUnitPath U := fun n =>
    ⟨⟨fun t => ⟨g n t, hmaps n t⟩, (g n).continuous.subtype_mk _⟩, Subtype.ext (hclosed n)⟩
  have hlim' := tendsto_circle_of_closedUnitPath (g := p₁) (γ := p₀) hlim
  have hU₀ (t : Circle) : e.symm p₀ t ∈ U := by
    obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    exact hγ v
  obtain ⟨n, hn, hH⟩ := (hlim'.eventually (eventually_homotopic_in_open_surface hU hU₀)).exists
  have he₀ : (⟨fun t => ⟨e.symm p₀ t, hU₀ t⟩, (e.symm p₀).continuous.subtype_mk _⟩ :
      C(Circle, U)) = TauCeti.circleMapHomeomorphClosedUnitPath.symm p := by
    ext t
    obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    change e.symm p₀ (TauCeti.unitToCircle v) = γ v
    exact TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle p₀ v
  have he₁ : (⟨fun t => ⟨e.symm (p₁ n) t, hn t⟩, (e.symm (p₁ n)).continuous.subtype_mk _⟩ :
      C(Circle, U)) = TauCeti.circleMapHomeomorphClosedUnitPath.symm (pU n) := by
    ext t
    obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    change e.symm (p₁ n) (TauCeti.unitToCircle v) = g n v
    exact TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle (p₁ n) v
  rw [he₀, he₁] at hH
  exact ⟨n, hH.trans (circle_homotopic_of_principal_angles (Γ n) (pU n) (hΦm n)
    (hΦs n) (fun t => Subtype.ext (hΦg n t)))⟩

/-- Unit-interval loops tracing essential nonperipheral loops in a marked compact surface
have a uniform chord, measured in the background metric of that surface. -/
theorem exists_unit_chord_of_essential {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] {marks : Set Y} (hmarks : ∀ y, IsClosed (marks \ {y})) :
    ∃ s > 0, ∀ (γ : C(Circle, (marksᶜ : Set Y))),
      IsEssentialLoop γ → ¬ IsPeriphVia Subtype.val marks γ →
      ∀ g : C(I, Y), range g = range (fun t => (γ t : Y)) →
      ∃ u v : I, u ≤ v ∧ ENNReal.ofReal s ≤ edist (g u) (g v) := by
  obtain ⟨s, hs, hchord⟩ := exists_chord_of_essential (inferInstance : PseudoMetricSpace Y) rfl hmarks
  refine ⟨s, hs, fun γ hess hper g hrg => ?_⟩
  let Γ : C(Circle, Y) := (⟨Subtype.val, continuous_subtype_val⟩ :
    C((marksᶜ : Set Y), Y)).comp γ
  have hΓ : range g = range Γ := hrg
  obtain ⟨t₀, ht₀⟩ : g 0 ∈ range Γ := hΓ ▸ mem_range_self (0 : I)
  obtain ⟨t, ht⟩ := hchord γ hess hper t₀
  exact exists_chord_Icc (Γ := Γ) ht hΓ ht₀.symm

/-- Inverse marking moves a testing circle to the same essential nonperipheral core class
on the fixed punctured surface, up to orientation. -/
theorem exists_inverseMarked_radialLoop {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} (m₀ m₁ : MarkedStructure S) {β : C(Circle, puncturedOpens A)}
    (hess : IsEssentialLoop β) (hper : ¬ IsPeripheralLoop A β)
    (Ann : ConfAnnulus (puncturedOpens (m₁.markImage A)))
    (hCore : Ann.HasCore ((m₁.puncturedMarking A :
      C(puncturedOpens A, puncturedOpens (m₁.markImage A))).comp β))
    {s : ℝ} (hr : Ann.r₁ < Real.exp s ∧ Real.exp s < Ann.r₂) :
    let β₀ := (m₀.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m₀.markImage A))).comp β
    ∃ Γ : C(Circle, puncturedOpens (m₀.markImage A)),
      IsEssentialLoop Γ ∧ ¬ IsPeripheralLoop (m₀.markImage A) Γ ∧
      (Γ.Homotopic β₀ ∨ Γ.Homotopic (reverseLoop β₀)) ∧
      ∀ θ : ℝ, (Γ (Circle.exp θ) : m₀.carrier) =
        (m₀.marking.symm.trans m₁.marking).symm
          (Ann.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) := by
  intro β₀
  let T := (m₁.puncturedMarking A).symm.trans (m₀.puncturedMarking A)
  let J : C(puncturedOpens (m₁.markImage A), puncturedOpens (m₀.markImage A)) := T
  let Γ := J.comp (Ann.radialLoop (Real.exp s) hr)
  let β₁ := (m₁.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m₁.markImage A))).comp β
  have hΓess : IsEssentialLoop Γ := isEssentialLoop_comp_homeomorph T
    (Ann.isEssentialLoop_radialLoop hCore
      (isEssentialLoop_comp_homeomorph (m₁.puncturedMarking A) hess) hr)
  have hβ : J.comp β₁ = β₀ := by
    apply ContinuousMap.ext
    intro t
    change m₀.puncturedMarking A ((m₁.puncturedMarking A).symm ((m₁.puncturedMarking A) (β t))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hreverse : J.comp (reverseLoop β₁) = reverseLoop β₀ := by
    rw [← hβ]
    ext t
    rfl
  have hnear : (Ann.radialLoop (Real.exp s) hr).Homotopic Ann.core :=
    Ann.radialLoop_homotopic hr Ann.coreRadius_mem
  have hΓclass : Γ.Homotopic β₀ ∨ Γ.Homotopic (reverseLoop β₀) := by
    rcases hCore with h | h
    · left
      rw [← hβ]
      exact (ContinuousMap.Homotopic.refl J).comp (hnear.trans h)
    · right
      rw [← hreverse]
      exact (ContinuousMap.Homotopic.refl J).comp (hnear.trans h)
  have hΓper : ¬ IsPeripheralLoop (m₀.markImage A) Γ := by
    intro hp
    have hp' : IsPeriphVia Subtype.val (m₀.markImage A : Set m₀.carrier) Γ := hp
    apply not_isPeripheralLoop_puncturedMarking m₀ hper
    rcases hΓclass with h | h
    · exact hp'.of_homotopic h
    · have hh := (hp'.of_homotopic h).reverse
      rwa [reverseLoop_reverseLoop] at hh
  refine ⟨Γ, hΓess, hΓper, hΓclass, fun θ => ?_⟩
  change (T (Ann.radialLoop (Real.exp s) hr (Circle.exp θ)) : m₀.carrier) = _
  rw [Ann.radialLoop_circleExp s θ hr]
  rfl

end Thurston
