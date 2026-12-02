module

public import Thurston.PartialMap.ClosedLiftComposition
public import Thurston.PartialMap.ClosedLiftHomotopy
public import Thurston.PartialMap.CirclePowerPath
public import Thurston.Cylinder.CoreDegree

@[expose] public section

/-! # Factorisation of actual closed curve lifts -/

open Set Function Topology

noncomputable section

namespace Thurston.ClosedCircleLift

variable {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  {p : E → Y} {q : Y → X}

/-- Compose the two parametrised lifts of a simple core. -/
def comp (β : C(Circle, X)) (L : ClosedCircleLift q β) (M : ClosedCircleLift p L.loop) :
    ClosedCircleLift (q ∘ p) β where
  loop := M.loop
  simple := M.simple
  degree := M.degree * L.degree
  degree_pos := Nat.mul_pos M.degree_pos L.degree_pos
  projection z := by
    change q (p (M.loop z)) = _
    rw [M.projection, L.projection]
    change β (((circlePower (L.degree : ℤ)).comp (circlePower (M.degree : ℤ))) z) = _
    rw [circlePower_comp, Nat.cast_mul]

/-- Two presentations of the same finite lift of a simple target curve have the
same degree and differ by rotation of the parameter circle. -/
theorem exists_rotation_of_range_eq {β : C(Circle, Y)} (hp : IsCoveringMap p) (hβ : Injective β)
    {L M : ClosedCircleLift p β} (h : range L.loop = range M.loop) :
    ∃ z : Circle, L.degree = M.degree ∧ ∀ w, M.loop (z * w) = L.loop w := by
  obtain ⟨z, hz⟩ : L.loop 1 ∈ range M.loop := h ▸ mem_range_self 1
  have hz' : circlePower (M.degree : ℤ) z = 1 := by
    apply hβ
    rw [← M.projection, hz, L.projection]
    simp [circlePower]
  let R : C(Circle, Circle) := ⟨fun w => z * w, continuous_const.mul continuous_id⟩
  let a := M.loop.comp R
  have ha : Injective a := M.simple.comp (mul_right_injective z)
  have ha₁ : a 1 = L.loop 1 := by simpa [a, R] using hz
  have hpa (w : Circle) : p (a w) = β (circlePower (M.degree : ℤ) w) := by
    change p (M.loop (z * w)) = _
    rw [M.projection, show circlePower (M.degree : ℤ) (z * w) =
      circlePower (M.degree : ℤ) z * circlePower (M.degree : ℤ) w from mul_zpow .., hz', one_mul]
  have hL := closedLiftDegree_eq_of_simple_power hp L.degree_pos L.simple L.projection
  have hM := closedLiftDegree_eq_of_simple_power hp M.degree_pos ha hpa
  have he : (⟨a 1, by simp [hpa, circlePower]⟩ : p ⁻¹' {β 1}) =
      ⟨L.loop 1, by simp [L.projection, circlePower]⟩ := Subtype.ext ha₁
  rw [he] at hM
  have hd := hL.symm.trans hM
  have hproj : p ∘ a = p ∘ L.loop := funext fun w => by
    change p (a w) = p (L.loop w)
    rw [hpa, L.projection, hd]
  have heq := hp.eq_of_comp_eq a.continuous L.loop.continuous hproj 1 ha₁
  exact ⟨z, hd, fun w => congrFun heq w⟩

/-- The degree depends only on the lift image. -/
theorem degree_eq_of_range_eq {β : C(Circle, Y)} (hp : IsCoveringMap p) (hβ : Injective β)
    {L M : ClosedCircleLift p β} (h : range L.loop = range M.loop) :
    L.degree = M.degree :=
  (exists_rotation_of_range_eq hp hβ h).choose_spec.1

/-- Every point of the parameter circle has a root of any positive degree. -/
theorem circlePower_surjective {d : ℕ} (hd : 0 < d) : Surjective (circlePower (d : ℤ)) := by
  intro z
  let t := Complex.arg z / (2 * Real.pi * (d : ℝ))
  refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
  rw [circlePower_exp, ← Circle.exp_arg z]
  congr 1
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  dsimp [t]
  push_cast
  field_simp

/-- Replacing the target presentation of an upper lift by an equal intermediate
image preserves its upper image and degree. -/
theorem exists_over_same_target_image {β : C(Circle, X)}
    (hq : IsCoveringMap q) (hβ : Injective β) {L M : ClosedCircleLift q β}
    (h : range L.loop = range M.loop) (N : ClosedCircleLift p L.loop) :
    ∃ K : ClosedCircleLift p M.loop, range K.loop = range N.loop ∧ K.degree = N.degree := by
  obtain ⟨z, -, hz⟩ := exists_rotation_of_range_eq hq hβ h
  obtain ⟨u, hu⟩ := circlePower_surjective N.degree_pos z⁻¹
  let R : C(Circle, Circle) := ⟨fun w => u * w, continuous_const.mul continuous_id⟩
  let a := N.loop.comp R
  have ha : Injective a := N.simple.comp (mul_right_injective u)
  have hproj (w : Circle) : p (a w) = M.loop (circlePower (N.degree : ℤ) w) := by
    change p (N.loop (u * w)) = _
    rw [N.projection, show circlePower (N.degree : ℤ) (u * w) =
      circlePower (N.degree : ℤ) u * circlePower (N.degree : ℤ) w from mul_zpow ..,
      hu, ← hz, ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨⟨a, ha, N.degree, N.degree_pos, hproj⟩, ?_, rfl⟩
  change range (N.loop ∘ fun w : Circle => u * w) = range N.loop
  rw [range_comp, (mul_left_surjective u).range_eq, image_univ]

private theorem closedLiftDegree_cast_toPath {x y : Y} (h : x = y) (cov : IsCoveringMap p)
    (P : Path y y) (e : p ⁻¹' {x}) :
    cov.closedLiftDegree (.fromPath (.mk (P.cast h h))) e =
      cov.closedLiftDegree (.fromPath (.mk P)) (⟨e, (show p e = x from e.2).trans h⟩ : p ⁻¹' {y}) := by
  subst y
  rfl

/-- Every finite closed lift through a composite covering factors into simple finite
closed lifts at the intermediate and upper levels. -/
theorem exists_factor {β : C(Circle, X)}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hc : IsCoveringMap (q ∘ p))
    (hβ : Injective β) (L : ClosedCircleLift (q ∘ p) β) :
    ∃ M : ClosedCircleLift q β, ∃ N : ClosedCircleLift p M.loop,
      N.loop = L.loop ∧ N.degree * M.degree = L.degree := by
  have he : (q ∘ p) (L.loop 1) = β 1 := by
    simpa only [circlePower, ContinuousMap.coe_mk, one_zpow] using L.projection 1
  let e : (q ∘ p) ⁻¹' {β 1} := ⟨L.loop 1, he⟩
  let γ := circleLoopClass β
  let y := IsCoveringMap.fiberProjection p q (β 1) e
  let d := hq.closedLiftDegree γ y
  have hL : hc.closedLiftDegree γ e = L.degree :=
    closedLiftDegree_eq_of_simple_power hc L.degree_pos L.simple L.projection
  have hd : 0 < d := Nat.pos_of_dvd_of_pos
    (IsCoveringMap.closedLiftDegree_projection_dvd hp hq hc γ e) (hL ▸ L.degree_pos)
  obtain ⟨m, hm, hm₁, hmp⟩ := exists_simple_closed_circle_lift hq hβ y hd
  let M : ClosedCircleLift q β := ⟨m, hm, d, hd, hmp⟩
  let P : Path (m 1) (m 1) := ⟨m.comp TauCeti.unitToCircle, by simp, by simp⟩
  let lift : Path (p e) (p e) := P.cast hm₁.symm hm₁.symm
  have hlift : q ∘ lift = circleTurnsPath β d := by
    ext t
    exact hmp (TauCeti.unitToCircle t)
  have hmul := IsCoveringMap.closedLiftDegree_comp_eq_mul hp hq hc γ e hd
    (circleLoopClass_pow_eq β d) lift hlift
  let e' : p ⁻¹' {m 1} := ⟨e, hm₁.symm⟩
  let j := hp.closedLiftDegree (circleLoopClass m) e'
  have hj : L.degree = d * j := by
    rw [hL] at hmul
    exact hmul.trans (congrArg (d * ·) (closedLiftDegree_cast_toPath hm₁.symm hp P ⟨e, rfl⟩))
  have hjpos : 0 < j := Nat.pos_of_ne_zero fun h => L.degree_pos.ne' (by simp [hj, h])
  obtain ⟨n, hn, hn₁, hnp⟩ := exists_simple_closed_circle_lift hp hm e' hjpos
  let N : ClosedCircleLift p M.loop := ⟨n, hn, j, hjpos, hnp⟩
  have hdegrees : N.degree * M.degree = L.degree := by
    change j * d = L.degree
    rw [mul_comm, ← hj]
  have hproj : (q ∘ p) ∘ N.loop = (q ∘ p) ∘ L.loop := by
    funext z
    change (q ∘ p) ((M.comp β N).loop z) = (q ∘ p) (L.loop z)
    rw [(M.comp β N).projection, L.projection]
    exact congrArg (fun j : ℕ => β (circlePower (j : ℤ) z)) hdegrees
  have hN : N.loop = L.loop :=
    ContinuousMap.ext (congrFun (hc.eq_of_comp_eq N.loop.continuous L.loop.continuous
      hproj 1 hn₁))
  exact ⟨M, N, hN, hdegrees⟩

end Thurston.ClosedCircleLift

