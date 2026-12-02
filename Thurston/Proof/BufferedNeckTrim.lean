module

public import Thurston.Levy.BufferedPlumbingNeck

@[expose] public section

open Set Function LiZhongQC

namespace Thurston

/-- Trimming by T in the buffered coordinates gives the same
subannulus as trimming by T + log 2 in the original coordinates. -/
theorem buffered_plumbing_neck_trim
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D E : ConfAnnulus X) (T : ℝ)
    (hScale : ∀ z : ℂ, E.e z = D.e ((((2 * D.r₁ : ℝ) : ℂ)) * z)) :
    let L := Real.log (D.r₂ / (4 * D.r₁))
    E.e '' annulus (Real.exp T) (Real.exp (L - T)) =
      D.e '' annulus (Real.exp (T + Real.log 2) * D.r₁)
        (D.r₂ / Real.exp (T + Real.log 2)) := by
  let s := 2 * D.r₁
  let R := D.r₂ / (4 * D.r₁)
  have hs : 0 < s := mul_pos (by norm_num) D.pos
  have hR : 0 < R := div_pos (D.pos.trans D.lt) (mul_pos (by norm_num) D.pos)
  have hLo : Real.exp (T + Real.log 2) * D.r₁ = s * Real.exp T := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    dsimp [s]
    ring
  have hHi : D.r₂ / Real.exp (T + Real.log 2) = s * Real.exp (Real.log R - T) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_sub, Real.exp_log hR]
    dsimp [s, R]
    field_simp [D.pos.ne', (Real.exp_pos T).ne']
    <;> ring
  have hMem (z : ℂ) :
      (s : ℂ) * z ∈ annulus (Real.exp (T + Real.log 2) * D.r₁)
          (D.r₂ / Real.exp (T + Real.log 2)) ↔
        z ∈ annulus (Real.exp T) (Real.exp (Real.log R - T)) := by
    change (Real.exp (T + Real.log 2) * D.r₁ < ‖(s : ℂ) * z‖ ∧
          ‖(s : ℂ) * z‖ < D.r₂ / Real.exp (T + Real.log 2)) ↔
      Real.exp T < ‖z‖ ∧ ‖z‖ < Real.exp (Real.log R - T)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, hLo, hHi]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨lt_of_mul_lt_mul_left ha hs.le, lt_of_mul_lt_mul_left hb hs.le⟩
    · rintro ⟨ha, hb⟩
      exact ⟨mul_lt_mul_of_pos_left ha hs, mul_lt_mul_of_pos_left hb hs⟩
  change E.e '' annulus (Real.exp T) (Real.exp (Real.log R - T)) = _
  have hE : E.e = D.e ∘ (fun z : ℂ => (s : ℂ) * z) := funext hScale
  rw [hE, image_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hMem w).2 hw
  · intro hz
    let w := z / (s : ℂ)
    have hRead : (s : ℂ) * w = z := by
      dsimp [w]
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
    refine ⟨w, (hMem w).1 ?_, hRead⟩
    rwa [hRead]

end Thurston

