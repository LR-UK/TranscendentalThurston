module

public import Thurston.Levy.PuncturedCapCircle

@[expose] public section

/-! # Characterising one-sheeted power circle maps -/

open Set Function Topology TauCeti
noncomputable section
namespace Thurston

/-- A positive-degree self-map of the circle given by a power is
injective only in degree one. -/
theorem eq_one_of_injective_circlePower {d : ℕ} (hd : 0 < d)
    (h : Injective (circlePower (d : ℤ))) : d = 1 := by
  by_contra hne
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd₀ : (d : ℝ) ≠ 0 := by positivity
  let a : ℝ := 2 * Real.pi / (d : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 2 * Real.pi := by
    apply (div_lt_iff₀ (by positivity : 0 < (d : ℝ))).2
    exact lt_mul_of_one_lt_right (by positivity) hd'
  have hpow : circlePower (d : ℤ) (Circle.exp a) = circlePower (d : ℤ) 1 := by
    change Circle.exp a ^ (d : ℤ) = (1 : Circle) ^ (d : ℤ)
    rw [← Circle.exp_intCast_mul, Int.cast_natCast, one_zpow]
    have he : (d : ℝ) * a = 2 * Real.pi := by dsimp [a]; field_simp
    rw [he]
    exact Circle.exp_eq_one.2 ⟨1, by simp⟩
  have he : Circle.exp a = Circle.exp 0 := by simpa using h hpow
  have ha₀ : a ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨ha.le, ha'⟩
  have h₀ : (0 : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  exact ha.ne' (Circle.exp_injOn_Ico (by simp) ha₀ h₀ he)

/-- An injective projection between two punctured end charts has
power degree one. -/
theorem degree_eq_one_of_injective_puncturedEnd_projection
    {X Y : Type*} {p : X → Y} (hp : Injective p)
    (a : ↥(Metric.ball (0 : ℂ) 1 \ {0}) → X) (ha : Injective a)
    (b : ↥(Metric.ball (0 : ℂ) 1 \ {0}) → Y)
    {d : ℕ} (hd : 0 < d)
    (hPow : ∀ z, p (a z) = b (puncturedDiscPow hd.ne' z)) : d = 1 := by
  let s := (1 : ℝ) / 2
  have hs : 0 < s := by norm_num [s]
  have hs₁ : s < 1 := by norm_num [s]
  have hr : 0 < s ^ d := pow_pos hs _
  have hr₁ : s ^ d < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hs₁ hs.le hd.ne'
  apply eq_one_of_injective_circlePower hd
  intro z w h
  apply puncturedCapCircle_injective hs hs₁
  apply ha
  apply hp
  rw [hPow, hPow, puncturedDiscPow_puncturedCapCircle hr hr₁ hs hs₁ hd rfl,
    puncturedDiscPow_puncturedCapCircle hr hr₁ hs hs₁ hd rfl, h]

end Thurston
