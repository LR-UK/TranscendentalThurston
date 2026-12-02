module

public import Thurston.Modulus.SerialFamily

@[expose] public section

/-! # Reflecting an annulus reverses its core (band route A, M2)

The inversion `z ↦ r₁ r₂ / z` maps the round annulus `r₁ < |z| < r₂` onto itself and reverses the
orientation of its circles. Precomposing an embedded annulus with it gives the same image and
modulus, with the reversed core (`ConfAnnulus.reflect`).

* `exists_core_homotopic`: an annulus whose core is in the unoriented class of `γ` can be replaced
  by one with the same image and modulus whose core is freely homotopic to `γ` itself.
-/

open Set Function Complex LiZhongQC
open scoped Manifold

noncomputable section

namespace Thurston.ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (C : ConfAnnulus X)

/-- The inversion of the round annulus. -/
def inv (z : ℂ) : ℂ := ((C.r₁ * C.r₂ : ℝ) : ℂ) / z

theorem inv_mem {z : ℂ} (hz : z ∈ C.dom) : C.inv z ∈ C.dom := by
  have hz0 : 0 < ‖z‖ := C.pos.trans hz.1
  have h12 : 0 < C.r₁ * C.r₂ := mul_pos C.pos (C.pos.trans C.lt)
  show C.r₁ < ‖C.inv z‖ ∧ ‖C.inv z‖ < C.r₂
  rw [inv, norm_div, norm_real, Real.norm_of_nonneg h12.le, lt_div_iff₀ hz0, div_lt_iff₀ hz0]
  have := hz.1; have := hz.2
  constructor <;> nlinarith [C.pos, C.lt]

theorem inv_inv {z : ℂ} (hz : z ∈ C.dom) : C.inv (C.inv z) = z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (C.pos.trans hz.1)
  have h12 : ((C.r₁ * C.r₂ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos C.pos (C.pos.trans C.lt)).ne'
  simp only [inv]; field_simp

/-- **The reflected annulus** `z ↦ e(r₁ r₂ / z)`. -/
def reflect : ConfAnnulus X where
  r₁ := C.r₁
  r₂ := C.r₂
  pos := C.pos
  lt := C.lt
  e := C.e ∘ C.inv
  inj := fun z hz z' hz' h => by
    have := congrArg C.inv (C.inj (C.inv_mem hz) (C.inv_mem hz') h)
    rwa [C.inv_inv hz, C.inv_inv hz'] at this
  holo := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (C.pos.trans hz.1)
    exact (C.holo _ (C.inv_mem hz)).comp z
      ((differentiableAt_const _).div differentiableAt_id hz0).mdifferentiableAt

@[simp] theorem mod_reflect : C.reflect.mod = C.mod := rfl

theorem image_reflect : C.reflect.image = C.image := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, C.inv_mem hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨C.inv z, C.inv_mem hz, by show C.e (C.inv (C.inv z)) = _; rw [C.inv_inv hz]⟩

theorem inv_radius_mem {ρ : ℝ} (hρ : C.r₁ < ρ ∧ ρ < C.r₂) :
    C.r₁ < C.r₁ * C.r₂ / ρ ∧ C.r₁ * C.r₂ / ρ < C.r₂ := by
  have hρ0 : 0 < ρ := C.pos.trans hρ.1
  rw [lt_div_iff₀ hρ0, div_lt_iff₀ hρ0]
  constructor <;> nlinarith [C.pos, C.lt, hρ.1, hρ.2]

theorem reflect_radialLoop {ρ : ℝ} (hρ : C.r₁ < ρ ∧ ρ < C.r₂) :
    C.reflect.radialLoop (C.r₁ * C.r₂ / ρ) (C.inv_radius_mem hρ) =
      reverseLoop (C.radialLoop ρ hρ) := by
  ext θ
  show C.e (C.inv (((C.r₁ * C.r₂ / ρ : ℝ) : ℂ) * (θ : ℂ))) = C.e ((ρ : ℂ) * ((θ⁻¹ : Circle) : ℂ))
  congr 1
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (C.pos.trans hρ.1).ne'
  have hθ : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ
  have h12 : ((C.r₁ * C.r₂ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos C.pos (C.pos.trans C.lt)).ne'
  rw [Circle.coe_inv, inv]
  push_cast at h12 ⊢
  field_simp
  try exact div_self h12

theorem reflect_core_homotopic : C.reflect.core.Homotopic (reverseLoop C.core) := by
  have h := C.reflect_radialLoop C.coreRadius_mem
  have hc : C.radialLoop C.coreRadius C.coreRadius_mem = C.core := rfl
  rw [hc] at h
  rw [← h]
  exact C.reflect.radialLoop_homotopic C.reflect.coreRadius_mem _

/-- **Normalising the orientation of the core.** -/
theorem exists_core_homotopic {γ : C(Circle, X)} (h : C.HasCore γ) :
    ∃ C' : ConfAnnulus X, C'.mod = C.mod ∧ C'.image = C.image ∧ C'.core.Homotopic γ := by
  rcases h with h | h
  · exact ⟨C, rfl, rfl, h⟩
  · refine ⟨C.reflect, rfl, C.image_reflect, ?_⟩
    have := C.reflect_core_homotopic.trans (homotopic_reverseLoop h)
    rwa [reverseLoop_reverseLoop] at this

end Thurston.ConfAnnulus
