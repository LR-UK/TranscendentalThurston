module

public import Thurston.Modulus.CurveModulus
public import Thurston.Modulus.LengthArea

@[expose] public section

/-! # The single-class upper test (Option 3, Stage 5.1)

`prop:cylinder-asymptotic`, upper bound: "we construct a conformal metric on `Y_t` in which almost
every parallel circle in any annulus of class `α` has length at least `1 - o(1)` … If almost every
parallel circle has length at least `L`, integration of the Cauchy–Schwarz inequality along the
circles gives area at least `mL²`."

**Theorem** (`curveMod_mul_sq_le`). Let a conformal metric be seen through every embedded annulus
`A` of class `γ` as a density `ρ_A` on the round domain `{r₁ < |z| < r₂}` (its pullback by `A.e`).
Suppose, for every such `A`:
- almost every circle `|z| = r` has `ρ_A`-length at least `L` (the exceptional null set may
  depend on `A`);
- the `ρ_A`-area of the round domain is at most `𝒜`, for instance because `A.e` is injective and
  the surface metric has total area `𝒜`.

Then `Mod_Y(γ) · L² ≤ 𝒜`.

The pullback of a surface metric to `ρ_A` (conformal invariance of `ρ|dz|`) is supplied at the
application.
-/

open Set MeasureTheory
open scoped ENNReal Real

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **The single-class upper test.** -/
theorem curveMod_mul_sq_le {γ : C(Circle, Y)} (ρ : ConfAnnulus Y → ℂ → ℝ≥0∞)
    (hρm : ∀ A, Measurable (ρ A)) {L 𝒜 : ℝ≥0∞}
    (hlen : ∀ A : ConfAnnulus Y, A.HasCore γ →
      ∀ᵐ r ∂(volume.restrict (Ioo A.r₁ A.r₂)),
        L ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ρ A (Complex.polarCoord.symm (r, θ)))
    (harea : ∀ A : ConfAnnulus Y, A.HasCore γ → ∫⁻ z in A.dom, ρ A z ^ 2 ≤ 𝒜) :
    curveMod γ * L ^ 2 ≤ 𝒜 := by
  unfold curveMod
  rw [ENNReal.iSup_mul]
  refine iSup_le fun A => ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun hA => ?_
  rw [A.mod_eq]
  exact (lengthArea_annulus A.pos A.lt (hρm A) (hlen A hA)).trans (harea A hA)

end Thurston
