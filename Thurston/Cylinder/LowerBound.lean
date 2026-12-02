module

public import Thurston.Modulus.SerialFamily

@[expose] public section

/-! # The lower bound in `prop:cylinder-asymptotic` (Option 3, first build target)

Fix a pullback depth `k`, an essential class `α` on `Y = σ^k X_0`, and the family `𝒟_α` of
finite-degree lifts `D` of maximal vertical cylinders whose cores represent `α`. A lift of degree
`d_D` of a cylinder of modulus `m_D` has modulus `m_D / d_D`. Along the Teichmüller ray it has
modulus `e^{2t} m_D / d_D` on `Y_t = σ^k X_t`. The lifts are pairwise disjoint.

**Theorem** (`tsum_le_exp_curveModFam`, `tsum_le_exp_curveMod`). For any such family of embedded
annuli on `Y_t`, with cores in `α`, pairwise disjoint, and moduli `e^{2t} c_D`,
  `∑_D c_D ≤ e^{-2t} Mod_{Y_t}(α)`.
For the single-annulus modulus this uses the named hypothesis
`SerialHyp α : curveModFam α ≤ curveMod α`, the disjoint-annuli inequality for `curveMod`. That is
a classical input (Epstein, *Curves on 2-manifolds and isotopies*, Lemma 2.4); see
`docs/BAND-PLAN.md`.

The sum is an extended nonnegative `tsum`, so it is the supremum of finite subsums, as in the
roadmap's second build target. At `t = 0` the same bound shows `b = ∑ m_D/d_D ≤ Mod_Y(α)`, so `b`
is finite whenever `Mod_Y(α)` is. Since the bound holds for every `t`, it gives
`b ≤ liminf_{t→∞} e^{-2t} Mod_{Y_t}(α)`.

The geometric input (the lifted cylinders as embedded annuli, their disjointness, their core
class, and their moduli `e^{2t} m/d` via `annulusModulus_rpow_inv` and the affine marking) is
supplied at the application.
-/

open scoped ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **The serial hypothesis** for the class of `γ`: disjoint annuli in the class have moduli
summing to at most the single-annulus modulus. Classical input (Epstein, Lemma 2.4). -/
def SerialHyp (γ : C(Circle, Y)) : Prop := curveModFam γ ≤ curveMod γ

theorem exp_neg_mul_exp (t : ℝ) :
    ENNReal.ofReal (Real.exp (-(2 * t))) * ENNReal.ofReal (Real.exp (2 * t)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- **Lower bound, family modulus.** -/
theorem tsum_le_exp_curveModFam {ι : Type*} (A : ι → ConfAnnulus Y) {γ : C(Circle, Y)}
    (hA : ∀ i, (A i).HasCore γ)
    (hd : Pairwise fun i j => Disjoint (A i).image (A j).image) (t : ℝ) (c : ι → ℝ≥0∞)
    (hmod : ∀ i, (A i).mod = ENNReal.ofReal (Real.exp (2 * t)) * c i) :
    ∑' i, c i ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * curveModFam γ := by
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  have h := serial_inequality (fun i : s => A i) (fun i => hA i)
    (fun i j hij => hd (Subtype.coe_injective.ne hij))
  have hsum : ∑ i : s, (A i).mod = ENNReal.ofReal (Real.exp (2 * t)) * ∑ i ∈ s, c i := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ => hmod i
  rw [hsum] at h
  calc ∑ i ∈ s, c i
      = ENNReal.ofReal (Real.exp (-(2 * t))) *
          (ENNReal.ofReal (Real.exp (2 * t)) * ∑ i ∈ s, c i) := by
        rw [← mul_assoc, exp_neg_mul_exp, one_mul]
    _ ≤ _ := by gcongr

/-- **Lower bound in `prop:cylinder-asymptotic`**, single-annulus modulus, under the serial
hypothesis. -/
theorem tsum_le_exp_curveMod {ι : Type*} (A : ι → ConfAnnulus Y) {γ : C(Circle, Y)}
    (hser : SerialHyp γ) (hA : ∀ i, (A i).HasCore γ)
    (hd : Pairwise fun i j => Disjoint (A i).image (A j).image) (t : ℝ) (c : ι → ℝ≥0∞)
    (hmod : ∀ i, (A i).mod = ENNReal.ofReal (Real.exp (2 * t)) * c i) :
    ∑' i, c i ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * curveMod γ :=
  (tsum_le_exp_curveModFam A hA hd t c hmod).trans (by gcongr; exact hser)

/-- At time zero: `b = ∑ c_D ≤ Mod_Y(α)`. -/
theorem tsum_le_curveMod {ι : Type*} (A : ι → ConfAnnulus Y) {γ : C(Circle, Y)}
    (hser : SerialHyp γ) (hA : ∀ i, (A i).HasCore γ)
    (hd : Pairwise fun i j => Disjoint (A i).image (A j).image) (c : ι → ℝ≥0∞)
    (hmod : ∀ i, (A i).mod = c i) : ∑' i, c i ≤ curveMod γ := by
  have h := tsum_le_exp_curveMod A hser hA hd 0 c (fun i => by simp [hmod i])
  simpa using h

end Thurston
