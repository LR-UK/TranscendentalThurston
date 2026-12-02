module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # The thin-cylinder contradiction (`thm:levy`, last paragraph; Option 3, Stage 7.4)

**Scalar step** (`exists_tiltedMod_eq`). A flat cylinder with area `A > 0` and core period
`(a, b)` has modulus `M(u) = A/(e^{2u} a² + e^{-2u} b²)` at time `u` of the Teichmüller ray. If
`a ≠ 0` (no vertical cylinder), then `M(u) → 0`. So if `M(t) > K₀ > 0`, there is a later time
`u > t` with `M(u) = K₀`.

**Contradiction** (`thin_cylinder_contradiction`). Let `λ` be a finite measure on the original
surface (`λ_s`, frozen at a late reference time) with total mass `> 3E/4`, and put
`ε = E/(8(r+1))`. Suppose that at every time `t ≥ t₀`:
- the long cylinders `cyl t`, at most `r` of them, are measurable regions in the original
  marking;
- their union misses mass `< 2ε` (`eq:long-cylinders`, transferred by total variation);
- each has the tilted modulus above with `M(t) > K₀`;
- at the time its modulus equals `K₀`, it is disjoint from the long cylinders of that time.

Then we reach `False`. In the paper this contradicts the absence of a Levy cycle.

The inputs (concentration on long cylinders, the bound `r = 3g-3+p` on their number, and
disjointness) are hypotheses here, supplied by the earlier parts of `thm:levy`.
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace Thurston

/-- The modulus `A/(e^{2u}a² + e^{-2u}b²)` of a flat cylinder at time `u`. -/
def tiltedMod (A a b u : ℝ) : ℝ := A / (Real.exp (2 * u) * a ^ 2 + Real.exp (-(2 * u)) * b ^ 2)

theorem tiltedMod_denom_pos {a : ℝ} (ha : a ≠ 0) (b u : ℝ) :
    0 < Real.exp (2 * u) * a ^ 2 + Real.exp (-(2 * u)) * b ^ 2 :=
  add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (by positivity)) <|
    mul_nonneg (Real.exp_pos _).le (sq_nonneg b)

theorem continuous_tiltedMod (A : ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Continuous (tiltedMod A a b) := by
  unfold tiltedMod
  exact continuous_const.div (by fun_prop) fun u => (tiltedMod_denom_pos ha b u).ne'

theorem tendsto_tiltedMod {A : ℝ} (hA : 0 ≤ A) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Tendsto (tiltedMod A a b) atTop (𝓝 0) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hup : Tendsto (fun u : ℝ => A / (Real.exp (2 * u) * a ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => Real.exp (2 * u) * a ^ 2) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).atTop_mul_const ha2
    exact this.const_div_atTop A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun u => ?_)
    (fun u => ?_)
  · exact div_nonneg hA (tiltedMod_denom_pos ha b u).le
  · unfold tiltedMod
    apply div_le_div_of_nonneg_left hA (mul_pos (Real.exp_pos _) ha2)
    have := mul_nonneg (Real.exp_pos (-(2 * u))).le (sq_nonneg b)
    linarith

/-- **The modulus falls to `K₀` at a later time.** -/
theorem exists_tiltedMod_eq {A a b K₀ t : ℝ} (hA : 0 < A) (ha : a ≠ 0) (hK : 0 < K₀)
    (ht : K₀ < tiltedMod A a b t) : ∃ u, t < u ∧ tiltedMod A a b u = K₀ := by
  have hev : ∀ᶠ u in atTop, tiltedMod A a b u < K₀ ∧ t ≤ u :=
    ((tendsto_tiltedMod hA.le ha b).eventually (gt_mem_nhds hK)).and (eventually_ge_atTop t)
  obtain ⟨T, hT, htT⟩ := hev.exists
  have hmem : K₀ ∈ Icc (tiltedMod A a b T) (tiltedMod A a b t) := ⟨hT.le, ht.le⟩
  obtain ⟨u, hu, hu'⟩ :=
    intermediate_value_Icc' htT (continuous_tiltedMod A ha b).continuousOn hmem
  refine ⟨u, lt_of_le_of_ne hu.1 fun h => ?_, hu'⟩
  rw [← h] at hu'; linarith

/-- **The thin-cylinder contradiction.** -/
theorem thin_cylinder_contradiction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {E K₀ t₀ : ℝ} {r : ℕ} (hE : 0 < E) (hr : 0 < r) (hK : 0 < K₀)
    (hmass : 3 * E / 4 < μ.real univ)
    (cyl : ℝ → Finset (Set α)) (hcard : ∀ t, (cyl t).card ≤ r)
    (hmeas : ∀ t, ∀ C ∈ cyl t, MeasurableSet C)
    (hsmall : ∀ t, t₀ ≤ t → μ.real (⋃ C ∈ cyl t, C)ᶜ < 2 * (E / (8 * (r + 1))))
    (hflat : ∀ C ∈ cyl t₀, ∃ A a b : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a b t₀ ∧
      ∀ u, t₀ < u → tiltedMod A a b u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C')) :
    False := by
  set ε := E / (8 * (r + 1)) with hε
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hεpos : 0 < ε := by positivity
  -- a cylinder of mass `> 2ε` at time `t₀`
  set U := ⋃ C ∈ cyl t₀, C with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ (hmeas t₀)
  have hUmass : 3 * E / 4 - 2 * ε < μ.real U := by
    have h1 := measureReal_compl (μ := μ) hUm
    have h2 := hsmall t₀ le_rfl
    linarith
  obtain ⟨C, hC, hCmass⟩ : ∃ C ∈ cyl t₀, 2 * ε < μ.real C := by
    by_contra hcon
    push Not at hcon
    have hsum : μ.real U ≤ ∑ C ∈ cyl t₀, μ.real C := measureReal_biUnion_finset_le _ _
    have hle : ∑ C ∈ cyl t₀, μ.real C ≤ (cyl t₀).card * (2 * ε) := by
      simpa using Finset.sum_le_card_nsmul _ _ _ hcon
    have hcardr : ((cyl t₀).card : ℝ) * (2 * ε) ≤ r * (2 * ε) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard t₀) (by positivity)
    have hkey : (r : ℝ) * (2 * ε) < 3 * E / 4 - 2 * ε := by
      rw [hε]; field_simp; nlinarith
    linarith
  -- it becomes thin later and is then disjoint from the long cylinders
  obtain ⟨A, a, b, hA, ha, hgt, hdisj⟩ := hflat C hC
  obtain ⟨u, htu, hu⟩ := exists_tiltedMod_eq hA ha hK hgt
  have hsub : C ⊆ (⋃ C' ∈ cyl u, C')ᶜ := (hdisj u htu hu).subset_compl_right
  have h1 := measureReal_mono (μ := μ) hsub
  have h2 := hsmall u htu.le
  linarith

end Thurston
