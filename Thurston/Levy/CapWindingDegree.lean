module

public import Thurston.Levy.CapTurningStability
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Analysis.Normed.Module.Normalize

@[expose] public section

/-! # The integer winding of the cap tangent evaluation -/

open Complex Set Filter Topology TauCeti
open scoped Real unitInterval

noncomputable section

namespace Thurston

/-- Normalise a nonvanishing complex loop to the unit circle. -/
def nonzeroLoopDirection (f : C(Circle, {z : ℂ // z ≠ 0})) : C(Circle, Circle) :=
  normalizeToSphere (fun z => (f z : ℂ)) (continuous_subtype_val.comp f.continuous) (fun z => (f z).2)

theorem coe_nonzeroLoopDirection (f : C(Circle, {z : ℂ // z ≠ 0})) (z : Circle) :
    (nonzeroLoopDirection f z : ℂ) = (f z : ℂ) / ‖(f z : ℂ)‖ := by
  change ((normalizeToSphere (fun w => (f w : ℂ)) _ _ z : Metric.sphere (0 : ℂ) 1) : ℂ) = _
  rw [coe_normalizeToSphere_apply, NormedSpace.normalize, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div]

/-- Integer winding with the counterclockwise orientation. -/
def nonzeroLoopDegree (f : C(Circle, {z : ℂ // z ≠ 0})) : ℤ :=
  Circle.degree (Circle.expLoop.map (nonzeroLoopDirection f).continuous)

/-- Winding is invariant under homotopies through nonvanishing loops. -/
theorem nonzeroLoopDegree_eq_of_homotopic {f g : C(Circle, {z : ℂ // z ≠ 0})}
    (h : f.Homotopic g) : nonzeroLoopDegree f = nonzeroLoopDegree g := by
  obtain ⟨H⟩ := h
  let F : C(I × I, ℂ) := ⟨fun x => (H (x.1, Circle.expLoop x.2) : ℂ), by
    exact continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd)))⟩
  apply Circle.degree_eq_of_homotopy_div_norm _ _ F (fun _ => (H _).2)
  · intro t
    change (nonzeroLoopDirection f (Circle.expLoop t) : ℂ) =
      (H (0, Circle.expLoop t) : ℂ) / ‖(H (0, Circle.expLoop t) : ℂ)‖
    rw [coe_nonzeroLoopDirection, H.apply_zero]
  · intro t
    change (nonzeroLoopDirection g (Circle.expLoop t) : ℂ) =
      (H (1, Circle.expLoop t) : ℂ) / ‖(H (1, Circle.expLoop t) : ℂ)‖
    rw [coe_nonzeroLoopDirection, H.apply_one]
  · intro s
    change (H (s, Circle.expLoop 0) : ℂ) = (H (s, Circle.expLoop 1) : ℂ)
    rw [Circle.expLoop.source, Circle.expLoop.target]

/-- Winding adds under pointwise multiplication of nonvanishing loops. -/
theorem nonzeroLoopDegree_eq_add_of_coe_eq_mul
    {f g h : C(Circle, {z : ℂ // z ≠ 0})}
    (he : ∀ z : Circle, (f z : ℂ) = (g z : ℂ) * (h z : ℂ)) :
    nonzeroLoopDegree f = nonzeroLoopDegree g + nonzeroLoopDegree h := by
  unfold nonzeroLoopDegree
  rw [← Circle.degree_mul]
  apply Circle.degree_congr
  intro t
  apply Circle.ext
  change (nonzeroLoopDirection f (Circle.expLoop t) : ℂ) =
    ((nonzeroLoopDirection g (Circle.expLoop t)) *
      (nonzeroLoopDirection h (Circle.expLoop t)) : Circle)
  rw [Circle.coe_mul, coe_nonzeroLoopDirection, coe_nonzeroLoopDirection, coe_nonzeroLoopDirection,
    he, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

/-- Evaluating a quadratic differential on the same nonvanishing frame
twice adds twice the winding of that frame to the coefficient winding. -/
theorem nonzeroLoopDegree_eq_add_two_mul_of_tangent_evaluation
    {f g v : C(Circle, {z : ℂ // z ≠ 0})}
    (h : ∀ z : Circle, (f z : ℂ) = (g z : ℂ) * (v z : ℂ) ^ 2) :
    nonzeroLoopDegree f = nonzeroLoopDegree g + 2 * nonzeroLoopDegree v := by
  let w : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨(v z : ℂ) ^ 2, pow_ne_zero _ (v z).2⟩,
      ((continuous_subtype_val.comp v.continuous).pow 2).subtype_mk _⟩
  have hw : nonzeroLoopDegree w = nonzeroLoopDegree v + nonzeroLoopDegree v :=
    nonzeroLoopDegree_eq_add_of_coe_eq_mul (fun z => pow_two (v z : ℂ))
  rw [nonzeroLoopDegree_eq_add_of_coe_eq_mul (g := g) (h := w) h, hw]
  ring

/-- A nonzero scalar factor leaves the winding of a power loop equal to
the power. -/
theorem nonzeroLoopDegree_eq_of_coe_eq_mul_zpow
    {f : C(Circle, {z : ℂ // z ≠ 0})} {c : ℂ} (hc : c ≠ 0) (m : ℤ)
    (hf : ∀ z : Circle, (f z : ℂ) = c * (z : ℂ) ^ m) :
    nonzeroLoopDegree f = m := by
  have hc' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  have harg : (Circle.exp c.arg : ℂ) = c / ‖c‖ := by
    rw [Circle.coe_exp, eq_div_iff hc', mul_comm]
    exact norm_mul_exp_arg_mul_I c
  unfold nonzeroLoopDegree
  refine Circle.degree_eq_of_sub_eq _ (θ := fun t : I => c.arg + m * (2 * π * t))
    (by fun_prop) (fun t => ?_) (by simp)
  apply Circle.ext
  change (Circle.exp (c.arg + (m : ℝ) * (2 * π * t)) : ℂ) =
    (nonzeroLoopDirection f (Circle.expLoop t) : ℂ)
  rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.coe_mul, Circle.coe_zpow, harg,
    coe_nonzeroLoopDirection, hf, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
    Circle.expLoop_apply]
  ring

/-- The winding of the twice-evaluated tangent on a small cap circle is
exactly the meromorphic order increased by two. -/
theorem exists_capTurning_degree {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {m : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ)) :
    ∃ (r : ℝ) (α : C(Circle, {z : ℂ // z ≠ 0})), 0 < r ∧ nonzeroLoopDegree α = m + 2 ∧
      ∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) *
        (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2 := by
  obtain ⟨r, hr, c, hc, α, β, h, hα, hβ⟩ := exists_capTurning_homotopy hq hm
  exact ⟨r, α, hr, (nonzeroLoopDegree_eq_of_homotopic h).trans
    (nonzeroLoopDegree_eq_of_coe_eq_mul_zpow hc (m + 2) hβ), hα⟩

/-- The meromorphic winding formula holds at every sufficiently
small positive radius, allowing compatible circle choices. -/
theorem exists_capTurning_degree_for_all_small_radii {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {m : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, ∃ (α : C(Circle, {z : ℂ // z ≠ 0})),
      nonzeroLoopDegree α = m + 2 ∧
      ∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) *
        (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2 := by
  obtain ⟨R, hR, h⟩ := exists_capTurning_homotopy_for_all_small_radii hq hm
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨c, hc, α, β, hαβ, hα, hβ⟩ := h r hr
  exact ⟨α, (nonzeroLoopDegree_eq_of_homotopic hαβ).trans
    (nonzeroLoopDegree_eq_of_coe_eq_mul_zpow hc (m + 2) hβ), hα⟩

/-- Uniform convergence on the circle eventually preserves the integer
winding of any nonvanishing limiting tangent evaluation. -/
theorem eventually_nonzeroLoopDegree_eq_of_tendstoUniformly
    (f : C(Circle, {z : ℂ // z ≠ 0})) (g : ℕ → C(Circle, ℂ))
    (h : TendstoUniformly (fun n => g n) (fun z => (f z : ℂ)) atTop) :
    ∀ᶠ n in atTop, ∃ g' : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree g' = nonzeroLoopDegree f ∧ ∀ z, (g' z : ℂ) = g n z := by
  filter_upwards [eventually_homotopic_of_tendstoUniformly_nonzero f g h] with n hn
  obtain ⟨g', hg', hcoe⟩ := hn
  exact ⟨g', (nonzeroLoopDegree_eq_of_homotopic hg').symm, hcoe⟩

/-- The winding identity for a complementary region follows by summing
the tangent evaluations in one frame. The two global inputs are the
argument principle for the coefficient and the turning of the boundary
tangent in the frame. -/
theorem sum_capOrders_of_boundary_frame {ι : Type*} (B : Finset ι)
    (eval coeff tang : ι → C(Circle, {z : ℂ // z ≠ 0})) (m : ι → ℤ)
    (hEval : ∀ i ∈ B, ∀ z : Circle,
      (eval i z : ℂ) = (coeff i z : ℂ) * (tang i z : ℂ) ^ 2)
    (hOrder : ∀ i ∈ B, nonzeroLoopDegree (eval i) = m i + 2)
    {χ Z : ℤ} (hCoeff : ∑ i ∈ B, nonzeroLoopDegree (coeff i) = Z)
    (hTangent : ∑ i ∈ B, nonzeroLoopDegree (tang i) = χ) :
    ∑ i ∈ B, (m i + 2) = 2 * χ + Z := by
  calc
    _ = ∑ i ∈ B, nonzeroLoopDegree (eval i) :=
      Finset.sum_congr rfl fun i hi => (hOrder i hi).symm
    _ = ∑ i ∈ B, (nonzeroLoopDegree (coeff i) + 2 * nonzeroLoopDegree (tang i)) :=
      Finset.sum_congr rfl fun i hi => nonzeroLoopDegree_eq_add_two_mul_of_tangent_evaluation (hEval i hi)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hCoeff, hTangent, add_comm]

end Thurston
