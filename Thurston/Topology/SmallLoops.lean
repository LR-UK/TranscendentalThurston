module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # Small loops are inessential or peripheral

Manuscript ("Cylinder implies Thurston obstruction", proof of the upper bound): "a loop of
sufficiently small diameter lies in a disc containing at most one mark". This is the local form.

**Theorem** (`exists_nhds_loops_trivial_or_peripheral`). Let `X` be a Riemann surface (charted on
`ℂ`) and `A` a set of marks with every `A ∖ {y}` closed (for example `A` finite and `X` T1). Every
point `x` has a neighbourhood `V` such that every loop in `V ∖ A`
* is null-homotopic in `X ∖ A` if `x ∉ A`;
* can be freely homotoped in `X ∖ A` into any neighbourhood of `x` if `x ∈ A` (it is peripheral
  at `x`).

`V` is the image of a chart ball around `x` that meets `A` at most in `x`. The homotopies shrink
the loop radially towards the centre in the chart. On a compact surface a Lebesgue number of the
resulting cover gives the diameter form of the statement.

Corollary `exists_chord_of_essential` (ANSWER Q0015): a uniform chord bound for essential,
nonperipheral loops on a compact surface with a metric inducing its topology.
-/

open Set Metric Topology

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Small loops are inessential or peripheral.** -/
theorem exists_nhds_loops_trivial_or_peripheral {A : Set X} (hA : ∀ y, IsClosed (A \ {y}))
    (x : X) :
    ∃ V ∈ 𝓝 x, ∀ γ : C(Circle, (Aᶜ : Set X)), (∀ t, (γ t : X) ∈ V) →
      (x ∉ A ∧ ¬ IsEssentialLoop γ) ∨
      (x ∈ A ∧ ∀ U ∈ 𝓝 x, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
        ∀ t, (γ' t : X) ∈ U) := by
  set e := chartAt ℂ x with he
  set c := e x with hc
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hct : c ∈ e.target := mem_chart_target ℂ x
  have hsc : e.symm c = x := e.left_inv hxs
  have hWo : IsOpen (e.target ∩ e.symm ⁻¹' (A \ {x})ᶜ) :=
    e.isOpen_inter_preimage_symm (hA x).isOpen_compl
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo c ⟨hct, by
    simp only [mem_preimage, hsc, mem_compl_iff, mem_sdiff, mem_singleton_iff, not_true_eq_false,
      and_false, not_false_eq_true]⟩
  have hbt : ball c r ⊆ e.target := fun z hz => (hrW hz).1
  refine ⟨e.symm '' ball c r, ?_, fun γ hγV => ?_⟩
  · rw [e.symm_image_eq_source_inter_preimage hbt]
    exact (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxs, mem_ball_self hr⟩
  -- chart coordinates of the loop
  set δ : Circle → ℂ := fun t => e (γ t) with hδ
  have hδc : Continuous δ := by
    refine (e.continuousOn.comp_continuous (continuous_subtype_val.comp γ.continuous)
      fun t => ?_)
    obtain ⟨z, hz, hzt⟩ := hγV t
    rw [← hzt]; exact e.map_target (hbt hz)
  have hδb : ∀ t, δ t ∈ ball c r := fun t => by
    obtain ⟨z, hz, hzt⟩ := hγV t
    simp only [hδ, ← hzt, e.right_inv (hbt hz)]; exact hz
  have hδγ : ∀ t, e.symm (δ t) = γ t := fun t => by
    obtain ⟨z, hz, hzt⟩ := hγV t
    simp only [hδ, ← hzt, e.right_inv (hbt hz)]
  -- the radial homotopy from `λ₀` to `1`
  have key : ∀ l₀ : ℝ, 0 ≤ l₀ → l₀ ≤ 1 →
      (∀ l ∈ Icc l₀ 1, ∀ t, e.symm (c + (l : ℂ) * (δ t - c)) ∉ A) →
      ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
        ∀ t, (γ' t : X) = e.symm (c + (l₀ : ℂ) * (δ t - c)) := by
    intro l₀ h0 h1 hA'
    let lam : unitInterval → ℝ := fun s => l₀ + s * (1 - l₀)
    have hlam : ∀ s, lam s ∈ Icc l₀ 1 := fun s => ⟨by
        have := mul_nonneg s.2.1 (sub_nonneg.2 h1); simp only [lam]; linarith, by
        have := mul_le_of_le_one_left (sub_nonneg.2 h1) s.2.2; simp only [lam]; linarith⟩
    have hPb : ∀ l ∈ Icc l₀ 1, ∀ t, c + (l : ℂ) * (δ t - c) ∈ ball c r := fun l hl t => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (h0.trans hl.1)]
      calc l * ‖δ t - c‖ ≤ 1 * ‖δ t - c‖ :=
            mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)
        _ < r := by rw [one_mul, ← dist_eq_norm]; exact hδb t
    have hHc : Continuous fun p : unitInterval × Circle =>
        e.symm (c + ((lam p.1 : ℝ) : ℂ) * (δ p.2 - c)) := by
      refine e.continuousOn_symm.comp_continuous (by fun_prop) fun p => hbt (hPb _ (hlam p.1) p.2)
    let H : C(unitInterval × Circle, (Aᶜ : Set X)) :=
      ⟨fun p => ⟨e.symm (c + ((lam p.1 : ℝ) : ℂ) * (δ p.2 - c)), hA' _ (hlam p.1) p.2⟩,
        hHc.subtype_mk _⟩
    let γ' : C(Circle, (Aᶜ : Set X)) := ⟨fun t => H (0, t), by fun_prop⟩
    have h1' : ∀ t, H (1, t) = γ t := fun t => Subtype.ext (by
      show e.symm (c + ((lam 1 : ℝ) : ℂ) * (δ t - c)) = γ t
      simp [lam, hδγ])
    let F : γ'.Homotopy γ :=
      { toContinuousMap := H
        map_zero_left := fun t => rfl
        map_one_left := h1' }
    exact ⟨γ', ⟨F⟩, fun t => by simp [γ', H, lam]⟩
  -- marks near the loop: only `x`
  have hnotA : ∀ z ∈ ball c r, e.symm z ∈ A → e.symm z = x := fun z hz h => by
    by_contra hne; exact (hrW hz).2 ⟨h, hne⟩
  by_cases hx : x ∈ A
  · right
    refine ⟨hx, fun U hU => ?_⟩
    have hU' : e.symm ⁻¹' U ∈ 𝓝 c :=
      (e.continuousAt_symm hct).preimage_mem_nhds (hsc ▸ hU)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
    set ρ := min (ε / (2 * r)) 1 with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) one_pos
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    have hδne : ∀ t, δ t ≠ c := fun t h => by
      have := hδγ t; rw [h, hsc] at this
      exact (γ t).2 (this ▸ hx)
    obtain ⟨γ', hh, hγ'⟩ := key ρ hρ0.le hρ1 fun l hl t hmem => by
      have hPb : c + (l : ℂ) * (δ t - c) ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ0.le.trans hl.1)]
        calc l * ‖δ t - c‖ ≤ 1 * ‖δ t - c‖ := mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)
          _ < r := by rw [one_mul, ← dist_eq_norm]; exact hδb t
      have := hnotA _ hPb hmem
      rw [← hsc] at this
      have h2 := e.symm.injOn (hbt hPb) hct this
      have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (hρ0.trans_le hl.1).ne'
      have : (l : ℂ) * (δ t - c) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · exact hl0 h
      · exact hδne t (sub_eq_zero.1 h)
    refine ⟨γ', hh, fun t => ?_⟩
    rw [hγ']
    apply hεU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
    have hd : ‖δ t - c‖ < r := by rw [← dist_eq_norm]; exact hδb t
    calc ρ * ‖δ t - c‖ ≤ ε / (2 * r) * r :=
          mul_le_mul (min_le_left _ _) hd.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · left
    refine ⟨hx, fun hess => ?_⟩
    obtain ⟨γ', hh, hγ'⟩ := key 0 le_rfl zero_le_one fun l hl t hmem => by
      have hPb : c + (l : ℂ) * (δ t - c) ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hl.1]
        calc l * ‖δ t - c‖ ≤ 1 * ‖δ t - c‖ := mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)
          _ < r := by rw [one_mul, ← dist_eq_norm]; exact hδb t
      exact hx (hnotA _ hPb hmem ▸ hmem)
    have hconst : γ' = ContinuousMap.const Circle ⟨x, hx⟩ := by
      ext t; rw [hγ']; simp [hsc]
    rw [hconst] at hh
    exact hess ⟨x, hx⟩ hh.symm

/-- **Uniformly small loops are inessential or peripheral** (compact surfaces, Lebesgue number).
For a compact `X` and a uniform structure `u` inducing its topology, there is an entourage `V`
such that every loop in `X ∖ A` lying in a `V`-ball is null-homotopic in `X ∖ A` or peripheral at
some mark. -/
theorem exists_entourage_loops_trivial_or_peripheral [CompactSpace X] (u : UniformSpace X)
    (hu : u.toTopologicalSpace = ‹TopologicalSpace X›)
    {A : Set X} (hA : ∀ y, IsClosed (A \ {y})) :
    ∃ V ∈ @uniformity X u, ∀ (x₀ : X) (γ : C(Circle, (Aᶜ : Set X))),
      (∀ t, (γ t : X) ∈ SetRel.ball V x₀) →
      ¬ IsEssentialLoop γ ∨
      ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
        ∀ t, (γ' t : X) ∈ U := by
  choose W hW hWprop using exists_nhds_loops_trivial_or_peripheral hA
  obtain ⟨V, hV, hVW⟩ : ∃ V ∈ @uniformity X u, ∀ x ∈ (univ : Set X), ∃ y,
      SetRel.ball V x ⊆ W y := by
    letI : UniformSpace X := u
    have hc : @IsCompact X u.toTopologicalSpace univ := by rw [hu]; exact isCompact_univ
    have hn : ∀ x ∈ (univ : Set X), W x ∈ @nhds X u.toTopologicalSpace x := fun x _ => by
      rw [hu]; exact hW x
    exact lebesgue_number_lemma_nhds hc hn
  refine ⟨V, hV, fun x₀ γ hγ => ?_⟩
  obtain ⟨y, hy⟩ := hVW x₀ (mem_univ _)
  rcases hWprop y γ (fun t => hy (hγ t)) with ⟨-, h⟩ | ⟨hyA, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, hyA, h⟩


/-- **Metrically small loops are inessential or peripheral** (step L6(c)): for a metric `m`
inducing the topology of a compact `X`, there is `s > 0` such that every loop in `X ∖ A` inside an
`m`-ball of radius `s` is null-homotopic or peripheral at some mark. -/
theorem exists_dist_loops_trivial_or_peripheral [CompactSpace X] (m : PseudoMetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {A : Set X} (hA : ∀ y, IsClosed (A \ {y})) :
    ∃ s > 0, ∀ (x₀ : X) (γ : C(Circle, (Aᶜ : Set X))),
      (∀ t, @dist X m.toDist (γ t : X) x₀ < s) →
      ¬ IsEssentialLoop γ ∨
      ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
        ∀ t, (γ' t : X) ∈ U := by
  obtain ⟨V, hV, hprop⟩ := exists_entourage_loops_trivial_or_peripheral m.toUniformSpace hm hA
  obtain ⟨ε, hε, hεV⟩ := @Metric.mem_uniformity_dist X m V |>.1 hV
  refine ⟨ε, hε, fun x₀ γ hγ => hprop x₀ γ fun t => ?_⟩
  exact hεV (hγ t)

/-- **The uniform chord bound** (case (f), ANSWER Q0015): there is `s > 0` such that every essential,
nonperipheral loop in `X ∖ A` has, from any base point `γ t₀`, a point at distance `≥ s`. -/
theorem exists_chord_of_essential [CompactSpace X] (m : PseudoMetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {A : Set X} (hA : ∀ y, IsClosed (A \ {y})) :
    ∃ s > 0, ∀ γ : C(Circle, (Aᶜ : Set X)), IsEssentialLoop γ →
      (¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
        ∀ t, (γ' t : X) ∈ U) →
      ∀ t₀ : Circle, ∃ t, s ≤ @dist X m.toDist (γ t : X) (γ t₀ : X) := by
  obtain ⟨s, hs, h⟩ := exists_dist_loops_trivial_or_peripheral m hm hA
  refine ⟨s, hs, fun γ hess hper t₀ => ?_⟩
  by_contra hcon
  push Not at hcon
  rcases h (γ t₀ : X) γ hcon with h1 | h2
  · exact h1 hess
  · exact hper h2
end Thurston
