module

public import Thurston.Cylinder.PeriodicCylinder
public import Thurston.Cylinder.DiscTarget
public import Mathlib.Algebra.Field.Periodic

@[expose] public section

/-! # Natural developments on a horizontal strip -/

open Set Filter Metric Topology LiZhongQC Complex
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} {F : ℂ → X} {a b : ℝ}

/-- Horizontal lines in a natural strip are entire unit-speed trajectories. -/
theorem isTraj_naturalStrip_line
    (hF : ∀ z : ℂ, z.im ∈ Ioo a b → s26v_a_IsNatAt q F z)
    {z : ℂ} (hz : z.im ∈ Ioo a b) :
    ∃ c : C(ℝ, X), (∀ t, c t = F (z + (t : ℂ))) ∧ s26v_IsTraj q c := by
  have hz' (t : ℝ) : (z + (t : ℂ)).im ∈ Ioo a b := by simpa using hz
  refine ⟨⟨fun t => F (z + (t : ℂ)), continuous_iff_continuousAt.2 fun t =>
    (hF _ (hz' t)).1.comp (f := fun t : ℝ => z + (t : ℂ)) (by fun_prop)⟩, fun _ => rfl, ?_⟩
  intro t
  simpa only [ContinuousMap.coe_mk, Complex.ofReal_one, one_mul] using
    (s26v_a_trajAt_of_natAt (σ := 1) (s := t) (w := z) (Or.inl rfl)
      (by simpa only [Complex.ofReal_one, one_mul] using hF _ (hz' t)))

/-- A collision of horizontal leaves gives an affine symmetry on the overlap of the strips. -/
theorem naturalStrip_affine_symmetry (hq : IsHolQuadDiff q)
    (hF : ∀ z : ℂ, z.im ∈ Ioo a b → s26v_a_IsNatAt q F z)
    {z z' : ℂ} (hz : z.im ∈ Ioo a b) (hz' : z'.im ∈ Ioo a b) (heq : F z = F z') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ u : ℂ, u.im ∈ Ioo a b → (z' + (σ : ℂ) * (u - z)).im ∈ Ioo a b →
      F u = F (z' + (σ : ℂ) * (u - z)) := by
  obtain ⟨c, hc, hct⟩ := isTraj_naturalStrip_line hF hz
  obtain ⟨c', hc', hc't⟩ := isTraj_naturalStrip_line hF hz'
  have h0 : c' 0 = c 0 := by simpa only [hc, hc', ofReal_zero, add_zero] using heq.symm
  obtain ⟨σ, hσ, hlin⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t : ℝ, F (z + (t : ℂ)) = F (z' + (σ : ℂ) * (t : ℂ)) := by
    rcases s26v_traj_unique hq hc't hct h0 with h | h
    · exact ⟨1, Or.inl rfl, fun t => by simpa only [ofReal_one, one_mul, hc, hc'] using h t⟩
    · exact ⟨-1, Or.inr rfl, fun t => by
        simpa only [ofReal_neg, ofReal_one, neg_one_mul, hc, hc'] using h t⟩
  refine ⟨σ, hσ, ?_⟩
  let T : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun u => z' + (σ : ℂ) * (u - z)
      linear := σ • LinearMap.id
      map_vadd' := by
        intro p v
        change z' + (σ : ℂ) * (v + p - z) = (σ : ℝ) • v + (z' + (σ : ℂ) * (p - z))
        rw [Algebra.smul_def, show algebraMap ℝ ℂ σ = (σ : ℂ) from rfl]
        ring }
  let S := Complex.im ⁻¹' Ioo a b
  let O := S ∩ T ⁻¹' S
  have hTc : Continuous T := by
    change Continuous fun u : ℂ => z' + (σ : ℂ) * (u - z)
    fun_prop
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  have hOo : IsOpen O := hSo.inter (hSo.preimage hTc)
  have hSc : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.imLm
  have hOc : IsPreconnected O := (hSc.inter (hSc.affine_preimage T)).isPreconnected
  have hTz : T z = z' := by change z' + (σ : ℂ) * (z - z) = z'; simp
  have hzO : z ∈ O := ⟨hz, by change T z ∈ S; rw [hTz]; exact hz'⟩
  have hσ2 : ((σ : ℂ)) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hFT (u : ℂ) (hu : u ∈ O) : s26v_a_IsNatAt q (F ∘ T) u := by
    have hT (v : ℂ) : T v = (z' - (σ : ℂ) * z) + (σ : ℂ) * v := by
      change z' + (σ : ℂ) * (v - z) = _
      ring
    have hn : s26v_a_IsNatAt q F (T u) := hF _ hu.2
    rw [hT] at hn
    refine s26v_a_natAt_congr (s26v_a_natAt_affine hσ2 hn) ?_
    exact Eventually.of_forall fun v => congrArg F (hT v).symm
  have hfr : ∃ᶠ u in 𝓝[≠] z, F u = (F ∘ T) u := by
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (f := fun t : ℝ => z + (t : ℂ)) ?_ ?_
      · have hc : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun h => ht (Set.mem_singleton_iff.mpr (ofReal_injective (by simpa using h)))
    refine ht.frequently (Eventually.of_forall fun t : ℝ => ?_).frequently
    change F (z + (t : ℂ)) = F (z' + (σ : ℂ) * (z + (t : ℂ) - z))
    rw [add_sub_cancel_left]
    exact hlin t
  exact fun u hu hv => s26v_a_natAt_eqOn hq hOo hOc (fun u hu => hF u hu.1) hFT hzO hfr ⟨hu, hv⟩

/-- A transverse period on a strip permits continuation to an entire natural map. -/
theorem exists_entire_natural_of_strip_period
    (hF : ∀ z : ℂ, z.im ∈ Ioo a b → s26v_a_IsNatAt q F z)
    {d : ℂ} (hd : 0 < d.im) (hdb : d.im < b - a)
    (hper : ∀ z : ℂ, z.im ∈ Ioo a b → (z + d).im ∈ Ioo a b → F z = F (z + d)) :
    ∃ G : ℂ → X, ∀ z, s26v_a_IsNatAt q G z := by
  classical
  let S := Complex.im ⁻¹' Ioo a b
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  have him (z : ℂ) (n : ℕ) : (z + (n : ℂ) * d).im = z.im + (n : ℝ) * d.im := by
    rw [add_im, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, im_ofReal_mul]
  have hn (n : ℕ) (z : ℂ) (hz : z ∈ S) (hz' : z + (n : ℂ) * d ∈ S) :
      F z = F (z + (n : ℂ) * d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : z + (n : ℂ) * d + d = z + ((n + 1 : ℕ) : ℂ) * d := by push_cast; ring
      have hzn : z + (n : ℂ) * d ∈ S := by
        change (z + (n : ℂ) * d).im ∈ Ioo a b
        change (z + ((n + 1 : ℕ) : ℂ) * d).im ∈ Ioo a b at hz'
        rw [him] at hz' ⊢
        refine ⟨lt_add_of_lt_of_nonneg hz.1 (mul_nonneg (Nat.cast_nonneg _) hd.le), ?_⟩
        have hmul := mul_le_mul_of_nonneg_right
          (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n) hd.le
        linarith [hz'.2]
      have h_step : F (z + (n : ℂ) * d) = F (z + (n : ℂ) * d + d) :=
        hper _ hzn (he.symm ▸ hz')
      exact (ih hzn).trans (h_step.trans (congrArg F he))
  have hi (n : ℤ) (z : ℂ) (hz : z ∈ S) (hz' : z + (n : ℂ) * d ∈ S) :
      F z = F (z + (n : ℂ) * d) := by
    rcases n.eq_nat_or_neg with ⟨k, rfl | rfl⟩
    · simpa using hn k z hz (by simpa using hz')
    · have he : z + ((-(k : ℤ) : ℤ) : ℂ) * d + (k : ℂ) * d = z := by push_cast; ring
      simpa only [he] using (hn k _ hz' (he.symm ▸ hz)).symm
  have hchoose (z : ℂ) : ∃ n : ℤ, z + (n : ℂ) * d ∈ S := by
    let l := a + (b - a - d.im) / 2
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hd z.im l
    refine ⟨n, ?_⟩
    have he : (z + (n : ℂ) * d).im = z.im + n • d.im := by
      rw [add_im, zsmul_eq_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, im_ofReal_mul]
    change (z + (n : ℂ) * d).im ∈ Ioo a b
    rw [he]
    exact ⟨(show a < l by dsimp [l]; linarith).trans_le hn.1,
      hn.2.trans_le (by dsimp [l]; linarith)⟩
  choose n hn using hchoose
  let G : ℂ → X := fun z => F (z + (n z : ℂ) * d)
  refine ⟨G, fun z => ?_⟩
  have hloc (w : ℂ) (hw : w + (n z : ℂ) * d ∈ S) : F (w + (n z : ℂ) * d) = G w := by
    have he : w + (n z : ℂ) * d + ((n w - n z : ℤ) : ℂ) * d = w + (n w : ℂ) * d := by
      push_cast
      ring
    exact (hi (n w - n z) _ hw (he.symm ▸ hn w)).trans (congrArg F he)
  have hc : Continuous (fun w : ℂ => w + (n z : ℂ) * d) := continuous_id.add continuous_const
  have hd' : s26v_a_IsNatAt q (fun w : ℂ => F (w + (n z : ℂ) * d)) z := by
    simpa only [one_mul, add_comm] using
      (s26v_a_natAt_affine (σ := 1) (a := (n z : ℂ) * d) (u := z) (by simp)
        (by simpa only [one_mul, add_comm] using hF _ (hn z)))
  exact s26v_a_natAt_congr hd' ((hc.continuousAt.eventually (hSo.mem_nhds (hn z))).mono hloc)

/-- On a surface admitting no entire natural development, a natural strip has no
identifications between distinct heights. -/
theorem naturalStrip_im_eq_of_eq (hq : IsHolQuadDiff q)
    (hno : ∀ G : ℂ → X, (∀ z, s26v_a_IsNatAt q G z) → False)
    (hF : ∀ z : ℂ, z.im ∈ Ioo a b → s26v_a_IsNatAt q F z)
    {z z' : ℂ} (hz : z.im ∈ Ioo a b) (hz' : z'.im ∈ Ioo a b) (heq : F z = F z') :
    z.im = z'.im := by
  by_contra hne
  wlog hlt : z.im < z'.im generalizing z z'
  · exact this hz' hz heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  obtain ⟨σ, hσ, hsym⟩ := naturalStrip_affine_symmetry hq hF hz hz' heq
  rcases hσ with rfl | rfl
  · let d := z' - z
    have hd : 0 < d.im := by change 0 < (z' - z).im; rw [sub_im]; linarith
    have hdb : d.im < b - a := by
      change (z' - z).im < b - a
      rw [sub_im]
      linarith [hz.1, hz'.2]
    obtain ⟨G, hG⟩ := exists_entire_natural_of_strip_period hF hd hdb
      (fun u hu hv => by
        have he : z' + ((1 : ℝ) : ℂ) * (u - z) = u + d := by simp [d]; ring
        exact (hsym u hu (he.symm ▸ hv)).trans (congrArg F he))
    exact hno G hG
  · let m : ℂ := (z + z') / 2
    let T : ℂ → ℂ := fun u => z' + ((-1 : ℝ) : ℂ) * (u - z)
    have hTm : T m = m := by simp only [T, m, ofReal_neg, ofReal_one]; ring
    have hm : m.im ∈ Ioo a b := by
      have he : m.im = (z.im + z'.im) / 2 := by
        simp only [m, Complex.div_ofNat_im, add_im]
      rw [he]
      exact ⟨by linarith [hz.1, hz'.1], by linarith [hz.2, hz'.2]⟩
    let S := Complex.im ⁻¹' Ioo a b
    have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
    obtain ⟨r₀, hr₀, hs₀⟩ := Metric.mem_nhds_iff.1 (hSo.mem_nhds hm)
    obtain ⟨r, hr, hI⟩ := s26v_a_natAt_injOn hq hr₀ (fun u hu => hF u (hs₀ hu))
    have hTc : Continuous T := by dsimp [T]; fun_prop
    have he : ∀ᶠ u in 𝓝 m, u = m := by
      filter_upwards [ball_mem_nhds m hr, hTc.continuousAt.eventually
        (show ball m r ∈ 𝓝 (T m) by rw [hTm]; exact ball_mem_nhds m hr),
        hSo.mem_nhds hm, hTc.continuousAt.eventually
        (show S ∈ 𝓝 (T m) by rw [hTm]; exact hSo.mem_nhds hm)] with u hu hTu huS hTuS
      have he := hI hu hTu (hsym u huS hTuS)
      change u = z' + ((-1 : ℝ) : ℂ) * (u - z) at he
      simp only [ofReal_neg, ofReal_one] at he
      dsimp [m]
      linear_combination he / 2
    have hne' : ∀ᶠ u in 𝓝[≠] m, u ≠ m := self_mem_nhdsWithin
    exact ((he.filter_mono nhdsWithin_le_nhds).and hne').exists.elim fun u hu => hu.2 hu.1

/-- A natural development of the plane cannot take values in an open subsurface of
a disc-covered punctured surface. -/
theorem no_entire_natural_of_disc_cover {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {U : TopologicalSpace.Opens Y} [IsManifold 𝓘(ℂ) ω U] {A : Set Y} {π : ℂ → Y}
    (hπ : MS.IsHoloDiscCover A π) (hU : (U : Set Y) ⊆ Aᶜ)
    {q : U → ℂ → ℂ} (G : ℂ → U) (hG : ∀ z, s26v_a_IsNatAt q G z) : False := by
  have hd (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z := by
    obtain ⟨hc, v, hv, hqv⟩ := hG z
    rw [mdifferentiableAt_iff_target]
    refine ⟨hc, ?_⟩
    have he : extChartAt 𝓘(ℂ) (G z) ∘ G = fun u => chartAt ℂ (G z) (G u) := by
      funext u
      simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id]
    rw [he]
    exact hv.differentiableAt.mdifferentiableAt
  have hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => (G z : Y)) :=
    fun z => ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (hd z)
  obtain ⟨x, hx⟩ := hπ.exists_const_of_mdifferentiable hd' (fun z => hU (G z).2)
  have he (z : ℂ) : G z = G 0 := Subtype.ext ((hx z).trans (hx 0).symm)
  obtain ⟨-, v, hv, hqv⟩ := hG 0
  have hv₀ : HasDerivAt (fun z => chartAt ℂ (G 0) (G z)) 0 0 := by
    simp_rw [he]
    exact hasDerivAt_const _ _
  rw [hv.unique hv₀, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hqv
  exact zero_ne_one hqv

end Thurston
