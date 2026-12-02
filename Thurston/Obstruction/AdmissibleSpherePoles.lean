module

public import Thurston.Levy.CapPoleCount
public import Thurston.Teichmuller.LZBridge
public import LiZhongQC.Ch09.S32_FiniteTypeTeichmuller

@[expose] public section

/-! # The poles of an admissible extremal differential on a sphere -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- If a meromorphic quadratic differential on a compact connected surface
has finite order at one point, then it has finite order everywhere. -/
theorem quadratic_order_ne_top_of_exists
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {g : ℕ} (hX : HasGenus X g)
    {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    (hqm : ∀ x, MeromorphicAt (q x) (chartAt ℂ x x))
    (hfin : ∃ x, meromorphicOrderAt (q x) (chartAt ℂ x x) ≠ ⊤) :
    ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) ≠ ⊤ := by
  letI : CompactSpace X := hX.1
  obtain ⟨K, ω₀, hω, hωm, hωo⟩ := k22q_canonical_exists (S := X)
  let f (y : X) := q y (chartAt ℂ y y) / ω₀ y (chartAt ℂ y y) ^ 2
  have he (x : X) : f ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] (chartAt ℂ x x)]
      fun z => q x z / ω₀ x z ^ 2 :=
    (eventuallyEq_quadratic_quotient_local hq hω x).filter_mono nhdsWithin_le_nhds
  let F : Jacobians.MeromorphicFunction X :=
    ⟨f, fun x => ((hqm x).div ((hωm x).pow 2)).congr (he x).symm⟩
  have hOrd (x : X) : F.orderW x =
      meromorphicOrderAt (q x) (chartAt ℂ x x) - 2 * (K x : WithTop ℤ) := by
    change meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = _
    rw [meromorphicOrderAt_congr (he x)]
    change meromorphicOrderAt (q x / (ω₀ x) ^ 2) (chartAt ℂ x x) = _
    rw [meromorphicOrderAt_div (hqm x) ((hωm x).pow 2),
      meromorphicOrderAt_pow (hωm x), ← hωo x]
    norm_num
  obtain ⟨x, hx⟩ := hfin
  have hF : ∃ x, F.orderW x ≠ ⊤ := by
    refine ⟨x, ?_⟩
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hx
    rw [hOrd, ← hj, ← WithTop.coe_ofNat 2]
    push_cast
    exact WithTop.coe_ne_top
  intro y hy
  apply F.orderW_ne_top_of_exists hF y
  rw [hOrd, hy, ← WithTop.coe_ofNat 2, ← WithTop.coe_mul]
  simp

/-- An admissible differential on a punctured sphere extends to a
meromorphic differential whose actual simple poles include at least four
of the marked points. -/
theorem exists_extension_with_four_simple_poles
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {n : ℕ}
    (F : FiniteTypeStructure X 0 n 0) {q : X → ℂ → ℂ}
    (hq : q ∈ admissibleQDInterior F) (hne : q ≠ 0) :
    ∃ Q : F.X.carrier → ℂ → ℂ, IsAdmissibleQD F Q ∧ pullbackQD F Q = q ∧
      4 ≤ (F.P.filter fun p =>
        meromorphicOrderAt (Q p) (chartAt ℂ p p) = ((-1 : ℤ) : WithTop ℤ)).card := by
  classical
  obtain ⟨Q, hQ, heq⟩ := Submodule.mem_map.1 hq
  have hQ' : IsAdmissibleQD F Q := hQ
  have hpull : pullbackQD F Q = q := heq
  have hAna (x : F.X.carrier) (hx : x ∉ F.P) : AnalyticAt ℂ (Q x) (chartAt ℂ x x) := by
    let U := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' range F.ι
    have hU : IsOpen U :=
      (chartAt ℂ x).isOpen_inter_preimage_symm F.embedding.isOpen_range
    have hxU : chartAt ℂ x x ∈ U := by
      refine ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), ?_⟩
      change (chartAt ℂ x).symm (chartAt ℂ x x) ∈ range F.ι
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), F.range_ι]
      simpa using hx
    exact (hQ'.2.1 x).analyticOnNhd hU _ hxU
  have hneg : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast (show (-1 : ℤ) ≤ 0 by decide)
  have hBoth (x : F.X.carrier) : MeromorphicAt (Q x) (chartAt ℂ x x) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Q x) (chartAt ℂ x x) := by
    by_cases hx : x ∈ F.P
    · let z₀ := chartAt ℂ x x
      obtain ⟨_, b, r, hr, he⟩ := hQ'.2.2.1 x x hx (mem_chart_source ℂ x)
      have hdiv : MeromorphicAt (fun z : ℂ => b / (z - z₀)) z₀ :=
        (MeromorphicAt.const b z₀).div (by fun_prop)
      have hadd := hdiv.add hr.meromorphicAt
      have he' : Q x =ᶠ[𝓝[≠] z₀] (fun z => b / (z - z₀)) + r := he
      refine ⟨hadd.congr he'.symm, ?_⟩
      rw [meromorphicOrderAt_congr he']
      have hs : ((-1 : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (fun z : ℂ => b / (z - z₀)) z₀ := by
        change _ ≤ meromorphicOrderAt ((fun _ : ℂ => b) / fun z => z - z₀) z₀
        rw [meromorphicOrderAt_div (MeromorphicAt.const b z₀) (by fun_prop),
          meromorphicOrderAt_id_sub_const, meromorphicOrderAt_const z₀ b]
        split_ifs <;> norm_num
      exact (le_min hs (le_trans hneg hr.meromorphicOrderAt_nonneg)).trans
        (meromorphicOrderAt_add hdiv hr.meromorphicAt)
    · exact ⟨(hAna x hx).meromorphicAt,
        le_trans hneg (hAna x hx).meromorphicOrderAt_nonneg⟩
  have hsome : ∃ x, meromorphicOrderAt (Q x) (chartAt ℂ x x) ≠ ⊤ := by
    by_contra! hzero
    apply hne
    rw [← hpull]
    funext p z
    rw [pullbackQD]
    by_cases hz : z ∈ (chartAt ℂ p).target
    · simp only [indicator_of_mem hz, Pi.zero_apply]
      let x := F.ι ((chartAt ℂ p).symm z)
      have hx : x ∉ F.P := by
        have hmem : x ∈ range F.ι := mem_range_self _
        rw [F.range_ι] at hmem
        simpa using hmem
      have hax := hAna x hx
      have hOrd := hzero x
      rw [meromorphicOrderAt_eq_top_iff] at hOrd
      have hAt : Q x (chartAt ℂ x x) = 0 :=
        tendsto_nhds_unique (hax.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hOrd))
      change Q x (chartAt ℂ x x) * _ = 0
      rw [hAt, zero_mul]
    · simp [indicator_of_notMem hz]
  have hG : HasGenus F.X.carrier 0 := F.genus
  have hfin := quadratic_order_ne_top_of_exists hG hQ'.1 (fun x => (hBoth x).1) hsome
  let b : F.P → F.X.carrier := Subtype.val
  let m : F.P → ℤ := fun i => (meromorphicOrderAt (Q i) (chartAt ℂ (i : F.X.carrier) i)).untop₀
  have hm (i : F.P) : meromorphicOrderAt (Q (b i)) (chartAt ℂ (b i) (b i)) = (m i : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top (hfin i)).symm
  have hpol (x : F.X.carrier) (hx : meromorphicOrderAt (Q x) (chartAt ℂ x x) < 0) :
      x ∈ range b := by
    have hxP : x ∈ F.P := by
      by_contra h
      exact (not_lt_of_ge (hAna x h).meromorphicOrderAt_nonneg) hx
    exact ⟨⟨x, hxP⟩, rfl⟩
  refine ⟨Q, hQ', hpull, ?_⟩
  have hfour := four_le_number_of_simple_pole_caps hG b m hQ'.1 (fun x => (hBoth x).1)
    hfin (fun x => (hBoth x).2) hpol hm
  refine hfour.trans (Finset.card_le_card_of_injOn b ?_ fun i _ j _ h => Subtype.ext h)
  intro i hi
  refine Finset.mem_filter.mpr ⟨i.2, ?_⟩
  rw [hm i, (Finset.mem_filter.mp hi).2]

end Thurston
