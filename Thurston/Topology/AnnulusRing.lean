module

public import Thurston.Topology.AnnulusSides
public import Thurston.Topology.AnnulusWinding

@[expose] public section

/-! # The image of a sub-annulus is the ring region between its boundary curves (band route A, P2)

Let `f` be continuous and injective on `a < |z| < b`, and `a < p < q < b`. Suppose the circle images
`C_p = f(|z| = p)` and `C_q = f(|z| = q)` are Jordan curves enclosing a common point.

**Theorem** (`annulus_image_eq_ringRegion`). `f(p < |z| < q)` is the ring region between `C_p` and
`C_q`, in one of the two orientations.

**Proof.** By `annulus_halves_opposite_sides` at `p` and at `q`, the image lies outside the inner
curve and inside the outer one. Conversely, the image `V` is open (invariance of domain). It is also
relatively closed in the ring region: `closure V ⊆ f(p ≤ |z| ≤ q)`, a compact set, which meets the
ring region only in `V`. The ring region is connected, so it equals `V`
(`eq_of_subset_of_isOpen_of_closure`).
-/

open Set Metric Topology TauCeti

noncomputable section

namespace Thurston

/-- A nonempty open subset of a connected set `R`, relatively closed in `R`, is `R`. -/
theorem eq_of_subset_of_isOpen_of_closure {R V : Set ℂ} (hR : IsPreconnected R) (hVR : V ⊆ R)
    (hVo : IsOpen V) (hVcl : closure V ∩ R ⊆ V) (hVne : V.Nonempty) : V = R := by
  refine Subset.antisymm hVR ?_
  have hcover : R ⊆ V ∪ (closure V)ᶜ := fun x hx => by
    by_cases h : x ∈ closure V
    · exact Or.inl (hVcl ⟨h, hx⟩)
    · exact Or.inr h
  have hdisj : Disjoint V (closure V)ᶜ := disjoint_compl_right.mono_left subset_closure
  obtain ⟨v, hv⟩ := hVne
  exact hR.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl hdisj hcover
    ⟨v, hVR hv, hv⟩

/-- **The image of a sub-annulus is the ring region between its boundary curves.** -/
theorem annulus_image_eq_ringRegion {f : ℂ → ℂ} {a p q b : ℝ} (ha : 0 < a) (hap : a < p)
    (hpq : p < q) (hqb : q < b) (hf : ContinuousOn f (LiZhongQC.annulus a b))
    (hinj : InjOn f (LiZhongQC.annulus a b)) (hp : IsJordanCurve (f '' sphere 0 p))
    (hq : IsJordanCurve (f '' sphere 0 q)) {c : ℂ} (hcp : c ∈ filledHull (f '' sphere 0 p))
    (hcq : c ∈ filledHull (f '' sphere 0 q)) :
    (f '' sphere 0 p ⊆ filledHull (f '' sphere 0 q) \ f '' sphere 0 q ∧
      f '' LiZhongQC.annulus p q = ringRegion (f '' sphere 0 q) (f '' sphere 0 p)) ∨
    (f '' sphere 0 q ⊆ filledHull (f '' sphere 0 p) \ f '' sphere 0 p ∧
      f '' LiZhongQC.annulus p q = ringRegion (f '' sphere 0 p) (f '' sphere 0 q)) := by
  set Cp := f '' sphere 0 p
  set Cq := f '' sphere 0 q
  have hp0 : 0 < p := ha.trans hap
  have hq0 : 0 < q := hp0.trans hpq
  have hab : LiZhongQC.annulus p q ⊆ LiZhongQC.annulus a b :=
    fun z hz => ⟨hap.trans hz.1, hz.2.trans hqb⟩
  -- halves at `p` and at `q`
  have Hp := annulus_halves_opposite_sides ha hap (hpq.trans hqb) hf hinj hp
  have Hq := annulus_halves_opposite_sides ha (hap.trans hpq) hqb hf hinj hq
  have hCq_pb : Cq ⊆ f '' LiZhongQC.annulus p b := image_mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hpq, hz ▸ hqb⟩
  have hCp_aq : Cp ⊆ f '' LiZhongQC.annulus a q := image_mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hap, hz ▸ hpq⟩
  have hV_pb : f '' LiZhongQC.annulus p q ⊆ f '' LiZhongQC.annulus p b :=
    image_mono fun z hz => ⟨hz.1, hz.2.trans hqb⟩
  have hV_aq : f '' LiZhongQC.annulus p q ⊆ f '' LiZhongQC.annulus a q :=
    image_mono fun z hz => ⟨hap.trans hz.1, hz.2⟩
  -- impossible configurations
  have hnotboth : ∀ {C D : Set ℂ}, IsJordanCurve C → IsJordanCurve D →
      D ⊆ filledHull C \ C → C ⊆ filledHull D \ D → False := fun {C D} hC hD h1 h2 => by
    have := filledHull_subset_inside hC hD h1
    obtain ⟨y, hy⟩ := hC.nonempty
    exact (this (h2 hy).1).2 hy
  have hnotout : Cq ⊆ (filledHull Cp)ᶜ → Cp ⊆ (filledHull Cq)ᶜ → False := fun h1 h2 => by
    have hdisj : Disjoint Cp Cq := disjoint_left.2 fun y hy hy' => h1 hy' (subset_filledHull hy)
    rcases jordan_nested_of_disjoint hp hq hdisj hcp hcq with h | h
    · obtain ⟨y, hy⟩ := hq.nonempty; exact h1 hy (h hy).1
    · obtain ⟨y, hy⟩ := hp.nonempty; exact h2 hy (h hy).1
  -- the image is all of the ring region once it is contained in it
  have hfin : ∀ {C₁ C₂ : Set ℂ}, IsJordanCurve C₁ → IsJordanCurve C₂ →
      C₂ ⊆ filledHull C₁ \ C₁ → (C₁ = Cq ∧ C₂ = Cp ∨ C₁ = Cp ∧ C₂ = Cq) →
      f '' LiZhongQC.annulus p q ⊆ ringRegion C₁ C₂ →
      f '' LiZhongQC.annulus p q = ringRegion C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ hin hC hsubR
    have hVo : IsOpen (f '' LiZhongQC.annulus p q) :=
      (LiZhongQC.isOpen_annulus p q).image_of_continuousOn_of_injOn (M := ℂ) (E := ℂ) (F := ℂ)
        (hf.mono hab) (hinj.mono hab) rfl
    have hVne : (f '' LiZhongQC.annulus p q).Nonempty :=
      ⟨_, ((p + q) / 2 : ℂ), by
        show p < ‖((p + q) / 2 : ℂ)‖ ∧ ‖((p + q) / 2 : ℂ)‖ < q
        have : ‖((p + q) / 2 : ℂ)‖ = (p + q) / 2 := by
          rw [show ((p + q) / 2 : ℂ) = (((p + q) / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [this]; constructor <;> linarith, rfl⟩
    refine eq_of_subset_of_isOpen_of_closure
      (isConnected_ringRegion h₁ h₂ hin (hVne.mono hsubR)).isPreconnected hsubR hVo ?_ hVne
    -- closure of the image lies in the image of the closed annulus
    set K := {z : ℂ | p ≤ ‖z‖ ∧ ‖z‖ ≤ q}
    have hKc : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) q).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
      rw [mem_closedBall, dist_zero_right]; exact hz.2
    have hKab : K ⊆ LiZhongQC.annulus a b := fun z hz =>
      ⟨hap.trans_le hz.1, hz.2.trans_lt hqb⟩
    have hfK : IsClosed (f '' K) := (hKc.image_of_continuousOn (hf.mono hKab)).isClosed
    have hclK : closure (f '' LiZhongQC.annulus p q) ⊆ f '' K :=
      closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hfK
    rintro y ⟨hy, hyR⟩
    obtain ⟨z, hzK, rfl⟩ := hclK hy
    have hRp : f z ∉ Cp := by
      intro h
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyR.2 (subset_filledHull h)
      · exact hyR.1.2 h
    have hRq : f z ∉ Cq := by
      intro h
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyR.1.2 h
      · exact hyR.2 (subset_filledHull h)
    rcases hzK.1.lt_or_eq with h1 | h1
    · rcases hzK.2.lt_or_eq with h2 | h2
      · exact ⟨z, ⟨h1, h2⟩, rfl⟩
      · exact absurd ⟨z, by rw [mem_sphere_zero_iff_norm]; exact h2, rfl⟩ hRq
    · exact absurd ⟨z, by rw [mem_sphere_zero_iff_norm]; exact h1.symm, rfl⟩ hRp
  rcases Hp with ⟨Hp1, Hp2⟩ | ⟨Hp1, Hp2⟩ <;> rcases Hq with ⟨Hq1, Hq2⟩ | ⟨Hq1, Hq2⟩
  · -- `Cp` inside `Cq`
    have hin : Cp ⊆ filledHull Cq \ Cq := hCp_aq.trans Hq1
    refine Or.inl ⟨hin, hfin hq hp hin (Or.inl ⟨rfl, rfl⟩) fun y hy => ?_⟩
    exact ⟨Hq1 (hV_aq hy), fun h => Hp2 (hV_pb hy) h⟩
  · exact (hnotout (hCq_pb.trans Hp2) (hCp_aq.trans Hq1)).elim
  · exact (hnotboth hp hq (hCq_pb.trans Hp2) (hCp_aq.trans Hq1)).elim
  · -- `Cq` inside `Cp`
    have hin : Cq ⊆ filledHull Cp \ Cp := hCq_pb.trans Hp2
    refine Or.inr ⟨hin, hfin hp hq hin (Or.inr ⟨rfl, rfl⟩) fun y hy => ?_⟩
    exact ⟨Hp2 (hV_pb hy), fun h => Hq1 (hV_aq hy) h⟩

end Thurston
