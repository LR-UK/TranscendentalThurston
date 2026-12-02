module

public import Thurston.Analysis.SmoothTransverseApproximation
public import Thurston.Topology.SubdivisionPaste
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

/-! # Smooth approximation of locally absolutely continuous paths -/

open Set Filter Function Metric Topology
open scoped ContDiff Interval unitInterval

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A compact path that is locally absolutely continuous in charts
has finitely many chart pieces with images in convex coordinate balls. -/
theorem exists_locallyAC_subdivision_in_chart_balls
    {Γ : ℝ → X} (hΓ : Continuous Γ) {a b : ℝ} (hab : a < b)
    (hLocal : ∀ s : ℝ, ∃ (x : X) (u v : ℝ), u < s ∧ s < v ∧
      MapsTo Γ (Icc u v) (chartAt ℂ x).source ∧
      AbsolutelyContinuousOnInterval (chartAt ℂ x ∘ Γ) u v) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (x : Fin n → X) (z : Fin n → ℂ)
      (r : Fin n → ℝ),
      τ 0 = a ∧ τ (Fin.last n) = b ∧ StrictMono τ ∧
      ∀ i : Fin n, let J := Icc (τ i.castSucc) (τ i.succ)
        ball (z i) (r i) ⊆ (chartAt ℂ (x i)).target ∧
        MapsTo Γ J (chartAt ℂ (x i)).source ∧
        MapsTo (chartAt ℂ (x i) ∘ Γ) J (ball (z i) (r i)) ∧
        AbsolutelyContinuousOnInterval (chartAt ℂ (x i) ∘ Γ) (τ i.castSucc) (τ i.succ) := by
  choose x u v hu hv hS hAC using hLocal
  have hz (s : ℝ) : chartAt ℂ (x s) (Γ s) ∈ (chartAt ℂ (x s)).target :=
    (chartAt ℂ (x s)).map_source (hS s ⟨(hu s).le, (hv s).le⟩)
  choose r hr hBall using fun s => Metric.isOpen_iff.1 (chartAt ℂ (x s)).open_target _ (hz s)
  let U (s : ℝ) : Set ℝ := Ioo (u s) (v s) ∩
    Γ ⁻¹' ((chartAt ℂ (x s)).source ∩ chartAt ℂ (x s) ⁻¹' ball (chartAt ℂ (x s) (Γ s)) (r s))
  have hU (s : ℝ) : IsOpen (U s) :=
    isOpen_Ioo.inter (((chartAt ℂ (x s)).isOpen_inter_preimage isOpen_ball).preimage hΓ)
  have hCover : Icc a b ⊆ ⋃ s : ℝ, U s := by
    intro s _
    exact mem_iUnion.2 ⟨s, ⟨hu s, hv s⟩, hS s ⟨(hu s).le, (hv s).le⟩, mem_ball_self (hr s)⟩
  obtain ⟨n, τ, j, h₀, h₁, hτ, hJ⟩ :=
    exists_interval_subdivision_subordinate U hU hab hCover
  refine ⟨n, τ, x ∘ j, (fun s => chartAt ℂ (x s) (Γ s)) ∘ j, r ∘ j, h₀, h₁, hτ, ?_⟩
  intro i
  refine ⟨hBall (j i), fun s hs => (hJ i hs).2.1, fun s hs => (hJ i hs).2.2, ?_⟩
  apply (hAC (j i)).mono
  rw [uIcc_of_le (hτ (Fin.castSucc_lt_succ (i := i))).le,
    uIcc_of_le ((hu (j i)).le.trans (hv (j i)).le)]
  intro s hs
  exact ⟨(hJ i hs).1.1.le, (hJ i hs).1.2.le⟩

/-- Smooth the finitely many chart pieces with fixed endpoints and
paste the coordinate interpolations to a homotopy of the whole path. -/
theorem exists_smooth_surface_path_approximation
    {Γ : ℝ → X} (hΓ : Continuous Γ) {a b : ℝ} (hab : a < b)
    {q : X → ℂ → ℂ} (hq : ∀ x, ContinuousOn (q x) (chartAt ℂ x).target)
    {ε : ℝ} (hε : 0 < ε)
    (hLocal : ∀ s : ℝ, ∃ (x : X) (u v : ℝ), u < s ∧ s < v ∧
      MapsTo Γ (Icc u v) (chartAt ℂ x).source ∧
      AbsolutelyContinuousOnInterval (chartAt ℂ x ∘ Γ) u v) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (x : Fin n → X) (Q : Fin n → ℝ → ℂ)
      (H : ℝ × ℝ → X),
      τ 0 = a ∧ τ (Fin.last n) = b ∧ StrictMono τ ∧
      ContinuousOn H (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, H (0, s) = Γ s) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (t, a) = Γ a ∧ H (t, b) = Γ b) ∧
      ∀ i : Fin n, let J := Icc (τ i.castSucc) (τ i.succ)
        ContDiff ℝ 1 (Q i) ∧
        MapsTo Γ J (chartAt ℂ (x i)).source ∧
        MapsTo (Q i) J (chartAt ℂ (x i)).target ∧
        EqOn (fun s => H (1, s)) ((chartAt ℂ (x i)).symm ∘ Q i) J ∧
        AbsolutelyContinuousOnInterval (chartAt ℂ (x i) ∘ Γ) (τ i.castSucc) (τ i.succ) ∧
        (∫ s in τ i.castSucc..τ i.succ, transverseSpeed (q (x i) (Q i s)) (deriv (Q i) s)) ≤
          (∫ s in τ i.castSucc..τ i.succ,
            transverseSpeed (q (x i) (chartAt ℂ (x i) (Γ s))) (deriv (chartAt ℂ (x i) ∘ Γ) s)) +
          ε / n := by
  obtain ⟨n, τ, x, z, r, h₀, h₁, hτ, hJ⟩ := exists_locallyAC_subdivision_in_chart_balls hΓ hab hLocal
  have hn : 0 < n := by
    by_contra! h
    have hn₀ : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    have h := h₀.symm.trans h₁
    exact hab.ne h
  have heps : 0 < ε / n := div_pos hε (Nat.cast_pos.2 hn)
  choose Q hQ hL hR hT hI using fun i : Fin n =>
    exists_smooth_transverse_approximation_in_chart isOpen_ball
      ((hq (x i)).mono (hJ i).1) (hτ (Fin.castSucc_lt_succ (i := i))) heps
      (hJ i).2.2.2 (hJ i).2.2.1
  let V := Icc (0 : ℝ) 1
  let J (i : Fin n) := Icc (τ i.castSucc) (τ i.succ)
  let P (i : Fin n) := chartAt ℂ (x i) ∘ Γ
  let G (i : Fin n) (ts : ℝ × ℝ) : ℂ :=
    (1 - ts.1) • P i ts.2 + ts.1 • Q i ts.2
  let Hpiece (i : Fin n) := (chartAt ℂ (x i)).symm ∘ G i
  have hG (i : Fin n) : MapsTo (G i) (V ×ˢ J i) (chartAt ℂ (x i)).target := by
    intro ts hts
    exact (hJ i).1 ((convex_ball (z i) (r i)) ((hJ i).2.2.1 hts.2) (hT i hts.2)
      (sub_nonneg.2 hts.1.2) hts.1.1 (sub_add_cancel _ _))
  have hC (i : Fin n) : ContinuousOn (Hpiece i) (V ×ˢ J i) := by
    apply (chartAt ℂ (x i)).continuousOn_symm.comp _ (hG i)
    have hP : ContinuousOn (P i ∘ Prod.snd) (V ×ˢ J i) := ((chartAt ℂ (x i)).continuousOn.comp hΓ.continuousOn (hJ i).2.1).comp
      continuous_snd.continuousOn (fun _ ht => ht.2)
    exact ((continuous_const.sub continuous_fst).continuousOn.smul hP).add
      ((continuous_fst.smul ((hQ i).continuous.comp continuous_snd)).continuousOn)
  have hFix (i : Fin n) {t s : ℝ} (hs : s ∈ J i)
      (he : s = τ i.castSucc ∨ s = τ i.succ) : Hpiece i (t, s) = Γ s := by
    have hQp : Q i s = P i s := he.elim (fun e => e ▸ hL i) (fun e => e ▸ hR i)
    change (chartAt ℂ (x i)).symm ((1 - t) • P i s + t • Q i s) = Γ s
    rw [hQp, ← add_smul, sub_add_cancel, one_smul]
    exact (chartAt ℂ (x i)).left_inv ((hJ i).2.1 hs)
  have hMatch (i j : Fin n) (t s : ℝ) (_ : t ∈ V) (hi : s ∈ J i) (hj : s ∈ J j) :
      Hpiece i (t, s) = Hpiece j (t, s) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨hei, hej⟩ := subdivision_eq_endpoint_of_mem_two hτ hij hi hj
      exact (hFix i hi (Or.inr hei)).trans (hFix j hj (Or.inl hej)).symm
    · rfl
    · obtain ⟨hej, hei⟩ := subdivision_eq_endpoint_of_mem_two hτ hji hj hi
      exact (hFix i hi (Or.inl hei)).trans (hFix j hj (Or.inr hej)).symm
  obtain ⟨H, hH, hE⟩ := exists_continuousOn_subdivision_paste hn τ hτ V Hpiece hC hMatch (Γ a)
  have ha' : a = τ 0 := h₀.symm
  have hb' : b = τ (Fin.last n) := h₁.symm
  have hEnds (t : ℝ) (ht : t ∈ V) (s : ℝ) (hs : s = a ∨ s = b) : H (t, s) = Γ s := by
    have hsJ : s ∈ Icc (τ 0) (τ (Fin.last n)) := by
      rw [h₀, h₁]
      exact hs.elim (fun h => h.symm ▸ ⟨le_rfl, hab.le⟩) (fun h => h.symm ▸ ⟨hab.le, le_rfl⟩)
    obtain ⟨i, hi⟩ := exists_mem_subdivision_interval hn τ hτ.monotone hsJ
    have hEndpoint : s = τ i.castSucc ∨ s = τ i.succ := by
      rcases hs with h | h
      · exact Or.inl (le_antisymm (h.trans ha' ▸ hτ.monotone (Fin.zero_le i.castSucc)) hi.1)
      · exact Or.inr (le_antisymm hi.2 (h.trans hb' ▸ hτ.monotone (Fin.le_last i.succ)))
    exact (hE i ⟨ht, hi⟩).trans (hFix i hi hEndpoint)
  refine ⟨n, τ, x, Q, H, h₀, h₁, hτ, by rwa [h₀, h₁] at hH, ?_,
    fun t ht => ⟨hEnds t ht a (Or.inl rfl), hEnds t ht b (Or.inr rfl)⟩, ?_⟩
  · intro s hs
    have hs' : s ∈ Icc (τ 0) (τ (Fin.last n)) := by rwa [h₀, h₁]
    obtain ⟨i, hi⟩ := exists_mem_subdivision_interval hn τ hτ.monotone hs'
    rw [hE i ⟨⟨le_rfl, zero_le_one⟩, hi⟩]
    change (chartAt ℂ (x i)).symm ((1 - 0 : ℝ) • P i s + (0 : ℝ) • Q i s) = Γ s
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact (chartAt ℂ (x i)).left_inv ((hJ i).2.1 hi)
  · intro i
    refine ⟨hQ i, (hJ i).2.1, (hT i).mono_right (hJ i).1, fun s hs => ?_, (hJ i).2.2.2, hI i⟩
    change H (1, s) = _
    rw [hE i (show ((1 : ℝ), s) ∈ V ×ˢ J i from ⟨⟨zero_le_one, le_rfl⟩, hs⟩)]
    change (chartAt ℂ (x i)).symm ((1 - 1 : ℝ) • P i s + (1 : ℝ) • Q i s) =
      (chartAt ℂ (x i)).symm (Q i s)
    rw [sub_self, zero_smul, one_smul, zero_add]
end Thurston