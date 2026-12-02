module

public import Thurston.Levy.CommonCapRadii

@[expose] public section

/-! # Compatible cut radii at every level of a finite cap tower -/

open Set Filter Metric Topology
noncomputable section
namespace Thurston

/-- One small base cut and a strictly larger buffered core give the
same exact preimage relations throughout the cap tower. The cut
circles also have their limiting differential winding numbers. -/
theorem exists_tower_cap_cut_and_buffer_radii
    {n : ℕ} {I : Fin (n + 1) → Type*} [∀ j, Finite (I j)]
    (κ : ∀ j : Fin n, I j.succ → I j.castSucc) (d : ∀ j : Fin n, I j.succ → ℕ)
    (hd : ∀ j i, 0 < d j i)
    (q : ∀ j, I j → ℂ → ℂ) (m : ∀ j, I j → ℤ)
    (hq : ∀ j i, MeromorphicAt (q j i) 0)
    (hm : ∀ j i, meromorphicOrderAt (q j i) 0 = (m j i : WithTop ℤ))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ r ∈ Ioo 0 ε, ∃ (ρ t : ∀ j, I j → ℝ)
      (α : ∀ j, I j → C(Circle, {z : ℂ // z ≠ 0})),
      (∀ i, ρ 0 i = r ∧ t 0 i = r / 2) ∧
      (∀ j i, 0 < t j i ∧ t j i < ρ j i ∧ ρ j i < 1) ∧
      (∀ (j : Fin n) i, ρ j.succ i ^ d j i = ρ j.castSucc (κ j i) ∧
        t j.succ i ^ d j i = t j.castSucc (κ j i)) ∧
      (∀ j i, nonzeroLoopDegree (α j i) = m j i + 2) ∧
      ∀ j i (z : Circle), (α j i z : ℂ) = q j i ((ρ j i : ℂ) * (z : ℂ)) *
        (Complex.I * ((ρ j i : ℂ) * (z : ℂ))) ^ 2 := by
  classical
  let e : ∀ j, I j → ℕ :=
    Fin.induction (fun _ => 1) (fun j v i => d j i * v (κ j i))
  have e₀ (i : I 0) : e 0 i = 1 := by simp [e]
  have eStep (j : Fin n) (i : I j.succ) : e j.succ i = d j i * e j.castSucc (κ j i) := by
    simp [e]
  have he : ∀ j i, 0 < e j i := by
    apply Fin.induction
    · intro i
      rw [e₀]
      exact Nat.one_pos
    · intro j h i
      rw [eStep]
      exact Nat.mul_pos (hd j i) (h (κ j i))
  let J := (j : Fin (n + 1)) × I j
  obtain ⟨r, hr, v, α, hv, hα⟩ :=
    exists_common_cap_radii_and_turnings (fun i : J => q i.1 i.2) (fun i => m i.1 i.2)
      (fun i => hq i.1 i.2) (fun i => hm i.1 i.2) (fun i => e i.1 i.2)
      (fun i => he i.1 i.2) hε
  let ρ (j) (i : I j) := v ⟨j, i⟩
  let t (j) (i : I j) := ConfAnnulus.rootRadius (r / 2) (e j i)
  have htpos (j) (i : I j) : 0 < t j i :=
    ConfAnnulus.rootRadius_pos _ (half_pos hr.1) _
  have htPow (j) (i : I j) : t j i ^ e j i = r / 2 :=
    ConfAnnulus.rootRadius_pow _ (half_pos hr.1) (he j i)
  have hρpos (j) (i : I j) : 0 < ρ j i := (hv ⟨j, i⟩).1
  have hρpow (j) (i : I j) : ρ j i ^ e j i = r := (hv ⟨j, i⟩).2.1
  have hUniq {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
      (h : a ^ k = b ^ k) : a = b :=
    le_antisymm (le_of_pow_le_pow_left₀ hk.ne' hb h.le)
      (le_of_pow_le_pow_left₀ hk.ne' ha h.ge)
  refine ⟨r, hr, ρ, t, fun j i => α ⟨j, i⟩, ?_, ?_, ?_, fun j i => (hv ⟨j, i⟩).2.2,
    fun j i z => hα ⟨j, i⟩ z⟩
  · intro i
    have h := hρpow 0 i
    have h' := htPow 0 i
    simpa only [e₀, pow_one] using And.intro h h'
  · intro j i
    refine ⟨htpos j i, lt_of_pow_lt_pow_left₀ (e j i) (hρpos j i).le ?_,
      lt_of_pow_lt_pow_left₀ (e j i) zero_le_one ?_⟩
    · rw [htPow, hρpow]
      exact half_lt_self hr.1
    · simpa only [hρpow, one_pow] using hr.2.trans_le hε₁
  · intro j i
    have hp (w : ∀ j, I j → ℝ) (hpos : ∀ j i, 0 < w j i) (c : ℝ)
        (hpow : ∀ j i, w j i ^ e j i = c) :
        w j.succ i ^ d j i = w j.castSucc (κ j i) := by
      apply hUniq (pow_nonneg (hpos _ _).le _) (hpos _ _).le (he _ _)
      rw [← pow_mul, ← eStep j i, hpow, hpow]
    exact ⟨hp ρ hρpos r hρpow, hp t htpos (r / 2) htPow⟩

end Thurston

