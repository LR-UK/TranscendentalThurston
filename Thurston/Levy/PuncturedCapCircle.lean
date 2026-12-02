module

public import Thurston.Levy.FinitePuncturedCover
public import Thurston.PartialMap.ClosedLiftHomotopy

@[expose] public section

/-! # The exact degree of the boundary circle in compatible cap coordinates -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The positively oriented circle of the given radius in a
punctured unit-disc chart. -/
def puncturedCapCircle {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : C(Circle, 𝔻*) := by
  let c (z : Circle) := (r : ℂ) * (z : ℂ)
  have hc (z : Circle) : ‖c z‖ = r := by simp [c, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hm (z : Circle) : c z ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ((hc z).symm ▸ hr₁), ?_⟩
    change c z ≠ 0
    exact norm_pos_iff.1 ((hc z).symm ▸ hr)
  exact ⟨fun z => ⟨c z, hm z⟩, (by dsimp [c]; fun_prop : Continuous c).subtype_mk hm⟩

@[simp]
theorem coe_puncturedCapCircle {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (z : Circle) :
    (puncturedCapCircle hr hr₁ z : ℂ) = (r : ℂ) * (z : ℂ) := by
  unfold puncturedCapCircle
  rfl

theorem norm_puncturedCapCircle {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (z : Circle) :
    ‖(puncturedCapCircle hr hr₁ z : ℂ)‖ = r := by
  simp [Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem puncturedCapCircle_injective {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Injective (puncturedCapCircle hr hr₁) := by
  intro z w he
  have h := congrArg (fun q : 𝔻* => (q : ℂ)) he
  simp only [coe_puncturedCapCircle] at h
  exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)

/-- Taking the power sends the source circle at the root radius
to the target circle with the expected positive circle degree. -/
theorem puncturedDiscPow_puncturedCapCircle {r s : ℝ} {d : ℕ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1) (hd : 0 < d)
    (hPow : s ^ d = r) (z : Circle) :
    puncturedDiscPow hd.ne' (puncturedCapCircle hs hs₁ z) =
      puncturedCapCircle hr hr₁ (circlePower (d : ℤ) z) := by
  apply Subtype.ext
  change (puncturedDiscPow hd.ne' (puncturedCapCircle hs hs₁ z) : ℂ) =
    (puncturedCapCircle hr hr₁ (circlePower (d : ℤ) z) : ℂ)
  rw [coe_puncturedDiscPow_apply, coe_puncturedCapCircle, coe_puncturedCapCircle, mul_pow]
  have h : (s : ℂ) ^ d = (r : ℂ) := by exact_mod_cast hPow
  rw [h]
  congr 1

/-- A cap circle belongs to the core obtained by cutting at its
radius and removing the other disjoint smaller caps. -/
theorem puncturedCapCircle_mem_core
    {X I : Type*} (φ : I → 𝔻* → X) (hi : ∀ i, Injective (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) (i : I) (z : Circle) :
    φ i (puncturedCapCircle (hr i) (hr₁ i) z) ∈ (⋃ j, φ j '' {w : 𝔻* | ‖(w : ℂ)‖ < r j})ᶜ := by
  intro h
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
  by_cases hij : i = j
  · subst j
    have hw' : ‖(w : ℂ)‖ < r i := hw
    rw [hi i he, norm_puncturedCapCircle] at hw'
    exact (lt_irrefl _) hw'
  · exact Set.disjoint_left.1 (hsep hij) (mem_range_self _) ⟨w, he⟩

/-- The cap circles in an actual placed cover form a closed lift
with the specified degree as soon as their local maps have the
power projection from the limiting chart. -/
def ClosedCircleLift.of_cap_power
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : Y → X) (β : C(Circle, X)) (γ : C(Circle, Y))
    (hγ : Injective γ) {d : ℕ} (hd : 0 < d)
    (h : ∀ z, p (γ z) = β (circlePower (d : ℤ) z)) :
    ClosedCircleLift p β := ⟨γ, hγ, d, hd, h⟩

end Thurston
