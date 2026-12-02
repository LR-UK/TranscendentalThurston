module

public import Thurston.Topology.StripLift
public import Thurston.Modulus.HalfPlaneQuotient

@[expose] public section

/-! # The projection of the round annular cover to the surface (band route A, P3)

For a dilation deck element `N ∘ G = kN` (`ℓ = |log k|`), let `q = π ∘ N⁻¹` on `ℍ`. It is invariant
under `z ↦ e^ℓ z`, so `annProj w = q(branch ℓ 0 w)` defines the projection of the round annulus
`dilAnnulus ℓ = ℍ / ⟨k⟩` to `X`.

* `q_exp_mul`: `q(e^ℓ z) = q z`.
* `annProj_hqMap`: `annProj (hqMap v) = q v`.
* `annProj_mdifferentiableAt`: `annProj` is holomorphic on the round annulus.
-/

open Set Metric Complex Topology Filter
open scoped Manifold

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- The projection of the round annular cover. -/
def annProj (π : ℂ → X) (ζ : ℂ) (x ℓ : ℝ) (w : ℂ) : X := π (cayleyInv ζ x (branch ℓ 0 w))

/-- `π ∘ N⁻¹` is invariant under `z ↦ e^ℓ z`. -/
theorem q_exp_mul {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {z : ℂ} (hz : z ∈ upperHalf') :
    π (cayleyInv ζ x (exp ((|Real.log k| : ℝ) : ℂ) * z)) = π (cayleyInv ζ x z) := by
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hw := norm_cayleyInv_lt (x := x) hζ hz
  have h := pi_dilDeck hGd hGπ hζ hk hkM σ hw
  rw [dilDeck, cayleyAt_cayleyInv hζ hz] at h
  rw [← h]
  congr 2
  rw [hkσ, ← exp_int_mul]
  congr 1
  rcases hσ with rfl | rfl <;> push_cast <;> ring

/-- `annProj` on `hqMap`-images. -/
theorem annProj_hqMap {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {v : ℂ} (hv : 0 < v.im) :
    annProj π ζ x |Real.log k| (hqMap |Real.log k| v) = π (cayleyInv ζ x v) := by
  have hℓ : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  have hm := hqMap_mem hℓ (show v ∈ upperHalf' from hv)
  obtain ⟨j, hj⟩ := hqMap_eq_iff hℓ (ne_zero_of_mem_upperHalf' (branch_mem hℓ 0 hm))
    (ne_zero_of_mem_upperHalf' hv) (hqMap_branch hℓ 0 hm)
  show π (cayleyInv ζ x (branch _ 0 _)) = _
  rw [hj]
  exact dilation_zpow_invariant (q := fun z => π (cayleyInv ζ x z))
    (fun z hz => q_exp_mul hGd hGπ hζ hk hk1 hkM hz) j hv

/-- **The projection is holomorphic on the round annulus.** -/
theorem annProj_mdifferentiableAt (hπ : IsHoloDiscCover A π) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {w₀ : ℂ} (hw₀ : w₀ ∈ dilAnnulus |Real.log k|) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (annProj π ζ x |Real.log k|) w₀ := by
  set ℓ := |Real.log k|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  have hopen : IsOpen (dilAnnulus ℓ) := LiZhongQC.isOpen_annulus _ _
  have hw0 : ∀ w ∈ dilAnnulus ℓ, w ≠ 0 := fun w hw h => by
    have := hw.1; rw [h, norm_zero] at this; linarith [Real.exp_pos (-(2 * Real.pi ^ 2 / ℓ))]
  -- `q` is holomorphic on `ℍ`
  have hq : ∀ z ∈ upperHalf', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => π (cayleyInv ζ x z)) z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hd : DifferentiableAt ℂ (cayleyInv ζ x) z := by
      have hne : z + x + I ≠ 0 := add_I_ne_zero_of_im_pos (by simpa using hz')
      unfold cayleyInv
      exact ((differentiableAt_const _).mul ((differentiableAt_id.add_const _).sub_const _)).div
        ((differentiableAt_id.add_const _).add_const _) hne
    exact (hπ.mdiff _ (norm_cayleyInv_lt hζ hz')).comp z hd.mdifferentiableAt
  -- independence of the branch
  have hinv : ∀ z ∈ upperHalf', π (cayleyInv ζ x (exp ℓ * z)) = π (cayleyInv ζ x z) :=
    fun z hz => q_exp_mul hGd hGπ hζ hk hk1 hkM hz
  have hindep : ∀ θ θ' : ℝ, ∀ w ∈ dilAnnulus ℓ,
      π (cayleyInv ζ x (branch ℓ θ w)) = π (cayleyInv ζ x (branch ℓ θ' w)) := by
    intro θ θ' w hw
    obtain ⟨j, hj⟩ := hqMap_eq_iff hℓ (ne_zero_of_mem_upperHalf' (branch_mem hℓ θ hw))
      (ne_zero_of_mem_upperHalf' (branch_mem hℓ θ' hw))
      ((hqMap_branch hℓ θ hw).trans (hqMap_branch hℓ θ' hw).symm)
    rw [hj]
    exact dilation_zpow_invariant (q := fun z => π (cayleyInv ζ x z)) hinv j
      (branch_mem hℓ θ' hw)
  set θ := arg w₀
  have hslit : w₀ * exp (-(θ * I)) ∈ slitPlane := by
    have : w₀ * exp (-(θ * I)) = (‖w₀‖ : ℂ) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w₀]
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [this, ofReal_mem_slitPlane]; exact norm_pos_iff.2 (hw0 w₀ hw₀)
  have hd := (hq _ (branch_mem hℓ θ hw₀)).comp w₀
    (branch_differentiableAt θ hslit).mdifferentiableAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hw₀] with w hw
  exact hindep 0 θ w hw

end Thurston.MS.IsHoloDiscCover
