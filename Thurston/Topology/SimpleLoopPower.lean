module

public import Thurston.Topology.PrimitiveCurve
public import Thurston.Topology.AnnularProjection

@[expose] public section

/-! # An essential nonperipheral simple loop is primitive -/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston

/-- The degree-`m` power map of the parameter circle. -/
def circlePower (m : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ m, continuous_id.zpow m⟩

theorem circlePower_exp (m : ℤ) (t : ℝ) :
    circlePower m (Circle.exp (2 * Real.pi * t)) = Circle.exp (2 * Real.pi * (t * m)) := by
  change Circle.exp (2 * Real.pi * t) ^ m = _
  rw [← Circle.exp_intCast_mul]
  congr 1
  ring

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  {A : Set X} {π : ℂ → X}

/-- If an essential nonperipheral simple loop is homotopic to a power of another loop, the
power is one up to orientation. The other loop then represents its class up to reversal. -/
theorem homotopic_core_of_simple_of_homotopic_power (hA : A.Finite) (hπ : IsHoloDiscCover A π)
    (α β : C(Circle, (Aᶜ : Set X))) (hαs : Function.Injective α) (hαe : IsEssentialLoop α)
    (hαp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ : C(Circle, (Aᶜ : Set X)), γ.Homotopic α ∧
      ∀ t, (γ t : X) ∈ U) {m : ℤ} (hαβ : α.Homotopic (β.comp (circlePower m))) :
    (m = 1 ∨ m = -1) ∧ (α.Homotopic β ∨ α.Homotopic (reverseLoop β)) := by
  have hm : m ≠ 0 := by
    rintro rfl
    apply hαe (β 1)
    convert hαβ using 1
    apply ContinuousMap.ext
    intro t
    simp [circlePower]
  have hβe : IsEssentialLoop β := by
    intro y hy
    apply hαe y
    exact hαβ.trans (hy.comp (ContinuousMap.Homotopic.refl (circlePower m)))
  have hβp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ : C(Circle, (Aᶜ : Set X)), γ.Homotopic β ∧
      ∀ t, (γ t : X) ∈ U := by
    rintro ⟨a, ha, h⟩
    apply hαp
    refine ⟨a, ha, fun U hU => ?_⟩
    obtain ⟨γ, hγ, hγU⟩ := h U hU
    exact ⟨γ.comp (circlePower m),
      (hγ.comp (ContinuousMap.Homotopic.refl (circlePower m))).trans hαβ.symm,
      fun t => hγU (circlePower m t)⟩
  obtain ⟨w, hw, hwπ⟩ := hπ.surj (β 1) (β 1).2
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk1, hkM⟩ :=
    hπ.exists_dilation_normal_form hA β hβe hβp ⟨w, mem_ball_zero_iff.2 hw⟩ hwπ
  have hGd := isDiskAutPlus_mapsTo_disk G hG
  let g : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) :=
    ⟨fun z => ⟨dilDeck ζ x k m z,
      mem_ball_zero_iff.2 (norm_dilDeck_lt hζ hk m (mem_ball_zero_iff.1 z.2))⟩,
      ((continuousOn_dilDeck hζ (x := x) hk m).comp_continuous continuous_subtype_val
        fun z => z.2).subtype_mk _⟩
  have hgπ (z : ball (0 : ℂ) 1) : π (g z) = π z :=
    pi_dilDeck hGd hGπ hζ hk hkM m (mem_ball_zero_iff.1 z.2)
  let Γm : C(ℝ, ball (0 : ℂ) 1) := Γ.comp ⟨fun t => t * (m : ℝ), continuous_id.mul_const _⟩
  have hΓm (t : ℝ) : π (Γm t) = (β.comp (circlePower m)) (Circle.exp (2 * Real.pi * t)) := by
    change π (Γ (t * (m : ℝ))) = β (circlePower m (Circle.exp (2 * Real.pi * t)))
    rw [hΓ, circlePower_exp]
  have hΓmg (t : ℝ) : Γm (t + 1) = g (Γm t) := by
    apply Subtype.ext
    change (Γ ((t + 1) * (m : ℝ)) : ℂ) = dilDeck ζ x k m (Γ (t * (m : ℝ)))
    rw [show (t + 1) * (m : ℝ) = t * (m : ℝ) + m by ring, dilDeck,
      ← cayleyAt_shift_int hGΓ hk hkM, cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γ _).2)]
  obtain ⟨Λ, hΛ, hΛg⟩ := hπ.exists_periodic_lift_of_homotopic_continuousDeck _ _
    hαβ.symm Γm hΓm g hgπ hΓmg
  let F : ℝ → ℂ := fun t => cayleyAt ζ (Λ t) - x
  have hΛd (t : ℝ) : ‖(Λ t : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Λ t).2
  have hFim (t : ℝ) : 0 < (F t).im := cayleyAt_sub_im_pos hζ (hΛd t) x
  have hFc : Continuous F := (continuous_cayleyAt_disc hζ Λ).sub continuous_const
  let ℓ := |Real.log k|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hmσ : σ * m ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> decide) hm
  have hkσm : (k : ℂ) ^ m = (Real.exp (((σ * m : ℤ) : ℝ) * ℓ) : ℂ) := by
    rw [hkσ, ← exp_int_mul, ofReal_exp]
    congr 1
    push_cast
    dsimp [ℓ]
    ring
  have hFper (t : ℝ) : F (t + 1) = (Real.exp (((σ * m : ℤ) : ℝ) * ℓ) : ℂ) * F t := by
    rw [← hkσm]
    change cayleyAt ζ (Λ (t + 1)) - x = (k : ℂ) ^ m * F t
    rw [hΛg]
    exact cayleyAt_cayleyInv hζ (dilDeck_im_pos hζ hk m (hΛd t))
  have hproj (t : ℝ) : annProj π ζ x ℓ (hqMap ℓ (F t)) =
      (α (Circle.exp (2 * Real.pi * t)) : X) := by
    rw [annProj_hqMap hGd hGπ hζ hk hk1 hkM (hFim t)]
    change π (cayleyInv ζ x (cayleyAt ζ (Λ t) - x)) = _
    rw [cayleyInv_cayleyAt hζ (hΛd t), hΛ]
  have hαs' : Function.Injective ((⟨Subtype.val, continuous_subtype_val⟩ :
      C((Aᶜ : Set X), X)).comp α) := Subtype.val_injective.comp hαs
  have hprim := winding_exponent_eq_one_or_neg_one_of_simple _ hαs' hℓ hmσ hFc hFim hFper
    (annProj π ζ x ℓ) hproj
  have hm' : m = 1 ∨ m = -1 := by
    rcases hσ with rfl | rfl <;> rcases hprim with h | h <;> omega
  refine ⟨hm', ?_⟩
  rcases hm' with rfl | rfl
  · left
    convert hαβ using 1
    ext t
    simp [circlePower]
  · right
    convert hαβ using 1
    ext t
    simp [circlePower, reverseLoop]

end MS.IsHoloDiscCover
end Thurston
