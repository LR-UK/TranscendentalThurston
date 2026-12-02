module

public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # Overlapping lifts of the same cylinder image -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]

/-- Over the same downstairs cylinder image, each strip lift has the same image as any
other strip lift that it meets. This uses uniqueness of path lifting and is independent
of the strip-coordinate choices. -/
theorem image_eq_of_overlapping_strip_lifts {q : X → ℂ → ℂ}
    {G : Y → X} {U : Set Y} (hcov : IsCoveringMap (fun v : U => G v))
    (D E : FlatCylChart q) {F H : ℂ → Y}
    (hF : ContinuousOn F (flatStrip D.w)) (hH : ContinuousOn H (flatStrip E.w))
    (hFU : MapsTo F (flatStrip D.w) U) (hHU : MapsTo H (flatStrip E.w) U)
    (hGF : ∀ z ∈ flatStrip D.w, G (F z) = D.F z)
    (hGH : ∀ z ∈ flatStrip E.w, G (H z) = E.F z)
    (hDE : D.F '' flatStrip D.w = E.F '' flatStrip E.w)
    (hinter : (F '' flatStrip D.w ∩ H '' flatStrip E.w).Nonempty) :
    F '' flatStrip D.w = H '' flatStrip E.w := by
  have hsub (B C : FlatCylChart q) (F H : ℂ → Y)
      (hF : ContinuousOn F (flatStrip B.w)) (hH : ContinuousOn H (flatStrip C.w))
      (hFU : MapsTo F (flatStrip B.w) U) (hHU : MapsTo H (flatStrip C.w) U)
      (hGF : ∀ z ∈ flatStrip B.w, G (F z) = B.F z)
      (hGH : ∀ z ∈ flatStrip C.w, G (H z) = C.F z)
      (hBC : B.F '' flatStrip B.w ⊆ C.F '' flatStrip C.w)
      (hinter : (F '' flatStrip B.w ∩ H '' flatStrip C.w).Nonempty) :
      F '' flatStrip B.w ⊆ H '' flatStrip C.w := by
    obtain ⟨p, ⟨a, ha, hap⟩, ⟨c, hc, hcp⟩⟩ := hinter
    rintro _ ⟨b, hb, rfl⟩
    let v : I → ℂ := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
    have hv (t : I) : v t ∈ flatStrip B.w :=
      convex_flatStrip B.w ha hb (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    have hvc : Continuous v := by fun_prop
    have hv₀ : v 0 = a := by simp [v]
    have hv₁ : v 1 = b := by simp [v]
    let γ : C(I, U) := ⟨fun t => ⟨F (v t), hFU (hv t)⟩,
      (hF.comp_continuous hvc hv).subtype_mk _⟩
    let η : C(I, X) := ⟨fun t => B.F (v t),
      continuous_iff_continuousAt.2 fun t => (B.vert _ (hv t)).1.comp hvc.continuousAt⟩
    obtain ⟨w, hw, hCw⟩ := C.exists_strip_lift η
      (fun t => hBC ⟨v t, hv t, rfl⟩)
    have hC0 : C.F c = C.F (w 0) := by
      rw [hCw]
      change C.F c = B.F (v 0)
      rw [hv₀, ← hGH _ hc, ← hGF _ ha, hap, hcp]
    obtain ⟨n, hn⟩ := C.inj c hc (w 0) (hw 0) hC0
    let w' : I → ℂ := fun t => w t + ((-n : ℤ) : ℂ) * C.ℓ
    have hw' (t : I) : w' t ∈ flatStrip C.w := by
      simpa only [w', Complex.ofReal_mul, Complex.ofReal_intCast] using
        flatStrip_add_real (hw t) ((-n : ℤ) * C.ℓ)
    have hCw' (t : I) : C.F (w' t) = η t :=
      (periodic_int_of_strip C.per (-n) _ (hw t)).trans (hCw t)
    have hw'₀ : w' 0 = c := by
      dsimp [w']
      rw [hn, Int.cast_neg]
      ring
    let γ' : C(I, U) := ⟨fun t => ⟨H (w' t), hHU (hw' t)⟩,
      (hH.comp_continuous (by dsimp [w']; fun_prop) hw').subtype_mk _⟩
    have hcomp : (fun u : U => G u) ∘ γ = (fun u : U => G u) ∘ γ' := by
      funext t
      exact (hGF _ (hv t)).trans ((hGH _ (hw' t)).trans (hCw' t)).symm
    have hstart : γ 0 = γ' 0 := by
      apply Subtype.ext
      change F (v 0) = H (w' 0)
      rw [hv₀, hw'₀, hap, hcp]
    have he := hcov.eq_of_comp_eq γ.continuous γ'.continuous hcomp (0 : I) hstart
    have he₁ := congrArg Subtype.val (congrFun he 1)
    change F (v 1) = H (w' 1) at he₁
    exact ⟨w' 1, hw' 1, (by simpa only [hv₁] using he₁.symm)⟩
  exact le_antisymm (hsub D E F H hF hH hFU hHU hGF hGH hDE.le hinter)
    (hsub E D H F hH hF hHU hFU hGH hGF hDE.ge (inter_comm _ _ ▸ hinter))

end Thurston
