module

public import LiZhongQC.Ch01.S07_GeometricDefinition

@[expose] public section

/-! # Quasiconformality depends only on the values on the domain

`LiZhongQC.IsKQC f D K` refers to `f` only on `D`: through `IsHomeomorphOnto f D (f '' D)` and the
images of quadrilaterals whose closures lie in `D` (their vertices are frontier points of the
domain, hence in `D` or `∞`).

* `IsKQC.congr`.
-/

open Set Function LiZhongQC

noncomputable section

namespace Thurston

/-- **Congruence for `IsKQC`.** -/
theorem IsKQC.congr {f g : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hf : IsKQC f D K) (hfg : EqOn f g D) :
    IsKQC g D K := by
  obtain ⟨hD, hK, ⟨hc, hi, himg, hinv⟩, hQ⟩ := hf
  have himg' : g '' D = f '' D := (image_congr hfg).symm
  have hinvEq : EqOn (invFunOn g D) (invFunOn f D) (f '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := invFunOn_mem (f := g) (s := D) ⟨x, hx, rfl⟩
    have h2 := invFunOn_eq (f := g) (s := D) ⟨x, hx, rfl⟩
    have h3 := invFunOn_mem (f := f) (s := D) ⟨x, hx, rfl⟩
    have h4 := invFunOn_eq (f := f) (s := D) ⟨x, hx, rfl⟩
    rw [hfg hx] at h3 h4 ⊢
    refine hi h1 h3 ?_
    rw [hfg h1, h2, h4]
  refine ⟨hD, hK, ⟨hc.congr fun x hx => (hfg hx).symm, hi.congr hfg, rfl, ?_⟩, fun Q hQD => ?_⟩
  · rw [himg']
    exact hinv.congr fun y hy => hinvEq hy
  · obtain ⟨Q', ⟨hdom, hvert⟩, hmod⟩ := hQ Q hQD
    refine ⟨Q', ⟨?_, fun i => ?_⟩, hmod⟩
    · rw [hdom]
      refine image_congr fun x hx => hfg ?_
      have : (x : ExtPlane) ∈ toExt D := hQD (subset_closure ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, hyx⟩ := this
      rwa [OnePoint.coe_injective hyx] at hy
    · rw [hvert i]
      have hv : Q.vert i ∈ closure (toExt Q.dom) := frontier_subset_closure (Q.isTopQuad.2.1 i)
      induction h : Q.vert i using OnePoint.rec with
      | infty => simp
      | coe z =>
        rw [h] at hv
        obtain ⟨y, hy, hyz⟩ := hQD hv
        rw [OnePoint.coe_injective hyz] at hy
        simp [hfg hy]


/-- **Restriction of a `K`-quasiconformal map to an open subdomain** (Q0013: restricting a
Teichmüller map to a punctured subsurface). -/
theorem IsKQC.restrict_open {f : ℂ → ℂ} {D D' : Set ℂ} {K : ℝ} (hf : IsKQC f D K)
    (hD' : IsOpen D') (hsub : D' ⊆ D) : IsKQC f D' K := by
  obtain ⟨-, hK, ⟨hfc, hinj, -, hinv⟩, hQ⟩ := hf
  have hinj' : InjOn f D' := hinj.mono hsub
  have heq : EqOn (invFunOn f D) (invFunOn f D') (f '' D') := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hinj.leftInvOn_invFunOn (hsub hx), hinj'.leftInvOn_invFunOn hx]
  refine ⟨hD', hK, ⟨hfc.mono hsub, hinj', rfl, ?_⟩, fun Q hQc => ?_⟩
  · exact (hinv.mono (image_mono hsub)).congr fun y hy => (heq hy).symm
  · exact hQ Q (hQc.trans (image_mono hsub))
end Thurston
