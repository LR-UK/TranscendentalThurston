module

public import Thurston.Cylinder.CaseERay
public import Thurston.Cylinder.TestingLoop
public import Thurston.Cylinder.ShortLoops

@[expose] public section

/-! # The transverse oscillation input of the short-loop argument on the ray -/

open Set Filter Topology MeasureTheory LiZhongQC Complex
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

/-- The unit testing loops of bounded annulus-coefficient length have transverse oscillation
tending to zero in every downstairs flow box of the vertical differential. -/
theorem testing_loop_box_bounds_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ : ℕ → MarkedStructure S} {M : ℕ → ℕ → MarkedStructure S} {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hc : ∀ n, IsPullbackChain f (M n) k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U : ∀ n, TopologicalSpace.Opens (M n 0).carrier}
    {TU : ∀ n, U₀ ≃ₜ U n}
    (hTU : ∀ n (x : U₀), ((TU n x : U n) : (M n 0).carrier) =
      ((M₀ 0).marking.symm.trans (M n 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : ∀ n, U n → ℂ → ℂ} {kk t : ℕ → ℝ}
    (hq : IsHolQuadDiff q) (hT : ∀ n, IsTeichmullerMap (TU n) q (q' n) (kk n))
    (hK : ∀ n, (1 + kk n) / (1 - kk n) = Real.exp (2 * t n))
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀) (p₀ : U₀)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hρall : ∀ y : (M₀ k).carrier,
      ENNReal.ofReal ε * bgDensity ψ y (chartAt ℂ y y) ≤ ρ y (chartAt ℂ y y))
    {Vc : Set (M₀ k).carrier} (hVco : IsOpen Vc) (hVc : Vc ⊆ compDomain f A M₀ k)
    {e : ∀ n, ℂ → (M n k).carrier} {s : ℕ → ℝ}
    (he : ∀ n (θ : ℝ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n)
      (exp ((s n : ℂ) + (θ : ℂ) * I))) :
    let G := compMapU f M₀ k U₀ p₀
    let F : ℕ → ℂ → (M₀ k).carrier :=
      fun n z => ((M₀ k).marking.symm.trans (M n k).marking).symm (e n z)
    let c : ℕ → ℝ → ℂ := fun n θ => exp ((s n : ℂ) + (θ : ℂ) * I)
    ∀ (hΓ : ∀ n, Continuous (F n ∘ c n))
      (_hloc : ∀ n θ₀, ∃ (x : (M₀ k).carrier) (a b : ℝ), a < θ₀ ∧ θ₀ < b ∧
        (∀ θ ∈ Icc a b, F n (c n θ) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F n (c n θ))) a b)
      (g : ℕ → C(Icc (0 : ℝ) 1, (M₀ k).carrier)),
      (∀ n, ∃ Φ : C(Icc (-Real.pi) Real.pi, Icc (0 : ℝ) 1),
        Monotone Φ ∧ Function.Surjective Φ ∧
        (g n).comp Φ = (ContinuousMap.mk _ (hΓ n)).restrict (Icc (-Real.pi) Real.pi)) →
      (∀ n, ENNReal.ofReal (Real.exp (s n)) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        annulusCoeff ρ (F n) (c n θ) ≤ ENNReal.ofReal L) →
      ∀ y ∈ Vc, ∃ O : Set (M₀ k).carrier, IsOpen O ∧ y ∈ O ∧
        ∀ (B : Set U₀) (Z : U₀ → ℂ), s26v_IsFlowBox (-q) B Z → ∃ δ : ℕ → ℝ,
          Tendsto δ atTop (𝓝 0) ∧ ∀ n (a b : Icc (0 : ℝ) 1), a ≤ b →
            MapsTo (g n) (Icc a b) ((Vc ∩ G ⁻¹' B) ∩ O) →
            |(Z (G (g n b))).im - (Z (G (g n a))).im| ≤ δ n := by
  intro G F c hΓ hloc g hg hshort y hy
  obtain ⟨C, O, hC, hOo, hyO, hOD, hratio⟩ :=
    exists_open_qRatio_bound_compDomain hf hAc hc₀ p₀ hU₀ hq hψ (hVc hy)
  have hGc : ContinuousOn G Vc := fun p hp =>
    (mdifferentiableAt_compMapU hc₀ p₀ (hVc hp).1 (hU₀ p (hVc hp))).continuousAt.continuousWithinAt
  have hεC : 0 < ε * C⁻¹ := mul_pos hε (inv_pos.mpr hC)
  refine ⟨O, hOo, hyO, fun B Z hB => ⟨fun n => L / (ε * C⁻¹ * Real.exp (2 * t n)),
    tendsto_div_exp hεC ht, ?_⟩⟩
  intro n a b hab hmap
  obtain ⟨Φ, hΦm, hΦs, hcomp⟩ := hg n
  have hWo : IsOpen ((Vc ∩ G ⁻¹' B) ∩ O) := (hGc.isOpen_inter_preimage hVco hB.1).inter hOo
  have hW (p : (M₀ k).carrier) (hp : p ∈ (Vc ∩ G ⁻¹' B) ∩ O) :
      p ∈ compDomain f A M₀ k ∧ G p ∈ B ∧ qRatio ψ (liftQD q G) p ≤ C :=
    ⟨hOD hp.2, hp.1.2, hratio p hp.2⟩
  have hb := transverse_unit_testing_loop_ray hf hAc hsing hA hc₀ (hc n) (hTU n) hq (hT n) (hK n)
    hU₀ p₀ hB hψ hε.le hC (ht0 n) hρall hWo hW (he n) (hΓ n) (hloc n) hΦm hΦs hcomp hab hmap
  exact le_div_of_ofReal_mul_le (mul_pos hεC (Real.exp_pos _)) (abs_nonneg _) hL
    (hb.trans (hshort n))

end Thurston
