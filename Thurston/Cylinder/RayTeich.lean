module

public import Thurston.Cylinder.TeichStretch
public import Thurston.Cylinder.RayLowerBound
public import Thurston.Topology.SerialBridge
public import Thurston.Teichmuller.LZBridge2

@[expose] public section

/-! # The ray lower bound for a Li–Zhong Teichmüller deformation (Stage 5, option (c))

Let `B = (X_t, f)` be a Li–Zhong marked surface of `S ∖ A` whose marking `f` is a Teichmüller map
with initial differential `q` and constant `k`, with `(1+k)/(1-k) = e^{2t}`. By
`exists_toLZ_equiv_marking`, `B` comes from a marked structure `m` whose marking agrees with `f`
under a holomorphic embedding.

* `mdifferentiableAt_of_val`: a map into an open subset is holomorphic if its composite with the
  inclusion is.
* `IsVerticalCylinderChart q F w`: near every point `v` of the strip `0 < Im v < w`, the chart
  expression `ψ` of `F` is analytic and `ψ^* q = -dv²`. This is a vertical cylinder of `q` in the
  rotated coordinate.
* `exists_marked_stretch`: `m` exists, and for every vertical cylinder chart `F` the stretched map
  `m.puncturedMarking ∘ F ∘ unstretch t` is holomorphic. This is the option (c) hypothesis.
* `exists_marked_tsum_le`: the ray lower bound `∑ w_i/ℓ_i ≤ e^{-2t} Mod_m(β)` for disjoint
  vertical cylinders of `q` with core class `β`. It has no stretch hypothesis.
-/

universe u

open Set Filter Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- A map into an open subset is holomorphic if its composite with the inclusion is. -/
theorem mdifferentiableAt_of_val {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Opens X} {g : ℂ → U} {z : ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (g w : X)) z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := by
  have e : g = codRestrictOpens U (fun w => (g w : X)) (g z) := by
    funext w; apply Subtype.ext; rw [val_codRestrictOpens (g w).2]
  rw [e]
  exact mdifferentiableAt_codRestrictOpens _ isOpen_univ (fun w _ => (g w).2) (mem_univ z) h

/-- **A vertical cylinder chart of `q`** on the strip `0 < Im v < w` (rotated natural parameter:
`F^* q = -dv²`). -/
def IsVerticalCylinderChart {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    (q : S₀ → ℂ → ℂ) (F : ℂ → S₀) (w : ℝ) : Prop :=
  ∀ v ∈ flatStrip w, ContinuousAt F v ∧
    AnalyticAt ℂ (fun v' => chartAt ℂ (F v) (F v')) v ∧
    ∀ᶠ v' in 𝓝 v, q (F v) (chartAt ℂ (F v) (F v')) *
      deriv (fun v' => chartAt ℂ (F v) (F v')) v' ^ 2 = -1

/-- A vertical cylinder chart is holomorphic. -/
theorem IsVerticalCylinderChart.mdifferentiableAt {S₀ : Type*} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] {q : S₀ → ℂ → ℂ} {F : ℂ → S₀} {w : ℝ} (hF : IsVerticalCylinderChart q F w)
    {v : ℂ} (hv : v ∈ flatStrip w) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v := by
  obtain ⟨hc, ha, -⟩ := hF v hv
  rw [mdifferentiableAt_iff_target]
  refine ⟨hc, ?_⟩
  have e : (extChartAt 𝓘(ℂ) (F v) ∘ F) = fun v' => chartAt ℂ (F v) (F v') := by
    funext v'; simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id]
  rw [e]
  exact ha.differentiableAt.mdifferentiableAt

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- **The option (c) hypothesis holds for a Li–Zhong Teichmüller deformation.** -/
theorem exists_marked_stretch (hg : HasGenus S g)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) {q : puncturedOpens A → ℂ → ℂ}
    {q' : B.X.carrier → ℂ → ℂ} {k t : ℝ} (hT : IsTeichmullerMap B.marking q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) :
    ∃ m : MarkedStructure S, MarkedFiniteTypeRS.Equiv (m.toLZ A hg) B ∧
      ∀ (F : ℂ → puncturedOpens A) (w : ℝ), IsVerticalCylinderChart q F w →
        ∀ ζ ∈ flatStrip (Real.exp t * w), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))) ∘ F ∘
            unstretch t) ζ := by
  obtain ⟨m, hm, ι, -, hιd, hι⟩ := MarkedStructure.exists_toLZ_equiv_marking hg B
  refine ⟨m, hm, fun F w hF ζ hζ => ?_⟩
  obtain ⟨hFc, hψ, hnat⟩ := hF _ (unstretch_mem hζ)
  have h1 := mdifferentiableAt_teich_stretch hT hK hFc hψ hnat
  apply mdifferentiableAt_of_val
  have h2 := (hιd _).comp ζ h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  show ((m.puncturedMarking A (F (unstretch t u)) : puncturedOpens (m.markImage A)) : m.carrier) =
    ι (B.marking (F (unstretch t u)))
  rw [hι]
  rfl

/-- **Ray lower bound in `prop:cylinder-asymptotic` for a Li–Zhong Teichmüller deformation.**
For pairwise disjoint vertical cylinders `F_i` of `q` (height `w_i`, circumference `ℓ_i`) with core
class `β`: `∑ w_i/ℓ_i ≤ e^{-2t} Mod_m(β)` on the marked structure `m` of the deformed surface. -/
theorem exists_marked_tsum_le (hg : HasGenus S g)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) {q : puncturedOpens A → ℂ → ℂ}
    {q' : B.X.carrier → ℂ → ℂ} {k t : ℝ} (hT : IsTeichmullerMap B.marking q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) :
    ∃ m : MarkedStructure S, MarkedFiniteTypeRS.Equiv (m.toLZ A hg) B ∧
      ∀ {ι : Type*} (w ℓ : ι → ℝ) (F : ι → ℂ → puncturedOpens A) (hw : ∀ i, 0 < w i)
        (hℓ : ∀ i, 0 < ℓ i) (hcyl : ∀ i, IsVerticalCylinderChart q (F i) (w i))
        (hper : ∀ i, ∀ ζ ∈ flatStrip (w i), F i (ζ + ℓ i) = F i ζ)
        (hinj : ∀ i, ∀ ζ ∈ flatStrip (w i), ∀ ζ' ∈ flatStrip (w i), F i ζ = F i ζ' →
          ∃ n : ℤ, ζ' = ζ + n * ℓ i)
        (_hdisj : Pairwise fun i j => Disjoint (F i '' flatStrip (w i)) (F j '' flatStrip (w j)))
        (β : C(Circle, puncturedOpens A))
        (_hcore : ∀ i, (ConfAnnulus.ofPeriodic (hw i) (hℓ i)
          (fun ζ hζ => (hcyl i).mdifferentiableAt hζ) (hper i) (hinj i)).HasCore β)
        {π : ℂ → m.carrier} (_hπ : MS.IsHoloDiscCover (m.markImage A : Set m.carrier) π)
        (_hess : IsEssentialLoop
          ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β))
        (_hnp : ¬ IsPeripheralLoop (m.markImage A)
          ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β)),
        ∑' i, ENNReal.ofReal (w i / ℓ i) ≤
          ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A m β := by
  obtain ⟨m, hm, hG⟩ := exists_marked_stretch hg B hT hK
  refine ⟨m, hm, fun w ℓ F hw hℓ hcyl hper hinj hdisj β hcore π hπ hess hnp => ?_⟩
  exact tsum_le_exp_markedMod_stretch m w ℓ F hw hℓ
    (fun i ζ hζ => (hcyl i).mdifferentiableAt hζ) hper hinj hdisj β hcore t
    (fun i => hG (F i) (w i) (hcyl i)) hπ hess hnp

end Thurston
