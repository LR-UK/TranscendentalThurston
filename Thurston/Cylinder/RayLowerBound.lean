module

public import Thurston.Cylinder.Stretch
public import Thurston.Topology.SerialProof
public import Thurston.Modulus.MarkedModulus

@[expose] public section

/-! # The lower bound in `prop:cylinder-asymptotic` on the ray (Stage 5, option (c))

Fix pairwise disjoint flat cylinders `F_i` (height `w_i`, circumference `ℓ_i`) on `S ∖ A` with core
class `β`, and a marked structure `m = (X_t, φ)` in which every stretched cylinder
`φ ∘ F_i ∘ unstretch t` is holomorphic (option (c); for a Li–Zhong Teichmüller map with
`K = e^{2t}` this is the affine form of the map in natural parameters). Then

  `∑_i w_i/ℓ_i ≤ e^{-2t} Mod_m(β)`.

For lifted cylinders of degree `d` the circumference is `dℓ`, so the term is `m/d`.

* `tsum_le_exp_curveMod_stretch`: the statement on general surfaces `Y₀ → Y₁`, under `SerialHyp`.
* `tsum_le_exp_markedMod_stretch`: the statement for marked structures. The serial hypothesis is
  discharged by `serialHyp_puncturedOpens`; essentiality and nonperipherality of the pushed loop and
  a disc cover of `X_t ∖ φ(A)` are hypotheses.
-/

open Set LiZhongQC
open scoped Manifold ENNReal ContDiff

noncomputable section

namespace Thurston

/-- **Ray lower bound for stretched cylinders**, general form. -/
theorem tsum_le_exp_curveMod_stretch {Y₀ Y₁ : Type*} [TopologicalSpace Y₀] [ChartedSpace ℂ Y₀]
    [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] {ι : Type*} (w ℓ : ι → ℝ) (F : ι → ℂ → Y₀)
    (hw : ∀ i, 0 < w i) (hℓ : ∀ i, 0 < ℓ i)
    (hF : ∀ i, ∀ ζ ∈ flatStrip (w i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F i) ζ)
    (hper : ∀ i, ∀ ζ ∈ flatStrip (w i), F i (ζ + ℓ i) = F i ζ)
    (hinj : ∀ i, ∀ ζ ∈ flatStrip (w i), ∀ ζ' ∈ flatStrip (w i), F i ζ = F i ζ' →
      ∃ n : ℤ, ζ' = ζ + n * ℓ i)
    (hdisj : Pairwise fun i j => Disjoint (F i '' flatStrip (w i)) (F j '' flatStrip (w j)))
    (β : C(Circle, Y₀))
    (hcore : ∀ i, (ConfAnnulus.ofPeriodic (hw i) (hℓ i) (hF i) (hper i) (hinj i)).HasCore β)
    (φ : C(Y₀, Y₁)) (hφ : Function.Injective φ) (t : ℝ)
    (hG : ∀ i, ∀ ζ ∈ flatStrip (Real.exp t * w i),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ F i ∘ unstretch t) ζ)
    (hser : SerialHyp (φ.comp β)) :
    ∑' i, ENNReal.ofReal (w i / ℓ i) ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * curveMod (φ.comp β) :=
  tsum_le_exp_curveMod
    (fun i => ConfAnnulus.stretch (hw i) (hℓ i) (hper i) (hinj i) φ hφ t (hG i)) hser
    (fun i => ConfAnnulus.stretch_hasCore (hw i) (hℓ i) (hper i) (hinj i) φ hφ t (hG i) (hF i)
      (hcore i))
    (fun i j hij => by
      simp only [ConfAnnulus.image_stretch]
      exact (disjoint_image_iff hφ).2 (hdisj hij))
    t (fun i => ENNReal.ofReal (w i / ℓ i))
    (fun i => ConfAnnulus.mod_stretch (hw i) (hℓ i) (hper i) (hinj i) φ hφ t (hG i))

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- **Ray lower bound in `prop:cylinder-asymptotic`** for a marked structure `m` on the ray. -/
theorem tsum_le_exp_markedMod_stretch (m : MarkedStructure S) {ι : Type*} (w ℓ : ι → ℝ)
    (F : ι → ℂ → puncturedOpens A) (hw : ∀ i, 0 < w i) (hℓ : ∀ i, 0 < ℓ i)
    (hF : ∀ i, ∀ ζ ∈ flatStrip (w i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F i) ζ)
    (hper : ∀ i, ∀ ζ ∈ flatStrip (w i), F i (ζ + ℓ i) = F i ζ)
    (hinj : ∀ i, ∀ ζ ∈ flatStrip (w i), ∀ ζ' ∈ flatStrip (w i), F i ζ = F i ζ' →
      ∃ n : ℤ, ζ' = ζ + n * ℓ i)
    (hdisj : Pairwise fun i j => Disjoint (F i '' flatStrip (w i)) (F j '' flatStrip (w j)))
    (β : C(Circle, puncturedOpens A))
    (hcore : ∀ i, (ConfAnnulus.ofPeriodic (hw i) (hℓ i) (hF i) (hper i) (hinj i)).HasCore β)
    (t : ℝ)
    (hG : ∀ i, ∀ ζ ∈ flatStrip (Real.exp t * w i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))) ∘ F i ∘
        unstretch t) ζ)
    {π : ℂ → m.carrier} (hπ : MS.IsHoloDiscCover (m.markImage A : Set m.carrier) π)
    (hess : IsEssentialLoop
      ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β))
    (hnp : ¬ IsPeripheralLoop (m.markImage A)
      ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β)) :
    ∑' i, ENNReal.ofReal (w i / ℓ i) ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A m β := by
  haveI : T2Space m.carrier := m.marking.symm.isEmbedding.t2Space
  haveI : CompactSpace m.carrier := m.marking.compactSpace
  exact tsum_le_exp_curveMod_stretch w ℓ F hw hℓ hF hper hinj hdisj β hcore
    (m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A)))
    (m.puncturedMarking A).injective t hG (serialHyp_puncturedOpens hπ _ hess hnp)

end Thurston
