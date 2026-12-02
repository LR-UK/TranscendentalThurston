module

public import Thurston.Levy.CoveringOverlapTests
public import Thurston.Levy.LimitingCoverFibre
public import Thurston.Levy.PlacedChartEndpoints

@[expose] public section

/-! # Stable overlap tests for chart lifts chosen by based paths -/

open Set Filter Function Topology TauCeti TauCeti.UniversalCover
open scoped unitInterval

noncomputable section

namespace Thurston

/-- Continuing from a based fibre along the path to a chart centre
and along an arc inside the chart gives the value of the named sheet. -/
theorem monodromy_chart_endpoint
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} (hp : IsCoveringMap p)
    {b : B} (a : p ⁻¹' {b}) {U : Set B} {x z : U}
    (c : Path b (x : B)) (u : Path x z) (s : C(U, E))
    (hs : ∀ w : U, p (s w) = w)
    (hcentre : s x = (hp.monodromy (Path.Homotopic.Quotient.mk c) a : E)) :
    (hp.monodromy (Path.Homotopic.Quotient.mk (c.trans (u.map continuous_subtype_val))) a : E) =
      s z := by
  have hx : hp.monodromy (Path.Homotopic.Quotient.mk c) a =
      (⟨s x, hs x⟩ : p ⁻¹' {(x : B)}) := Subtype.ext hcentre.symm
  rw [Path.Homotopic.Quotient.mk_trans, hp.monodromy_trans_apply, hx]
  exact monodromy_image_path_through_section hp (ContinuousMap.subtypeVal U) s (funext hs) u

/-- A comparison loop closes at the distinguished sheet of the
limiting cover exactly when it belongs to its defining subgroup. -/
theorem limitingCover_based_loop_closes_iff
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] (b : B) (H : Subgroup (FundamentalGroup B b))
    (g : FundamentalGroup B b) :
    (isCoveringMap_subgroupQuotientProj b H).monodromy g.toPath (SubgroupQuotient.basepointFiber b H) =
      SubgroupQuotient.basepointFiber b H ↔ g ∈ H := by
  have he := limitingCover_monodromy_eq_iff b H 1 g
  have h1 : (1 : FundamentalGroup B b).toPath = Path.Homotopic.Quotient.refl b := rfl
  rw [h1, IsCoveringMap.monodromy_refl, id_eq, inv_one, one_mul] at he
  exact eq_comm.trans he

/-- Based chart lifts in the approximating covers eventually agree at an
overlap point exactly when the corresponding named sections agree in the
limiting cover. The test is the fixed loop made from the two centre paths
and the arcs to the overlap point. -/
theorem eventually_based_chart_overlap_eq
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] {q : E → B} (hq : IsCoveringMap q)
    {b : B} (a : q ⁻¹' {b})
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {ψ n ⟨b, hb n⟩})
    {U V : Set B} {z : B} (hzU : z ∈ U) (hzV : z ∈ V)
    (x : U) (y : V) (c : Path b (x : B)) (d : Path b (y : B))
    (u : Path x ⟨z, hzU⟩) (v : Path y ⟨z, hzV⟩)
    (S : C(U, E)) (T : C(V, E))
    (hS : ∀ w : U, q (S w) = w) (hT : ∀ w : V, q (T w) = w)
    (hSc : S x = (hq.monodromy (Path.Homotopic.Quotient.mk c) a : E))
    (hTc : T y = (hq.monodromy (Path.Homotopic.Quotient.mk d) a : E))
    (s : (n : ℕ) → C(U, Y n)) (t : (n : ℕ) → C(V, Y n))
    (hs : ∀ᶠ n in atTop, ∃ (hUn : U ⊆ K n) (hc : ∀ τ, c τ ∈ K n),
      (∀ w : U, p n (s n w) = ψ n ⟨w, hUn w.2⟩) ∧
      s n x = ((hp n).monodromy (Path.Homotopic.Quotient.mk
        (placedPath (hx := hb n) (hy := hUn x.2) (ψ n) c hc)) (e n) : Y n))
    (ht : ∀ᶠ n in atTop, ∃ (hVn : V ⊆ K n) (hd : ∀ τ, d τ ∈ K n),
      (∀ w : V, p n (t n w) = ψ n ⟨w, hVn w.2⟩) ∧
      t n y = ((hp n).monodromy (Path.Homotopic.Quotient.mk
        (placedPath (hx := hb n) (hy := hVn y.2) (ψ n) d hd)) (e n) : Y n))
    (hstab : ∀ᶠ n in atTop,
      let l := (c.trans (u.map continuous_subtype_val)).trans
        (d.trans (v.map continuous_subtype_val)).symm
      let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)
      (hp n).monodromy (placedLoopClass K ψ hb n g).toPath (e n) = e n ↔
        hq.monodromy (Path.Homotopic.Quotient.mk l) a = a) :
    ∀ᶠ n in atTop, s n ⟨z, hzU⟩ = t n ⟨z, hzV⟩ ↔ S ⟨z, hzU⟩ = T ⟨z, hzV⟩ := by
  have htest := eventually_overlap_test_eq_of_placed_coverings hq a
    (c.trans (u.map continuous_subtype_val)) (d.trans (v.map continuous_subtype_val)) K hK ψ hb p hp e hstab
  filter_upwards [htest, hs, ht] with n hn hsn htn
  obtain ⟨hz, hu, hv, h⟩ := hn
  obtain ⟨hUn, hc, hpS, hcx⟩ := hsn
  obtain ⟨hVn, hd, hpT, hdy⟩ := htn
  have h₁ := monodromy_placed_chart_endpoint hUn (ψ n) (hp n) (hb n) (e n)
    c hc u hu (s n) hpS hcx
  have h₂ := monodromy_placed_chart_endpoint hVn (ψ n) (hp n) (hb n) (e n)
    d hd v hv (t n) hpT hdy
  have h₃ := monodromy_chart_endpoint hq a c u S hS hSc
  have h₄ := monodromy_chart_endpoint hq a d v T hT hTc
  exact (Iff.of_eq (congrArg₂ Eq h₁ h₂)).symm.trans
    ((Subtype.ext_iff.symm.trans (h.trans Subtype.ext_iff)).trans
      (Iff.of_eq (congrArg₂ Eq h₃ h₄)))

end Thurston
