module

public import Thurston.PartialMap.ClosedLift

@[expose] public section

/-! # Closed lift degrees through an intermediate covering -/

open Set Function

namespace IsCoveringMap

variable {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  {p : E → Y} {q : Y → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
  (hc : IsCoveringMap (q ∘ p))

/-- The projection from a composite fibre to the intermediate fibre. -/
def fiberProjection (p : E → Y) (q : Y → X) (x : X) :
    (q ∘ p) ⁻¹' {x} → q ⁻¹' {x} :=
  fun e => ⟨p e, e.2⟩

include hp

/-- Projecting a lifted path commutes with monodromy. -/
theorem fiberProjection_monodromy {x y : X} (γ : Path.Homotopic.Quotient x y)
    (e : (q ∘ p) ⁻¹' {x}) :
    fiberProjection p q y (hc.monodromy γ e) = hq.monodromy γ (fiberProjection p q x e) := by
  obtain ⟨path, rfl⟩ := Quotient.exists_rep γ
  let h₀ : path 0 = (q ∘ p) e := path.source.trans (show (q ∘ p) e = x from e.2).symm
  let F := hc.liftPath path e h₀
  let G : C(unitInterval, Y) := (⟨p, hp.continuous⟩ : C(E, Y)).comp F
  have hG : q ∘ G = path := hc.liftPath_lifts path e h₀
  have hG₀ : G 0 = fiberProjection p q x e := congrArg p (hc.liftPath_zero path e h₀)
  apply Subtype.ext
  exact (congrArg p (hc.coe_monodromy_mk path e)).trans
    (hq.monodromy_eq_apply_one hG hG₀).symm

/-- The monodromy on the composite fibre semiconjugates to that on the intermediate fibre. -/
theorem fiberProjection_monodromyPerm {x : X} (γ : FundamentalGroup X x) :
    Semiconj (fiberProjection p q x) (hc.monodromyPerm x γ) (hq.monodromyPerm x γ) :=
  fun e => fiberProjection_monodromy hp hq hc γ.asHom e

/-- A closed lift in the composite projects to a closed lift at the intermediate level,
and the intermediate degree divides the composite degree. -/
theorem closedLiftDegree_projection_dvd {x : X} (γ : FundamentalGroup X x)
    (e : (q ∘ p) ⁻¹' {x}) :
    hq.closedLiftDegree γ (fiberProjection p q x e) ∣ hc.closedLiftDegree γ e := by
  let n := hc.closedLiftDegree γ e
  apply (hq.monodromy_pow_eq_self_iff γ n _).1
  rw [← fiberProjection_monodromyPerm hp hq hc (γ ^ n) e, hc.monodromy_pow_closedLiftDegree]

/-- The composite degree is the intermediate degree times the period measured in blocks
of exactly one closed intermediate lift. -/
theorem closedLiftDegree_comp_eq_period_of_blocks {x : X} (γ : FundamentalGroup X x)
    (e : (q ∘ p) ⁻¹' {x})
    (hd : 0 < hq.closedLiftDegree γ (fiberProjection p q x e)) :
    hc.closedLiftDegree γ e =
      hq.closedLiftDegree γ (fiberProjection p q x e) *
        minimalPeriod ((hc.monodromyPerm x γ)^[hq.closedLiftDegree γ (fiberProjection p q x e)]) e := by
  let d := hq.closedLiftDegree γ (fiberProjection p q x e)
  let n := hc.closedLiftDegree γ e
  have hdiv : d ∣ n := closedLiftDegree_projection_dvd hp hq hc γ e
  have hd' : d ≠ 0 := hd.ne'
  change n = d * minimalPeriod ((hc.monodromyPerm x γ)^[d]) e
  rw [minimalPeriod_iterate_eq_div_gcd hd', show minimalPeriod (hc.monodromyPerm x γ) e = n from rfl,
    Nat.gcd_eq_right hdiv, mul_comm d, Nat.div_mul_cancel hdiv]

/-- The fibre for the upper covering over one intermediate sheet sits inside the
fibre for the composite covering. -/
def fiberInclusion (p : E → Y) (q : Y → X) {x : X} (y : q ⁻¹' {x}) :
    p ⁻¹' {(y : Y)} → (q ∘ p) ⁻¹' {x} :=
  fun u => ⟨u, (congrArg q (show p u = y from u.2)).trans y.2⟩

/-- The closed path lifted to an intermediate sheet represents the monodromy of
one block on the fibre of the composite covering. -/
theorem fiberInclusion_monodromyPerm {x : X} {y : q ⁻¹' {x}}
    {σ : FundamentalGroup X x} {base : Path x x} (hbase : σ.toPath = .mk base)
    (lifted : Path (y : Y) (y : Y)) (hlifted : q ∘ lifted = base) :
    Semiconj (fiberInclusion p q y) (hp.monodromyPerm (y : Y) (.fromPath (.mk lifted)))
      (hc.monodromyPerm x σ) := by
  intro u
  let G := hp.liftPath lifted u (lifted.source.trans (show p u = y from u.2).symm)
  have hG : p ∘ G = lifted := hp.liftPath_lifts ..
  have hG₀ : G 0 = u := hp.liftPath_zero ..
  have hcomp : (q ∘ p) ∘ G = base :=
    (Function.comp_assoc q p G).trans ((congrArg (q ∘ ·) hG).trans hlifted)
  apply Subtype.ext
  change (hp.monodromy (.mk lifted) u : E) =
    (hc.monodromy σ.toPath (fiberInclusion p q y u) : E)
  rw [hbase]
  exact (hp.monodromy_eq_apply_one hG hG₀).trans
    (hc.monodromy_eq_apply_one hcomp (e := fiberInclusion p q y u) hG₀).symm

/-- The degree in the composite is the product of the two degrees, with the
second degree taken around the closed intermediate lift. -/
theorem closedLiftDegree_comp_eq_mul {x : X} (γ : FundamentalGroup X x)
    (e : (q ∘ p) ⁻¹' {x})
    (hd : 0 < hq.closedLiftDegree γ (fiberProjection p q x e))
    {base : Path x x}
    (hbase : (γ ^ hq.closedLiftDegree γ (fiberProjection p q x e)).toPath = .mk base)
    (lifted : Path (p e) (p e)) (hlifted : q ∘ lifted = base) :
    hc.closedLiftDegree γ e =
      hq.closedLiftDegree γ (fiberProjection p q x e) *
        hp.closedLiftDegree (.fromPath (.mk lifted)) (⟨e, rfl⟩ : p ⁻¹' {p e}) := by
  let y := fiberProjection p q x e
  let d := hq.closedLiftDegree γ y
  let u : p ⁻¹' {(y : Y)} := ⟨e, rfl⟩
  have hu : fiberInclusion p q y u = e := rfl
  have hinj : Injective (fiberInclusion p q y) :=
    fun a b h => Subtype.ext (congrArg (fun z : (q ∘ p) ⁻¹' {x} => (z : E)) h)
  rw [closedLiftDegree_comp_eq_period_of_blocks hp hq hc γ e hd]
  congr 1
  change minimalPeriod ((hc.monodromyPerm x γ)^[d]) e =
    minimalPeriod (hp.monodromyPerm (y : Y) (.fromPath (.mk lifted))) u
  refine (minimalPeriod_eq_minimalPeriod_iff).2 fun n => ?_
  have h := (fiberInclusion_monodromyPerm hp hc hbase lifted hlifted).iterate_right n u
  have hiter : hc.monodromyPerm x (γ ^ d) = ((hc.monodromyPerm x γ)^[d]) :=
    funext (hc.monodromyPerm_pow_apply γ d)
  rw [hiter, hu] at h
  change ((hc.monodromyPerm x γ)^[d])^[n] e = e ↔
    (hp.monodromyPerm (y : Y) (.fromPath (.mk lifted)))^[n] u = u
  rw [← h, ← hu]
  exact hinj.eq_iff

omit hp

/-- A path representing one intermediate degree admits a closed lift at its
initial sheet. -/
theorem exists_path_of_closedLiftDegree {x : X} (γ : FundamentalGroup X x) (y : q ⁻¹' {x}) :
    ∃ base : Path x x, (γ ^ hq.closedLiftDegree γ y).toPath = .mk base ∧
      ∃ lifted : Path (y : Y) (y : Y), q ∘ lifted = base := by
  obtain ⟨base, hbase⟩ := Quotient.exists_rep (γ ^ hq.closedLiftDegree γ y).toPath
  have heq : (γ ^ hq.closedLiftDegree γ y).toPath = .mk base := hbase.symm
  let G := hq.liftPath base y (base.source.trans (show q y = x from y.2).symm)
  have hG : q ∘ G = base := hq.liftPath_lifts ..
  have hG₀ : G 0 = y := hq.liftPath_zero ..
  have hG₁ : G 1 = y := by
    have h := congrArg Subtype.val (hq.monodromy_pow_closedLiftDegree γ y)
    change (hq.monodromy (γ ^ hq.closedLiftDegree γ y).toPath y : Y) = y at h
    rwa [heq, hq.monodromy_eq_apply_one hG hG₀] at h
  exact ⟨base, heq, ⟨G, hG₀, hG₁⟩, hG⟩

end IsCoveringMap
