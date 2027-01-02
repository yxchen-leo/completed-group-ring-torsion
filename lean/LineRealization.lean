module

public import LineBasis

/-!
Each line contributes its entire exterior image already integrally,
by corrected pairs with an arbitrary common denominator beyond a bound.
Both directions use the same connecting map and the same chosen parameters.
-/

@[expose] public section
noncomputable section
namespace PrincipalParts
open Filter Module PlaneKoszul
open scoped TensorProduct
variable {A D V W K : Type} [CommRing A] [CommRing D] [Algebra D A]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]
    (f h : A) (g : V →ₗ[D] W) (b : Basis K D V)
    (P : ℕ → (H f h ⊗[D] (⋀[D]^2 W)) → Prop)

/-- It suffices to lift each basis pair with each numerator at each
stage. A common stage then works for any element of the tensor product. -/
theorem realize_pair_sum
    (hz : ∀ n, P n 0) (ha : ∀ n u v, P n u → P n v → P n (u+v))
    (hp : ∀ i j n r, P n (atLevel f h n r ⊗ₜ[D] wed D (g (b i)) (g (b j))))
    (v : H f h ⊗[D] (⋀[D]^2 V)) :
    ∀ᶠ n in atTop, P n (onExterior f h 2 g v) := by
  let M : Submodule D (⋀[D]^2 V) :=
    { carrier := {w | ∀ a : H f h, ∀ᶠ n in atTop, P n (a ⊗ₜ[D] exteriorPower.map 2 g w)}
      zero_mem' := by
        intro a
        simp only [map_zero,TensorProduct.tmul_zero]
        exact Eventually.of_forall hz
      add_mem' := by
        intro w z hw hv a
        simp only [map_add,TensorProduct.tmul_add]
        exact ((hw a).and (hv a)).mono fun n hn => ha n _ _ hn.1 hn.2
      smul_mem' := by
        intro c w hw a
        simp only [map_smul,← TensorProduct.smul_tmul]
        exact hw (c • a) }
  have hm (x y : V) : wed D x y ∈ M := by
    refine PlaneLines.span_pairs (S:=Set.range b) ?_ (by rw [b.span_eq];trivial)
      (by rw [b.span_eq];trivial)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ a
    obtain ⟨k,r,rfl⟩ := represent f h a
    rw [PlaneLines.map_pair]
    refine (eventually_ge_atTop k).mono fun n hn => ?_
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← transition f h k t]
    exact hp i j _ _
  have hall (w : ⋀[D]^2 V) : w ∈ M :=
    PlaneKoszul.induction (· ∈ M) w hm M.zero_mem
      (fun _ _ => M.add_mem) (fun c _ => M.smul_mem c)
  induction v using TensorProduct.inductionOn with
  | tmul a w => rw [onExterior_tmul];exact hall w a
  | add _ _ hu hv =>
    rw [map_add]
    exact (hu.and hv).mono fun n hn => ha n _ _ hn.1 hn.2

end PrincipalParts
end
noncomputable section
namespace Support.Low
variable {R T P L Q S M : Type} [CommRing R] [CommRing S] [AddCommGroup T]
    [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q] [AddCommGroup M]
    [Module R T] [Module R P] [Module R L] [Module R Q] [Module S M]
    (K : Low R T P L Q) {x y : R} {σ : R →+* S} (f : K.OpenOne x y 0 →ₛₗ[σ] M)
    (U : ℕ → Submodule R L) (k : ℕ)

def allowed (z : M) : Prop :=
  ∃ w : K.near x y 0 k, w.val.1 = 0 ∧ w.val.2.2 ∈ U k ∧
    f (K.oneAt x y 0 k (Submodule.Quotient.mk w)) = z

theorem allowed_zero : K.allowed f U k 0 := by
  refine ⟨0,rfl,(U k).zero_mem,?_⟩
  rw [Submodule.Quotient.mk_zero,map_zero,map_zero]

theorem allowed_add (z z' : M) (hz : K.allowed f U k z) (hz' : K.allowed f U k z') :
    K.allowed f U k (z+z') := by
  obtain ⟨v,hv,hv',rfl⟩ := hz
  obtain ⟨w,hw,hw',rfl⟩ := hz'
  refine ⟨v+w,?_,(U k).add_mem hv' hw',?_⟩
  · change v.val.1 + w.val.1 = _
    rw [hv,hw,zero_add]
  rw [Submodule.Quotient.mk_add,map_add,map_add]

end Support.Low
end

noncomputable section
namespace PlaneDiagonal
open Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {G J : Type} [AddCommGroup G] [Fintype J]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis J ℤ G)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "L" => (PadicInt p ⊗[ℤ] G)
local notation "δ" => SeriesLocal.diff D (letters e)
local notation "d" => form (δ ∘ b)
local notation "fl" => lft D A
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000

open PrincipalParts KoszulExterior
local notation "F" => Basis.constr (Basis.baseChange D b) D (Pi.basisFun T J)
variable {α : G} {n : ℕ} {l : Lines p}


theorem corrected_jet_member {γ : G} {c : D} (hc : e γ = c • e α) (k : ℕ) :
    ∃ v ∈ jetWords e b α k, ∀ i, fullMap D (v i) = fullMap D (F (discrepancy e hc).val i) := by
  obtain ⟨u,hu⟩ := words b D (letters e)
  obtain ⟨t,ht,hd⟩ := line_jet e c hc _ (dvd_refl _) k
  let v := u γ - t • u α
  refine ⟨v,⟨?_,u,hu,γ,c,t,hc,ht,rfl⟩,fun i => ?_⟩
  · unfold v
    rw [map_sub,map_smul,hu.eval,hu.eval,smul_eq_mul]
    exact hd
  have h (x : G) : diag D (u x i) = (b.repr x i : A) :=
    (congrFun (hu.diagonal (diag D) (fun z => diag_ratio (letters e) _) x) i).trans
      (coords_apply b x i)
  have hr := discrepancy_letter b γ α c i
  refine Eq.trans ?_ hr.symm
  change diag D (u γ i - t * u α i) = _
  rw [map_sub,map_mul,h,h,ht]

local notation "x" => direction (e α)
local notation "K" => low (d)
variable [LinearOrder J] {h : MvPowerSeries Bool (PadicInt p)}


local notation "B" => Basis.baseChange D b
local notation "t" => Pi.basisFun T J
local notation "U₀" => fun k => square (Submodule.span T (jetWords e b α k))

theorem allowed_pair (Y : FullComparison.Coordinates (B) (V e).subtype (d) (x) h)
    (hg : ∃ r : L →ₗ[D] (V e), r.comp (V e).subtype = LinearMap.id)
    {γ γ' : G} {c c' : D} (hc : e γ = c • e α) (hc' : e γ' = c' • e α)
    (k : ℕ) (r : A) :
    (K).allowed Y.delta (U₀) k
      (atLevel x h k r ⊗ₜ[D] wed D (discrepancy e hc) (discrepancy e hc')) := by
  have h₁ := corrected_jet_member e b hc k
  have h₂ := corrected_jet_member e b hc' k
  let u := h₁.choose
  let v := h₂.choose
  have hu : u ∈ jetWords e b α k := h₁.choose_spec.1
  have hv : v ∈ jetWords e b α k := h₂.choose_spec.1
  have ht := punctured_pair («x»:=fl x) (y:=fl h) (k:=k) (d) hu.1 hv.1 (fl r)
  let z := ht.choose
  have he := ht.choose_spec.2
  have ha (i) : F ((B) i) = t i := Basis.constr_basis _ _ _ i
  have hr := wed_read x h (fullMap D) k (B) (F) ha u v (discrepancy e hc).val
    (discrepancy e hc').val h₁.choose_spec.2 h₂.choose_spec.2
  refine ⟨z,ht.choose_spec.1,?_,?_⟩
  · rw [he]
    exact ((U₀) k).smul_mem (fl r) (in_sq (Submodule.subset_span hu) (Submodule.subset_span hv))
  apply onExterior_inj (V:=↥(V e)) (W:=D ⊗[ℤ] G) x h 2 (V e).subtype hg.choose hg.choose_spec
  rw [Y.delta_at,he,readTop_scale,hr,onExterior_tmul,PlaneLines.map_pair,
    TensorProduct.smul_tmul',← map_smul,smul_eq_mul,mul_one]
  exact congrArg (fun a => atLevel x h k a ⊗ₜ[D]
    wed D (discrepancy e hc).val (discrepancy e hc').val) (diag_left r)

open Filter
local instance (l : Lines p) : AddCommGroup (W e l) :=
  Module.addCommMonoidToAddCommGroup D

/-- At every sufficiently large common stage, each coefficient of the
line square comes from one integral line representative. -/
theorem line_realization (Y : FullComparison.Coordinates (B) (V e).subtype (d) (x) h)
    (hg : ∃ r : L →ₗ[D] (V e), r.comp (V e).subtype = LinearMap.id)
    (ha : α ∈ U e l) {I : Type} (w : Basis I D (W e l))
    (hw : ∀ i, ∃ (γ : G) (c : D) (hc : e γ = c • e α), (w i).val = discrepancy e hc)
    (z : H x h ⊗[D] (⋀[D]^2 (V e))) :
    z ∈ lineClasses e x h l ↔ ∀ᶠ k in atTop, (K).allowed Y.delta (U₀) k z := by
  constructor
  · intro hz
    let Φ : ℕ → H x h ⊗[D] (⋀[D]^2 (V e)) → Prop := (K).allowed Y.delta (U₀)
    have h₀ : ∀ k, Φ k 0 := (K).allowed_zero Y.delta (U₀)
    have hplus : ∀ k a c, Φ k a → Φ k c → Φ k (a+c) := (K).allowed_add Y.delta (U₀)
    have hp (i j : I) (k : ℕ) (r : A) :
        Φ k (atLevel x h k r ⊗ₜ[D] wed D ((W e l).subtype (w i)) ((W e l).subtype (w j))) := by
      obtain ⟨γ,c,hc,hi⟩ := hw i
      obtain ⟨γ',c',hc',hj⟩ := hw j
      rw [Submodule.subtype_apply,Submodule.subtype_apply,hi,hj]
      exact allowed_pair e b Y hg hc hc' k r
    have H₀ := realize_pair_sum («D»:=D) (V:=↥(W e l)) (W:=↥(V e)) x h (W e l).subtype w
      Φ h₀ hplus (by
        intro i j n r
        exact hp i j n r)
    have h₁ : ∀ z ∈ (onExterior («D»:=D) (V:=↥(W e l)) (W:=↥(V e)) x h 2 (W e l).subtype).range,
        ∀ᶠ k in atTop, (K).allowed Y.delta (U₀) k z := by
      rintro _ ⟨v,rfl⟩
      exact H₀ v
    exact h₁ z hz
  intro hz
  obtain ⟨k,hk⟩ := hz.exists
  let v := hk.choose
  have hv := hk.choose_spec
  have H₁ := delta_single e b Y hg ha k v hv.2.1
  exact hv.2.2 ▸ H₁

end PlaneDiagonal
end

noncomputable section
namespace PlaneDiagonal
open Filter PrincipalParts Module IntegralLines RingBalance SeriesLocal MvPowerSeries PlaneKoszul
open scoped TensorProduct
attribute [local instance] axesOrder
variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype I] [LinearOrder I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)
  (hb : ∀ i, e (b (.inl i)) = coordAxis p i) (l : Met e)
local notation "D" => PadicInt p
local notation "T" => Full (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "d" => form (SeriesLocal.diff D (letters e) ∘ b)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 550000

theorem axis_complement {v : D × D} (hv : v ≠ 0) :
    ∃ j, area v (coordAxis p j) ≠ 0 := by
  by_contra! hn
  apply hv
  exact Prod.ext (by simpa [area,coordAxis] using hn true)
    (by simpa [area,coordAxis] using hn false)

include hb in
theorem one_line_image :
    ∃ (α : U e l.val) (j : Bool), area (e α.val) (coordAxis p j) ≠ 0 ∧
      (∀ y : U e l.val, ∃ c : D, e y.val = c • e α.val) ∧
      let f := direction (e α.val)
      let h := direction (coordAxis p j)
      ∃ Y : FullComparison.Coordinates (b.baseChange D) (V e).subtype (d) f h,
        ∀ z, z ∈ lineClasses e f h l.val ↔ ∀ᶠ k in atTop,
          (low (d)).allowed Y.delta
            (fun n => square (Submodule.span T (jetWords e b α.val n))) k z := by
  let := Free.of_basis b
  let := Module.Finite.of_basis b
  obtain ⟨J,_,c,s,w,ha,hm,hs,hw⟩ := line_basis e l
  obtain ⟨j,hj⟩ := axis_complement ha
  have hg := lattice_split e b hb
  let Y := (integral_full e b hb hj 2).coordinates hg (character_pair hj)
  refine ⟨c none,j,hj,hm,Y,fun z => ?_⟩
  have ht (i) : (w i).val = discrepancy e (hs i) := Subtype.ext (hw i)
  have hr := line_realization e b Y hg (l:=l.val) (c none).property w
    (fun i => ⟨_,_,hs i,ht i⟩) z
  exact hr

end PlaneDiagonal
end
