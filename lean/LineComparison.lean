module

public import IntegralRelators

/-!
Relate the integral divided wedges and their reductions. After this
step the only remaining inputs to the comparison are independence of
group characters and the description of primes with a rank drop.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open PlaneAlgebra PlaneKoszul SeriesLocal Module MvPowerSeries RingBalance
open scoped TensorProduct

section
variable {B T J : Type} [CommRing B] [CommRing T] [Fintype J] (f : B →+* T)

theorem reduced_wedge {a : J → B} {g : B} {u v z : J → B}
    (N : Submodule T (J → T)) (hz : (vectors f).map z ∈ N)
    (he : differential (form a) (wed B u v) = g • z) :
    wed T ((vectors f).map u) ((vectors f).map v) ∈ divisible (f ∘ a) (f g) N := by
  refine ⟨_,hz,?_⟩
  rw [← wedge_map,diff_wedges,he,Extend.smul]

theorem reduced_dvd {a : J → B} {g : B} {u : J → B} (hu : g ∣ form a u) :
    f g ∣ form (f ∘ a) ((vectors f).map u) := by
  rw [form_vectors]
  exact map_dvd f hu
end

variable {p : ℕ} [Fact p.Prime] {G I L K : Type} [AddCommGroup G] [Fintype I]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (b : Basis (Bool ⊕ I) ℤ G)

local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "R" => Full (PadicInt p)
local notation "J" => Bool ⊕ I
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "E" => Both Bool (PadicInt p)
local notation "v" => Multiplicative.ofAdd ∘ b
local notation "χ" => reduced p (letters e)
local notation "a" => SeriesLocal.diff (PadicInt p) (letters e) ∘ b
local notation "a₀" => SeriesLocal.diff (ZMod p) (reduced p (letters e)) ∘ b
local notation "d" => form (tailRel (PadicInt p) (letters e) (Multiplicative.ofAdd ∘ b))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 82000
set_option maxHeartbeats 500000

omit [Fintype I] in
theorem reduce_rel : modFull p ∘ a = a₀ :=
  funext fun i => modFull_ratio p (letters e) (v i)

variable [LinearOrder I]

def admissible : Submodule (Full k) (J → Full k) :=
  pulled p (candidates p (letters e) v (marked (lineSpan e b)))

variable {e b} (hb : ∀ i : Bool, letters e (Multiplicative.ofAdd (b (.inl i))) = 1 + X i)

include hb in
theorem accept_wedge {n : ℕ} {w : A} {u u' : J → R} {s t : I → D}
    (hc : Cross (X false) (X true) (p:A) w)
    (hu : lft D A w ^ n ∣ form a u) (hv : lft D A w ^ n ∣ form a u')
    (hs : records ((Axes.forget (project D)).map u) s)
    (ht : records ((Axes.forget (project D)).map u') t)
    (h : wed D s t ∈ lineSpan e b) :
    wed (Full k) ((vectors (modFull p)).map u) ((vectors (modFull p)).map u') ∈
      divisible a₀ (lft k S (residue p w) ^ n) (admissible e b) := by
  obtain ⟨z,_,he,hz,hg⟩ := projected_pair hb hu hv
  have hc' := cross_map (first D Bool) hc
  rw [map_natCast] at hc'
  have hm := marked_wedge _ hs ht h
  have hz' : (vectors (modFull p)).map z ∈ admissible e b :=
    into_pulled p _ (cross_generator hc' n hz hm hg)
  have hh := reduced_wedge (modFull p) _ hz' he
  rw [reduce_rel,map_pow,modFull_left] at hh
  exact hh

variable (c : Basis (L ⊕ Option K) ℤ G)
local notation "α" => c (Sum.inr none)

include hb in
theorem special_jets {F : G → J → R}
    (hF : Words b (SeriesLocal.diff D (letters e)) F)
    {w : A} (hc : Cross (X false) (X true) (p:A) w)
    (ha : e α ≠ 0) (hw : w ∣ direction (e α))
    (h : ∀ i, ∃ s : D, e (c (.inr (some i))) = s • e α) :
    Jets k χ b (residue p w) c ((vectors (modFull p)).map ∘ F) (admissible e b) := by
  intro n
  choose s hs using h
  choose t ht hr using fun i => lift_relation hF (hs i) hw n
  let F₀ := (vectors (modFull p)).map ∘ F
  have he (i : K) : frame c F₀ (modFull p ∘ t) (.inr (some i)) =
      (vectors (modFull p)).map (F (c (.inr (some i))) - t i • F α) := by
    rw [frame,map_sub,Extend.smul]
    rfl
  refine ⟨modFull p ∘ t,?_,?_⟩
  · intro i
    rw [he]
    have hh := reduced_dvd (modFull p) (ht i)
    rw [reduce_rel,map_pow,modFull_left] at hh
    exact hh
  intro i j
  rw [he,he]
  exact accept_wedge hb hc (ht i) (ht j) (hr i) (hr j)
    (line_mem e b ha (hs i) (hs j))

open DiagonalRegular

def LineAt (e : G →ₗ[ℤ] (PadicInt p × PadicInt p)) (P : Ideal S) : Prop :=
  ∃ (i : Bool) (r : D), P = Ideal.span {special (graph i r)} ∧ special (graph i r) ≠ 0 ∧
  ∃ (L K : Type) (_ : Fintype L) (_ : Fintype K) (c : Basis (L ⊕ Option K) ℤ G),
    let z := c (.inr none)
    e z ≠ 0 ∧ direction (graph i r) ∣ direction (e z) ∧
    (∀ j, ∃ s : D, e (c (.inr (some j))) = s • e z) ∧
    (reduced p (letters e)) (Multiplicative.ofAdd z)⁻¹ ≠ 1 ∧
    AlgebraicIndependent k (Ideal.Quotient.mk P ∘ reduced p (letters e) ∘
      Multiplicative.ofAdd ∘ c ∘ Sum.inl)

include hb in
theorem along_graph (hi : AlgebraicIndependent k (χ ∘ v))
    (P : Ideal (Full k)) [P.IsPrime] (h : LineAt e (left k P))
    (h₀ : (differential (form a₀)).range ≤ admissible e b) :
    (form a₀).ker ≤ sat P.primeCompl (admissible e b) := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let : LinearOrder (Bool ⊕ I) := LinearOrder.lift' _ (Fintype.equivFin _).injective
  obtain ⟨i,r,hp,hw,L',K',_,_,c',hz,hd,hs,hn,hj⟩ := h
  obtain ⟨F,hF⟩ := words b D (letters e)
  have hF' := hF.map (modFull p) (δ':=SeriesLocal.diff k χ) (fun x =>
    modFull_ratio p (letters e) (Multiplicative.ofAdd x))
  have jets := special_jets hb c' hF (graph_cross i r) hz hd hs
  rw [hp] at hj
  refine full_line k χ b P (special (graph i r)) c' _ _ hi hF' hp hw ?_ hn hj jets h₀
  rw [← sub_eq_zero,← map_one (Ideal.Quotient.mk _),← map_sub,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hdiv := map_dvd (residue p) hd
  rw [reduced_apply,letters_apply,← map_one (residue p),← map_sub]
  exact hdiv

open PlaneTorsion

include hb in
theorem with_geometry (hi : AlgebraicIndependent k (χ ∘ v))
    (hc : ∀ (P : Ideal S) [P.IsPrime], (∃ i : Bool, X i ∉ P) →
      ¬ Almost k (Ideal.Quotient.mk P ∘ χ ∘ v) → LineAt e P) :
    Nonempty ((PrincipalParts.Plane D ⊗[D] tor D ((⋀[D]^2 (I → D)) ⧸ lineSpan e b)) ≃ₗ[A]
      tor A (E ⧸ (d).range)) := by
  have hd (z : I → E) : mu (d z) = 0 := by
    rw [tail_system]
    exact diagonal_system _ _ _
  refine from_charts hd _ (all_realized hb) ?_ (overlap p (letters e) b hb hi)
  refine chart_criterion p (letters e) v hb _ hi ?_
  intro P _ hs ht
  exact along_graph hb hi P (hc _ hs ht)

end PlaneDiagonal
end
