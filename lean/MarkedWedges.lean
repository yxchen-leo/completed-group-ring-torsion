module

public import PlaneCharts

/-!
Divided wedges and their diagonal coefficients. A primitive direction
with a transverse coordinate supplies a generator on the punctured
special fiber. It need not be transverse to that coordinate integrally.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries PlaneAlgebra PlaneTensor PlaneKoszul Support SeriesLocal Module

section
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  {x y : R} {u u' v v' : P}
local notation "W" => ⋀[R]^2 P

theorem divided_wedge (d : P →ₗ[R] R) {r : R} (hu : r ∣ d u) (hv : r ∣ d v) :
    ∃ z, d z = 0 ∧ differential d (wed R u v) = r • z := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  refine ⟨s • v - t • u,?_,?_⟩
  · rw [map_sub,map_smul,map_smul,hs,ht,smul_eq_mul,smul_eq_mul]
    ring
  rw [wedge,hs,ht,mul_smul,mul_smul,smul_sub]

theorem wed_congr (hu : u-u' ∈ multiples P x y) (hv : v-v' ∈ multiples P x y) :
    wed R u v - wed R u' v' ∈ multiples (W) x y := by
  obtain ⟨s,t,ht⟩ := hu
  obtain ⟨a,b,hb⟩ := hv
  refine ⟨wed R s v + wed R u' a,wed R t v + wed R u' b,?_⟩
  have he : wed R u v - wed R u' v' = wed R (u-u') v + wed R u' (v-v') := by
    have e₁ := wed_add R (u-u') u' v
    have e₂ := wed_add' R u' (v-v') v'
    rw [sub_add_cancel] at e₁ e₂
    rw [e₁,e₂]
    abel
  rw [he,ht,hb,wed_add,wed_add',wed_smul,wed_smul,wed_smul',wed_smul',smul_add,smul_add]
  abel
end

variable {B I : Type} [CommRing B]
local notation "A" => MvPowerSeries Bool B
local notation "E" => Both Bool B
local notation "x" => first B Bool (X false)
local notation "y" => first B Bool (X true)
local notation "L" => ⋀[E]^2 (I → E)
local notation "W" => ⋀[B]^2 (I → B)

def records (u : I → E) (s : I → B) := ∀ i, mu (u i) = C (s i)

theorem records_box {u : I → E} {s : I → B} (h : records u s) (n : ℕ) :
    u - vec s ∈ multiples (I → E) (x^n) (y^n) := by
  have he (i : I) : u i - vec («E»:=E) s i ∈ multiples E (x^n) (y^n) := by
    rw [multiple_ideal]
    have hd := diagonal n n (u i)
    rw [h] at hd
    exact hd
  choose a b hab using he
  exact ⟨a,b,funext hab⟩

theorem records_wedge {u v : I → E} {s t : I → B}
    (hu : records u s) (hv : records v t) (n : ℕ) :
    wed E u v - exterior (wed B s t) ∈ multiples (L) (x^n) (y^n) := by
  rw [exterior_wedge]
  exact wed_congr (records_box hu n) (records_box hv n)

theorem marked_wedge [Fintype I] [LinearOrder I] (N : Submodule B (W))
    {u v : I → E} {s t : I → B} (hu : records u s) (hv : records v t) (h : wed B s t ∈ N) :
    wed E u v ∈ marked N := by
  intro n
  have he := (symbol_kernel n _).mpr (records_wedge hu hv n)
  rw [map_sub,sub_eq_zero] at he
  rw [he]
  exact mark_lift N h n

end PlaneDiagonal
namespace PlaneDiagonal

variable {R S : Type} [CommRing R] [CommRing S] {x y p w : R}

theorem raise_pair {z : R} {I : Ideal R}
    (h : z ∈ (Ideal.span {x,y} ⊔ I).radical) (m n : ℕ) :
    z ∈ (Ideal.span {x^m,y^n} ⊔ I).radical := by
  rw [← Ideal.radical_idem (Ideal.span {x^m,y^n} ⊔ I)]
  refine Ideal.radical_mono (sup_le (Ideal.span_le.mpr ?_)
    (le_sup_right.trans Ideal.le_radical)) h
  rintro _ (rfl|hx)
  · exact Ideal.mem_radical_iff.mpr
      ⟨m,Submodule.mem_sup_left (Ideal.subset_span (by simp))⟩
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact Ideal.mem_radical_iff.mpr ⟨n,Submodule.mem_sup_left (Ideal.subset_span (by simp))⟩

theorem raise_two {z : R} (h : z ∈ (Ideal.span {x,y}).radical) (m n : ℕ) :
    ∃ (a : ℕ) (u v : R), z^a = u*x^m + v*y^n := by
  have ht := raise_pair (x:=x) (y:=y) (I:=⊥) (z:=z) (by simpa using h) m n
  rw [sup_bot_eq,Ideal.mem_radical_iff] at ht
  obtain ⟨a,ha⟩ := ht
  obtain ⟨u,v,he⟩ := Ideal.mem_span_pair.mp ha
  exact ⟨a,u,v,he.symm⟩

/-- One parameter is axial or defines a line transverse to the first
axis in the special fiber and to at least one axis integrally. -/
def Cross (x y p w : R) : Prop :=
  w = x ∨ (y ∈ (Ideal.span {x,w} ⊔ Ideal.span {p}).radical ∧
    (y ∈ (Ideal.span {x,w}).radical ∨ x ∈ (Ideal.span {y,w}).radical))

theorem cross_powers (h : Cross x y p w) (k : ℕ) :
    w = x ∨ (∀ n : ℕ, ∃ (m : ℕ) (a b c : R), y^m = a*x^n + b*w^k + p*c) ∧
      ((∀ n : ℕ, ∃ (m : ℕ) (a b : R), y^m = a*x^n + b*w^k) ∨
        (∀ m : ℕ, ∃ (l : ℕ) (d e : R), x^l = d*y^m + e*w^k)) := by
  rcases h with he | ⟨hs,hi⟩
  · exact .inl he
  right
  constructor
  · intro n
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (raise_pair hs n k)
    obtain ⟨t,ht,v,hv,he⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ht
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨m,a,b,c,he.symm⟩
  exact Or.imp (fun h₁ n => raise_two h₁ n k) (fun h₂ n => raise_two h₂ n k) hi

theorem cross_map (f : R →+* S) (h : Cross x y p w) : Cross (f x) (f y) (f p) (f w) := by
  have hm {z a b : R} (hz : z ∈ (Ideal.span {a,b}).radical) :
      f z ∈ (Ideal.span {f a,f b}).radical := by
    obtain ⟨n,u,v,he⟩ := raise_two hz 1 1
    refine Ideal.mem_radical_iff.mpr ⟨n,Ideal.mem_span_pair.mpr ⟨f u,f v,?_⟩⟩
    rw [← map_pow,he,pow_one,pow_one,map_add,map_mul,map_mul]
  rcases h with h₁ | ⟨hs,hi⟩
  · exact .inl (congrArg f h₁)
  refine .inr ⟨?_,hi.imp hm hm⟩
  obtain ⟨m,hm'⟩ := Ideal.mem_radical_iff.mp hs
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm'
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hu
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine Ideal.mem_radical_iff.mpr ⟨m,?_⟩
  rw [← map_pow,← he,map_add,map_add,map_mul,map_mul,map_mul]
  exact Submodule.add_mem_sup (Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩)
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

open PlaneKoszul

theorem cross_generator {P : Type} [AddCommGroup P] [Module R P]
    {d : P →ₗ[R] R} {J : Submodule R (⋀[R]^2 P)}
    (h : Cross x y p w) (k : ℕ) {z : P} (hz : d z = 0)
    {U : ⋀[R]^2 P} (hu : U ∈ J) (he : differential d U = w^k • z) :
    z ∈ (low d).generators x y p J := by
  rcases cross_powers h k with rfl | ⟨h₁,h₂⟩
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨hz,k,U,hu,he⟩)
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨hz,w^k,U,hu,he,h₁,h₂⟩)

end PlaneDiagonal
end
