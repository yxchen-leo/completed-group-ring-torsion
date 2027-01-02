module

public import SupportChange
public import PlaneRecovery

/-!
Degree one and two of the Koszul complex of a linear form. The third
term is replaced by its image, spanned by the boundaries of decomposable
triples. For a thickening on which the form vanishes the actual supported
quotient is the exterior square modulo both denominators.
-/

@[expose] public section
noncomputable section
namespace PlaneKoszul

open Module Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
local notation "L" => (⋀[R]^2 P)

def wed (R : Type) [CommRing R] {P : Type} [AddCommGroup P] [Module R P] (s t : P) :=
  exteriorPower.ιMulti R 2 ![s,t]

variable (d : P →ₗ[R] R)

def bracket : P [⋀^Fin 2]→ₗ[R] P where
  toFun z := d (z 0) • z 1 - d (z 1) • z 0
  map_update_add' z i a b := by
    fin_cases i <;> simp [Function.update,add_smul,smul_add] <;> abel
  map_update_smul' z i r a := by
    fin_cases i <;> simp [Function.update,smul_sub,smul_eq_mul,mul_smul,smul_comm r]
  map_eq_zero_of_eq' z i j hij hn := by
    fin_cases i <;> fin_cases j <;> simp_all

def differential : L →ₗ[R] P := exteriorPower.alternatingMapLinearEquiv (bracket d)

theorem wedge (s t : P) :
    differential d (wed R s t) = d s • t - d t • s := by
  rw [differential,wed,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem induction (prop : L → Prop) (w : L) (pure : ∀ u v, prop (wed R u v))
    (zero : prop 0) (add : ∀ u v, prop u → prop v → prop (u + v))
    (smul : ∀ (r : R) u, prop u → prop (r • u)) : prop w := by
  have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2 (M := P))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨a,rfl⟩ := hs
    have ha : ![a 0,a 1] = a := by funext i; fin_cases i <;> rfl
    simpa only [wed,ha] using pure (a 0) (a 1)
  | zero => exact zero
  | add _ _ _ _ hu hv => exact add _ _ hu hv
  | smul r u _ hu => exact smul r u hu

theorem db (w : L) : d (differential d w) = 0 := by
  induction w using PlaneKoszul.induction with
  | pure s t => rw [wedge,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,zero_add]
  | smul r u hu => rw [map_smul,map_smul,hu,smul_zero]

def triple (u v w : P) : L :=
  d u • wed R v w - d v • wed R u w + d w • wed R u v

theorem bc (u v w : P) : differential d (triple d u v w) = 0 := by
  simp only [triple,map_add,map_sub,map_smul,wedge,smul_sub]
  rw [smul_comm (d v) (d u),smul_comm (d w) (d u),smul_comm (d w) (d v)]
  abel

/-- The image in degree two is spanned by the differentials of pure triples. -/
def third := Submodule.span R (Set.range fun z : P × P × P => triple d z.1 z.2.1 z.2.2)

theorem cycle_of_third (w : L) (hw : w ∈ third d) : differential d w = 0 := by
  suffices third d ≤ LinearMap.ker (differential d) from this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact bc _ _ _ _

def low : Support.Low R R P L (third d) where
  d := d
  b := differential d
  c := (third d).subtype
  db := db d
  bc z := cycle_of_third d z z.property

end PlaneKoszul

namespace Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]

/-- The multiples of the two denominators on a module. -/
def multiples (P : Type) [AddCommGroup P] [Module R P] (x y : R) : Submodule R P where
  carrier := {w | ∃ a b : P, w = x • a + y • b}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by rw [smul_add,smul_add]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,b,rfl⟩
    exact ⟨r • a,r • b,by rw [smul_add,smul_comm r x,smul_comm r y]⟩

variable {x y : R}

theorem from_coeff {r : R} (hr : r ∈ multiples R x y) (u : P) :
    r • u ∈ multiples P x y := by
  obtain ⟨a,b,hr⟩ := hr
  exact ⟨a • u,b • u,by rw [hr,add_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul]⟩

theorem multiple_ideal (r : R) : r ∈ multiples R x y ↔ r ∈ Ideal.span {x,y} := by
  rw [Ideal.mem_span_pair]
  change (∃ a b, r = x * a + y * b) ↔ _
  simp only [mul_comm x,mul_comm y,eq_comm]

theorem push_multiples {f h : R} (e : Change x y f h) {v : P} (hv : v ∈ multiples P x y) :
    e.det • v ∈ multiples P f h := by
  obtain ⟨a,b,rfl⟩ := hv
  refine ⟨e.d • a - e.c • b,e.a • b - e.b • a,?_⟩
  rw [smul_add,← mul_smul,← mul_smul,e.adj.1,e.adj.2,sub_smul,sub_smul,smul_sub,smul_sub]
  simp only [mul_comm _ f,mul_comm _ h,mul_smul]
  abel

end Support

namespace Support

open LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]


abbrev Low.H (K : Low R T P L Q) (x y : R) := K.cycles x y ⧸ K.bounds x y

def Low.supportedClass (K : Low R T P L Q) (x y : R) : K.cycles x y →ₗ[R] K.H x y :=
  (K.bounds x y).mkQ

end Support
namespace PlaneKoszul
open Support Module
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
local notation "L" => (⋀[R]^2 P)
variable {d : P →ₗ[R] R} {x y : R}

theorem cover (hd : ∀ u, d u ∈ multiples R x y) (w : L) :
    w ∈ (low d).thickCycles x y := by
  have h : differential d w ∈ multiples P x y := by
    induction w using PlaneKoszul.induction with
    | pure s t => rw [wedge]; exact Submodule.sub_mem _ (from_coeff (hd s) t) (from_coeff (hd t) s)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
  obtain ⟨a,b,h⟩ := h
  exact ⟨-b,a,by rw [smul_neg,sub_neg_eq_add]; exact h⟩

theorem third_le (hd : ∀ u, d u ∈ multiples R x y) :
    third d ≤ multiples L x y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b,c⟩,rfl⟩
  exact Submodule.add_mem _ (Submodule.sub_mem _ (from_coeff (hd a) _) (from_coeff (hd b) _))
    (from_coeff (hd c) _)

theorem thin (hd : ∀ u, d u ∈ multiples R x y) :
    (low d).thickBound x y = multiples L x y := by
  apply le_antisymm
  · rintro _ ⟨a,b,q,rfl⟩
    exact Submodule.add_mem _ ⟨b,-a,by rw [smul_neg,sub_eq_add_neg]⟩ (third_le hd q.property)
  rintro _ ⟨a,b,rfl⟩
  exact ⟨-b,a,0,by simp⟩

theorem computed (hd : ∀ u, d u ∈ multiples R x y) : (low d).thickH x y = ⊤ := by
  have he : (low d).thickCycles x y = ⊤ := top_unique (fun w _ => cover hd w)
  rw [Low.thickH,he,Submodule.map_top,Submodule.range_mkQ]

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 800000

def comparison (hx : IsSMulRegular R x) (ht : Middle R x y) (hp : Middle P x y)
    (hd : ∀ u, d u ∈ multiples R x y) :
    (low d).H x y ≃ₗ[R] (L ⧸ multiples L x y) :=
  ((low d).thickEquiv x y hx ht hp).trans
    ((LinearEquiv.ofEq _ _ (computed hd)).trans
      ((Submodule.topEquiv).trans (Submodule.quotEquivOfEq _ _ (thin hd))))

theorem comparison_apply (hx : IsSMulRegular R x) (ht : Middle R x y) (hp : Middle P x y)
    (hd : ∀ u, d u ∈ multiples R x y) (z : (low d).cycles x y) :
    comparison hx ht hp hd ((low d).supportedClass x y z) =
      (multiples L x y).mkQ z.val.2.2.2 := rfl

end PlaneKoszul
end
