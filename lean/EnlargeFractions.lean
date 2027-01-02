module

public import SupportedLimit
public import CharacterPairs
public import KoszulStage
public import Mathlib.Tactic.LinearCombination

/-!
Enlargement of support by containment up to radical. The determinant
rule descends to fractions independently of both the relation matrix
and the target index. It composes and is invertible for equal radicals.
-/

@[expose] public section

noncomputable section
namespace Support.Change
open PrincipalParts
variable {A : Type} [CommRing A] {x y f h : A}

theorem determinant_mod (hm : Middle A x y) (e g : Change x y f h) :
    e.det - g.det ∈ multiples A f h := by
  obtain ⟨t,ht,ht'⟩ := hm (g.b-e.b) (e.a-g.a) (by
    simp only [smul_eq_mul]; linear_combination g.first - e.first)
  obtain ⟨s,hs,hs'⟩ := hm (g.d-e.d) (e.c-g.c) (by
    simp only [smul_eq_mul]; linear_combination g.second - e.second)
  refine ⟨-s,t,?_⟩
  simp only [smul_eq_mul] at *
  rw [det,det,sub_eq_iff_eq_add.mp ht',sub_eq_iff_eq_add.mp hs',
    show e.b = g.b-x*t by linear_combination -ht,
    show e.d = g.d-x*s by linear_combination -hs]
  simp only [g.first,g.second]
  ring

theorem same_target {m : ℕ} (hm : Middle A x y)
    (e g : Change x y (f^m) (h^m)) (z : A) :
    atLevel f h m (e.det*z) = atLevel f h m (g.det*z) := by
  rw [← sub_eq_zero,← map_sub,← sub_mul]
  exact zero_of_num _ _ _ (from_coeff (determinant_mod hm e g) z)

theorem later {m k : ℕ} (e : Change x y (f^m) (h^m)) (z : A) :
    atLevel f h (m+k) ((e.trans (powers f h m k)).det*z) =
      atLevel f h m (e.det*z) := by
  rw [det_trans,det_powers,mul_assoc,PrincipalParts.transition]

theorem any_target {m k : ℕ} (hm : Middle A x y)
    (e : Change x y (f^m) (h^m)) (g : Change x y (f^k) (h^k)) (z : A) :
    atLevel f h m (e.det*z) = atLevel f h k (g.det*z) := by
  rw [← later (k:=k) e,← later (k:=m) g]
  generalize e.trans _ = a
  generalize g.trans _ = b
  revert b
  rw [Nat.add_comm k m]
  intro b
  exact same_target hm a b z

end Support.Change
end

noncomputable section
namespace Support
open PrincipalParts
variable {A : Type} [CommRing A] {x y f h : A}

structure Enlargement (x y f h : A) : Prop where
  middle : ∀ n : ℕ, Middle A (x^n) (y^n)
  first : f ∈ (Ideal.span {x,y}).radical
  second : h ∈ (Ideal.span {x,y}).radical

namespace Enlargement
variable (U : Enlargement x y f h)
include U

theorem findLevel (i : ℕ) : ∃ j : ℕ, Nonempty (Change (x^i) (y^i) (f^j) (h^j)) := by
  obtain ⟨r,hr⟩ := U.first
  obtain ⟨s,hs⟩ := U.second
  obtain ⟨a,ha⟩ := PlaneDiagonal.powered_pair hr i
  obtain ⟨b,hb⟩ := PlaneDiagonal.powered_pair hs i
  rw [← pow_mul] at ha hb
  let J := Ideal.span {x^i,y^i}
  have hf : f^(r*a+s*b) ∈ J := by
    rw [pow_add]; exact J.mul_mem_right _ ha
  have hh : h^(r*a+s*b) ∈ J := by
    rw [pow_add]; exact J.mul_mem_left _ hb
  obtain ⟨u,v,he⟩ := Ideal.mem_span_pair.mp hf
  obtain ⟨t,w,hg⟩ := Ideal.mem_span_pair.mp hh
  exact ⟨r*a+s*b,⟨u,v,t,w,he.symm,hg.symm⟩⟩

def index (i : ℕ) := (U.findLevel i).choose
def matrix (i : ℕ) : Change (x^i) (y^i) (f^(U.index i)) (h^(U.index i)) :=
  Classical.choice (U.findLevel i).choose_spec

def part (i : ℕ) : A →ₗ[A] H f h :=
  (atLevel f h (U.index i)).comp (LinearMap.mulLeft A (U.matrix i).det)

theorem part_value (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (a : A) :
    U.part i a = atLevel f h j (e.det*a) :=
  Change.any_target (U.middle i) (U.matrix i) e a

def system : PrincipalParts.System x y (H f h) where
  f i := (U.part i).toAddMonoidHom
  grow i k a := by
    change U.part (i+k) _ = U.part i _
    rw [U.part_value i _ ((Change.powers x y i k).trans (U.matrix (i+k))),
      Change.det_trans,Change.det_powers,mul_assoc]
    rfl
  vanish i a ha := zero_of_num _ _ _ (push_multiples (U.matrix i) ha)

def fractions : H x y →ₗ[A] H f h :=
  U.system.lift fun i r a => (U.part i).map_smul r a

theorem value (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (a : A) :
    U.fractions (atLevel x y i a) = atLevel f h j (e.det*a) := by
  exact (U.system.value_at i a).trans (U.part_value i j e a)

omit U in
theorem refl {X : Enlargement x y x y} (z : H x y) : X.fractions z = z := by
  obtain ⟨n,a,rfl⟩ := represent x y z
  rw [X.value n n (nextPair x y n n le_rfl),nextPair_det,Nat.sub_self,pow_zero,one_mul]

theorem trans {r s : A} (Y : Enlargement f h r s) (Z : Enlargement x y r s) (z : H x y) :
    Y.fractions (U.fractions z) = Z.fractions z := by
  obtain ⟨n,a,rfl⟩ := represent x y z
  rw [U.value n _ (U.matrix n),Y.value _ _ (Y.matrix _),
    Z.value n _ ((U.matrix n).trans (Y.matrix _)),Change.det_trans,mul_assoc]

theorem invert (Y : Enlargement f h x y) :
    Function.Bijective U.fractions := by
  have h₁ : Enlargement x y x y :=
    ⟨U.middle,Ideal.le_radical (Ideal.subset_span (Or.inl rfl)),
      Ideal.le_radical (Ideal.subset_span (Or.inr (Set.mem_singleton _)))⟩
  have h₂ : Enlargement f h f h :=
    ⟨Y.middle,Ideal.le_radical (Ideal.subset_span (Or.inl rfl)),
      Ideal.le_radical (Ideal.subset_span (Or.inr (Set.mem_singleton _)))⟩
  exact ⟨Function.LeftInverse.injective (g:=Y.fractions)
    (fun z => (U.trans Y h₁ z).trans (refl (X:=h₁) z)),
    fun z => ⟨_,(Y.trans U h₂ z).trans (refl (X:=h₂) z)⟩⟩

end Enlargement
end Support
end
