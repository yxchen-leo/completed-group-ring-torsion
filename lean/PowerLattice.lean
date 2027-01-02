module

public import PowerProducts
public import CyclicProjection

/-!
The dense lattice with prescribed p-power multipliers on horizontal
generators. Its word map is injective by independence of powers, including
when some of the exponents vanish.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open Module PlaneDiagonal
variable {p n : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p

def basis (n : ℕ) : Basis (Index n) ℤ (Word n) := Pi.basisFun ℤ _

theorem basis_entry (i j : Index n) : basis n i j = if j = i then 1 else 0 := by
  simp [basis,Pi.single_apply]

@[simp] theorem r_zero (p : ℕ) (a : Fin n → ℕ) (x : Word n) : r p a x 0 = x (.inl false) := rfl

@[simp] theorem r_succ (p : ℕ) (a : Fin n → ℕ) (x : Word n) (i : Fin n) :
    r p a x i.succ = (p : ℤ)^(a i) * x (.inr (.inl i)) + x (.inr (.inr i)) := by
  simp [r]

@[simp] theorem s_zero (x : Word n) : s n x 0 = x (.inl true) := rfl

@[simp] theorem s_succ (x : Word n) (i : Fin n) : s n x i.succ = x (.inr (.inr i)) := by simp [s]

variable (t : PadicInt p) (a : Fin n → ℕ)

theorem axes (i : Bool) : embed t a (basis n (.inl i)) = coordAxis p i := by
  cases i <;> apply Prod.ext <;>
    simp [embed,Fintype.linearCombination_apply,Fin.sum_univ_succ,basis_entry,coordAxis]

theorem u_image (i : Fin n) :
    embed t a (basis n (.inr (.inl i))) = ((p : D)^(a i) * A t n i.succ,0) := by
  apply Prod.ext <;>
    simp [embed,Fintype.linearCombination_apply,Fin.sum_univ_succ,basis_entry,zsmul_eq_mul]

theorem w_image (i : Fin n) :
    embed t a (basis n (.inr (.inr i))) = (A t n i.succ,B t n i.succ) := by
  apply Prod.ext <;>
    simp [embed,Fintype.linearCombination_apply,Fin.sum_univ_succ,basis_entry,zsmul_eq_mul]

theorem first_zero (h : Independent t n) (x : Word n) :
    (embed t a x).1 = 0 ↔ r p a x = 0 := evalA_zero t h _

theorem second_zero (h : Independent t n) (x : Word n) :
    (embed t a x).2 = 0 ↔ s n x = 0 := evalB_zero t h _

theorem embed_injective (h : Independent t n) : Function.Injective (embed t a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hr := (first_zero t a h x).mp (congrArg Prod.fst hx)
  have hs := (second_zero t a h x).mp (congrArg Prod.snd hx)
  funext i
  rcases i with (i|i|i)
  · cases i
    · exact congrFun hr 0
    exact congrFun hs 0
  · have hz := congrFun hr i.succ
    simp only [r_succ,Pi.zero_apply,← s_succ,hs,add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))
  simpa using congrFun hs i.succ

theorem embed_dense : DenseRange (embed t a) := by
  have hd : DenseRange (Int.cast : ℤ → D) := PadicInt.denseRange_intCast
  refine (hd.prodMap hd).mono ?_
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact ⟨x • basis n (.inl false) + y • basis n (.inl true),by
    rw [map_add,map_zsmul,map_zsmul,axes,axes]
    simp [coordAxis,Prod.smul_mk]⟩

theorem rank_word (n : ℕ) : finrank ℤ (Word n) = 2 + 2 * n := by
  simp [Word,Index,Tail,two_mul]

end PowerPlane
end
