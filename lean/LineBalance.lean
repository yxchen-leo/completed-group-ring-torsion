module

public import LineCoordinates
public import DenseLine

/-!
Ordinary group algebra balance on the line in any power series chart.
Testing scalar and basis-letter relations suffices.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open RingBalance PlaneAlgebra PlaneDiagonal OMA.S_mo_300445 Module
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {J : Type}
    (Γ : Subgroup (Multiplicative (PadicInt p)))
local notation "D" => PadicInt p
local notation "Z" => Multiplicative (PadicInt p)
local notation "S" => MvPowerSeries Unit (PadicInt p)
local notation "Ω" => CompletedMaps.C (PadicInt p) (Multiplicative (PadicInt p))
local notation "Λ" => CyclicAmbient.lineLattice Γ
attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 470000

abbrev lineTensor := Ω ⊗[MonoidAlgebra D Γ] Ω

local instance tensorRing : CommRing (lineTensor Γ) :=
  inferInstanceAs (CommRing (Ω ⊗[MonoidAlgebra D Γ] Ω))

variable (b : Basis J ℤ (CyclicAmbient.lineLattice Γ))
    (q : CompletedMaps.C (PadicInt p) (Multiplicative (PadicInt p)) ≃ₐ[PadicInt p]
      MvPowerSeries Unit (PadicInt p))

def polySet : Set S := q.symm ⁻¹' Set.range (TensorBalance.incl D Γ)

theorem scalar_mem (u : D) : MvPowerSeries.C u ∈ polySet Γ q :=
  ⟨algebraMap D (MonoidAlgebra D Γ) u,
    ((TensorBalance.incl D Γ).commutes u).trans (q.symm.commutes u).symm⟩

theorem element_mem (z : Λ) :
    q (groupElement D (Multiplicative.ofAdd z.val)) ∈ polySet Γ q :=
  ⟨MonoidAlgebra.of D Γ ⟨_,z.property⟩,
    (MonoidAlgebra.lift_of ((TensorBalance.elementHom D).comp Γ.subtype)
      ⟨_,z.property⟩).trans (q.symm_apply_apply _).symm⟩

def letter : Multiplicative (CyclicAmbient.lineLattice Γ) →* S :=
  q.toAlgHom.toMonoidHom.comp ((TensorBalance.elementHom D).comp
    (AddMonoidHom.toMultiplicative (CyclicAmbient.lineLattice Γ).subtype.toAddMonoidHom))

local notation "J₀" => Set.range (MvPowerSeries.C : D →+* S) ∪
  Set.range (letter Γ q ∘ Multiplicative.ofAdd ∘ b)

theorem basis_agree {T : Type} [CommRing T] (l r : S →+* T) (h : Agree l r (J₀)) :
    Agree l r (polySet Γ q) := by
  have hc (u : D) : l (algebraMap D S u) = r (algebraMap D S u) :=
    h _ (Or.inl (Set.mem_range_self u))
  have hg := agree_letters b (l.toMonoidHom.comp (letter Γ q)) (r.toMonoidHom.comp (letter Γ q))
    (fun i => h _ (Or.inr (Set.mem_range_self i)))
  let f := q.toAlgHom.comp (TensorBalance.incl D Γ)
  have he (x : MonoidAlgebra D Γ) : l (f x) = r (f x) :=
    MonoidAlgebra.induction_on (motive := fun z => l (f z) = r (f z)) x
      (fun g => (congrArg (fun u => l (q u))
        (MonoidAlgebra.lift_of ((TensorBalance.elementHom D).comp Γ.subtype) g)).trans
          ((hg ⟨g.val.toAdd,g.property⟩).trans (congrArg (fun u => r (q u))
            (MonoidAlgebra.lift_of ((TensorBalance.elementHom D).comp Γ.subtype) g).symm)))
      (fun x y hx hy => (map_add (l.comp f.toRingHom) x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add (r.comp f.toRingHom) x y).symm))
      (fun c y hy => by rw [map_smul,Algebra.smul_def,map_mul,map_mul,hy,hc])
  rintro x ⟨a,ha⟩
  have ha' : f a = x := (congrArg q ha).trans (q.apply_symm_apply x)
  exact ha' ▸ he a

def L : S →+* lineTensor Γ :=
  (lft (MonoidAlgebra D Γ) Ω).comp q.symm.toRingEquiv.toRingHom
def R : S →+* lineTensor Γ :=
  (rgt (MonoidAlgebra D Γ) Ω).comp q.symm.toRingEquiv.toRingHom

theorem line_balance :
    Presents (A:=S) (E:=lineTensor Γ) (L Γ q) (R Γ q) (J₀) := by
  have h := (canonical (MonoidAlgebra D Γ) Ω).rename q.symm.toRingEquiv
  refine h.change ?_ (fun l r => basis_agree Γ b q l r)
  rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
  · exact h.same _ (scalar_mem Γ q a)
  exact h.same _ (element_mem Γ q (b i))

end CyclicKoszul
end
