module

public import GridCycle
public import ExplicitModule

/-!
The primitive vector for the unique index pair in rank six. The sign
is fixed by the orientation of the two-open complex. Compute its exact
period and a retraction modulo relations on the saturated submodule.
-/

@[expose] public section

noncomputable section
namespace PowerPlane
open AxisWedges
variable (p k : ℕ) [Fact p.Prime]
local notation "D" => PadicInt p
local notation "V" => ((Fin 2 → D) × (Fin 2 → D))
local notation "E" => (⋀[D]^2 V)
local notation "a" => same k
local notation "C" => AxisWedges.rel p (same k)

def onlyPair : AxisWedges.Pairs 2 := ⟨(0,1),by decide⟩

def gen : E := prim p a onlyPair

def readGen : E →ₗ[D] D := mixed p a onlyPair

theorem unique_lift (x : Pairs 2 → D) : lift p a x = x onlyPair • gen p k := by
  let : Unique (Pairs 2) := pairTwo
  rw [lift,Fintype.linearCombination_apply,Fintype.sum_unique]
  rfl

theorem period (r : D) : r • gen p k ∈ C ↔ (p:D)^k ∣ r := by
  rw [span_iff]
  constructor
  · rintro ⟨x,y,he⟩
    have hv := congrArg (seeV p a) he
    rw [map_add,v_zero,zero_add,v_read,map_smul] at hv
    have hh := congrFun hv onlyPair
    change scale p a onlyPair * y onlyPair = r * mixed p a onlyPair (prim p a onlyPair) at hh
    simp only [scale,same,min_self,mixed_prim,ite_true,mul_one] at hh
    exact ⟨y onlyPair,hh.symm⟩
  rintro ⟨s,rfl⟩
  exact ⟨0,fun _ => s,by rw [map_zero,zero_add,unique_lift];simp only [scale,same,min_self]⟩

theorem remainder (z : E) (n : ℕ) (hn : 0 < n) (hz : n • z ∈ C) :
    z - readGen p k z • gen p k ∈ C := by
  have h := project p a z n hn hz
  rw [unique_lift] at h
  have h' : z - readGen p k z • gen p k = horizontal p (seeH p z) :=
    sub_eq_iff_eq_add.mpr h.symm
  rw [h',span_iff]
  exact ⟨seeH p z,0,by simp; exact map_zero _⟩


open PlaneKoszul

theorem gen_eq : gen p k =
    primitiveTop ((p:D)^k) (U p (n:=2) 0) (U p 1) (Z p 0) (Z p 1) := by
  simp only [gen,prim,onlyPair,PairFactors.primitive,same,max_self,min_self,Nat.sub_self,pow_zero,
    primitiveTop]
  change _ • wed D _ _ + -wed D _ _ + -wed D _ _ = _
  rw [wed_neg D (U p 0) (Z p (n:=2) 1)]
  abel

def Hcol (i : Fin 2) : Tail 2 → D := Pi.basisFun D _ (.inl i)
def Zcol (i : Fin 2) : Tail 2 → D := Pi.basisFun D _ (.inr i)

theorem split_h (i : Fin 2) : split p 2 (Hcol p i) = U p i := by
  apply Prod.ext
  · funext j
    change Hcol p i (.inl j) = (Pi.single i (1:D) : Fin 2 → D) j
    simp [Hcol,Pi.basisFun_apply,Pi.single_apply]
  funext j
  change Hcol p i (.inr j) = 0
  simp [Hcol,Pi.basisFun_apply]

theorem split_z (i : Fin 2) : split p 2 (Zcol p i) = Z p i := by
  apply Prod.ext
  · funext j
    change Zcol p i (.inl j) = 0
    simp [Zcol,Pi.basisFun_apply]
  funext j
  change Zcol p i (.inr j) = (Pi.single i (1:D) : Fin 2 → D) j
  simp [Zcol,Pi.basisFun_apply,Pi.single_apply]

def vector := primitiveTop ((p:D)^k) (Hcol p 0) (Hcol p 1) (Zcol p 0) (Zcol p 1)

theorem gen_vector : (PlaneLines.square (split p 2)).symm (gen p k) = vector p k := by
  apply (PlaneLines.square (split p 2)).injective
  rw [LinearEquiv.apply_symm_apply,gen_eq]
  simp only [vector,primitiveTop,map_add,map_sub,map_smul,PlaneLines.square_pair,split_h,split_z]

end PowerPlane
end
