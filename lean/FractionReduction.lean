module

public import EnlargeSupport

/-!
Change of coefficients on two-denominator principal parts. A quotient
by a principal ideal gives the corresponding quotient on fractions.
The induced map on tensors commutes with lattice inclusion and with
enlargement of support.
-/

@[expose] public section

noncomputable section
namespace PrincipalParts
open Module TensorProduct Support
open scoped TensorProduct
variable {A C D : Type} [CommRing A] [CommRing C] [CommRing D] [Algebra D A] [Algebra D C]

def changeSystem (q : A →+* C) (x y : A) : System x y (H (q x) (q y)) where
  f n := (atLevel (q x) (q y) n).toAddMonoidHom.comp q.toAddMonoidHom
  grow n k a := by
    change atLevel _ _ _ (q _) = atLevel _ _ _ (q _)
    rw [map_mul q,map_pow q,map_mul q,transition]
  vanish n a ha := by
    apply zero_of_num
    obtain ⟨u,v,rfl⟩ := ha
    change q _ ∈ _
    simp only [smul_eq_mul,map_add,map_mul,map_pow]
    exact ⟨_,_,rfl⟩

variable (q : A →ₐ[D] C) (x y : A)
def changeBase : H x y →ₗ[D] H (q x) (q y) :=
  (changeSystem q.toRingHom x y).restrictLift D (by
    intro n r a
    change atLevel (q x) (q y) n (q (r • a)) = r • atLevel _ _ _ (q a)
    rw [map_smul,LinearMap.map_smul_of_tower])

theorem changeBase_value (n : ℕ) (a : A) :
    changeBase q x y (atLevel x y n a) = atLevel (q x) (q y) n (q a) :=
  (changeSystem q.toRingHom x y).value_at n a

theorem changeBase_onto (hq : Function.Surjective q) :
    Function.Surjective (changeBase q x y) := by
  intro z
  obtain ⟨i,a,rfl⟩ := represent (q x) (q y) z
  obtain ⟨a,rfl⟩ := hq a
  exact ⟨_,changeBase_value q x y i a⟩

theorem changeBase_scale (a : A) (z : H x y) :
    changeBase q x y (a • z) = q a • changeBase q x y z := by
  obtain ⟨i,u,rfl⟩ := represent x y z
  rw [← map_smul,smul_eq_mul,changeBase_value,map_mul q,changeBase_value]
  exact map_smul (atLevel (q x) (q y) i) (q a) (q u)

theorem changeBase_zero (hq : Function.Surjective q) (p : A)
    (hk : RingHom.ker q.toRingHom = Ideal.span {p}) (z : H x y) :
    changeBase q x y z = 0 ↔ ∃ w, z = p • w := by
  constructor
  · obtain ⟨n,a,rfl⟩ := represent x y z
    rw [changeBase_value,zero_iff]
    rintro ⟨k,u,v,he⟩
    obtain ⟨u,rfl⟩ := hq u
    obtain ⟨v,rfl⟩ := hq v
    have hd : p ∣ (x*y)^k*a - (x^(n+k)*u+y^(n+k)*v) := by
      rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker]
      change q _ = 0
      simp only [map_sub,map_mul,map_pow,map_add,sub_eq_zero]
      exact he
    obtain ⟨w,hw⟩ := hd
    refine ⟨atLevel x y (n+k) w,?_⟩
    rw [← transition x y n k,sub_eq_iff_eq_add.mp hw,map_add,
      zero_of_num x y (n+k) (a := x^(n+k)*u+y^(n+k)*v) ⟨u,v,rfl⟩,add_zero]
    exact map_smul (atLevel x y (n+k)) p w
  rintro ⟨w,rfl⟩
  have hz : q p = 0 := RingHom.mem_ker.mp (show p ∈ RingHom.ker q.toRingHom by
    rw [hk]; exact Ideal.subset_span (Set.mem_singleton _))
  rw [changeBase_scale,hz,zero_smul]

theorem changeBase_support {f h : A} (U : Enlargement x y f h)
    (U' : Enlargement (q x) (q y) (q f) (q h)) (z : H x y) :
    changeBase q f h (U.fractions z) = U'.fractions (changeBase q x y z) := by
  obtain ⟨i,a,rfl⟩ := represent x y z
  rw [U.value i _ (U.matrix i),changeBase_value,changeBase_value,
    U'.value i _ ((U.matrix i).send q.toRingHom),Change.det_send,map_mul q]
  rfl

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module D V] [Module D W]

def reduceTensor (V : Type) [AddCommGroup V] [Module D V] :
    H x y ⊗[D] V →ₗ[D] H (q x) (q y) ⊗[D] V :=
  TensorProduct.map (changeBase q x y) LinearMap.id

theorem reduceTensor_tmul (n : ℕ) (a : A) (w : V) :
    reduceTensor q x y V (atLevel x y n a ⊗ₜ[D] w) =
      atLevel (q x) (q y) n (q a) ⊗ₜ[D] w := by
  rw [reduceTensor,map_tmul,changeBase_value,LinearMap.id_apply]

theorem reduceTensor_onto (hq : Function.Surjective q) :
    Function.Surjective (reduceTensor q x y V) :=
  TensorProduct.map_surjective (changeBase_onto q x y hq) Function.surjective_id

theorem reduceTensor_inclusion (n : ℕ) (g : V →ₗ[D] W) (z : H x y ⊗[D] (⋀[D]^n V)) :
    reduceTensor q x y _ (onExterior x y n g z) =
      onExterior (q x) (q y) n g (reduceTensor q x y _ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t v =>
    obtain ⟨i,a,rfl⟩ := represent x y t
    rw [onExterior_tmul,reduceTensor_tmul,reduceTensor_tmul,onExterior_tmul]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem reduceTensor_support {f h : A} (U : Enlargement x y f h)
    (U' : Enlargement (q x) (q y) (q f) (q h)) (z : H x y ⊗[D] V) :
    reduceTensor q f h V (U.tensor V z) = U'.tensor V (reduceTensor q x y V z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t v =>
    simp only [Enlargement.tensor,AlgebraTensorModule.map_tmul,reduceTensor,map_tmul,
      LinearMap.id_apply,changeBase_support q x y U U']
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

end PrincipalParts
end
