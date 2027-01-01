module

public import GeneratorIndex

/-!
# The integral product subgroup and its uniform index
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct
variable {p b : ℕ} [hp : Fact p.Prime]
  {V D : Type} [CommGroup V] [CommGroup D]

variable (z : Time p b → D) (g : Fin 6 → V) (t : D)

abbrev Idx (p b : ℕ) := Fin 6 × Fin (d p b)

def basisCol (p b : ℕ) (g : Fin 6 → V) (i : Idx p b) : U p b V :=
  col (i.2.val : Slot p b) (g i.1)

def lattice (p b : ℕ) (g : Fin 6 → V) :=
  Subgroup.closure (Set.range (basisCol p b g))

def back := (translations z g t).map (MonoidHom.snd _ _)

def extended := (lattice p b g).prod (back z g t)

omit hp in
theorem basis_mem (i : Idx p b) : basisCol p b g i ∈ lattice p b g :=
  Subgroup.subset_closure (Set.mem_range_self i)

theorem col_mem (i : Fin 6) (k : Slot p b) : col k (g i) ∈ lattice p b g :=
  from_basis (g i) _ (fun j => basis_mem g (i,j)) k

theorem column_mem (x : V) (hx : x ∈ Subgroup.closure (Set.range g)) (k : Slot p b) :
    col k x ∈ lattice p b g :=
  (Subgroup.closure_le ((lattice p b g).comap (col k))).mpr
    (show Set.range g ⊆ _ from fun _ ⟨i,hi⟩ => hi ▸ col_mem g i k) hx

theorem pack_mem : pack p b g ∈ lattice p b g :=
  (lattice p b g).prod_mem fun i _ => col_mem g i _

theorem lattice_stable (u : PT p b) (v : U p b V) (hv : v ∈ lattice p b g) :
    action u v ∈ lattice p b g :=
  (Subgroup.closure_le ((lattice p b g).comap (action (V := V) u).toMonoidHom)).mpr
    (show Set.range (basisCol p b g) ⊆ _ from by
      rintro _ ⟨i,rfl⟩
      exact Subgroup.mem_comap.mpr (by
        rw [MulEquiv.coe_toMonoidHom,basisCol,act_col]
        exact col_mem _ _ _)) hv

theorem fst_mem (a : S p b V D) (h : a ∈ generated z g t) : a.left.1 ∈ lattice p b g :=
  Subgroup.closure_induction (p := fun y _ => y.left.1 ∈ lattice p b g)
    (fun _ hy => (Set.mem_insert_iff.mp hy).elim
      (fun e => e.symm ▸ (show (X V z).left.1 ∈ lattice p b g from (lattice p b g).one_mem))
      (fun e => (Set.mem_singleton_iff.mp e).symm ▸
        (show (Y p b g t).left.1 ∈ lattice p b g from pack_mem g)))
    (lattice p b g).one_mem
    (fun y _ _ _ h₁ h₂ => (lattice p b g).mul_mem h₁ (lattice_stable g y.right _ h₂))
    (fun y _ hy => lattice_stable g y.right⁻¹ _ ((lattice p b g).inv_mem hy)) h

theorem translations_le : translations z g t ≤ extended z g t :=
  fun x hx => ⟨fst_mem z g t (inl x) hx,Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩

def inBasis (p b : ℕ) (D : Type) [CommGroup D] (g : Fin 6 → V) (i : Idx p b) :=
  front p b V D (basisCol p b g i)

theorem inBasis_mem (i : Idx p b) : inBasis p b D g i ∈ extended z g t :=
  ⟨basis_mem g i, (back z g t).one_mem⟩

omit hp in
theorem lattice_front (x : U p b V) (hx : x ∈ lattice p b g) :
    front p b V D x ∈ Subgroup.closure (Set.range (inBasis p b D g)) :=
  (Subgroup.closure_le ((Subgroup.closure (Set.range (inBasis p b D g))).comap
    (front p b V D))).mpr (show Set.range (basisCol p b g) ⊆ _ from by
      rintro _ ⟨i,rfl⟩
      exact Subgroup.mem_comap.mpr (Subgroup.subset_closure ⟨i,rfl⟩)) hx

theorem representatives :
    extended z g t ≤ translations z g t ⊔ Subgroup.closure (Set.range (inBasis p b D g)) := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := Subgroup.mem_map.mp (show x.2 ∈ back z g t from hx.2)
  exact Subgroup.mem_sup.mpr ⟨y,hy,front p b V D (x.1/y.1),
    lattice_front g _ ((lattice p b g).div_mem hx.1 (translations_le z g t hy).1),
    Prod.ext (mul_div_cancel _ _) ((mul_one y.2).trans eq)⟩

def cost (p b : ℕ) : ℕ := 6 * d p b * (b+2)

theorem cost_ge : b+2 ≤ cost p b := by
  have hd : 0 < d p b := Nat.sub_pos_of_lt (w_lt p b)
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hd)

theorem uniform_index (hN : 6 ≤ N p b) :
    ((translations z g t).subgroupOf (extended z g t)).index ∣ p ^ cost p b := by
  have he (i : Idx p b) : inBasis p b D g i ^ (p^(b+2)) ∈ translations z g t := by
    rw [inBasis,← map_pow]
    exact pure z g t hN _ (Subgroup.subset_closure (Set.mem_range_self i.1)) _
  simpa only [Idx,Fintype.card_prod,Fintype.card_fin,← pow_mul,cost,
    Nat.mul_comm (b+2)] using index_bound _ _ (translations_le z g t)
      (inBasis p b D g) (inBasis_mem z g t) he (representatives z g t)

theorem finite_index (hN : 6 ≤ N p b) :
    ((translations z g t).subgroupOf (extended z g t)).FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.out.ne_zero) (uniform_index z g t hN)⟩

theorem generated_fg : Group.FG (generated z g t) :=
  (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr
    ⟨{X V z,Y p b g t},rfl,by simp⟩)

def projection (H : Subgroup (S p b V D)) : H →* PT p b :=
  rightHom.comp H.subtype

def kernelEquiv (H : Subgroup (S p b V D)) :
    H.comap inl ≃* (projection H).ker where
  toFun x := ⟨⟨inl x.val,x.property⟩,rfl⟩
  invFun y := ⟨y.val.val.left,show inl y.val.val.left ∈ H from
    (show inl y.val.val.left = y.val.val from
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp y.property).symm).symm ▸ y.val.property⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Subtype.ext
    (SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp y.property).symm))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul inl _ _))

theorem translations_fg : Group.FG (translations z g t) := by
  let := generated_fg z g t
  exact Group.fg_of_surjective (f := (kernelEquiv (generated z g t)).symm.toMonoidHom)
    (kernelEquiv (generated z g t)).symm.surjective

theorem back_fg : Group.FG (back z g t) := by
  let := translations_fg z g t
  exact Group.fg_of_surjective ((MonoidHom.snd (U p b V) (E p b D)).subgroupMap_surjective
    (translations z g t))

omit hp in
theorem lattice_eval (v : U p b V) (h : v ∈ lattice p b g) (k : Slot p b) :
    v k ∈ Subgroup.closure (Set.range g) := by
  let R := Subgroup.closure (Set.range g)
  have he (i : Idx p b) : basisCol p b g i k ∈ R := by
    have hi : g i.1 ∈ R := Subgroup.subset_closure (Set.mem_range_self _)
    rw [basisCol,col_apply]
    exact R.div_mem (by split <;> first | exact hi | exact R.one_mem) (by split <;> first | exact hi | exact R.one_mem)
  exact Subgroup.closure_induction (k := Set.range (basisCol p b g)) (p := fun u _ => u k ∈ R)
    (fun _ ⟨i,hi⟩ => hi ▸ he i) R.one_mem (fun _ _ _ _ => R.mul_mem)
    (fun _ _ => R.inv_mem) h

def restrictColumns (p b : ℕ) (g : Fin 6 → V) :
    (Fin (d p b) → ↥(Subgroup.closure (Set.range g))) →* U p b V :=
  (columns p b).comp (MonoidHom.mk' (fun f i => (f i).val) (fun _ _ => rfl))

theorem restrict_inj : Function.Injective (restrictColumns p b g) :=
  columns_inj.comp (fun _ _ e => funext (fun i => Subtype.ext (congrFun e i)))

theorem restrict_range : (restrictColumns p b g).range = lattice p b g := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨f,rfl⟩
    exact (lattice p b g).prod_mem (t := Finset.univ) fun i _ =>
      column_mem g _ (f i).property (i.val : Slot p b)
  rintro _ ⟨i,rfl⟩
  let x : ↥(Subgroup.closure (Set.range g)) :=
    ⟨g i.1,Subgroup.subset_closure (Set.mem_range_self _)⟩
  refine ⟨Pi.mulSingle i.2 x, ?_⟩
  exact (congrArg (columns p b) (show
    (fun j => ((Pi.mulSingle i.2 x : Fin (d p b) → _) j).val) = Pi.mulSingle i.2 (g i.1) from
      funext fun j => by simp only [Pi.mulSingle_apply,apply_ite Subtype.val]; rfl)).trans
    (columns_single i.2 _)

end

end TwoGenerators
