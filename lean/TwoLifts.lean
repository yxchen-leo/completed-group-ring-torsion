module

public import PureColumns

/-!
# The two lifts, their commutator and the translation kernel
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT SemidirectProduct
variable {p b : ℕ} [hp : Fact p.Prime]
  {V D : Type} [CommGroup V] [CommGroup D]

abbrev U (p b : ℕ) (V : Type) := Slot p b → V
abbrev E (p b : ℕ) (D : Type) := (Time p b → D) × D
abbrev L (p b : ℕ) (V D : Type) := U p b V × E p b D

def move : PT p b →* MulAut (L p b V D) where
  toFun g := MulEquiv.prodCongr (action g) (MulEquiv.prodCongr (rotate g) (.refl _))
  map_one' := MulEquiv.ext fun x => Prod.ext
    (congrArg (fun z : MulAut (U p b V) => z x.1) (map_one action))
    (Prod.ext (congrArg (fun z : MulAut (Time p b → D) => z x.2.1) (map_one rotate)) rfl)
  map_mul' g h := MulEquiv.ext fun x => Prod.ext
    (congrArg (fun z : MulAut (U p b V) => z x.1) (map_mul action g h))
    (Prod.ext (congrArg (fun z : MulAut (Time p b → D) => z x.2.1) (map_mul rotate g h)) rfl)

abbrev S (p b : ℕ) [Fact p.Prime] (V D : Type) [CommGroup V] [CommGroup D] :=
  SemidirectProduct (L p b V D) (PT p b) move

def X (V : Type) [CommGroup V] (z : Time p b → D) : S p b V D := ⟨(1,z,1),A p b⟩

def Y (p b : ℕ) [Fact p.Prime] (g : Fin 6 → V) (t : D) : S p b V D :=
  ⟨(pack p b g,1,t), B p b⟩

variable (z : Time p b → D) (g : Fin 6 → V) (t : D)

def generated : Subgroup (S p b V D) := Subgroup.closure {X V z,Y p b g t}

def translations : Subgroup (L p b V D) := (generated z g t).comap inl

def front (p b : ℕ) (V D : Type) [CommGroup V] [CommGroup D] :
    U p b V →* L p b V D := MonoidHom.inl _ _

def purePart : Subgroup (U p b V) := (translations z g t).comap (front p b V D)

theorem x_mem : X V z ∈ generated z g t :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem y_mem : Y p b g t ∈ generated z g t :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem right_pow (a : S p b V D) (n : ℕ) : (a^n).right = a.right ^ n :=
  map_pow rightHom a n

theorem lift_element (u : PT p b) : ∃ a ∈ generated z g t, a.right = u :=
  ⟨_,(generated z g t).mul_mem ((generated z g t).pow_mem (x_mem z g t) u.i.val)
    ((generated z g t).pow_mem (y_mem z g t) u.j.val),
    (congrArg₂ (· * ·) (right_pow _ _) (right_pow _ _)).trans (generate u)⟩

theorem cancel_right (a y : S p b V D) (h : a.right = y.right) :
    a / y = inl (a.left / y.left) :=
  div_eq_iff_eq_mul.mpr (SemidirectProduct.ext
    (by simp only [mul_left,left_inl,right_inl,map_one,MulAut.one_apply,div_mul_cancel])
    (h.trans (one_mul _).symm))

theorem conjugate (a : S p b V D) (x : L p b V D) :
    a * inl x / a = inl (move a.right x) :=
  div_eq_iff_eq_mul.mpr (SemidirectProduct.ext
    (by simp only [mul_left,left_inl,right_inl,map_one,MulAut.one_apply,mul_comm])
    ((mul_one _).trans (one_mul _).symm))

theorem stable (u : PT p b) (v : U p b V) (h : v ∈ purePart z g t) :
    action u v ∈ purePart z g t := by
  obtain ⟨a,ha,rfl⟩ := lift_element z g t u
  have hh : inl (move a.right (front p b V D v)) ∈ generated z g t :=
    (conjugate a (front p b V D v)) ▸ (generated z g t).div_mem
      ((generated z g t).mul_mem ha h) ha
  have hm : move a.right (front p b V D v) = front p b V D (action a.right v) :=
    Prod.ext rfl (Prod.ext (map_one (rotate a.right)) rfl)
  exact (show inl (front p b V D (action a.right v)) ∈ generated z g t from hm ▸ hh)

theorem fst_mul (a y : S p b V D) :
    (a*y).left.1 = a.left.1 * action a.right y.left.1 := rfl

theorem fst_X_pow (n : ℕ) : ((X V z)^n).left.1 = 1 :=
  Nat.rec (motive := fun i => ((X V z)^i).left.1 = 1)
    (by rw [pow_zero,one_left,Prod.fst_one]) (fun i ih => by
      rw [pow_succ,fst_mul,ih,show (X V z).left.1 = 1 from rfl,map_one,mul_one]) n

def word : L p b V D :=
  (Y p b g t * X V z).left / ((X V z)^r p * Y p b g t).left

theorem word_eq :
    Y p b g t * X V z / ((X V z)^r p * Y p b g t) = inl (word z g t) :=
  cancel_right _ _ (by rw [mul_right,mul_right,right_pow]; exact commute_generators)

theorem word_mem : word z g t ∈ translations z g t :=
  show inl (word z g t) ∈ generated z g t from
    (word_eq z g t) ▸ (generated z g t).div_mem
      ((generated z g t).mul_mem (y_mem z g t) (x_mem z g t))
      ((generated z g t).mul_mem ((generated z g t).pow_mem (x_mem z g t) _) (y_mem z g t))

theorem word_front : (word z g t).1 =
    pack p b g / action (A p b ^ r p) (pack p b g) := by
  rw [word,Prod.fst_div,fst_mul,fst_mul, fst_X_pow,right_pow,show (X V z).left.1 = 1 from rfl,
    map_one,mul_one,one_mul]
  rfl

theorem still_A (u : L p b V D) : (move (A p b) u).2 = u.2 :=
  Prod.ext (funext (fun k => congrArg u.2.1 ((congrArg (· + k) neg_zero).trans (zero_add k)))) rfl

theorem strip (u : L p b V D) (hu : u ∈ translations z g t) :
    action (A p b) u.1 / u.1 ∈ purePart z g t := by
  have hh : move (A p b) u ∈ translations z g t :=
    show inl (move (X V z).right u) ∈ generated z g t from
      (conjugate (X V z) u) ▸ (generated z g t).div_mem
        ((generated z g t).mul_mem (x_mem z g t) hu) (x_mem z g t)
  have he : move (A p b) u / u = front p b V D (action (A p b) u.1 / u.1) :=
    Prod.ext rfl (by rw [Prod.snd_div,still_A,div_self']; rfl)
  exact show front p b V D _ ∈ translations z g t from
    he ▸ (translations z g t).div_mem hh hu

theorem pure_pack : pack p b g ^ (p^2) ∈ purePart z g t :=
  twice _ (stable z g t) g
    (by rw [← word_front z g t]; exact strip z g t _ (word_mem z g t))

theorem pure (hN : 6 ≤ N p b) (x : V) (hx : x ∈ Subgroup.closure (Set.range g))
    (k : Slot p b) :
    col k x ^ (p^(b+2)) ∈ purePart z g t :=
  pure_column _ (stable z g t) hN g (pure_pack z g t) x hx k

end

end TwoGenerators
