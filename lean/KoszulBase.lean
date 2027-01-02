module

public import PlaneTensor
public import RegularBlocks
public import LocalClearing

/-!
Change of coefficients, including the degree-three image, in a finite
coordinate model of the Koszul complex. The final two tests descend
cycles over local charts to annihilators over the original ring.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul PlaneTensor Module
variable {R S I : Type} [CommRing R] [CommRing S] (f : R →+* S)
local notation "U" => I → R
local notation "V" => I → S
local notation "L" => ⋀[R]^2 (I → R)
local notation "L'" => ⋀[S]^2 (I → S)

def vectors : Extend f U V where
  map :=
    { toFun := fun x => f ∘ x
      map_zero' := funext (fun _ => map_zero f)
      map_add' a b := funext (fun i => map_add f (a i) (b i)) }
  smul r v := funext (fun i => map_mul f r (v i))

theorem vectors_apply (u : U) (i : I) : (vectors f).map u i = f (u i) := rfl

theorem vector_basis [Fintype I] (j : I) :
    (vectors f).map (Pi.basisFun R I j) = Pi.basisFun S I j := by
  classical
  ext i
  simp only [vectors_apply,Pi.basisFun_apply,Pi.single_apply]
  split <;> simp

def wedges : Extend f L L' :=
  letI := f.toAlgebra
  { map := (exterior (B:=R) (I:=I) (E:=S)).toAddMonoidHom
    smul := fun r u => (map_smul (exterior (B:=R) (I:=I) (E:=S)) r u).trans
      (IsScalarTower.algebraMap_smul S r _).symm }

theorem wedge_map (u v : U) :
    (wedges f).map (wed R u v) = wed S ((vectors f).map u) ((vectors f).map v) := by
  let := f.toAlgebra
  exact exterior_wedge (E:=S) u v

theorem wedge_basis [Fintype I] [LinearOrder I] (j : Set.powersetCard I 2) :
    (wedges f).map ((Pi.basisFun R I).exteriorPower 2 j) =
      (Pi.basisFun S I).exteriorPower 2 j := by
  let := f.toAlgebra
  exact exterior_basis (B:=R) (E:=S) j

variable [Fintype I]

def form (a : I → R) : (I → R) →ₗ[R] R := Fintype.linearCombination R a

theorem form_vectors (a u : U) :
    form (f ∘ a) ((vectors f).map u) = f (form a u) := by
  simp only [form,Fintype.linearCombination_apply,vectors_apply,Function.comp_apply,smul_eq_mul,
    map_sum,map_mul]

theorem diff_wedges (a : U) (w : L) :
    differential (form (f ∘ a)) ((wedges f).map w) =
      (vectors f).map (differential (form a) w) := by
  induction w using PlaneKoszul.induction with
  | pure u v =>
    rw [wedge_map,wedge,wedge,map_sub,(vectors f).smul,(vectors f).smul,
      form_vectors,form_vectors]
  | zero => simp
  | add _ _ h h' => rw [map_add,map_add,map_add,map_add,h,h']
  | smul r _ h => rw [(wedges f).smul,map_smul,map_smul,(vectors f).smul,h]

theorem triple_vectors (a u v w : U) :
    triple (form (f ∘ a)) ((vectors f).map u) ((vectors f).map v) ((vectors f).map w) =
    (wedges f).map (triple (form a) u v w) := by
  simp only [triple,form_vectors,map_add,map_sub,(wedges f).smul,wedge_map]

section Test
variable {P M : Type} [AddCommGroup P] [Module S P] [AddCommGroup M] [Module S M]
  {N : Submodule S M} {s : Set P}
omit [Fintype I] in
theorem on_span (g : P → M) (hadd : ∀ a b, g (a+b) = g a + g b)
    (hsmul : ∀ (r : S) a, g (r • a) = r • g a)
    (h : ∀ a ∈ s, g a ∈ N) : ∀ a ∈ Submodule.span S s, g a ∈ N := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem _ he => exact h _ he
  | zero =>
    have he := hsmul 0 0
    rw [zero_smul,zero_smul] at he
    rw [he]
    exact N.zero_mem
  | add _ _ _ _ hx hy => rw [hadd]; exact N.add_mem hx hy
  | smul _ _ _ hx => rw [hsmul]; exact N.smul_mem _ hx
end Test

omit [Fintype I] in
theorem sq_span {S : Type} [CommRing S] {P : Type} [AddCommGroup P] [Module S P]
    {N : Submodule S (⋀[S]^2 P)} {s : Set P}
    (h : ∀ u ∈ s, ∀ v ∈ s, wed S u v ∈ N) :
    square (Submodule.span S s) ≤ N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  refine on_span (fun u => wed S u b) (fun _ _ => wed_add _ _ _ _)
    (fun _ _ => wed_smul _ _ _ _) ?_ a ha
  intro u hu
  exact on_span (wed S u) (wed_add' S u) (fun _ _ => wed_smul' _ _ _ _) (h u hu) b hb

omit [Fintype I] in
theorem square_image (N : Submodule R U) :
    square ((vectors f).image N) ≤ (wedges f).image (square N) := by
  apply sq_span
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [← wedge_map]
  exact Extend.mem_image _ (in_sq ha hb)

variable [LinearOrder I]

theorem diff_range (a : U) :
    (differential (form (f ∘ a))).range ≤ (vectors f).image (differential (form a)).range := by
  rintro _ ⟨w,rfl⟩
  have hh : w ∈ (wedges f).image ⊤ := by
    rw [(wedges f).image_top _ _ (wedge_basis f)]
    exact Submodule.mem_top
  refine on_span (differential (form (f ∘ a))) (map_add _) (map_smul _) ?_ w hh
  rintro _ ⟨z,_,rfl⟩
  rw [diff_wedges]
  exact (vectors f).mem_image ⟨z,rfl⟩

omit [LinearOrder I] in
theorem third_image (a : U) :
    third (form (f ∘ a)) ≤ (wedges f).image (third (form a)) := by
  let d := form (f ∘ a)
  have hv (v : V) : v ∈ (vectors f).image ⊤ := by
    rw [(vectors f).image_top _ _ (vector_basis f)]
    exact Submodule.mem_top
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,v,w⟩,rfl⟩
  refine on_span (fun i => triple d i v w) ?_ ?_ ?_ u (hv u)
  · intro x y
    simp only [triple,wed_add,map_add,smul_add,add_smul]
    abel
  · intro r x
    simp only [triple,wed_smul,map_smul,smul_eq_mul]
    module
  rintro _ ⟨x,_,rfl⟩
  refine on_span (fun i => triple d ((vectors f).map x) i w) ?_ ?_ ?_ v (hv v)
  · intro u v
    simp only [triple,wed_add,wed_add',map_add,smul_add,add_smul]
    abel
  · intro r u
    simp only [triple,wed_smul,wed_smul',map_smul,smul_eq_mul]
    module
  rintro _ ⟨y,_,rfl⟩
  refine on_span (fun i => triple d ((vectors f).map x) ((vectors f).map y) i)
    ?_ ?_ ?_ w (hv w)
  · intro u v
    simp only [triple,wed_add',map_add,smul_add,add_smul]
    abel
  · intro r u
    simp only [triple,wed_smul',map_smul,smul_eq_mul]
    module
  rintro _ ⟨z,_,rfl⟩
  unfold d
  rw [triple_vectors]
  exact (wedges f).mem_image (triple_mem _ _ _ _)

omit [Fintype I] [LinearOrder I] in
theorem Extend.image_mono {f : R →+* S} {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module S Q] (e : Extend f P Q) {N N' : Submodule R P} (h : N ≤ N') :
    e.image N ≤ e.image N' :=
  Submodule.span_mono (Set.image_mono h)

variable {f} {M : Submonoid R} {J : Ideal R}

omit [LinearOrder I] in
theorem Chart.vector_descent (h : Chart f M J)
    {N : Submodule R U} (hn : ∀ t ∈ J, ∀ u, t • u ∈ N)
    {z : U} (hz : (vectors f).map z ∈ (vectors f).image N) : z ∈ sat M N :=
  (vectors f).descend h _ _ (vector_basis f) hn hz

theorem Chart.wedge_descent (h : Chart f M J)
    {N : Submodule R L} (hn : ∀ t ∈ J, ∀ u, t • u ∈ N)
    {z : L} (hz : (wedges f).map z ∈ (wedges f).image N) : z ∈ sat M N :=
  (wedges f).descend h _ _ (wedge_basis f) hn hz

theorem Chart.cycles_one (h : Chart f M J) (a : U)
    (he : (form (f ∘ a)).ker ≤ (differential (form (f ∘ a))).range)
    {N : Submodule R U} (hn : ∀ t ∈ J, ∀ u, t • u ∈ N)
    (hb : (differential (form a)).range ≤ N)
    {z : U} (hz : f (form a z) = 0) : z ∈ sat M N := by
  apply h.vector_descent hn
  apply (vectors f).image_mono hb
  apply diff_range f a
  apply he
  rwa [LinearMap.mem_ker,form_vectors]

theorem Chart.cycles_two (h : Chart f M J) (a : U)
    (he : (differential (form (f ∘ a))).ker ≤ third (form (f ∘ a)))
    {N : Submodule R L} (hn : ∀ t ∈ J, ∀ u, t • u ∈ N)
    (hb : third (form a) ≤ N)
    {z : L} (hz : (vectors f).map (differential (form a) z) = 0) : z ∈ sat M N := by
  apply h.wedge_descent hn
  apply (wedges f).image_mono hb
  apply third_image f a
  apply he
  rwa [LinearMap.mem_ker,diff_wedges]

end SeriesLocal
end
