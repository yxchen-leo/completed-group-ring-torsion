module

public import KoszulLow

/-!
Wedges of a submodule, the elementary splitting upon adjoining a vector,
and the Koszul homotopy in degree two. No splitting assumption is made on
the given submodule.
-/

@[expose] public section

noncomputable section
namespace PlaneKoszul
open Module
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
local notation "L" => (⋀[R]^2 P)

variable (R)
theorem wed_add (a b c : P) : wed R (a+b) c = wed R a c + wed R b c := by
  have he (u : P) : Function.update ![a,c] (0 : Fin 2) u = ![u,c] := by
    funext i; fin_cases i <;> simp
  simpa only [wed,he] using (exteriorPower.ιMulti R 2).map_update_add ![a,c] 0 a b

theorem wed_smul (r : R) (a b : P) : wed R (r • a) b = r • wed R a b := by
  have he (u : P) : Function.update ![a,b] (0 : Fin 2) u = ![u,b] := by
    funext i; fin_cases i <;> simp
  simpa only [wed,he] using (exteriorPower.ιMulti R 2).map_update_smul ![a,b] 0 r a

theorem wed_neg (a b : P) : wed R b a = -wed R a b := by
  have he : ![a,b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b,a] := by
    funext i; fin_cases i <;> simp
  simpa only [wed,he] using
    (exteriorPower.ιMulti R 2).map_swap ![a,b] (show (0:Fin 2) ≠ 1 by decide)

theorem wed_add' (a b c : P) : wed R a (b+c) = wed R a b + wed R a c := by
  rw [wed_neg R (b+c),wed_add,wed_neg R a b,wed_neg R a c,neg_add,neg_neg,neg_neg]

theorem wed_smul' (r : R) (a b : P) : wed R a (r • b) = r • wed R a b := by
  rw [wed_neg R (r • b),wed_smul,wed_neg R a b,smul_neg,neg_neg]

theorem wed_self (a : P) : wed R a a = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![a,a] (i:=0) (j:=1) rfl (by decide)

theorem wed_zero (a : P) : wed R a 0 = 0 := by
  simpa using (wed_smul' R (0:R) a a)

def wedRight (a : P) : P →ₗ[R] L where
  toFun := wed R a
  map_add' := wed_add' R a
  map_smul' r := wed_smul' R r a

variable {R}

/-- The image in the ambient exterior square, without assuming the inclusion
of the submodule splits. -/
def square (F : Submodule R P) : Submodule R L :=
  Submodule.span R {w | ∃ a ∈ F, ∃ b ∈ F, w = wed R a b}

theorem in_sq {F : Submodule R P} {u v : P} (hu : u ∈ F) (hv : v ∈ F) :
    wed R u v ∈ square F := Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

theorem sq_mono {F G : Submodule R P} (h : F ≤ G) : square F ≤ square G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact in_sq (h hu) (h hv)

theorem square_top : square (⊤ : Submodule R P) = ⊤ := by
  apply top_unique
  intro w hw
  clear hw
  induction w using PlaneKoszul.induction with
  | pure u v => exact in_sq Submodule.mem_top Submodule.mem_top
  | zero => exact Submodule.zero_mem _
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | smul r _ h => exact Submodule.smul_mem _ r h

theorem square_bot : square (⊥ : Submodule R P) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,v,hv,rfl⟩
  rw [Submodule.mem_bot] at hv
  rw [hv,wed_zero]
  exact Submodule.zero_mem _

theorem split_step {F : Submodule R P} {e a : P} (ha : a ∈ R ∙ e ⊔ F) :
    ∃ (r : R) (u : P), u ∈ F ∧ a = r • e + u := by
  rcases Submodule.mem_sup.mp ha with ⟨b,hb,u,hu,rfl⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨r,u,hu,by rw [hr]⟩

theorem split_sq (F : Submodule R P) (e : P) {w : L}
    (hw : w ∈ square (R ∙ e ⊔ F)) :
    ∃ u ∈ F, ∃ z ∈ square F, w = wed R e u + z := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a,ha,b,hb,rfl⟩
    obtain ⟨s,u,hu,rfl⟩ := split_step ha
    obtain ⟨t,v,hv,rfl⟩ := split_step hb
    refine ⟨_,F.sub_mem (F.smul_mem s hv) (F.smul_mem t hu),_,in_sq hu hv,?_⟩
    have hh : wed R e (s • v - t • u) = wed R e (s • v) - wed R e (t • u) :=
      map_sub (wedRight R e) _ _
    simp only [hh,wed_add,wed_add',wed_smul,wed_smul',wed_self,smul_zero,wed_neg R e u]
    module
  | zero => exact ⟨0,F.zero_mem,0,Submodule.zero_mem _,by rw [wed_zero,zero_add]⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu,z,hz,rfl⟩ := ha
    obtain ⟨v,hv,t,ht,rfl⟩ := hb
    exact ⟨_,F.add_mem hu hv,_,Submodule.add_mem _ hz ht,by rw [wed_add']; abel⟩
  | smul r a _ ha =>
    obtain ⟨u,hu,z,hz,rfl⟩ := ha
    exact ⟨_,F.smul_mem r hu,_,Submodule.smul_mem _ r hz,by rw [wed_smul',smul_add]⟩

variable (d : P →ₗ[R] R)

theorem diff_mem {F : Submodule R P} {w : L} (hw : w ∈ square F) :
    differential d w ∈ F := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨u,hu,v,hv,rfl⟩
    rw [wedge]
    exact F.sub_mem (F.smul_mem _ hv) (F.smul_mem _ hu)
  | zero => rw [map_zero]; exact F.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact F.add_mem ha hb
  | smul _ _ _ ha => rw [map_smul]; exact F.smul_mem _ ha

theorem triple_mem (u v w : P) : triple d u v w ∈ third d :=
  Submodule.subset_span ⟨(u,v,w),rfl⟩

theorem homotopy (e : P) (w : L) :
    d e • w - wed R e (differential d w) ∈ third d := by
  induction w using PlaneKoszul.induction with
  | pure a b =>
    have h : wed R e (d a • b - d b • a) =
        wed R e (d a • b) - wed R e (d b • a) := map_sub (wedRight R e) _ _
    rw [wedge,h,wed_smul',wed_smul',sub_sub_eq_add_sub]
    convert triple_mem d e a b using 1
    unfold triple
    abel
  | zero => rw [smul_zero,map_zero,wed_zero,sub_zero]; exact Submodule.zero_mem _
  | add _ _ h h' =>
    rw [smul_add,map_add,wed_add',add_sub_add_comm]
    exact Submodule.add_mem _ h h'
  | smul r w h =>
    rw [map_smul,wed_smul',smul_comm (d e)]
    simpa only [smul_sub] using (third d).smul_mem r h

theorem scalar_on_cycle {w : L} (hw : differential d w = 0) {t : R} (ht : t ∈ d.range) :
    t • w ∈ third d := by
  obtain ⟨u,rfl⟩ := ht
  simpa only [hw,wed_zero,sub_zero] using homotopy d u w

end PlaneKoszul
end
