module

public import IntegralColumns

/-!
# Extracting pure multiples by two cyclic norm identities
-/

@[expose] public section

namespace TwoGenerators
noncomputable section
open PT
variable {p b : ℕ} [hp : Fact p.Prime] {V : Type} [CommGroup V]

def normA (p b s : ℕ) [Fact p.Prime] : (Slot p b → V) →* (Slot p b → V) where
  toFun u := ∏ j ∈ Finset.range p, action (A p b ^ (s * (w p b * j))) u
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, Finset.prod_mul_distrib]

theorem norm_col (s : ℕ) (hs : (s : Slot p b) * w p b = w p b)
    (i : Slot p b) (x : V) : normA p b s (col i x) = 1 := by
  simp only [normA,MonoidHom.coe_mk, OneHom.coe_mk, shift_col,Nat.cast_mul,← mul_assoc,
    hs,add_comm _ i, col_rel]

theorem norm_pack (s : ℕ) (hs : (s : Slot p b) * w p b = w p b)
    (g : Fin 6 → V) : normA p b s (pack p b g) = 1 := by
  simp only [pack,map_prod,norm_col s hs,Finset.prod_const_one]

theorem aa (s t : ℕ) (u : Slot p b → V) :
    action (A p b ^ s) (action (A p b ^ t) u) =
      action (A p b ^ (s+t)) u := by
  rw [pow_add,map_mul,MulAut.mul_apply]

theorem commute_norm (s t : ℕ) (u : Slot p b → V) :
    normA p b s (action (A p b ^ t) u) = action (A p b ^ t) (normA p b s u) := by
  simp only [normA,MonoidHom.coe_mk, OneHom.coe_mk,map_prod,aa,add_comm t]

variable (H : Subgroup (Slot p b → V))
  (stable : ∀ g : PT p b, ∀ u ∈ H, action g u ∈ H)
include stable

theorem telescope (s : ℕ) (v : Slot p b → V) (hv : v / action (A p b ^ s) v ∈ H)
    (n : ℕ) : v / action (A p b ^ (s*n)) v ∈ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [Nat.mul_succ,map_div,aa,div_mul_div_cancel] using
      H.mul_mem ih (stable (A p b ^ (s*n)) _ hv)

theorem lift_p (s : ℕ) (v : Slot p b → V) (hv : v / action (A p b ^ s) v ∈ H)
    (h : normA p b s v = 1) : v^p ∈ H := by
  have h₁ := H.prod_mem (t := Finset.range p) (fun j _ => telescope H stable s v hv (w p b * j))
  simpa only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,← show
    normA p b s v = ∏ j ∈ Finset.range p, action (A p b ^ (s*(w p b*j))) v from rfl,
    h,div_one] using h₁

theorem twice (g : Fin 6 → V)
    (hw : let u := pack p b g / action (A p b ^ r p) (pack p b g)
          action (A p b) u / u ∈ H) :
    (pack p b g)^(p^2) ∈ H := by
  let v := pack p b g
  let u := v / action (A p b ^ r p) v
  have h₁ : normA p b 1 v = 1 := norm_pack 1 (by rw [Nat.cast_one,one_mul]) g
  have h₂ : normA p b (r p) v = 1 := norm_pack _ (by
    simpa only [phase_one] using phase_w (1 : Time p b)) g
  have h₃ : normA p b 1 u = 1 := by
    rw [show u = v / action (A p b ^ r p) v from rfl,map_div,commute_norm,h₁,map_one,div_self']
  have h₄ : u^p ∈ H := lift_p H stable 1 u (by
    rw [pow_one,← inv_div]
    exact H.inv_mem hw) h₃
  simpa only [pow_two,pow_mul] using (show (v^p)^p ∈ H from lift_p H stable (r p) (v^p)
    (by rw [map_pow,← div_pow]; exact h₄) (by rw [map_pow,h₂,one_pow]))

theorem pure_generator (hN : 6 ≤ N p b) (g : Fin 6 → V)
    (hv : (pack p b g)^(p^2) ∈ H) (i : Fin 6) (k : Slot p b) :
    col k (g i) ^ (p^(b+2)) ∈ H := by
  have h : inspectCol (i.val : Slot p b) ((pack p b g)^(p^2)) ∈ H :=
    H.prod_mem (t := Finset.univ) fun j _ => stable (sample (i.val : Slot p b) j) _ hv
  have he := stable (A p b ^ k.val) _ h
  rw [map_pow (inspectCol (V := V) (i.val : Slot p b)),
    map_pow (action (V := V) (A p b ^ k.val)), recover hN, ZMod.natCast_zmod_val, map_pow,← pow_mul] at he
  simpa only [pow_add] using he

theorem pure_column (hN : 6 ≤ N p b) (g : Fin 6 → V)
    (hv : (pack p b g)^(p^2) ∈ H) (x : V) (hx : x ∈ Subgroup.closure (Set.range g))
    (k : Slot p b) : col k x ^ (p^(b+2)) ∈ H :=
  (Subgroup.closure_le (H.comap ((powMonoidHom (p^(b+2))).comp (col k)))).mpr
    (show Set.range g ⊆ _ from fun _ ⟨i,hi⟩ => hi ▸ pure_generator H stable hN g hv i k) hx

end

end TwoGenerators
