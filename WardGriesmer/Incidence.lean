module

public import WardGriesmer.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

open scoped Classical BigOperators
open Finset

namespace WardGriesmer

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V] [Fintype V]

public theorem fiber_card {a : Module.Dual F V} (ha : a ≠ 0) (z : F) :
    (univ.filter (fun x => a x = z)).card = Fintype.card F ^ (Module.finrank F V - 1) := by
  classical
  let _ := Fintype.ofFinite a.ker
  have e : {x : V // a x = z} ≃ a.ker :=
    AddMonoidHom.fiberEquivKerOfSurjective (f := a.toAddMonoidHom) (LinearMap.surjective ha) z
  rw [← Fintype.card_subtype, Fintype.card_congr e, Module.card_eq_pow_finrank (K := F)]
  congr 1
  have := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  omega

private theorem incidence_count {s : ℕ} (hdim : Module.finrank F V = s+2)
    {a b : Module.Dual F V} (ha : a ≠ 0) (hb : b ≠ 0) :
    Fintype.card F * (univ.filter (fun x => b x ≠ 0 ∧ a x = 1)).card =
    (univ.filter (fun x => b x ≠ 0)).card +
      (if ∃ c : F, a = c • b then Fintype.card F ^ (s+1) else 0) := by
  classical
  let q := Fintype.card F
  let M := q^(s+1)
  have hdim' : Module.finrank F V - 1 = s+1 := by omega
  have hcard : Fintype.card V = q*M := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]; exact pow_succ' .. 
  have hbn : (univ.filter (fun x => b x ≠ 0)).card + M = q*M := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => b x = 0)
    rw [fiber_card hb, hdim', card_univ, hcard, add_comm] at h
    exact h
  have hc : (univ.filter (fun x => a x = 1)).card = M := (fiber_card ha 1).trans (by rw [hdim'])
  by_cases h : ∃ c : F, a = c • b
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    obtain ⟨c, rfl⟩ := h
    have he : (univ.filter (fun x => b x ≠ 0 ∧ (c • b) x = 1)) =
        univ.filter (fun x => (c • b) x = 1) := by
      ext x; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hx hz
      simp [hz] at hx
    rw [he, hc]
    exact hbn.symm
  · rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim), add_zero]
    let K := b.ker
    let _ := Fintype.ofFinite K
    let l : Module.Dual F K := a.comp K.subtype
    obtain ⟨v, hv⟩ := LinearMap.surjective hb 1
    have hl : l ≠ 0 := by
      intro hl
      apply h
      refine ⟨a v, LinearMap.ext fun y => ?_⟩
      have hmem : y - b y • v ∈ K := by
        change b (y - b y • v) = 0
        simp [hv]
      have hz : l ⟨_,hmem⟩ = 0 := by rw [hl]; rfl
      change a (y - b y • v) = 0 at hz
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
      simpa [mul_comm] using hz
    have hdimK : Module.finrank F K - 1 = s := by
      have H := Module.Dual.finrank_ker_add_one_of_ne_zero hb
      change Module.finrank F K + 1 = _ at H
      omega
    have hz : (univ.filter (fun x => b x = 0 ∧ a x = 1)).card = q^s := by
      have e : {x : V // b x = 0 ∧ a x = 1} ≃ {y : K // l y = 1} :=
        { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
          invFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype, fiber_card hl, hdimK]
    have H := card_filter_add_card_filter_not (s := univ.filter (fun x => a x = 1))
      (fun x => b x = 0)
    simp only [filter_filter] at H
    simp_rw [@and_comm (a _ = 1)] at H
    rw [hz, hc] at H
    have hM : q*q^s = M := (pow_succ' ..).symm
    have H' := congrArg (q * ·) H
    change q * _ = _
    rw [Nat.mul_add, hM] at H'
    exact Nat.add_left_cancel (H'.trans (hbn.symm.trans (Nat.add_comm _ _)))

variable {G : Type*} [CommMonoid G] [Fintype (Module.Dual F V)]

private theorem one_ray {s : ℕ} (hdim : Module.finrank F V = s+2) (b : Module.Dual F V)
    (f : Module.Dual F V → G) (f0 : f 0 = 1) :
    (∏ x : V, if b x ≠ 0 then (∏ a : Module.Dual F V, if a x = 1 then f a else 1)^Fintype.card F else 1) =
    (∏ x : V, if b x ≠ 0 then (∏ a, f a) else 1) *
      (∏ c : F, f (c • b))^(Fintype.card F^(s+1)) := by
  classical
  by_cases hb : b = 0
  · simp [hb, f0]
  let n := (univ.filter (fun x : V => b x ≠ 0)).card
  let m := Fintype.card F^(s+1)
  have ray : (∏ c : F, f (c • b)) = ∏ a : Module.Dual F V, (if ∃ c : F, a = c • b then f a else 1) := by
    rw [Finset.prod_ite]
    simp only [prod_const_one, mul_one]
    have he : univ.filter (fun a => ∃ c : F, a = c • b) = univ.image (fun c : F => c • b) := by
      ext a
      simp [eq_comm]
    rw [he, Finset.prod_image (fun _ _ _ _ h => smul_left_injective F hb h)]
  rw [ray, Finset.prod_ite (fun _ => ∏ a, f a) (fun _ => 1)]
  simp only [prod_const_one, mul_one, Finset.prod_const]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ x : V, ∏ a : Module.Dual F V,
        (if b x ≠ 0 ∧ a x = 1 then (f a)^Fintype.card F else 1) := by
      apply prod_congr rfl
      intro x _
      by_cases hx : b x = 0 <;> simp [hx, ← Finset.prod_pow]
    _ = _ := by
      rw [prod_comm]
      apply prod_congr rfl
      intro a _
      rw [Finset.prod_ite]
      simp only [prod_const_one, mul_one, prod_const, ← pow_mul]
      by_cases ha : a = 0
      · simp [ha, f0]
      have H := incidence_count hdim ha hb
      rw [H, pow_add]
      split_ifs <;> simp

/-- Incidence inversion for the projective point multiset, with both sides expressed using
    ordinary vectors and linear forms. -/
public theorem ray_product_eq_one {s n h : ℕ} (hdim : Module.finrank F V = s+2)
    (B : Fin n → Module.Dual F V) (f : Module.Dual F V → G) (f0 : f 0 = 1)
    (hw : ∀ x, h ∣ (univ.filter (fun i => B i x ≠ 0)).card)
    (hall : (∏ a, f a)^h = 1)
    (hfiber : ∀ x : V, (∏ a, if a x = 1 then f a else 1)^(Fintype.card F * h) = 1) :
    (∏ i, ∏ c : F, f (c • B i))^(Fintype.card F^(s+1)) = 1 := by
  classical
  have H := Finset.prod_congr (s₁ := univ) rfl (fun i _ => one_ray hdim (B i) f f0)
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at H
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i (x : V) =>
    if B i x ≠ 0 then (∏ a, f a) else 1)] at H
  have hl (x : V) : (∏ i, if B i x ≠ 0 then
      (∏ a, if a x = 1 then f a else 1)^Fintype.card F else 1) = 1 := by
    obtain ⟨m, hm⟩ := hw x
    rw [Finset.prod_ite]
    simp only [prod_const, mul_one, one_pow, hm, ← pow_mul, ← mul_assoc,
      pow_mul _ (Fintype.card F*h), hfiber, one_pow]
  have hr (x : V) : (∏ i, if B i x ≠ 0 then (∏ a, f a) else 1) = 1 := by
    obtain ⟨m, hm⟩ := hw x
    rw [Finset.prod_ite]
    simp [hm, pow_mul, hall]
  simp only [hl, hr, prod_const_one, one_mul] at H
  exact H.symm

end WardGriesmer
