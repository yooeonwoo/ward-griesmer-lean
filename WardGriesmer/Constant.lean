module

public import WardGriesmer.Griesmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset

namespace WardGriesmer

private theorem bound_multiple {q : ℕ} (hq : 0 < q) (s m : ℕ) :
    griesmerBound q (s+1) (q^s*m) = m * ∑ i ∈ range (s+1), q^i := by
  unfold griesmerBound
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ s := by simpa using mem_range.mp hi
  have H : q ^ s * m = q ^ (s + 1 - 1 - i) * (m * q^i) := by
    rw [Nat.add_sub_cancel, mul_comm m, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
  rw [H, ← Nat.ceilDiv_eq_add_pred_div]
  exact smul_ceilDiv (pow_pos hq _) _

variable {F : Type*} [Field F] [Fintype F]

/-- The constant-weight case of Lemma 2.3, indexed by the positive dimension `s + 1`. -/
public theorem constant_weight_of_dvd {n s d : ℕ} (C : Submodule F (Fin n → F))
    (hC : IsGriesmerCode C (s+1) d) (hm : Fintype.card F ^ s ∣ d)
    (c : Fin n → F) (hc : c ∈ C) (hc0 : c ≠ 0) : hammingWeight c = d := by
  classical
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  let _ := Fintype.ofFinite C
  have cardC : Fintype.card C = q^(s+1) := (Module.card_eq_pow_finrank (K := F)).trans
    (congrArg (q ^ ·) hC.1.1)
  let L (i : Fin n) : Module.Dual F C := (LinearMap.proj i).comp C.subtype
  have column (i : Fin n) : (∑ x : C, if L i x ≠ 0 then 1 else 0) ≤ q^s*(q-1) := by
    by_cases h : L i = 0
    · simp [h]
    let _ := Fintype.ofFinite (L i).ker
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero h
    rw [hC.1.1, Nat.add_right_cancel_iff] at hdim
    have hker : Fintype.card (L i).ker = q^s := by
      rw [Module.card_eq_pow_finrank (K := F), hdim]
    have hker' : Fintype.card {x : C // L i x = 0} = q^s := by
      convert hker using 1
      exact Fintype.card_congr (Equiv.refl _)
    rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype, Fintype.card_subtype_compl,
      hker', cardC, pow_succ, Nat.mul_sub_left_distrib, mul_one]
  let W (x : C) := hammingWeight (x : Fin n → F)
  have upper : ∑ x : C, W x ≤ n * (q^s*(q-1)) := by
    change (∑ x : C, (univ.filter (fun i => L i x ≠ 0)).card) ≤ _
    simp only [card_filter]
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun i _ => column i)
  have length_eq : n * (q^s*(q-1)) = (Fintype.card C - 1) * d := by
    obtain ⟨m, hm⟩ := hm
    change d = q^s*m at hm
    rw [cardC, hC.2, hm, bound_multiple hq]
    have hh := geom_sum_mul_of_one_le (x := q) hq (s+1)
    change (∑ i ∈ range (s+1), q^i) * (q-1) = _ at hh
    rw [← hh]
    ring
  let D (x : C) := if x ≠ 0 then d else 0
  have pointwise (x : C) : D x ≤ W x := by
    by_cases h : x = 0
    · simp [D, h]
    · simpa [D, h] using hC.1.2.1 x x.property (fun he => h (Subtype.ext he))
  have lower : ∑ x : C, D x = (Fintype.card C - 1) * d := by
    simp only [D, sum_ite, sum_const, nsmul_eq_mul]
    have hh : univ.filter (fun x : C => x ≠ 0) = univ.erase 0 := by ext; simp
    simp [hh]
  have eqs := (sum_eq_sum_iff_of_le (s := univ) (fun x _ => pointwise x)).mp
    ((sum_le_sum (fun x _ => pointwise x)).antisymm (upper.trans <| by rw [length_eq, lower]))
  have hxc : (⟨c, hc⟩ : C) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  simpa [D, W, hxc] using (eqs ⟨c,hc⟩ (mem_univ _)).symm

public theorem ward_of_large_valuation {k d n p f : ℕ} [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) (hq : Fintype.card F = p^f) (hk : 1 ≤ k) (_hd : 1 ≤ d)
    (C : Submodule F (Fin n → F)) (hC : IsGriesmerCode C k d)
    (he : f*(k-1) ≤ d.factorization p) : IsDivisibleCode C (p^(d.factorization p+1-f)) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at he
    have hpd := Nat.ordProj_dvd d p
    have hqk : Fintype.card F ^ k ∣ d := by
      rw [hq, ← pow_mul]
      exact (pow_dvd_pow p he).trans hpd
    intro c hc
    by_cases h : c = 0
    · simp [h, hammingWeight]
    rw [constant_weight_of_dvd C hC hqk c hc h]
    exact (pow_dvd_pow p (by omega)).trans hpd

public theorem ward_of_small_valuation {k d n p f : ℕ} (C : Submodule F (Fin n → F))
    (_hC : IsGriesmerCode C k d) (he : d.factorization p < f) :
    IsDivisibleCode C (p^(d.factorization p+1-f)) := by
  simp [IsDivisibleCode, Nat.sub_eq_zero_of_le (show d.factorization p + 1 ≤ f by omega)]

end WardGriesmer
