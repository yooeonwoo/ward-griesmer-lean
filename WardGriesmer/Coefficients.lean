module

public import WardGriesmer.Defs
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem coeff_prod_degree {σ ι : Type*} (s : Finset ι) (z : ι → MvPolynomial σ F)
    (D : ℕ) (h : ∀ i ∈ s, (z i).totalDegree ≤ D) (j : ℕ) :
    ((∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)).coeff j).totalDegree ≤ D*j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    let E := ∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)
    have hE (k : ℕ) : (E.coeff k).totalDegree ≤ D*k :=
      ih (fun l hl => h _ (mem_insert_of_mem hl)) k
    have hrec : (∏ l ∈ insert i s, (1 + Polynomial.C (z l) * Polynomial.X)) =
        E + (Polynomial.C (z i) * E) * Polynomial.X := by
      rw [prod_insert hi]; dsimp [E]; ring
    rw [hrec]
    cases j with
    | zero => simpa using hE 0
    | succ j =>
      rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
      apply (MvPolynomial.totalDegree_add ..).trans
      apply max_le (hE _) ((MvPolynomial.totalDegree_mul ..).trans _)
      have hiD := h i (mem_insert_self _ _)
      have := hE j
      rw [Nat.mul_succ]
      omega

public theorem weightCoefficient_degree {n r : ℕ} (A : Fin r → Fin n → F) (j : ℕ) :
    (weightCoefficient A j).totalDegree ≤ (Fintype.card F - 1)*j := by
  apply coeff_prod_degree
  intro l _
  apply (MvPolynomial.totalDegree_pow ..).trans
  have h : (∑ i, MvPolynomial.C (A i l) * MvPolynomial.X i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C (A i l)) (MvPolynomial.X i)
  simpa [mul_comm] using Nat.mul_le_mul_right (Fintype.card F - 1) h

public theorem eval_weightCoefficient {n r : ℕ} (A : Fin r → Fin n → F) (x : Fin r → F) (j : ℕ) :
    MvPolynomial.eval x (weightCoefficient A j) =
      ((hammingWeight (fun l => ∑ i, A i l * x i)).choose j : F) := by
  let w (l : Fin n) := ∑ i, A i l * x i
  have hq : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  rw [weightCoefficient, ← Polynomial.coeff_map]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  simp only [map_pow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h (l : Fin n) : (1 + Polynomial.C (w l ^ (Fintype.card F - 1)) * Polynomial.X) =
      (if w l ≠ 0 then (1 + Polynomial.X : Polynomial F) else 1) := by
    by_cases hz : w l = 0
    · simp [hz, zero_pow hq]
    · simp [hz, FiniteField.pow_card_sub_one_eq_one _ hz]
  have hf (l : Fin n) : (∑ i, Polynomial.C (A i l) * Polynomial.C (x i)) ^ (Fintype.card F - 1) =
      Polynomial.C (w l ^ (Fintype.card F - 1)) := by simp [w]
  simp_rw [hf]
  simp_rw [h]
  rw [prod_ite]
  simp [Polynomial.coeff_one_add_X_pow, hammingWeight, w]

omit [Fintype F] in
private theorem expand_weight {p : ℕ} [Fact p.Prime] [CharP F p] (t m : ℕ) :
    (1 + Polynomial.X : Polynomial F)^(p^t*m) =
      Polynomial.expand F (p^t) ((1 + Polynomial.X)^m) := by
  rw [pow_mul, add_pow_expChar_pow, one_pow]
  simp

omit [Fintype F] in
public theorem binomial_cast_zero_of_dvd {p t w j : ℕ} [Fact p.Prime] [CharP F p]
    (h : p^t ∣ w) (hj : 0 < j) (hjt : j < p^t) : (w.choose j : F) = 0 := by
  obtain ⟨m, rfl⟩ := h
  rw [← Polynomial.coeff_one_add_X_pow, expand_weight (p := p), Polynomial.coeff_expand
    (pow_pos (Fact.out : p.Prime).pos _)]
  simp [show ¬ p^t ∣ j from fun h => hjt.not_ge (Nat.le_of_dvd hj h)]

omit [Fintype F] in
public theorem pow_dvd_of_binomial_digits {p t w : ℕ} [Fact p.Prime] [CharP F p]
    (h : ∀ a < t, (w.choose (p^a) : F) = 0) : p^t ∣ w := by
  by_cases hw : w = 0
  · simp [hw]
  let a := w.factorization p
  have hp := (Fact.out : p.Prime)
  apply (hp.pow_dvd_iff_le_factorization hw).mpr
  by_contra! hlt
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd w p
  change w = p^a*m at hm
  have hh := h a hlt
  rw [hm, ← Polynomial.coeff_one_add_X_pow, expand_weight (p := p),
    Polynomial.coeff_expand (pow_pos hp.pos _), ite_eq_left_iff.mpr (fun hn => (hn (dvd_refl _)).elim),
    Nat.div_self (pow_pos hp.pos _),
    Polynomial.coeff_one_add_X_pow, Nat.choose_one_right, CharP.cast_eq_zero_iff F p] at hh
  apply Nat.pow_succ_factorization_not_dvd hw hp
  obtain ⟨b, hb⟩ := hh
  refine ⟨b, ?_⟩
  change w = p^(a+1)*b
  calc
    w = p^a*m := hm
    _ = p^(a+1)*b := by rw [hb, pow_succ, mul_assoc]

public theorem eval_zero_of_divisibility {n r p t : ℕ} [Fact p.Prime] [CharP F p]
    (C : Submodule F (Fin n → F)) (A : Fin r → Fin n → F) (hA : ∀ i, A i ∈ C)
    (hC : IsDivisibleCode C (p^t)) {j : ℕ} (hj : 0 < j) (hjt : j < p^t) (x : Fin r → F) :
    MvPolynomial.eval x (weightCoefficient A j) = 0 := by
  rw [eval_weightCoefficient]
  apply binomial_cast_zero_of_dvd (p := p) (t := t) _ hj hjt
  apply hC
  have h := C.sum_mem (t := univ) (fun i _ => C.smul_mem (x i) (hA i))
  convert h using 1
  ext l
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The first coefficient has degree below the field size, so pointwise vanishing is formal. -/
public theorem formal_first_coefficient {n r p t : ℕ} [Fact p.Prime] [CharP F p]
    (C : Submodule F (Fin n → F)) (A : Fin r → Fin n → F) (hA : ∀ i, A i ∈ C)
    (ht : 0 < t) (hC : IsDivisibleCode C (p^t)) : weightCoefficient A 1 = 0 := by
  classical
  have hv := eval_zero_of_divisibility C A hA hC Nat.zero_lt_one
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt ht.ne')
  by_contra hne
  have H := MvPolynomial.schwartz_zippel_totalDegree hne (univ : Finset F)
  have hq : 0 < (Fintype.card F : ℚ≥0) := by positivity
  simp [hv, hq.ne', Fintype.card_pi] at H
  have H' := (le_div_iff₀ hq).mp H
  rw [one_mul] at H'
  have hh : Fintype.card F ≤ (weightCoefficient A 1).totalDegree := by exact_mod_cast H'
  have hdeg := weightCoefficient_degree A 1
  simp at hdeg
  have := Fintype.card_pos (α := F)
  omega

end WardGriesmer
