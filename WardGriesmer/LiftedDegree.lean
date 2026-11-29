module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset

namespace WardGriesmer.LiftedDegree

variable {p : ℕ} {K R : Type*} [CommRing R] {τ : K → R} {n : ℕ}

@[expose] public def mon (τ : K → R) (m : Fin n → ℕ) (x : Fin n → K) : R := ∏ i, τ (x i)^m i

/-- One factor of `p` permits an extra `p−1` powers of the coordinates. -/
public inductive Bounded (p : ℕ) (τ : K → R) (n : ℕ) : ℕ → ((Fin n → K) → R) → Prop
  | term (d b : ℕ) (m : Fin n → ℕ) (c : R) (h : ∑ i, m i ≤ d+(p-1)*b) :
      Bounded p τ n d (fun x => c*(p:R)^b*mon τ m x)
  | add {d : ℕ} {f g} : Bounded p τ n d f → Bounded p τ n d g → Bounded p τ n d (f+g)

namespace Bounded

public theorem const (d : ℕ) (c : R) : Bounded p τ n d (fun _ => c) := by
  simpa [mon] using term (p := p) (τ := τ) d 0 (fun _ : Fin n => 0) c (by simp)

public theorem coord (i : Fin n) : Bounded p τ n 1 (fun x => τ (x i)) := by
  classical
  simpa [mon, Pi.single_apply] using term (p := p) (τ := τ) 1 0 (Pi.single i 1) (1:R) (by simp)

public theorem smul {d : ℕ} {f} (hf : Bounded p τ n d f) (s : R) :
    Bounded p τ n d (fun x => s*f x) := by
  induction hf with
  | term b m c h => simpa only [mul_assoc] using term (τ := τ) d b m (s*c) h
  | add ha hb ia ib => simpa only [Pi.add_def, mul_add] using ia.add ib

public theorem sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → (Fin n → K) → R)
    (hf : ∀ i ∈ s, Bounded p τ n d (f i)) : Bounded p τ n d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def, Pi.one_def] using const (p := p) (τ := τ) (n := n) d 0
  | insert i s hi ih =>
    rw [sum_insert hi]; exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

public theorem mul {d e : ℕ} {f g} (hf : Bounded p τ n d f) (hg : Bounded p τ n e g) :
    Bounded p τ n (d+e) (f*g) := by
  induction hf with
  | term b m c h =>
    induction hg with
    | term v u z h' =>
      have hl : ∑ i, (m i+u i) ≤ d+e+(p-1)*(b+v) := by rw [sum_add_distrib, Nat.mul_add]; omega
      convert term (τ := τ) _ _ _ (c*z) hl using 1
      ext x
      simp only [Pi.mul_apply, mon, pow_add, prod_mul_distrib]; ring
    | add _ _ ia ib => simpa only [mul_add] using ia.add ib
  | add _ _ ia ib => simpa only [add_mul] using ia.add ib

public theorem pow {d : ℕ} {f} (hf : Bounded p τ n d f) (m : ℕ) :
    Bounded p τ n (d*m) (f^m) := by
  induction m with
  | zero => simpa [Pi.zero_def, Pi.one_def] using const (p := p) (τ := τ) (n := n) 0 1
  | succ m ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hf

private theorem absorb {d : ℕ} {f} (hf : Bounded p τ n d f) (hd : d = 1+(p-1)) :
    Bounded p τ n 1 (fun x => (p:R)*f x) := by
  induction hf with
  | term b m c h =>
    have hh : ∑ i, m i ≤ 1+(p-1)*(b+1) := by rw [Nat.mul_succ]; omega
    convert term (τ := τ) 1 (b+1) m c hh using 1
    ext x; dsimp; ring
  | add ha hb ia ib => simpa only [Pi.add_def, mul_add] using ia.add ib

public theorem pow_prime (hp : p.Prime) (hτ : ∀ a, τ a ^p = τ a) {f}
    (hf : Bounded p τ n 1 f) : Bounded p τ n 1 (f^p) := by
  suffices H : ∀ d f, Bounded p τ n d f → d = 1 → Bounded p τ n 1 (f^p) from H _ _ hf rfl
  intro d f H
  induction H with
  | term b m c h =>
    rintro rfl
    have hmon (x : Fin n → K) : mon τ m x ^p = mon τ m x := by
      simp only [mon, ← Finset.prod_pow]
      apply prod_congr rfl; intro i _
      rw [← pow_mul, Nat.mul_comm, pow_mul, hτ]
    have H := term (τ := τ) 1 (b*p) m (c^p)
      (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp.pos)) _))
    change Bounded p τ n 1 (fun x => (c*(p:R)^b*mon τ m x)^p)
    simpa only [mul_pow, ← pow_mul, hmon] using H
  | @add f g hf hg if' ig =>
    rintro rfl
    rw [add_pow]
    apply sum; intro i hi
    have hi' := mem_range.mp hi
    by_cases hi0 : i = 0
    · subst i; simpa using ig rfl
    by_cases hip : i = p
    · subst i; simpa using if' rfl
    have h := (hf.pow i).mul (hg.pow (p-i))
    have he : 1*i + 1*(p-i) = 1+(p-1) := by have := hp.pos; omega
    obtain ⟨z,hz⟩ := Nat.Prime.dvd_choose_self hp hi0 (by omega)
    have HH := (absorb h he).smul (z:R)
    rw [hz]
    convert HH using 1
    ext x; simp [Nat.cast_mul]; ring

public theorem pow_digit (hp : p.Prime) (hτ : ∀ a, τ a ^p = τ a) {f}
    (hf : Bounded p τ n 1 f) (m : ℕ) :
    Bounded p τ n (p.digits m).sum (f^m) := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases hm : m=0
    · subst m; simpa [Pi.zero_def, Pi.one_def] using const (p := p) (τ := τ) (n := n) 0 1
    have h := (hf.pow (m%p)).mul
      (ih (m/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt) (hf.pow_prime hp hτ))
    simpa only [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hm), List.sum_cons, one_mul, ← pow_mul, ← pow_add,
      Nat.mod_add_div] using h

public theorem prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → (Fin n → K) → R)
    (hf : ∀ i ∈ s, Bounded p τ n (d i) (f i)) :
    Bounded p τ n (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def, Pi.one_def] using const (p := p) (τ := τ) (n := n) 0 1
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

/-- Summing a weighted polynomial over the prime-field grid gains one factor of `p`
    for each coordinate whose exponent is below `p−1`. -/
public theorem sum_dvd [Fintype K] (hp : p.Prime)
    (hτ : ∀ m < p-1, (p:R) ∣ ∑ a, τ a ^m) {d : ℕ} {f}
    (hf : Bounded p τ n d f) : (p:R)^(n - d/(p-1)) ∣ ∑ x, f x := by
  classical
  induction hf with
  | @add f g _ _ ia ib => simpa [sum_add_distrib] using dvd_add ia ib
  | term b m c h =>
    let S := univ.filter (fun i => m i < p-1)
    have hd : (p:R)^S.card ∣ ∏ i, ∑ a, τ a ^m i := by
      have H := Finset.prod_dvd_prod_of_dvd (s := univ)
        (f := fun i => if m i < p-1 then (p:R) else 1) (g := fun i => ∑ a, τ a ^m i)
        (fun i _ => by split_ifs with hi; exact hτ _ hi; exact one_dvd _)
      simpa [Finset.prod_ite, S] using H
    have hcard : (n-S.card)*(p-1) ≤ ∑ i, m i := by
      let U := univ.filter (fun i => ¬m i < p-1)
      have hU := card_filter_add_card_filter_not (s := univ) (fun i => m i < p-1)
      change S.card + U.card = _ at hU
      rw [card_univ, Fintype.card_fin] at hU
      have HH := sum_le_sum (s := U) (f := fun _ => p-1) (g := m)
        (fun i hi => Nat.le_of_not_gt (mem_filter.mp hi).2)
      rw [sum_const, nsmul_eq_mul] at HH
      rw [show n-S.card = U.card by omega]
      exact HH.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega))
    have hdiv : n - d/(p-1) ≤ b+S.card := by
      have hz : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
      have H := (Nat.le_div_iff_mul_le hz).mpr (hcard.trans h)
      rw [Nat.add_mul_div_left _ _ hz] at H
      omega
    simp only [mon, ← mul_sum]
    rw [← Fintype.prod_sum (fun i (a : K) => τ a ^m i)]
    obtain ⟨v,hv⟩ := hd
    rw [hv]
    refine (pow_dvd_pow (p:R) hdiv).trans ⟨c*v, ?_⟩
    rw [pow_add]; ring

end Bounded
end WardGriesmer.LiftedDegree
