module

public import WardGriesmer.LiftedDegree
public import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset WittVector

namespace WardGriesmer.LiftedDegree

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [CharP F p]
variable [Algebra (ZMod p) F]

private theorem power_precision {R : Type*} [CommRing R] (x y : R)
    (h : (p:R) ∣ x-y) (s : ℕ) :
    (p:R)^(s+1) ∣ x^(p^s)-y^(p^s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    let A := x^(p^s)-y^(p^s)
    have H : (p:R)^(s+1) ∣ A := ih
    have H1 : (p:R)^(s+1+1) ∣ A^p := by
      have hh := pow_dvd_pow_of_dvd H p
      rw [← pow_mul] at hh
      apply (pow_dvd_pow (p:R) _).trans hh
      have h2 := (Fact.out : p.Prime).two_le
      nlinarith
    have H2 : (p:R)^(s+1+1) ∣ (p:R)*A := by
      rw [pow_succ']; exact mul_dvd_mul_left _ H
    have HH := (Fact.out : p.Prime).dvd_add_pow_sub_pow_of_dvd A (y^(p^s)) H1 H2
    simpa only [A, sub_add_cancel, pow_succ p, pow_mul] using HH

omit [Fintype F] in
private theorem prime_coordinate_sum (m : ℕ) (hm : m < p-1) :
    (p : WittVector p F) ∣ ∑ z : ZMod p, (teichmuller p (algebraMap (ZMod p) F z))^m := by
  classical
  by_cases hm0 : m=0
  · simp [hm0]
  have hh : m < Nat.card (ZMod p)ˣ := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] using hm
  obtain ⟨a, ha⟩ := exists_pow_ne_one_of_isCyclic hm0 hh
  let τ (z : ZMod p) := teichmuller p (algebraMap (ZMod p) F z)
  let S := ∑ z : ZMod p, τ z^m
  have hmul : τ a ^ m * S = S := by
    rw [show S = ∑ z : ZMod p, τ z^m from rfl, mul_sum]
    simpa only [τ, map_mul, mul_pow, Equiv.mulLeft₀_apply] using
      Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) a.ne_zero) (fun z => τ z ^m)
  have hne : τ a ^ m ≠ 1 := by
    intro he
    have H := congrArg (WittVector.constantCoeff (p := p)) he
    simp only [τ, map_pow, map_one, constantCoeff_apply, teichmuller_coeff_zero] at H
    apply ha
    apply Units.ext
    exact (algebraMap (ZMod p) F).injective (by simpa using H)
  have hzero : S=0 := by
    have hh : (τ a^m - 1)*S=0 := by rw [sub_mul, hmul, one_mul, sub_self]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
  change (p : WittVector p F) ∣ S
  rw [hzero]; exact dvd_zero _

private theorem affine_approx {n : ℕ} (N : ℕ) (l : (Fin n → ZMod p) →ₗ[ZMod p] F) (z : F) :
    let W := WittVector p F
    let I : Ideal W := Ideal.span {(p:W)^N}
    let π := Ideal.Quotient.mk I
    let τ := fun a : ZMod p => π (teichmuller p (algebraMap (ZMod p) F a))
    Bounded p τ n 1 (fun x => π (teichmuller p (z + l x))) := by
  classical
  let W := WittVector p F
  let I : Ideal W := Ideal.span {(p:W)^N}
  let π := Ideal.Quotient.mk I
  let τ₀ (a : ZMod p) := teichmuller p (algebraMap (ZMod p) F a)
  let τ := fun a : ZMod p => π (τ₀ a)
  have hp := (Fact.out : p.Prime)
  have hτ (a : ZMod p) : τ a ^p = τ a := by
    simp only [τ, τ₀, ← map_pow, ZMod.pow_card]
  let b := Pi.basisFun (ZMod p) (Fin n)
  let Z (x : Fin n → ZMod p) := teichmuller p z + ∑ i, teichmuller p (l (b i))*τ₀ (x i)
  have H (x : Fin n → ZMod p) : (p:W) ∣ Z x - teichmuller p (z+l x) := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    change WittVector.constantCoeff (Z x - teichmuller p (z+l x)) = 0
    have he : ∑ i, x i • l (b i) = l x := by
      calc
        _ = ∑ i, l (b.repr x i • b i) := by
          apply sum_congr rfl; intro i _; rw [l.map_smul]; rfl
        _ = _ := by rw [← map_sum, b.sum_repr]
    simp only [Z, τ₀, map_sub, map_add, map_sum, map_mul, constantCoeff_apply,
      teichmuller_coeff_zero, add_sub_add_left_eq_sub, sub_eq_zero]
    simpa [Algebra.smul_def, mul_comm] using he
  have hb : Bounded p τ n 1 (fun x => π (Z x)) := by
    let f (i : Fin n) (x : Fin n → ZMod p) := π (teichmuller p (l (b i)))*τ (x i)
    have Hs := Bounded.sum (p := p) (τ := τ) univ f (fun i _ =>
      (Bounded.coord (p := p) (τ := τ) i).smul (π (teichmuller p (l (b i)))))
    have HH := (Bounded.const (p := p) (τ := τ) 1 (π (teichmuller p z))).add Hs
    convert HH using 1
    ext x; simp [Z, f, τ, Pi.add_apply, Finset.sum_apply]
  obtain ⟨u, _, hq⟩ := FiniteField.card F p
  let s := (u:ℕ)*N
  have hb' (a : ℕ) : Bounded p τ n 1 ((fun x => π (Z x))^(p^a)) := by
    induction a with
    | zero => simpa using hb
    | succ a ih => simpa only [pow_succ p, pow_mul] using ih.pow_prime hp hτ
  have he (x : Fin n → ZMod p) : π (teichmuller p (z+l x)) = π (Z x)^(p^s) := by
    have hh := power_precision (p := p) _ _ (H x) s
    have hT : (teichmuller p (z+l x))^(p^s) = teichmuller p (z+l x) := by
      rw [← map_pow, show p^s = Fintype.card F ^ N by rw [hq, ← pow_mul]]
      rw [FiniteField.pow_card_pow]
    rw [hT] at hh
    symm
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact (pow_dvd_pow (p:W) (show N ≤ s+1 by
      exact (Nat.le_mul_of_pos_left N u.2).trans (Nat.le_succ s))).trans hh
  change Bounded p τ n 1 (fun x => π (teichmuller p (z+l x)))
  simpa only [he, Pi.pow_def] using hb' s

/-- A Teichmüller moment over an affine prime-field grid gains one power of the
    prime per free dimension after deducting its digit degree. -/
public theorem affine_moment {n r : ℕ}
    (l : Fin r → (Fin n → ZMod p) →ₗ[ZMod p] F) (z : Fin r → F) (m : Fin r → ℕ) :
    (p : WittVector p F)^(n-(∑ i, (p.digits (m i)).sum)/(p-1)) ∣
      ∑ x, ∏ i, (teichmuller p (z i + l i x))^(m i) := by
  classical
  let W := WittVector p F
  let d := ∑ i, (p.digits (m i)).sum
  let N := n-d/(p-1)
  let I : Ideal W := Ideal.span {(p:W)^N}
  let π := Ideal.Quotient.mk I
  let τ (a : ZMod p) := π (teichmuller p (algebraMap (ZMod p) F a))
  let f (i : Fin r) (x : Fin n → ZMod p) := π (teichmuller p (z i + l i x))
  have hp := (Fact.out : p.Prime)
  have hτ (a : ZMod p) : τ a ^p = τ a := by simp only [τ, ← map_pow, ZMod.pow_card]
  have hb := Bounded.prod (p := p) (τ := τ) univ (fun i => (p.digits (m i)).sum)
    (fun i => (f i)^(m i)) (fun i _ =>
      (affine_approx N (l i) (z i)).pow_digit hp hτ (m i))
  have hx (k : ℕ) (hk : k < p-1) : (p : W ⧸ I) ∣ ∑ a, τ a ^k := by
    simpa [τ] using map_dvd π (prime_coordinate_sum (F := F) k hk)
  have hh := hb.sum_dvd hp hx
  have hz : (p : W ⧸ I)^N = 0 := by
    rw [← map_natCast π p, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  change (p : W ⧸ I)^N ∣ _ at hh
  rw [hz, zero_dvd_iff] at hh
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  simpa only [map_sum, map_prod, map_pow, Finset.prod_apply, Pi.pow_apply, f] using hh

end WardGriesmer.LiftedDegree
