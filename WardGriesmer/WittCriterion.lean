module

public import WardGriesmer.Defs
public import WardGriesmer.Moments
import WardGriesmer.Incidence
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset WittVector

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]

private theorem subspace_moment {r s f : ℕ} (hcard : Fintype.card F = p^f)
    (hd : Module.finrank F V = s) (L : Fin r → Module.Dual F V) (z : Fin r → F) (m : Fin r → ℕ) :
    (p : WittVector p F)^(f*s-(∑ i, (p.digits (m i)).sum)/(p-1)) ∣
      ∑ x : V, ∏ i, teichmuller p (z i+L i x)^m i := by
  classical
  let _ := ZMod.algebra F p
  have hp := (Fact.out : p.Prime)
  have hf : Module.finrank (ZMod p) F = f := by
    apply pow_right_injective₀ hp.pos hp.ne_one
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rwa [ZMod.card, hcard, eq_comm] at this
  let E := (Module.finBasisOfFinrankEq F V hd).equivFun.symm
  have hdim : Module.finrank (ZMod p) (Fin s → F) = f*s := by
    rw [← Module.finrank_mul_finrank (ZMod p) F, hf, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let U := (Module.finBasisOfFinrankEq (ZMod p) (Fin s → F) hdim).equivFun.symm
  rw [← E.toEquiv.sum_comp, ← U.toEquiv.sum_comp]
  exact LiftedDegree.affine_moment (fun i => ((L i).comp E.toLinearMap).restrictScalars (ZMod p)
    ∘ₗ U.toLinearMap) z m

private theorem slice_moment {r k f : ℕ} (hcard : Fintype.card F = p^f)
    (hd : Module.finrank F V = k+1) (L : Fin r → Module.Dual F V) (m : Fin r → ℕ)
    (a : Module.Dual F V) :
    (p : WittVector p F)^(f*k-(∑ i, (p.digits (m i)).sum)/(p-1)) ∣
      ∑ x : V, if a x = 1 then ∏ i, teichmuller p (L i x)^m i else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  let _ := Fintype.ofFinite a.ker
  have hd' := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  rw [hd, Nat.add_right_cancel_iff] at hd'
  obtain ⟨z,hz⟩ := LinearMap.surjective ha 1
  let E : a.ker ≃ {x : V // a x = 1} :=
    { toFun := fun y => ⟨z+y, by simp [hz, show a y = 0 from y.property]⟩
      invFun := fun x => ⟨x-z, by change a (x.val-z) = 0; simp [hz, x.property]⟩
      left_inv := fun y => by ext; simp
      right_inv := fun x => by ext; simp }
  rw [Finset.sum_ite, sum_const_zero, add_zero, Finset.sum_subtype (p := fun x => a x = 1) _ (by simp),
    ← E.sum_comp]
  simpa [E, map_add] using subspace_moment hcard hd' (fun i => (L i).comp a.ker.subtype) (fun i => L i z) m

private theorem incidence_sum {R : Type*} [CommRing R] [Fintype (Module.Dual F V)] {k n h : ℕ}
    (hd : Module.finrank F V = k+2) (B : Fin n → Module.Dual F V)
    (φ : Module.Dual F V → R) (h0 : φ 0 = 0) (I : Ideal R)
    (hw : ∀ x, h ∣ (univ.filter (fun i => B i x ≠ 0)).card)
    (hall : (h:R) * ∑ l, φ l ∈ I)
    (hsl : ∀ x : V, ((Fintype.card F*h:ℕ):R) * (∑ l, if l x = 1 then φ l else 0) ∈ I) :
    ((Fintype.card F^(k+1):ℕ):R) * (∑ i, ∑ c : F, φ (c • B i)) ∈ I := by
  classical
  let π := Ideal.Quotient.mk I
  let g (l : Module.Dual F V) := Multiplicative.ofAdd (π (φ l))
  have g0 : g 0 = 1 := by simp [g,h0]
  have all : (∏ a, g a)^h = 1 := by
    apply Multiplicative.toAdd.injective
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hall
    simpa [g, nsmul_eq_mul, map_sum, π] using hh
  have sl (x : V) : (∏ a, if a x = 1 then g a else 1)^(Fintype.card F*h) = 1 := by
    apply Multiplicative.toAdd.injective
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (hsl x)
    simpa [g, nsmul_eq_mul, map_sum, π, apply_ite] using hh
  have H := congrArg Multiplicative.toAdd (ray_product_eq_one hd B g g0 hw all sl)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [g, nsmul_eq_mul, π] using H

/-- Hence the digit quotient in Ward's bound is an exact integer. -/
public theorem digit_sum_divisible {p f r : ℕ} (hp : p.Prime) (m : Fin r → ℕ)
    (h : p^f-1 ∣ ∑ i, m i) : p-1 ∣ ∑ i, (p.digits (m i)).sum := by
  have H : p ≡ 1 [MOD p-1] := by
    have H := (Nat.add_modEq_right_iff (a := p-1) (b := 1) (n := p-1)).mpr (dvd_refl _)
    simpa [Nat.sub_add_cancel hp.one_lt.le] using H
  have hh (i : Fin r) : m i ≡ (p.digits (m i)).sum [MOD p-1] := by
    simpa only [Nat.ofDigits_digits, Nat.ofDigits_one] using Nat.ofDigits_modEq' p 1 (p-1) H (p.digits (m i))
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.sum (fun i _ => hh i)).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr ((Nat.sub_one_dvd_pow_sub_one p f).trans h)))

/-- Necessary direction of Ward's Teichmüller divisibility criterion, in integral
    divisibility form. The sum of digit sums is divisible by `p-1` under the
    positive-multiple hypothesis. -/
public theorem teichmuller_divisibility_criterion {r n t f : ℕ}
    (hf : 1 ≤ f) (hq : Fintype.card F = p^f) (_ht : 1 ≤ t)
    (D : Submodule F (Fin n → F)) (b : Module.Basis (Fin r) F D) (hD : IsDivisibleCode D (p^t))
    (m : Fin r → ℕ) (_hm : ∀ i, m i ≤ Fintype.card F-1)
    (hmpos : 0 < ∑ i, m i) (hmdiv : Fintype.card F-1 ∣ ∑ i, m i) :
    (p : WittVector p F)^(t+f-(∑ i, (p.digits (m i)).sum)/(p-1)) ∣
      ∑ l : Fin n, ∏ i : Fin r, teichmuller p ((b i : Fin n → F) l)^(m i) := by
  classical
  let W := WittVector p F
  let q := Fintype.card F
  let δ := (∑ i, (p.digits (m i)).sum)/(p-1)
  let k := Module.finrank F D
  let V := D × (Fin 2 → F)
  let _ := Fintype.ofFinite V
  let U := Module.Dual F V
  let _ : Fintype U := Fintype.ofInjective (fun a : U => (a : V → F)) DFunLike.coe_injective
  let hd : Module.finrank F V = k+2 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hdU : Module.finrank F U = k+2 := by rw [Subspace.dual_finrank_eq, hd]
  let B (l : Fin n) : U := ((LinearMap.proj l).comp D.subtype).comp (LinearMap.fst F D (Fin 2 → F))
  let L (i : Fin r) : Module.Dual F U := (Module.Dual.eval F V) (b i,0)
  let φ (a : U) : W := ∏ i, teichmuller p (L i a)^m i
  have hφ0 : φ 0 = 0 := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (m i))).mp hmpos
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi.ne'])
  have hscale (a : U) (c : F) (hc : c ≠ 0) : φ (c • a) = φ a := by
    have ht1 : teichmuller p c ^ (∑ i, m i) = 1 := by
      obtain ⟨v,hv⟩ := hmdiv
      rw [← map_pow, hv, pow_mul, FiniteField.pow_card_sub_one_eq_one c hc, one_pow, map_one]
    simp [φ, map_smul, smul_eq_mul, mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht1]
  let M := ∑ l, φ (B l)
  have hray (l : Fin n) : (∑ c : F, φ (c • B l)) = (q-1:ℕ) * φ (B l) := by
    have h (c : F) : φ (c • B l) = if c ≠ 0 then φ (B l) else 0 := by
      by_cases hc : c=0 <;> simp [hc, hscale, hφ0]
    simp_rw [h]
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    have he : univ.filter (fun c : F => c ≠ 0) = univ.erase 0 := by ext; simp
    simp [he,q]
  let N := t+f*(k+2)-δ
  let I : Ideal W := Ideal.span {(p:W)^N}
  have hall : ((p^t:ℕ):W)*(∑ a, φ a) ∈ I := by
    apply Ideal.mem_span_singleton.mpr
    have H := subspace_moment hq hdU L 0 m
    simp only [Pi.zero_apply, zero_add] at H
    change (p:W)^(f*(k+2)-δ) ∣ ∑ a, φ a at H
    rw [Nat.cast_pow]
    apply (pow_dvd_pow (p:W) (show N ≤ t+(f*(k+2)-δ) by dsimp [N]; omega)).trans
    rw [pow_add]; exact mul_dvd_mul_left _ H
  have hslice (x : V) : ((q*p^t:ℕ):W) * (∑ l : U, if l x=1 then φ l else 0) ∈ I := by
    apply Ideal.mem_span_singleton.mpr
    have H := slice_moment hq hdU L m ((Module.Dual.eval F V) x)
    change (p:W)^(f*(k+1)-δ) ∣ ∑ l : U, if l x=1 then φ l else 0 at H
    change (p:W)^N ∣ ((Fintype.card F*p^t:ℕ):W) * _
    rw [hq, ← pow_add, Nat.cast_pow]
    apply (pow_dvd_pow (p:W) (show N ≤ f+t+(f*(k+1)-δ) by
      dsimp [N]; rw [show f*(k+2)=f*(k+1)+f by ring]; omega)).trans
    rw [pow_add _ (f+t)]; exact mul_dvd_mul_left _ H
  have HH := incidence_sum hd B φ hφ0 I (fun x => hD x.1 x.1.property) hall hslice
  simp_rw [hray] at HH
  rw [← mul_sum, Ideal.mem_span_singleton] at HH
  change (p:W)^N ∣ ((q^(k+1):ℕ):W) * ((q-1:ℕ)*M) at HH
  change (p:W)^(t+f-δ) ∣ M
  by_cases he : t+f ≤ δ
  · simp [Nat.sub_eq_zero_of_le he]
  have hN : N = f*(k+1)+(t+f-δ) := by
    dsimp [N]; rw [show f*(k+2)=f*(k+1)+f by ring]; omega
  have hq' : q=p^f := hq
  rw [hq', ← pow_mul, Nat.cast_pow, hN, pow_add] at HH
  have hp0 : (p:W) ≠ 0 := WittVector.p_nonzero p F
  have H := (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp HH
  have hunit : IsUnit ((p^f-1:ℕ):W) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff ((p^f-1:ℕ):W) ≠ 0
    rw [map_natCast, Nat.cast_sub (show 1 ≤ p^f from pow_pos (Fact.out : p.Prime).pos _), Nat.cast_pow, CharP.cast_eq_zero F p,
      zero_pow (by omega : f ≠ 0), Nat.cast_one]
    simp
  exact (hunit.dvd_mul_left).mp H

end WardGriesmer
