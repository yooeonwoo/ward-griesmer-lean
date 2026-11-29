module

public import WardGriesmer.Coefficients
import WardGriesmer.Incidence
import WardGriesmer.Simplex
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

open scoped BigOperators Classical
open Polynomial Finset

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F]

private theorem space_gap {V R : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype V] [CommRing R] [IsDomain R] [Algebra F R] {k : ℕ} (hd : Module.finrank F V = k+1)
    (L : V →ₗ[F] R) (T z : R) :
    T^((Fintype.card F-1)*Fintype.card F^k) ∣ (∏ a, (1-T*(z + L a))) - 1 := by
  let E := (Module.finBasisOfFinrankEq F V hd).equivFun.symm
  have h := (affine_product_gap T (k+1) (L.comp E.toLinearMap) z).resolve_right (by omega)
  rw [← E.toEquiv.prod_comp]
  exact h

private theorem slice_gap {V R : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype V] [CommRing R] [IsDomain R] [Algebra F R] {k : ℕ} (hd : Module.finrank F V = k+2)
    (L : V →ₗ[F] R) (T : R) (a : Module.Dual F V) :
    T^((Fintype.card F-1)*Fintype.card F^k) ∣
      (∏ x : V, if a x = 1 then 1-T*L x else 1) - 1 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  let _ := Fintype.ofFinite a.ker
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  have hd' : Module.finrank F a.ker = k+1 := by omega
  obtain ⟨z, hz⟩ := LinearMap.surjective ha 1
  let E : a.ker ≃ {x : V // a x = 1} :=
    { toFun := fun y => ⟨z+y, by simp [hz, show a y = 0 from y.property]⟩
      invFun := fun x => ⟨x-z, by change a (x.val-z) = 0; simp [hz, x.property]⟩
      left_inv := fun y => by ext; simp
      right_inv := fun x => by ext; simp }
  rw [Finset.prod_ite, prod_const_one, mul_one, Finset.prod_subtype (p := fun x => a x = 1) _ (by simp),
    ← E.prod_comp]
  simpa [E, map_add] using space_gap hd' (L.comp a.ker.subtype) T (L z)

private theorem coeff_descent {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (a h d : ℕ) (hd : 0 < d) (E : Polynomial R)
    (H : X^((d*p^a)*h) ∣ (expand R d (E.comp (-X)))^(p^a) - 1) :
    X^h ∣ E-1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let P := (E.comp (-X))-1
  have HH : X^((d*p^a)*h) ∣ (expand R d P)^(p^a) := by
    simpa [P, sub_pow_expChar_pow] using H
  have HP : X^h ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hlt : (j*d)*p^a < (d*p^a)*h := by
      rw [mul_assoc, mul_comm (d*p^a)]
      exact Nat.mul_lt_mul_of_pos_right hj (Nat.mul_pos hd (pow_pos hp _))
    have he := X_pow_dvd_iff.mp HH _ hlt
    rw [← map_iterateFrobenius_expand p, coeff_map, coeff_expand_mul (pow_pos hp _),
      coeff_expand_mul hd, iterateFrobenius_def] at he
    exact (pow_eq_zero_iff (pow_pos hp a).ne').mp he
  obtain ⟨g, hg⟩ := HP
  have H' := congrArg (fun f : Polynomial R => f.comp (-X)) hg
  simp only [P, sub_comp, comp_neg_X_comp_neg_X, one_comp, mul_comp, pow_comp, X_comp] at H'
  exact ⟨(-1)^h*g.comp (-X), by rw [H', ← mul_assoc, ← mul_pow]; ring_nf⟩

/-- Transfer a divisibility relation on evaluations of a family of forms to its
    coefficient identity over an arbitrary integral domain extending the base field. -/
public theorem coefficient_transfer {V R : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype V] [CommRing R] [IsDomain R] [Algebra F R] {k n p t : ℕ}
    [Fact p.Prime] [CharP F p] [CharP R p] (hd : Module.finrank F V = k+2)
    (B : Fin n → Module.Dual F V) (L : Module.Dual F V →ₗ[F] R)
    (hw : ∀ x, p^t ∣ (univ.filter (fun i => B i x ≠ 0)).card) :
    (X : Polynomial R)^(p^t) ∣ (∏ i, (1 + C ((L (B i))^(Fintype.card F-1))*X))-1 := by
  classical
  let W := Module.Dual F V
  let _ : Fintype W := Fintype.ofInjective (fun a : W => (a : V → F)) DFunLike.coe_injective
  let q := Fintype.card F
  let m := q^(k+1)
  let h := p^t
  let d := q-1
  let N := (d*m)*h
  let I : Ideal (Polynomial R) := Ideal.span {X^N}
  let π := Ideal.Quotient.mk I
  let L' : W →ₗ[F] Polynomial R := (Algebra.linearMap R (Polynomial R)).restrictScalars F ∘ₗ L
  let Z (a : W) := (1-X*L' a)
  let f (a : W) := π (Z a)
  have hf0 : f 0 = 1 := by simp [f, Z]
  have hdW : Module.finrank F W = k+2 := by rw [Subspace.dual_finrank_eq, hd]
  have proj (P : Polynomial R) : π P = 1 ↔ X^N ∣ P - 1 := by
    change Ideal.Quotient.mk I P = 1 ↔ _
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hfull : (∏ a : W, f a)^h = 1 := by
    change (∏ a : W, π (Z a))^h = 1
    rw [← map_prod, ← map_pow, proj]
    have h1 := space_gap hdW L' X 0
    simp only [zero_add] at h1
    have h2 := pow_dvd_pow_of_dvd h1 h
    simpa only [h, q, m, d, N, Z, ← pow_mul, sub_pow_expChar_pow, one_pow] using h2
  obtain ⟨u, _, hu⟩ := FiniteField.card F p
  have hq : q = p^(u:ℕ) := hu
  have hfib (x : V) : (∏ a : W, if a x = 1 then f a else 1)^(q*h) = 1 := by
    let ev : Module.Dual F W := (Module.Dual.eval F V) x
    let S := ∏ a : W, if ev a = 1 then Z a else 1
    have he : (∏ a : W, if a x = 1 then f a else 1) = π S := by
      simp only [S, map_prod]; apply prod_congr rfl; intro a _
      change (if ev a = 1 then π _ else _) = _
      split_ifs <;> simp
    rw [he, ← map_pow, proj]
    have hh := slice_gap hdW L' X ev
    change X^(d*q^k) ∣ S-1 at hh
    have H := pow_dvd_pow_of_dvd hh (q*h)
    have hN : (d*q^k)*(q*h) = N := by dsimp [N, m]; rw [pow_succ]; ring
    rw [← pow_mul, hN, hq, show p^(u:ℕ)*h = p^((u:ℕ)+t) by rw [pow_add],
      sub_pow_expChar_pow, one_pow] at H
    simpa only [hq, h, ← pow_add] using H
  have H := ray_product_eq_one hd B f hf0 hw hfull hfib
  let E : Polynomial R := ∏ i, (1 + C ((L (B i))^d)*X)
  have ray (i : Fin n) : (∏ c : F, Z (c • B i)) = 1 - (X*L' (B i))^d := by
    calc
      _ = ∏ c : F, (1 - c • (X*L' (B i))) := by
        apply prod_congr rfl; intro c _
        simp [Z, Algebra.smul_def, mul_left_comm]
      _ = _ := by simpa [d, q] using homogeneous_product (F := F) (1 : Polynomial R) (X*L' (B i))
  have he : (∏ i, ∏ c : F, Z (c • B i)) = expand R d (E.comp (-X)) := by
    simp only [E, Polynomial.prod_comp, add_comp, one_comp, mul_comp, C_comp, X_comp,
      map_prod, map_add, map_one, map_mul, expand_C, map_neg, expand_X, ray]
    apply prod_congr rfl; intro i _
    change 1 - (X*C (L (B i)))^d = _
    rw [mul_pow, map_pow]; ring
  change (∏ i, ∏ c : F, π (Z (c • B i)))^m = 1 at H
  have H' : π ((∏ i, ∏ c : F, Z (c • B i))^m) = 1 := by simpa only [map_pow, map_prod] using H
  rw [proj, he] at H'
  have hm : m = p^((u:ℕ)*(k+1)) := by simp [m,hq,pow_mul]
  have hpos : 0 < d := Nat.sub_pos_of_lt Fintype.one_lt_card
  change X^(d*m*h) ∣ (expand R d (E.comp (-X)))^m-1 at H'
  rw [hm] at H'
  exact coeff_descent _ h d hpos E H'

public theorem coefficient_transfer_all {V R : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [CommRing R] [IsDomain R] [Algebra F R] {n p t : ℕ}
    [Fact p.Prime] [CharP F p] [CharP R p] (B : Fin n → Module.Dual F V)
    (L : Module.Dual F V →ₗ[F] R) (hw : ∀ x, p^t ∣ (univ.filter (fun i => B i x ≠ 0)).card) :
    (X : Polynomial R)^(p^t) ∣ (∏ i, (1 + C ((L (B i))^(Fintype.card F-1))*X))-1 := by
  let U := V × (Fin 2 → F)
  let hd : Module.finrank F U = Module.finrank F V + 2 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let B' (i : Fin n) := (B i).comp (LinearMap.fst F V (Fin 2 → F))
  let L' : Module.Dual F U →ₗ[F] R :=
    L.comp ((LinearMap.inl F V (Fin 2 → F)).dualMap)
  have H := coefficient_transfer hd B' L' (p := p) (t := t) (fun x => hw x.1)
  have hl (i : Fin n) : L' (B' i) = L (B i) := by
    apply congrArg L
    ext x
    rfl
  simpa only [hl] using H

public theorem formal_polynomial_vanishing {p t r n : ℕ} [Fact p.Prime] [CharP F p]
    (D : Submodule F (Fin n → F)) (b : Module.Basis (Fin r) F D)
    (_ht : 1 ≤ t) (hD : IsDivisibleCode D (p^t)) {j : ℕ} (hj : 1 ≤ j) (hjt : j < p^t) :
    weightCoefficient (fun i => (b i : Fin n → F)) j = 0 := by
  classical
  let _ := Fintype.ofFinite D
  let B (l : Fin n) : Module.Dual F D := (LinearMap.proj l).comp D.subtype
  let L : Module.Dual F D →ₗ[F] MvPolynomial (Fin r) F :=
    ∑ i : Fin r, ((Module.Dual.eval F D) (b i)).smulRight (MvPolynomial.X i)
  have h := coefficient_transfer_all B L (p := p) (t := t) (fun x => hD x x.property)
  have he := X_pow_dvd_iff.mp h j hjt
  have hl (l : Fin n) : L (B l) = ∑ i : Fin r, MvPolynomial.C ((b i : Fin n → F) l)*MvPolynomial.X i := by
    simp [L, B, LinearMap.sum_apply, Algebra.smul_def]
  simpa only [hl, weightCoefficient, coeff_sub, coeff_one, ite_eq_right_iff.mpr
    (show j = 0 → (1 : MvPolynomial (Fin r) F) = 0 by omega), sub_zero] using he

end WardGriesmer
