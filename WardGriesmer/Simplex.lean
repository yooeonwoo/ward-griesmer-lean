module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

open scoped BigOperators Classical
open Polynomial Finset

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F]

private theorem field_root_product {K : Type*} [Field K] [Algebra F K] (u : K) :
    (∏ a : F, (u - algebraMap F K a)) = u ^ Fintype.card F - u := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hm : (X ^ q - X : Polynomial F).Monic :=
    monic_X_pow_sub (by simpa using (show (1 : WithBot ℕ) < q by exact_mod_cast hq))
  have H := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X F, ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq F hq])
  rw [FiniteField.roots_X_pow_card_sub_X F] at H
  change (∏ a : F, (X - C a)) = X^q - X at H
  simpa using congrArg (Polynomial.aeval u) H

private theorem homogeneous_product_field {K : Type*} [Field K] [Algebra F K] (u v : K) :
    (∏ a : F, (u - algebraMap F K a * v)) = u ^ Fintype.card F - u*v^(Fintype.card F-1) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  by_cases hv : v = 0
  · simp [hv, zero_pow (show Fintype.card F - 1 ≠ 0 by change q-1 ≠ 0; omega)]
  have he (a : F) : u - algebraMap F K a*v = (u/v - algebraMap F K a)*v := by
    field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib, field_root_product, Finset.prod_const, Finset.card_univ,
    sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hv)]
  congr 1
  change u / v * v ^ q = u * v ^ (q-1)
  conv_lhs => rw [← Nat.sub_add_cancel hq.le, pow_succ]
  field_simp

public theorem homogeneous_product {R : Type*} [CommRing R] [IsDomain R] [Algebra F R]
    (u v : R) : (∏ a : F, (u - a • v)) = u ^ Fintype.card F - u*v^(Fintype.card F-1) := by
  let K := FractionRing R
  apply IsFractionRing.injective R K
  simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply F R K] using
    (homogeneous_product_field (F := F) (algebraMap R K u) (algebraMap R K v))

private theorem qpow_sub {R : Type*} [CommRing R] [Algebra F R] (u v : R) :
    (u-v)^Fintype.card F = u^Fintype.card F - v^Fintype.card F :=
  map_sub (FiniteField.frobeniusAlgHom F R) u v

/-- A coset of an `r`-space has a product close to one. The second alternative
    records the stronger bound in dimension zero. -/
public theorem affine_product_gap {R : Type*} [CommRing R] [IsDomain R] [Algebra F R]
    (T : R) (r : ℕ) (L : (Fin r → F) →ₗ[F] R) (z : R) :
    T^((Fintype.card F-1)*Fintype.card F^(r-1)) ∣
      (∏ a, (1 - T*(z + L a))) - 1 ∨ r = 0 := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  suffices H : ∀ (s : ℕ) (l : (Fin s → F) →ₗ[F] R),
      ∃ P : R →ₗ[F] R, (∀ u, P u = ∏ a, (u - T*l a)) ∧
      (∀ v, T^(q^s) ∣ P (T*v)) ∧
      T^(q^s - q^(s-1)) ∣ P 1 - 1 by
    obtain ⟨P, hp, hT, h1⟩ := H r L
    cases r with
    | zero => exact Or.inr rfl
    | succ s =>
      left
      have Hs : q^(s+1) - q^s = (q-1)*q^s := by rw [pow_succ', Nat.sub_mul, one_mul]
      simp only [Nat.add_sub_cancel, Hs] at h1 ⊢
      have he : (∏ a, (1 - T*(z + L a))) = P (1 - T*z) := by
        rw [hp]; apply prod_congr rfl; intro a _; ring
      rw [he, map_sub, sub_right_comm]
      apply dvd_sub h1
      apply dvd_trans (pow_dvd_pow T ?_) (hT z)
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  intro s
  induction s with
  | zero =>
    intro l
    refine ⟨LinearMap.id, ?_, ?_, ?_⟩
    · intro u
      have hl (x : Fin 0 → F) : l x = 0 := by rw [Subsingleton.elim x 0, map_zero]
      simp [hl]
    · intro v; simp
    · simp
  | succ s ih =>
    intro l
    let tail : (Fin s → F) →ₗ[F] (Fin (s+1) → F) :=
      { toFun := fun v => Fin.cons 0 v
        map_add' := fun a b => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := fun a b => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let e : Fin (s+1) → F := Fin.cons 1 0
    obtain ⟨P, hp, hT, h1⟩ := ih (l.comp tail)
    let b := P (T*l e)
    let D := (FiniteField.frobeniusAlgHom F R).toLinearMap.comp P -
      LinearMap.mulLeft F (b^(q-1)) ∘ₗ P
    have dval (u : R) : D u = (P u)^q - P u*b^(q-1) := by
      change _ - b^(q-1)*P u = _
      rw [mul_comm (b^(q-1))]; rfl
    have hd (u : R) : D u = ∏ a, (u - T*l a) := by
      rw [dval, ← homogeneous_product (F := F)]
      let E := Fin.consEquiv (fun _ : Fin (s+1) => F)
      rw [← E.prod_comp, Fintype.prod_prod_type]
      apply prod_congr rfl
      intro c _
      rw [show c • b = P (c • (T*l e)) by rw [map_smul], ← map_sub, hp]
      apply prod_congr rfl
      intro a _
      have hcons : E (c,a) = c • e + tail a := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [E, e, tail]
      rw [hcons, map_add, map_smul, LinearMap.comp_apply, Algebra.smul_def, Algebra.smul_def]
      ring
    refine ⟨D, hd, ?_, ?_⟩
    · intro v
      rw [hd]
      simp_rw [← mul_sub, Finset.prod_mul_distrib]
      simp [q]
    · rw [dval, sub_right_comm]
      have hpow : T^((q^s - q^(s-1))*q) ∣ (P 1)^q-1 := by
        have h := pow_dvd_pow_of_dvd h1 q
        simpa only [q, ← pow_mul, qpow_sub (F := F), one_pow] using h
      have hb : T^(q^s*(q-1)) ∣ b^(q-1) := by
        simpa only [pow_mul] using pow_dvd_pow_of_dvd (hT (l e)) (q-1)
      simp only [Nat.add_sub_cancel]
      have hh : q^(s+1) - q^s = q^s*(q-1) := by rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
      rw [hh]
      apply dvd_sub _ (dvd_mul_of_dvd_right hb _)
      cases s with
      | zero =>
        have hl (x : Fin 0 → F) : (l.comp tail) x = 0 := by rw [Subsingleton.elim x 0, map_zero]
        have hz : P 1 = 1 := by simpa only [hl, mul_zero, sub_zero, prod_const_one] using hp 1
        simp [hz]
      | succ s =>
        convert hpow using 2
        simp only [Nat.add_sub_cancel, pow_succ, Nat.sub_mul, Nat.mul_sub_left_distrib, mul_one]

end WardGriesmer
