module

public import WardGriesmer.Formal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open scoped BigOperators Classical
open Polynomial Finset

namespace WardGriesmer

private noncomputable def profile {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (z : Fin n → R) (j : ℕ) : R :=
  (∏ i, (1 + C ((z i)^d)*X)).coeff j

private theorem map_profile {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K)
    {n : ℕ} (d : ℕ) (z : Fin n → R) (j : ℕ) :
    φ (profile d z j) = profile d (fun i => φ (z i)) j := by
  unfold profile
  rw [← coeff_map]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  simp only [map_pow]

private theorem profile_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (d : ℕ) (z : Fin n → Polynomial R) (hz : ∀ i, (z i).natDegree ≤ 1) (j : ℕ) :
    (profile d z j).natDegree ≤ d*j := by
  suffices ∀ (s : Finset (Fin n)) (j : ℕ),
      ((∏ i ∈ s, (1 + C ((z i)^d)*X)).coeff j).natDegree ≤ d*j from this univ j
  intro s
  induction s using Finset.induction_on with
  | empty => intro j; cases j <;> simp [coeff_one]
  | @insert i s hi ih =>
    let P := ∏ i ∈ s, (1+C ((z i)^d)*X)
    have hP (k : ℕ) : (P.coeff k).natDegree ≤ d*k := ih k
    have hrec : (∏ l ∈ insert i s, (1+C ((z l)^d)*X)) = P+(C ((z i)^d)*P)*X := by
      rw [prod_insert hi]; dsimp [P]; ring
    intro j
    rw [hrec]
    cases j with
    | zero => simpa using hP 0
    | succ j =>
      rw [coeff_add, coeff_mul_X, coeff_C_mul]
      apply natDegree_add_le_of_degree_le (hP _)
      apply natDegree_mul_le.trans
      have hi' : ((z i)^d).natDegree ≤ d := by
        simpa using (natDegree_pow_le (p := z i) (n := d)).trans (Nat.mul_le_mul_left d (hz i))
      have := hP j
      rw [Nat.mul_succ]; omega

variable {F : Type*} [Field F] [Fintype F]

private theorem scalar_profile {n : ℕ} (c : Fin n → F) (j : ℕ) :
    profile (Fintype.card F-1) c j = ((hammingWeight c).choose j : F) := by
  let A (_ : Fin 1) := c
  have he := eval_weightCoefficient A (fun _ => 1) j
  rw [weightCoefficient, ← coeff_map] at he
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X] at he
  simpa [profile, A, Fin.sum_univ_one] using he

/-- A line through a generic message meets the prescribed kernels at distinct parameters.
    Specializing its coefficient polynomial at these parameters bounds the number of roots. -/
public theorem shortening_forms {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype V] {n p t : ℕ} [Fact p.Prime] [CharP F p]
    (A : Fin n → Module.Dual F V) (S : Finset (Module.Dual F V))
    (hdist : ∀ l ∈ S, ∀ m ∈ S, l ≠ m → ∀ a : F, l ≠ a • m)
    (ht : 1 ≤ t) (hsize : (Fintype.card F-1)*p^(t-1) < S.card)
    (hdiv : ∀ l ∈ S, ∀ y : V, l y = 0 → p^t ∣ hammingWeight (fun i => A i y))
    (x : V) : p^t ∣ hammingWeight (fun i => A i x) := by
  classical
  by_contra hn
  have hnx (l : S) : l.val x ≠ 0 := fun h => hn (hdiv _ l.property x h)
  let b := Module.finBasis F V
  let I := Fin (Module.finrank F V)
  let R := MvPolynomial I F
  let g : Module.Dual F V →ₗ[F] R :=
    ∑ i : I, ((Module.Dual.eval F V) (b i)).smulRight (MvPolynomial.X i)
  have eval_g (l : Module.Dual F V) (u : I → F) :
      MvPolynomial.eval u (g l) = ∑ i, l (b i)*u i := by
    simp [g, R, I, LinearMap.sum_apply, Algebra.smul_def]
  have hg : Function.Injective g := by
    intro l m h
    apply b.ext; intro i
    have E := congrArg (MvPolynomial.eval (Pi.single i 1)) h
    simpa [eval_g, Pi.single_apply, mul_ite] using E
  let N (l : S) : Module.Dual F V := (l.val x)⁻¹ • l.val
  let root (l : S) : R := -g (N l)
  have hroot : Function.Injective root := by
    intro l m h
    have hN : N l = N m := hg (neg_injective h)
    by_contra hne
    apply hdist l l.property m m.property (fun hh => hne (Subtype.ext hh)) ((l.val x)*(m.val x)⁻¹)
    have he := congrArg (fun z : Module.Dual F V => (l.val x) • z) hN
    simpa [N, smul_smul, hnx l] using he
  let q := Fintype.card F
  let z (i : Fin n) : Polynomial R := C (g (A i)) + C (MvPolynomial.C (A i x))*X
  apply hn
  apply pow_dvd_of_binomial_digits (F := F)
  intro a hat
  let j := p^a
  have hj : 0 < j := pow_pos (Fact.out : p.Prime).pos _
  have hjt : j < p^t := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hat
  let P := profile (q-1) z j
  have hp0 : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hroot
    · intro l
      let K := l.val.ker
      let _ := Fintype.ofFinite K
      have hNx : N l x = 1 := by simp [N, hnx]
      let proj : V →ₗ[F] K := (LinearMap.id - (N l).smulRight x).codRestrict K (fun y => by
        change l.val (y - (N l y) • x) = 0
        simp [N, hnx, mul_comm])
      let B (i : Fin n) : Module.Dual F K := (A i).comp K.subtype
      let g' := g.comp proj.dualMap
      have hrel (i : Fin n) : g' (B i) = (z i).eval (root l) := by
        have he : proj.dualMap (B i) = A i - (A i x) • N l := by
          ext y
          change A i (y-(N l y) • x) = A i y - (A i x)*N l y
          simp [mul_comm]
        change g (proj.dualMap (B i)) = _
        rw [he]
        simp [z, root, R, Algebra.smul_def, sub_eq_add_neg]
      have H := coefficient_transfer_all B g' (t := t) (p := p)
        (fun y => hdiv _ l.property y y.property)
      have HH := X_pow_dvd_iff.mp H j hjt
      change (Polynomial.evalRingHom (root l)) (profile (q-1) z j) = 0
      rw [map_profile]
      simpa only [profile, hrel, q, coeff_sub, coeff_one, ite_eq_right_iff.mpr (fun h => (hj.ne' h).elim), sub_zero,
        Polynomial.coe_evalRingHom] using HH
    · rw [Fintype.card_coe]
      apply lt_of_le_of_lt (profile_degree (q-1) z _ j) _
      · intro i; dsimp [z]; compute_degree
      · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (show a ≤ t-1 by omega))).trans_lt hsize
  let φ : Polynomial R →+* F := (MvPolynomial.eval 0).comp (Polynomial.evalRingHom 1)
  have hz (i : Fin n) : φ (z i) = A i x := by
    have he := eval_g (A i) 0
    simpa [φ, z] using (show MvPolynomial.constantCoeff (g (A i)) = 0 by simpa using he)
  have hn' := congrArg φ hp0
  change φ (profile (q-1) z j) = φ 0 at hn'
  simpa only [map_profile, map_zero, hz, q, scalar_profile] using hn'

public theorem shortening_divisibility_criterion {p t k n : ℕ} [Fact p.Prime] [CharP F p]
    (D : Submodule F (Fin n → F)) (_hk : 2 ≤ k) (_hr : Module.finrank F D = k) (ht : 1 ≤ t)
    (S : Finset (Module.Dual F D)) (_hnz : ∀ l ∈ S, l ≠ 0)
    (hdist : ∀ l ∈ S, ∀ m ∈ S, l ≠ m → ∀ a : F, l ≠ a • m)
    (hsize : (Fintype.card F - 1)*p^(t-1) < S.card)
    (hdiv : ∀ l ∈ S, IsDivisibleCode (shortenedSubcode D l) (p^t)) :
    IsDivisibleCode D (p^t) := by
  classical
  let _ := Fintype.ofFinite D
  let A (i : Fin n) : Module.Dual F D := (LinearMap.proj i).comp D.subtype
  intro c hc
  exact shortening_forms A S hdist ht hsize (fun l hl y hy =>
    hdiv _ hl y ⟨y, hy, rfl⟩) ⟨c,hc⟩

end WardGriesmer
