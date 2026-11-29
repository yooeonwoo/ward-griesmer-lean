module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

open scoped BigOperators Classical

@[expose] public section

namespace WardGriesmer

variable {F : Type*} [Field F]

noncomputable def hammingWeight {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def griesmerBound (q k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + q ^ i - 1) / q ^ i

def IsLinearCodeWithMinDist {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧
  ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d

def IsGriesmerCode [Fintype F] {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  IsLinearCodeWithMinDist C k d ∧ n = griesmerBound (Fintype.card F) k d

def IsDivisibleCode {n : ℕ} (C : Submodule F (Fin n → F)) (Δ : ℕ) : Prop :=
  ∀ c ∈ C, Δ ∣ hammingWeight c

def shortenedSubcode {n : ℕ} (C : Submodule F (Fin n → F)) (l : Module.Dual F C) :
    Submodule F (Fin n → F) := l.ker.map C.subtype

noncomputable def weightCoefficient [Fintype F] {n r : ℕ} (A : Fin r → Fin n → F) (j : ℕ) :
    MvPolynomial (Fin r) F :=
  (∏ l : Fin n, (1 + Polynomial.C ((∑ i : Fin r, MvPolynomial.C (A i l) *
    MvPolynomial.X i) ^ (Fintype.card F - 1)) * Polynomial.X)).coeff j

theorem ward_conjecture [Fintype F] {p f k d n : ℕ} [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) (hq : Fintype.card F = p ^ f) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (C : Submodule F (Fin n → F)) (hC : IsGriesmerCode C k d) :
    IsDivisibleCode C (p ^ (d.factorization p + 1 - f)) := by sorry

theorem griesmer_bound [Fintype F] {k d n : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (C : Submodule F (Fin n → F)) (hC : IsLinearCodeWithMinDist C k d) :
    griesmerBound (Fintype.card F) k d ≤ n := by sorry

theorem shortening_divisibility_criterion [Fintype F] {p t k n : ℕ} [Fact p.Prime] [CharP F p]
    (C : Submodule F (Fin n → F)) (hk : 2 ≤ k) (hr : Module.finrank F C = k) (ht : 1 ≤ t)
    (S : Finset (Module.Dual F C)) (hnz : ∀ l ∈ S, l ≠ 0)
    (hdist : ∀ l ∈ S, ∀ m ∈ S, l ≠ m → ∀ a : F, l ≠ a • m)
    (hsize : (Fintype.card F - 1) * p ^ (t - 1) < S.card)
    (hdiv : ∀ l ∈ S, IsDivisibleCode (shortenedSubcode C l) (p ^ t)) :
    IsDivisibleCode C (p ^ t) := by sorry

theorem formal_polynomial_vanishing [Fintype F] {p t r n : ℕ} [Fact p.Prime] [CharP F p]
    (C : Submodule F (Fin n → F)) (b : Module.Basis (Fin r) F C)
    (ht : 1 ≤ t) (hC : IsDivisibleCode C (p ^ t)) {j : ℕ} (hj : 1 ≤ j) (hjt : j < p ^ t) :
    weightCoefficient (fun i => (b i : Fin n → F)) j = 0 := by sorry

end WardGriesmer
