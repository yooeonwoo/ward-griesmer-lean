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

end WardGriesmer
