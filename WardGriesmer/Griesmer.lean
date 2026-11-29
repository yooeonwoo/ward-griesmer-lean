module

public import WardGriesmer.Defs
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F]

private noncomputable def nz (a : F) : ℕ := if a ≠ 0 then 1 else 0

omit [Fintype F] in
private theorem weight_eq_sum {n : ℕ} (c : Fin n → F) :
    hammingWeight c = ∑ i, nz (c i) := by
  simp only [hammingWeight, nz, sum_boole, Nat.cast_id]

private theorem coord_sum (u v : F) (hu : u ≠ 0) :
    (∑ a : F, nz (v + a * u)) = Fintype.card F - 1 := by
  have h (a : F) : v + a * u = 0 ↔ a = -v / u := by
    rw [eq_div_iff hu]
    constructor <;> intro he <;> linear_combination he
  simp only [nz, ne_eq, h]
  rw [sum_boole]
  have hh : univ.filter (fun a : F => ¬ a = -v / u) = univ.erase (-v / u) := by
    ext
    simp
  simp [hh]

private theorem residual_average {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    (A : ι → Module.Dual F V) (x y : V)
    (hl : ∀ a : F, (∑ i, nz (A i x)) ≤ ∑ i, nz (A i (y + a • x))) :
    (∑ i, nz (A i x)) ⌈/⌉ Fintype.card F ≤ ∑ i : {i : ι // A i x = 0}, nz (A i.val y) := by
  classical
  let q := Fintype.card F
  let W (z : V) := ∑ i, nz (A i z)
  have hq : 0 < q := Fintype.card_pos
  have hcard : Fintype.card {i : ι // ¬ A i x = 0} = W x := by
    simp only [W, nz, Fintype.card_subtype, sum_boole, Nat.cast_id]
  rw [ceilDiv_le_iff_le_mul hq]
  have hsum : q * W x ≤ ∑ a : F, W (y + a • x) := by
    simpa [q, W] using (sum_le_sum (s := (univ : Finset F))
      (fun a _ => hl a))
  have heq : (∑ a : F, W (y + a • x)) =
      q * (∑ i : {i : ι // A i x = 0}, nz (A i.val y)) + W x * (q - 1) := by
    unfold W
    rw [sum_comm, ← Fintype.sum_subtype_add_sum_subtype (fun i => A i x = 0)]
    congr 1
    · rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      simp [i.property, q]
    · calc
        _ = ∑ _ : {i : ι // ¬ A i x = 0}, (q - 1) := by
          apply sum_congr rfl
          intro i _
          simpa only [map_add, map_smul, smul_eq_mul] using
            coord_sum (A i x) (A i y) i.property
        _ = _ := by simp [hcard, W]
  rw [heq] at hsum
  have hp : q = (q - 1) + 1 := by omega
  change W x ≤ q * _
  nlinarith only [hsum, congrArg (· * W x) hp]

private theorem ceil_iter {a q d : ℕ} (ha : 0 < a) (hq : 0 < q) :
    (d ⌈/⌉ q) ⌈/⌉ a = d ⌈/⌉ (q * a) := by
  apply le_antisymm
  · rw [ceilDiv_le_iff_le_mul ha, ceilDiv_le_iff_le_mul hq, ← mul_assoc]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos hq ha)).mp le_rfl
  · rw [ceilDiv_le_iff_le_mul (Nat.mul_pos hq ha), mul_assoc,
        ← ceilDiv_le_iff_le_mul hq, ← ceilDiv_le_iff_le_mul ha]

private theorem bound_step {q : ℕ} (hq : 0 < q) (k d : ℕ) :
    griesmerBound q (k + 1) d = d + griesmerBound q k (d ⌈/⌉ q) := by
  simp only [griesmerBound, ← Nat.ceilDiv_eq_add_pred_div, sum_range_succ', pow_zero,
    ceilDiv_one, add_comm _ d, pow_succ', ceil_iter (pow_pos hq _) hq]

private theorem bound_mono {q : ℕ} (hq : 0 < q) (k : ℕ) {d e : ℕ} (h : d ≤ e) :
    griesmerBound q k d ≤ griesmerBound q k e := by
  apply sum_le_sum
  intro i _
  exact (gc_mul_ceilDiv (pow_pos hq i)).monotone_l h

universe v w

private theorem forms_bound (k : ℕ) {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type w} [Fintype ι] (A : ι → Module.Dual F V)
    (hr : Module.finrank F V = k) (d : ℕ) (hd : 0 < d)
    (hw : ∀ y : V, y ≠ 0 → d ≤ ∑ i, nz (A i y)) :
    griesmerBound (Fintype.card F) k d ≤ Fintype.card ι := by
  classical
  induction k generalizing V ι d with
  | zero => simp [griesmerBound]
  | succ k ih =>
    let q := Fintype.card F
    have hq : 0 < q := Fintype.card_pos
    let W (z : V) := ∑ i, nz (A i z)
    obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero (R := F) (M := V) |>.mp
      (by omega)
    have hex : ∃ m : ℕ, ∃ x : V, x ≠ 0 ∧ W x = m := ⟨W z, z, hz, rfl⟩
    obtain ⟨x, hx, hxw⟩ := Nat.find_spec hex
    have hmin (y : V) (hy : y ≠ 0) : W x ≤ W y :=
      hxw ▸ Nat.find_min' hex ⟨y, hy, rfl⟩
    have hdx := hw x hx
    change d ≤ W x at hdx
    obtain ⟨i₀, hi₀⟩ : ∃ i, A i x ≠ 0 := by
      by_contra! hn
      simp [W, hn, nz] at hdx
      omega
    have hA : A i₀ ≠ 0 := fun h => hi₀ (by rw [h]; rfl)
    let K := LinearMap.ker (A i₀)
    let J := {i : ι // A i x = 0}
    let B (i : J) : Module.Dual F K := (A i.val).comp K.subtype
    have hdim : Module.finrank F K = k := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hA
      change Module.finrank F K + 1 = _ at this
      omega
    have hcard : Fintype.card {i : ι // ¬ A i x = 0} = W x := by
      simp only [W, nz, Fintype.card_subtype, sum_boole, Nat.cast_id]
    have hJ : Fintype.card J + W x = Fintype.card ι := by
      rw [← hcard]
      rw [Fintype.card_subtype_compl (fun i => A i x = 0)]
      show Fintype.card J + (Fintype.card ι - Fintype.card J) = _
      exact Nat.add_sub_of_le (Fintype.card_le_of_injective (Subtype.val : J → ι) Subtype.val_injective)

    have hres (y : K) (hy : y ≠ 0) : W x ⌈/⌉ q ≤ ∑ i, nz (B i y) := by
      have hyx (a : F) : (y : V) + a • x ≠ 0 := by
        intro h
        have h0 := congrArg (A i₀) h
        have hy0 : A i₀ y = 0 := y.property
        simp [hy0, hi₀] at h0
        subst a
        exact hy (Subtype.ext (by simpa using h))
      exact residual_average A x y (fun a => hmin _ (hyx a))
    have hdist : 0 < W x ⌈/⌉ q := by
      by_contra! h
      have := (ceilDiv_le_iff_le_mul hq).mp h
      simp at this
      omega
    have H := ih B hdim _ hdist hres
    change griesmerBound q k (W x ⌈/⌉ q) ≤ Fintype.card J at H
    calc
      griesmerBound q (k+1) d ≤ griesmerBound q (k+1) (W x) := bound_mono hq _ hdx
      _ = W x + griesmerBound q k (W x ⌈/⌉ q) := bound_step hq _ _
      _ ≤ Fintype.card ι := by omega

/-- The image of puncturing off a minimum word's support has length `n-d`,
    dimension `k-1`, and all its nonzero weights are at least `⌈d/q⌉`. -/
public theorem residual_code_parameters {n k d : ℕ} (D : Submodule F (Fin n → F))
    (hD : IsLinearCodeWithMinDist D k d) (hd : 0 < d) (x : D)
    (hx : hammingWeight (x : Fin n → F) = d) :
    let J := {i : Fin n // (x : Fin n → F) i = 0}
    let P : D →ₗ[F] (J → F) := LinearMap.pi (fun i => (LinearMap.proj i.val).comp D.subtype)
    Fintype.card J = n-d ∧ Module.finrank F P.range = k-1 ∧
      ∀ y ∈ P.range, y ≠ 0 → d ⌈/⌉ Fintype.card F ≤ (univ.filter (fun i => y i ≠ 0)).card := by
  classical
  let J := {i : Fin n // (x : Fin n → F) i = 0}
  let A (i : Fin n) : Module.Dual F D := (LinearMap.proj i).comp D.subtype
  let P : D →ₗ[F] (J → F) := LinearMap.pi (fun i => A i.val)
  have hP : P x = 0 := funext fun i => i.property
  have h0 : x ≠ 0 := by intro h; simp [h,hammingWeight] at hx; omega
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hpos : 0 < d ⌈/⌉ Fintype.card F := by
    by_contra! h
    have := (ceilDiv_le_iff_le_mul hq).mp h
    omega
  have hres (v : D) (hv : ∀ a : F, v + a • x ≠ 0) :
      d ⌈/⌉ Fintype.card F ≤ (univ.filter (fun i => P v i ≠ 0)).card := by
    have hh := residual_average A x v (fun a => by
      change (∑ i, nz ((x : Fin n → F) i)) ≤ ∑ i, nz (((v+a • x : D) : Fin n → F) i)
      rw [← weight_eq_sum, ← weight_eq_sum, hx]
      exact hD.2.1 _ (v+a • x).property (fun h => hv a (Subtype.ext h)))
    change (∑ i, nz ((x : Fin n → F) i)) ⌈/⌉ Fintype.card F ≤ ∑ i : J, nz (P v i) at hh
    rw [← weight_eq_sum, hx] at hh
    simpa only [nz, sum_boole, Nat.cast_id] using hh
  have hker : P.ker = F ∙ x := by
    apply le_antisymm
    · intro v hv
      by_contra h
      have HH := hres v (fun a he => h (Submodule.mem_span_singleton.mpr
        ⟨-a, by rw [neg_smul, ← eq_neg_of_add_eq_zero_left he]⟩))
      change P v = 0 at hv
      simp [hv] at HH
      omega
    · apply Submodule.span_le.mpr
      intro y hy
      obtain rfl : y = x := hy
      exact hP
  have hdim := P.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton h0, hD.1] at hdim
  change Fintype.card J = n-d ∧ Module.finrank F P.range = k-1 ∧ _
  refine ⟨?_, by omega, ?_⟩
  · have hN := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => (x : Fin n → F) i = 0)
    change _ + hammingWeight (x : Fin n → F) = _ at hN
    rw [hx, card_univ, Fintype.card_fin] at hN
    change Fintype.card {i : Fin n // (x : Fin n → F) i = 0} = _
    rw [Fintype.card_subtype]
    omega
  · rintro y ⟨v,rfl⟩ hy
    apply hres
    intro a he
    apply hy
    simpa [map_add, map_smul, hP] using congrArg P he

public theorem griesmer_bound_forms {V ι : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] (A : ι → Module.Dual F V) {k d : ℕ}
    (hr : Module.finrank F V = k) (hd : 0 < d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card) :
    griesmerBound (Fintype.card F) k d ≤ Fintype.card ι := by
  apply forms_bound k A hr d hd
  intro x hx
  simpa only [nz, sum_boole, Nat.cast_id] using hw x hx

public theorem griesmer_strict {q : ℕ} (hq : 0 < q) (k : ℕ) {d e : ℕ} (h : d < e) :
    griesmerBound q (k+1) d < griesmerBound q (k+1) e := by
  rw [bound_step hq, bound_step hq]
  exact Nat.add_lt_add_of_lt_of_le h (bound_mono hq _ ((gc_mul_ceilDiv hq).monotone_l h.le))

public theorem griesmer_bound {k d n : ℕ} (_hk : 1 ≤ k) (hd : 1 ≤ d)
    (C : Submodule F (Fin n → F)) (hC : IsLinearCodeWithMinDist C k d) :
    griesmerBound (Fintype.card F) k d ≤ n := by
  let A (i : Fin n) : Module.Dual F C := (LinearMap.proj i).comp C.subtype
  have h := forms_bound k A hC.1 d hd (fun y hy => by
    change d ≤ ∑ i, nz ((y : Fin n → F) i)
    rw [← weight_eq_sum (y : Fin n → F)]
    exact hC.2.1 y y.property (fun h => hy (Subtype.ext h)))
  simpa using h

end WardGriesmer
