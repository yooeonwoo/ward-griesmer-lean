module

public import WardGriesmer.Griesmer
import WardGriesmer.Incidence
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic

open scoped Classical BigOperators
open Finset

namespace WardGriesmer

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The zero column stays zero. Every other column is replaced by a fixed
    representative of its point in the projective dual. -/
@[expose] public noncomputable def columnRep (a : Module.Dual F V) : Module.Dual F V :=
  if h : a = 0 then 0 else (Projectivization.mk F a h).rep

private theorem rep_unit (a : Module.Dual F V) : ∃ u : Fˣ, u • a = columnRep a := by
  by_cases h : a = 0
  · exact ⟨1, by simp [columnRep,h]⟩
  simpa [columnRep, h] using Projectivization.exists_smul_eq_mk_rep F a h

theorem rep_eval_ne (a : Module.Dual F V) (x : V) : columnRep a x ≠ 0 ↔ a x ≠ 0 := by
  obtain ⟨u, hu⟩ := rep_unit a
  rw [← hu]
  change (u : F)*a x ≠ 0 ↔ _
  simp

private theorem rep_smul (a : Module.Dual F V) (c : F) (hc : c ≠ 0) :
    columnRep (c • a) = columnRep a := by
  by_cases ha : a = 0
  · simp [ha]
  have hca : c • a ≠ 0 := smul_ne_zero hc ha
  simp only [columnRep, ha, hca, ↓reduceDIte]
  apply congrArg Projectivization.rep
  exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c,rfl⟩

private theorem rep_fixed (a : Module.Dual F V) : columnRep (columnRep a) = columnRep a := by
  obtain ⟨u, hu⟩ := rep_unit a
  conv_lhs => rw [← hu]
  exact rep_smul _ (u : F) u.ne_zero

variable [Fintype ι] (A : ι → Module.Dual F V)

@[expose] public noncomputable def multiplicity (l : Module.Dual F V) : ℕ :=
  (univ.filter (fun i => columnRep (A i) = l)).card

@[expose] public noncomputable def endpointForms (m : ℕ) : Finset (Module.Dual F V) :=
  (univ.image (fun i => columnRep (A i))).filter (fun l => l ≠ 0 ∧ multiplicity A l = m)

public theorem endpoint_distinct (m : ℕ) (l : Module.Dual F V) (hl : l ∈ endpointForms A m)
    (j : Module.Dual F V) (hj : j ∈ endpointForms A m) (hne : l ≠ j) (a : F) : l ≠ a • j := by
  intro he
  have ha : a ≠ 0 := fun h => (mem_filter.mp hl).2.1 (by simp [he,h])
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hl).1
  obtain ⟨i',_,hi'⟩ := mem_image.mp (mem_filter.mp hj).1
  apply hne
  calc
    l = columnRep l := by rw [← hi, rep_fixed]
    _ = columnRep j := by rw [he, rep_smul _ _ ha]
    _ = j := by rw [← hi', rep_fixed]

public theorem restrict_weight (l : Module.Dual F V) (x : l.ker) :
    (univ.filter (fun i : {i : ι // columnRep (A i) ≠ l} => A i.val x ≠ 0)).card =
    (univ.filter (fun i : ι => A i x ≠ 0)).card := by
  classical
  have hs (i : ι) (hi : A i x ≠ 0) : columnRep (A i) ≠ l := by
    exact fun he => ((rep_eval_ne (A i) x).mpr hi) (he ▸ x.property)
  let E : {i : {i : ι // columnRep (A i) ≠ l} // A i.val x ≠ 0} ≃
      {i : ι // A i x ≠ 0} :=
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨⟨i.val,hs i.val i.property⟩,i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_subtype] using Fintype.card_congr E

variable [Fintype F] [FiniteDimensional F V]

public theorem multiplicity_bound {k d : ℕ} (hr : Module.finrank F V = k+1) (hd : 0 < d)
    (hn : Fintype.card ι = griesmerBound (Fintype.card F) (k+1) d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card)
    (l : Module.Dual F V) (hl : l ≠ 0) :
    multiplicity A l ≤ d ⌈/⌉ Fintype.card F^k := by
  classical
  let J := {i : ι // columnRep (A i) ≠ l}
  let B (i : J) := (A i.val).comp l.ker.subtype
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  rw [hr, Nat.add_right_cancel_iff] at hk
  have hh := griesmer_bound_forms B hk hd (fun y hy => by
    change d ≤ (univ.filter (fun i : J => A i.val y ≠ 0)).card
    rw [restrict_weight]
    exact hw y (fun h => hy (Subtype.ext h)))
  have hcard : Fintype.card J + multiplicity A l = Fintype.card ι := by
    change Fintype.card {i : ι // ¬ columnRep (A i) = l} + _ = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    exact Nat.sub_add_cancel ((univ.filter _).card_le_univ)
  change Fintype.card ι = (∑ i ∈ range (k+1), (d+Fintype.card F^i-1)/Fintype.card F^i) at hn
  rw [sum_range_succ] at hn
  change _ ≤ (d+Fintype.card F^k-1)/Fintype.card F^k
  unfold griesmerBound at hh
  omega

/-- Each nonzero message sees at least `η` different endpoints outside its hyperplane. -/
public theorem endpoint_weight {k m d : ℕ} (hr : Module.finrank F V = k+1)
    (hm : 0 < m) (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card)
    (hmul : ∀ l : Module.Dual F V, l ≠ 0 → multiplicity A l ≤ m)
    (x : V) (hx : x ≠ 0) :
    d - (m-1)*Fintype.card F^k ≤ ((endpointForms A m).filter (fun l => l x ≠ 0)).card := by
  classical
  let g (i : ι) := columnRep (A i)
  let U := (univ.image g).filter (fun l => l x ≠ 0)
  let E := (endpointForms A m).filter (fun l => l x ≠ 0)
  have hU (l : Module.Dual F V) (hl : l ∈ U) : l x ≠ 0 := (mem_filter.mp hl).2
  have hf (l : Module.Dual F V) (hl : l ∈ U) : columnRep l = l := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hl).1
    exact rep_fixed _
  let norm (l : Module.Dual F V) := (l x)⁻¹ • l
  let _ : Fintype (Module.Dual F V) :=
    Fintype.ofEquiv (Fin (Module.finrank F V) → F) ((Module.finBasis F V).constr F).toEquiv
  let ev := (Module.Dual.eval F V) x
  have hev : ev ≠ 0 := by
    intro he
    have hinj := (Module.finBasis F V).eval_injective
    apply hx
    apply hinj
    simpa [ev] using he
  have hUc : U.card ≤ Fintype.card F^k := by
    calc
      _ ≤ (univ.filter (fun l => ev l = 1)).card := by
        apply Finset.card_le_card_of_injOn norm
        · intro l hl
          apply mem_filter.mpr
          exact ⟨mem_univ _, by change (l x)⁻¹*l x = 1; simp [hU l hl]⟩
        · intro l hl j hj h
          have h1 := rep_smul l (l x)⁻¹ (inv_ne_zero (hU l hl))
          have h2 := rep_smul j (j x)⁻¹ (inv_ne_zero (hU j hj))
          exact (hf l hl).symm.trans (h1.symm.trans ((congrArg columnRep h).trans (h2.trans (hf j hj))))
      _ = _ := by rw [fiber_card hev, Subspace.dual_finrank_eq, hr, Nat.add_sub_cancel]
  have hc : (univ.filter (fun i => A i x ≠ 0)).card = ∑ l ∈ U, multiplicity A l := by
    rw [show (∑ l ∈ U, multiplicity A l) = (univ.filter (fun i => g i ∈ U)).card from
      sum_card_fiberwise_eq_card_filter univ U g]
    congr 1
    ext i
    simp [U, g, rep_eval_ne]
  have hsplit : U.filter (fun l => multiplicity A l = m) = E := by
    ext l
    simp only [U, E, endpointForms, mem_filter, mem_image, mem_univ, true_and, g]
    constructor
    · rintro ⟨⟨hi, hx⟩, he⟩
      exact ⟨⟨hi, fun hz => hx (by rw [hz]; rfl), he⟩, hx⟩
    · tauto
  have H : ∑ l ∈ U, multiplicity A l ≤ U.card*(m-1) + E.card := by
    calc
      _ ≤ ∑ l ∈ U, ((m-1) + if multiplicity A l = m then 1 else 0) := by
        apply sum_le_sum
        intro l hl
        have h := hmul l (fun hz => hU l hl (by rw [hz]; rfl))
        split_ifs <;> omega
      _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, Nat.cast_id, hsplit]
  have H' := hw x hx
  rw [hc] at H'
  have hn := Nat.mul_le_mul_right (m-1) hUc
  rw [mul_comm (Fintype.card F^k)] at hn
  change _ ≤ E.card
  omega

end WardGriesmer
