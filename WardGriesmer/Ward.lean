module

public import WardGriesmer.Shortening
public import WardGriesmer.Constant
public import WardGriesmer.Endpoints
import Mathlib.Tactic

open scoped BigOperators Classical
open Finset

namespace WardGriesmer

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem reindex_weight {ι : Type*} [Fintype ι] (f : ι → F) :
    hammingWeight (fun i => f ((Fintype.equivFin ι).symm i)) =
      (univ.filter (fun i => f i ≠ 0)).card := by
  classical
  unfold hammingWeight
  simp only [card_filter]
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => if f i ≠ 0 then (1 : ℕ) else 0)

private theorem range_griesmer {n k d : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : Fin n → Module.Dual F V) (hr : Module.finrank F V = k+1)
    (hd : 0 < d) (hn : n = griesmerBound (Fintype.card F) (k+1) d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ hammingWeight (fun i => B i x)) :
    IsGriesmerCode (LinearMap.pi B).range (k+1) d := by
  let enc := LinearMap.pi B
  have inj : Function.Injective enc := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have h := hw x hn
    change enc x = 0 at hx
    change d ≤ hammingWeight (enc x) at h
    simp [hx,hammingWeight] at h
    omega
  have hex : ∃ x : V, x ≠ 0 ∧ hammingWeight (enc x) = d := by
    by_contra! h
    have hh := griesmer_bound_forms B hr (show 0 < d+1 by omega) (fun x hx => by
      have h1 := hw x hx
      have h2 := h x hx
      change d ≤ hammingWeight (enc x) at h1
      exact lt_of_le_of_ne h1 (Ne.symm h2))
    rw [Fintype.card_fin, hn] at hh
    exact (griesmer_strict Fintype.card_pos k (Nat.lt_succ_self d)).not_ge hh
  obtain ⟨x,hx,he⟩ := hex
  exact ⟨⟨(LinearMap.finrank_range_of_inj inj).trans hr,
    fun c ⟨v,hv⟩ hc => hv ▸ hw v (fun hz => hc (hv.symm.trans (by rw [hz]; exact map_zero enc))),
    enc x, ⟨x,rfl⟩, fun h => hx (inj (h.trans (map_zero enc).symm)), he⟩, hn⟩

private theorem eta_pos {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    0 < d - (d ⌈/⌉ a - 1)*a := by
  have h : 0 < d ⌈/⌉ a := by
    by_contra! h
    have := (ceilDiv_le_iff_le_mul ha).mp h
    omega
  apply Nat.sub_pos_of_lt
  rw [mul_comm, ← not_le, ← ceilDiv_le_iff_le_mul ha]
  omega

/-- The endpoint multiplicity is attained. The endpoint evaluation code satisfies
    the full Griesmer lower bound from Lemma 2.2. -/
public theorem endpoint_count {V ι : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype ι] (A : ι → Module.Dual F V) {k d : ℕ} (hr : Module.finrank F V = k+1)
    (hd : 0 < d) (hn : Fintype.card ι = griesmerBound (Fintype.card F) (k+1) d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card) :
    let a := Fintype.card F^k
    let m := d ⌈/⌉ a
    let η := d - (m-1)*a
    0 < η ∧ η ≤ a ∧ griesmerBound (Fintype.card F) (k+1) η ≤ (endpointForms A m).card := by
  classical
  let a := Fintype.card F^k
  let m := d ⌈/⌉ a
  let η := d - (m-1)*a
  let S := endpointForms A m
  have ha : 0 < a := pow_pos Fintype.card_pos _
  have hη : 0 < η := eta_pos ha hd
  have hm : 0 < m := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul ha).mp h
    simp at hh
    omega
  have hle : η ≤ a := by
    have HH := (ceilDiv_le_iff_le_mul ha).mp (show d ⌈/⌉ a ≤ m from le_rfl)
    have hh := Nat.sub_add_cancel (show 1 ≤ m from hm)
    have H := congrArg (· * a) hh
    simp only [Nat.add_mul, one_mul] at H
    rw [mul_comm] at HH
    dsimp [η]; omega
  refine ⟨hη, hle, ?_⟩
  let B (l : S) := l.val
  have H := griesmer_bound_forms B hr hη (fun x hx => by
    have h := endpoint_weight A hr hm hw (multiplicity_bound A hr hd hn hw) x hx
    change η ≤ (univ.filter (fun l : S => l.val x ≠ 0)).card
    have e : {l : S // l.val x ≠ 0} ≃ (S.filter (fun l => l x ≠ 0)) :=
      { toFun := fun l => ⟨l.val,mem_filter.mpr ⟨l.val.property,l.property⟩⟩
        invFun := fun l => ⟨⟨l, (mem_filter.mp l.property).1⟩,(mem_filter.mp l.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe] using h)
  simpa [S] using H

/-- In positive dimension there is a column with multiplicity equal to the ceiling. -/
public theorem endpoint_exists {V ι : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype ι] (A : ι → Module.Dual F V) {k d : ℕ} (hr : Module.finrank F V = k+1)
    (hd : 0 < d) (hn : Fintype.card ι = griesmerBound (Fintype.card F) (k+1) d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card) :
    (endpointForms A (d ⌈/⌉ Fintype.card F^k)).Nonempty := by
  obtain ⟨hη, _, hc⟩ := endpoint_count A hr hd hn hw
  apply Finset.card_pos.mp
  apply lt_of_lt_of_le _ hc
  unfold griesmerBound
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨0, by simp, ?_⟩
  simpa using hη

/-- Puncturing the identically zero positions of an endpoint kernel gives a Griesmer code. -/
public theorem endpoint_shortening {V ι : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype ι] (A : ι → Module.Dual F V) {k d : ℕ} (hr : Module.finrank F V = (k+1)+1)
    (hd : 0 < d) (hn : Fintype.card ι = griesmerBound (Fintype.card F) ((k+1)+1) d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card)
    (l : Module.Dual F V) (hl : l ∈ endpointForms A (d ⌈/⌉ Fintype.card F^(k+1))) :
    let J := {i : ι // columnRep (A i) ≠ l}
    let B (i : Fin (Fintype.card J)) := (A ((Fintype.equivFin J).symm i).val).comp l.ker.subtype
    IsGriesmerCode (LinearMap.pi B).range (k+1) d := by
  classical
  dsimp only
  let J := {i : ι // columnRep (A i) ≠ l}
  have hl' := (Finset.mem_filter.mp hl).2
  have hr' := Module.Dual.finrank_ker_add_one_of_ne_zero hl'.1
  rw [hr, Nat.add_right_cancel_iff] at hr'
  apply range_griesmer _ hr' hd
  · rw [Fintype.card_subtype_compl, Fintype.card_subtype, ← show multiplicity A l =
        (univ.filter (fun i => columnRep (A i) = l)).card from rfl, hl'.2, hn]
    unfold griesmerBound
    rw [sum_range_succ]
    exact Nat.add_sub_cancel ..
  · intro x hx
    have H := reindex_weight (fun i : J => A i.val x)
    rw [restrict_weight] at H
    exact (hw x (fun he => hx (Subtype.ext he))).trans_eq H.symm

universe v w

private theorem ward_forms {p f : ℕ} [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) (hq : Fintype.card F = p^f) (k : ℕ) {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] {ι : Type w} [Fintype ι] (A : ι → Module.Dual F V)
    (hr : Module.finrank F V = k) (d : ℕ) (hd : 0 < d)
    (hn : Fintype.card ι = griesmerBound (Fintype.card F) k d)
    (hw : ∀ x : V, x ≠ 0 → d ≤ (univ.filter (fun i => A i x ≠ 0)).card)
    (x : V) : p^(d.factorization p+1-f) ∣ (univ.filter (fun i => A i x ≠ 0)).card := by
  classical
  induction k generalizing V ι d with
  | zero =>
    have h : Fintype.card ι = 0 := by simpa [griesmerBound] using hn
    have := (univ.filter (fun i => A i x ≠ 0)).card_le_univ
    rw [show (univ.filter (fun i => A i x ≠ 0)).card = 0 by omega]; exact dvd_zero _
  | succ k ih =>
    let q := Fintype.card F
    let e := d.factorization p
    let t := e+1-f
    by_cases het : e < f
    · simp [show d.factorization p+1-f = 0 by change e+1-f = 0; omega]
    let B (i : Fin (Fintype.card ι)) := A ((Fintype.equivFin ι).symm i)
    have hwt (y : V) : hammingWeight (fun i => B i y) = (univ.filter (fun i => A i y ≠ 0)).card :=
      reindex_weight (fun i : ι => A i y)
    by_cases he : f*k ≤ e
    · have HC := range_griesmer B hr hd hn (fun y hy => (hw y hy).trans_eq (hwt y).symm)
      have HH := ward_of_large_valuation hf hq (Nat.succ_pos k) hd _ HC (by simpa [e] using he)
      rw [← hwt]
      exact HH _ ⟨x,rfl⟩
    let a := q^k
    let m := d ⌈/⌉ a
    let η := d-(m-1)*a
    let S := endpointForms A m
    have ha : 0 < a := pow_pos Fintype.card_pos _
    have hp := (Fact.out : p.Prime)
    obtain ⟨hη, _, hS⟩ := endpoint_count A hr hd hn hw
    change 0 < η at hη
    change griesmerBound q (k+1) η ≤ S.card at hS
    have hpe : p^e ∣ η := by
      have hpa : p^e ∣ a := by
        change p^e ∣ Fintype.card F^k
        rw [hq, ← pow_mul]; exact pow_dvd_pow p (by omega)
      exact Nat.dvd_sub (Nat.ordProj_dvd d p) (dvd_mul_of_dvd_right hpa _)
    have hη' := Nat.le_of_dvd hη hpe
    have hfirst : η ≤ griesmerBound q (k+1) η := by
      have H := Finset.single_le_sum (s := range (k+1)) (f := fun i => (η+q^i-1)/q^i)
        (fun _ _ => Nat.zero_le _) (show 0 ∈ range (k+1) by simp)
      simpa [griesmerBound] using H
    have ht : 1 ≤ t := by dsimp [t]; omega
    have ht1 : f+(t-1)=e := by dsimp [t]; omega
    have hthreshold : (q-1)*p^(t-1) < S.card := by
      calc
        _ < q*p^(t-1) := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt Fintype.card_pos (by decide)) (pow_pos hp.pos _)
        _ = p^e := by rw [← ht1]; conv_lhs => rw [show q = p^f from hq, ← pow_add]
        _ ≤ _ := hη'.trans (hfirst.trans hS)
    rw [← hwt]
    apply shortening_forms B S (endpoint_distinct A m) ht hthreshold _ x
    intro l hl y hy
    rw [hwt]
    let J := {i : ι // columnRep (A i) ≠ l}
    let K := l.ker
    let _ := Fintype.ofFinite K
    let A' (i : J) : Module.Dual F K := (A i.val).comp K.subtype
    have hl' : l ≠ 0 ∧ multiplicity A l = m := (mem_filter.mp hl).2
    have hrK : Module.finrank F K = k := by
      have H := Module.Dual.finrank_ker_add_one_of_ne_zero hl'.1
      change Module.finrank F K + 1 = _ at H
      omega
    have hnJ : Fintype.card J = griesmerBound q k d := by
      change Fintype.card {i : ι // ¬columnRep (A i) = l} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype, ← show multiplicity A l =
        (univ.filter (fun i => columnRep (A i) = l)).card from rfl, hl'.2, hn]
      unfold griesmerBound
      rw [sum_range_succ]
      exact Nat.add_sub_cancel ..
    have hwt' (v : K) : (univ.filter (fun i => A' i v ≠ 0)).card =
        (univ.filter (fun i => A i v ≠ 0)).card := restrict_weight A l v
    rw [← hwt' (⟨y,hy⟩ : K)]
    exact ih A' hrK d hd hnJ (fun v hv => (hw v (fun h => hv (Subtype.ext h))).trans_eq
      (hwt' v).symm) _

public theorem ward_conjecture {p f k d n : ℕ} [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) (hq : Fintype.card F = p^f) (_hk : 1 ≤ k) (hd : 1 ≤ d)
    (D : Submodule F (Fin n → F)) (hD : IsGriesmerCode D k d) :
    IsDivisibleCode D (p^(d.factorization p+1-f)) := by
  classical
  let _ := Fintype.ofFinite D
  let A (i : Fin n) : Module.Dual F D := (LinearMap.proj i).comp D.subtype
  intro x hx
  exact ward_forms hf hq k A hD.1.1 d hd (by simpa using hD.2)
    (fun y hy => hD.1.2.1 y y.property (fun h => hy (Subtype.ext h))) ⟨x,hx⟩

end WardGriesmer
