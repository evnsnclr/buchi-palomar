/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

@[expose] public section

-- Source unit BuchiFinish.lean
/-!
# Büchi's problem from finitely many exceptional pairs

The definition and docstring of `IsBuchi` below are copied from The Formal
Conjectures Authors, `FormalConjectures/Wikipedia/Buchi.lean`, revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` of google-deepmind/formal-conjectures.
The finite-set argument uses the shifts proposed in the investigation brief.
-/


namespace Buchi

/-- `IsBuchi M` asserts that whenever `M` consecutive values `(x + n)² + a` (for
`n = 0, …, M - 1`) are all perfect squares, then `a` must be `0`. -/
def IsBuchi (M : ℕ) : Prop :=
  ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

/-- Pairs `(x, a)` giving a nontrivial sequence of length `N`. -/
def badPairs (N : ℕ) : Set (ℤ × ℤ) :=
  {p | p.2 ≠ 0 ∧ ∀ n ∈ Finset.range N, IsSquare ((p.1 + (n : ℤ)) ^ 2 + p.2)}

/-- The exceptional pairs for the indices `0, …, 26`. -/
def B27 : Set (ℤ × ℤ) := badPairs 27

/-- Every translated window still has the same nonzero constant offset. -/
theorem mem_badPairs_shift {K N i : ℕ} {x a : ℤ} (h : (x, a) ∈ badPairs (K + N))
    (hi : i ≤ K) : (x + (i : ℤ), a) ∈ badPairs N := by
  refine ⟨h.1, ?_⟩
  intro n hn
  have hlt : i + n < K + N := Nat.add_lt_add_of_le_of_lt hi (Finset.mem_range.mp hn)
  simpa only [Int.natCast_add, Int.add_assoc] using h.2 (i + n) (Finset.mem_range.mpr hlt)

/-- If there are `K` exceptional pairs at length `N`, then length `K + N` works.
The `K + 1` starting points of its length-`N` windows are distinct. -/
theorem isBuchi_card_add {N : ℕ} (h : (badPairs N).Finite) :
    IsBuchi (h.toFinset.card + N) := by
  let K := h.toFinset.card
  intro x a hsq
  by_contra ha
  let shift (i : ℕ) : ℤ × ℤ := (x + (i : ℤ), a)
  have hinj : Function.Injective shift := by
    intro i j hij
    have hfirst : x + (i : ℤ) = x + (j : ℤ) := congrArg Prod.fst hij
    exact Int.ofNat_inj.mp (Int.add_left_cancel hfirst)
  have hcard : (Finset.range (K + 1)).card ≤ h.toFinset.card := by
    refine Finset.card_le_card_of_injOn shift ?_ hinj.injOn
    intro i hi
    have hiK : i ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact h.mem_toFinset.mpr (mem_badPairs_shift ⟨ha, hsq⟩ hiK)
  rw [Finset.card_range] at hcard
  exact Nat.not_succ_le_self K hcard

/-- Finiteness for any single positive window length suffices. -/
theorem of_finite_badPairs {N : ℕ} (hN : 1 ≤ N) (h : (badPairs N).Finite) :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  ⟨h.toFinset.card + N, hN.trans (Nat.le_add_left _ _), isBuchi_card_add h⟩

/-- The witness from finiteness is `#B27 + 27`. -/
theorem of_finite_B27 : B27.Finite → ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  of_finite_badPairs (N := 27) (by decide)

end Buchi

-- Source unit BuchiEscape.lean
/-!
# Escaping a homogeneous exceptional polynomial by translation

A nonzero homogeneous form of degree `d` that vanishes on the coefficient
vectors of all length-27 counterexamples leaves only finitely many
counterexamples of length `2d + 27`. The remaining ones are handled by
`Buchi.of_finite_badPairs`.
-/


namespace Buchi

noncomputable section

open MvPolynomial

variable {P : MvPolynomial (Fin 3) ℚ} {d : ℕ}

/-- Multiplying by the first coordinate ensures the nonvanishing witness
can be normalized into the chart with leading coefficient one. -/
private lemma chart_nonzero (hP : P ≠ 0) (hhom : P.IsHomogeneous d) :
    ∃ t a : ℚ, eval ![1, 2 * t, t ^ 2 + a] P ≠ 0 := by
  have hex : ∃ v : Fin 3 → ℚ, eval v (X 0 * P) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 3)) hP
      (((isHomogeneous_X ℚ 0).mul hhom).eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨v, hv⟩ := hex
  rw [map_mul, eval_X] at hv
  have h0 : v 0 ≠ 0 := left_ne_zero_of_mul hv
  let w := (v 0)⁻¹ • v
  have hw : eval w P ≠ 0 := by
    rw [show w = (v 0)⁻¹ • v from rfl, OAI.NumberTheory.ABC.Curve.eval_smul hhom]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (right_ne_zero_of_mul hv)
  let t := w 1 / 2
  refine ⟨t, w 2 - t ^ 2, ?_⟩
  have hvec : ![1, 2 * t, t ^ 2 + (w 2 - t ^ 2)] = w := by
    funext i
    fin_cases i
    · change 1 = (v 0)⁻¹ * v 0
      exact (inv_mul_cancel₀ h0).symm
    · change 2 * (w 1 / 2) = w 1
      ring
    · change t ^ 2 + (w 2 - t ^ 2) = w 2
      ring
  rwa [hvec]

private def specialize (P : MvPolynomial (Fin 3) ℚ) (t a : Polynomial ℚ) : Polynomial ℚ :=
  eval₂ Polynomial.C ![1, Polynomial.C 2 * t, t ^ 2 + a] P

private lemma eval_specialize (P : MvPolynomial (Fin 3) ℚ) (t a : Polynomial ℚ) (u : ℚ) :
    (specialize P t a).eval u = eval ![1, 2 * t.eval u, (t.eval u) ^ 2 + a.eval u] P := by
  have hC : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id (ℚ) := by
    ext c
    simp
  unfold specialize
  rw [← Polynomial.coe_evalRingHom, hom_eval₂, hC, eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma specialize_degree (hhom : P.IsHomogeneous d) (a : ℚ) :
    (specialize P Polynomial.X (Polynomial.C a)).natDegree ≤ d * 2 := by
  let v : Fin 3 → Polynomial ℚ := ![1, Polynomial.C 2 * Polynomial.X,
    Polynomial.X ^ 2 + Polynomial.C a]
  have hv (i : Fin 3) : (v i).natDegree ≤ 2 := by
    fin_cases i
    · change (1 : Polynomial ℚ).natDegree ≤ 2
      simp
    · change (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change ((Polynomial.X : Polynomial ℚ) ^ 2 + Polynomial.C a).natDegree ≤ 2
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  change (eval₂ Polynomial.C v P).natDegree ≤ d * 2
  rw [eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hhom (mem_support_iff.mp hm)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [← hdeg, Finsupp.degree_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le_of_le _ (hv i)

/-- At a fixed offset `a`, a long enough block forces the whole translated
parabola to lie in the zero set of the exceptional polynomial. -/
private lemma vanish_along_parabola (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0)
    {x a : ℤ} (h : (x, a) ∈ badPairs (d * 2 + 27)) (t : ℚ) :
    eval ![1, 2 * t, t ^ 2 + (a : ℚ)] P = 0 := by
  let q := specialize P Polynomial.X (Polynomial.C (a : ℚ))
  let f (i : Fin (d * 2 + 1)) : ℚ := ((x + (i.val : ℤ) : ℤ) : ℚ)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Int.ofNat_inj.mp (Int.add_left_cancel (Int.cast_injective hij)))
  have hq : q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj ?_ ?_
    · intro i
      have hi : i.val ≤ d * 2 := Nat.le_of_lt_succ i.isLt
      simpa only [q, eval_specialize, Polynomial.eval_X, Polynomial.eval_C, f] using
        hbad _ _ (mem_badPairs_shift h hi)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (specialize_degree hhom _)
  simpa only [q, eval_specialize, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
    using congrArg (Polynomial.eval t) hq

/-- Both factors `y + x` and `y - x` divide the nonzero offset. -/
theorem natAbs_le_of_square_offset {x a : ℤ} (ha : a ≠ 0) (hsq : IsSquare (x ^ 2 + a)) :
    x.natAbs ≤ a.natAbs := by
  obtain ⟨y, hy⟩ := hsq
  have hfactor : a = (y - x) * (y + x) := by
    rw [mul_comm, ← sq_sub_sq, sq y, ← hy]
    ring
  have hminus := Int.natAbs_le_of_dvd_ne_zero (show y - x ∣ a from ⟨_, hfactor⟩) ha
  have hplus := Int.natAbs_le_of_dvd_ne_zero (show y + x ∣ a from ⟨_, hfactor.trans (mul_comm _ _)⟩) ha
  omega

/-- For every positive length, finitely many offsets suffice for finiteness
of all pairs, by the factorization at the first position. -/
theorem finite_badPairs_of_finite_offsets {N : ℕ} (hN : 1 ≤ N)
    (h : (Prod.snd '' badPairs N).Finite) : (badPairs N).Finite := by
  refine Set.Finite.of_finite_fibers Prod.snd h ?_
  intro a _
  refine ((Set.finite_Icc (-(a.natAbs : ℤ)) (a.natAbs : ℤ)).prod
    (Set.finite_singleton a)).subset ?_
  rintro ⟨x, b⟩ ⟨hxb, hb⟩
  change b = a at hb
  subst b
  have hsq : IsSquare (x ^ 2 + a) := by
    simpa using hxb.2 0 (Finset.mem_range.mpr hN)
  have hx := natAbs_le_of_square_offset hxb.1 hsq
  exact ⟨⟨by omega, by omega⟩, rfl⟩

/-- If the coefficient vectors of all nontrivial 27-blocks lie on one
proper homogeneous hypersurface, there are only finitely many nontrivial
`(d * 2 + 27)`-blocks. -/
theorem finite_badPairs_of_polynomial_escape (hP : P ≠ 0) (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0) :
    (badPairs (d * 2 + 27)).Finite := by
  obtain ⟨t, b, htb⟩ := chart_nonzero hP hhom
  let r := specialize P (Polynomial.C t) Polynomial.X
  have hr : r ≠ 0 := by
    intro hr
    apply htb
    simpa only [r, eval_specialize, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      using congrArg (Polynomial.eval b) hr
  have hf : {a : ℤ | r.IsRoot (a : ℚ)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hr).preimage (Int.cast_injective (α := ℚ)).injOn
  apply finite_badPairs_of_finite_offsets (by omega)
  refine hf.subset ?_
  rintro _ ⟨⟨x, a⟩, hx, rfl⟩
  change r.eval (a : ℚ) = 0
  simpa only [r, eval_specialize, Polynomial.eval_C, Polynomial.eval_X] using
    vanish_along_parabola hhom hbad hx t

/-- Escape the hypersurface first, then use the finite-pair shift argument. -/
theorem of_polynomial_escape (hP : P ≠ 0) (hhom : P.IsHomogeneous d)
    (hbad : ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1, 2 * (x : ℚ), (x : ℚ) ^ 2 + (a : ℚ)] P = 0) :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M :=
  of_finite_badPairs (N := d * 2 + 27) (by omega)
    (finite_badPairs_of_polynomial_escape hP hhom hbad)

end

end Buchi

-- Source unit BuchiForms.lean
/-!
# The rational configuration

Any three distinct evaluations recover every coordinate by interpolation.
The local basis changes used in the arithmetic estimate are integral shears.
-/
namespace Buchi.Forms
noncomputable section

abbrev Mark := Fin 27
abbrev Coord := Option (Option Mark)
def mark (i : Mark) : Coord := some (some i)
def val (b c : ℤ) : Coord → ℤ
  | none => 1
  | some none => b
  | some (some i) => c + i.val * b + (i.val : ℤ)^2

def point (b c : ℤ) (r : Coord) : ℚ := val b c r

def frame (i : Mark) : Fin 3 → Coord := ![none, some none, mark i]

def change (i : Mark) : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  let t : ℤ := i.val
  ⟨!![1,0,0; 0,1,0; -(t^2),-t,1], !![1,0,0; 0,1,0; t^2,t,1],
   by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

theorem base (b c : ℤ) :
    point b c ∘ frame 0 = ![1, (b : ℚ), (c : ℚ)] := by
  funext i
  fin_cases i <;> simp [frame, point, val, mark]

theorem relation (b c : ℤ) (i : Mark) :
    ((change i).val.map (Int.castRingHom ℚ)).mulVec (point b c ∘ frame i) =
      point b c ∘ frame 0 := by
  rw [base]
  funext k
  fin_cases k <;>
    simp [change, frame, point, val, mark, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

def weights : Coord → ℚ × ℚ × ℚ
  | none => (1,0,0)
  | some none => (0,1,0)
  | some (some i) => ((i.val : ℚ)^2, i.val, 1)

private theorem expand (r : Coord) (b c : ℤ) :
    point b c r = (weights r).1 + (weights r).2.1 * b + (weights r).2.2 * c := by
  rcases r with _ | (_ | i) <;> simp [point,val,weights]
  ring

def coeff (r : Coord) (i j k : Mark) : ℚ :=
  let x : ℚ := i.val
  let y : ℚ := j.val
  let z : ℚ := k.val
  ((weights r).1 - (y+z)*(weights r).2.1 + y*z*(weights r).2.2) / ((x-y)*(x-z))

private theorem interp (x y z A B C b c : ℚ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    A + B*b + C*c =
      (A-(y+z)*B+y*z*C)/((x-y)*(x-z)) * (c+x*b+x^2) +
      (A-(z+x)*B+z*x*C)/((y-z)*(y-x)) * (c+y*b+y^2) +
      (A-(x+y)*B+x*y*C)/((z-x)*(z-y)) * (c+z*b+z^2) := by
  have h₁ := sub_ne_zero.mpr hxy
  have h₂ := sub_ne_zero.mpr hxz
  have h₃ := sub_ne_zero.mpr hyz
  have h₄ := sub_ne_zero.mpr hxy.symm
  have h₅ := sub_ne_zero.mpr hxz.symm
  have h₆ := sub_ne_zero.mpr hyz.symm
  field_simp
  ring

def triple (i j k : Mark) : Fin 3 → Mark := ![i,j,k]
def factors (r : Coord) (i j k : Mark) : Fin 3 → ℚ :=
  ![coeff r i j k, coeff r j k i, coeff r k i j]

theorem recover (r : Coord) (b c : ℤ) {i j k : Mark}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    point b c r = ∑ l, factors r i j k l * point b c (mark (triple i j k l)) := by
  have cast_ne {m n : Mark} (h : m ≠ n) : (m.val : ℚ) ≠ n.val := by
    exact_mod_cast (mt Fin.ext h : m.val ≠ n.val)
  rw [expand r, Fin.sum_univ_three]
  simp only [factors, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    point, mark, val, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact interp _ _ _ _ _ _ _ _ (cast_ne hij) (cast_ne hik) (cast_ne hjk)

end
end Buchi.Forms

-- Source unit BuchiLoss.lean
/-!
# Losses at a place

The interpolation coefficients form a fixed finite set. Outside a finite set
of places their absolute values are all at most 1. Even at the remaining
places we only lose a constant independent of the pair of integers.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real

private abbrev Index := Coord × Mark × Mark × Mark × Fin 3
private def entry (x : Index) := factors x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private lemma fixed_coefficients :
    ∃ g : Place ℚ → ℝ, Gauge.Light g ∧ (∀ v, 0 ≤ g v) ∧
      ∀ v r i j k l, v.abv (factors r i j k l) ≤ exp (g v) := by
  obtain ⟨g, hg, hpos, h⟩ := Gauge.exists_light_bound
    (fun x : Index => Gauge.light_log (P := Place ℚ) (entry x))
  refine ⟨g, hg, hpos, fun v r i j k l => ?_⟩
  exact (le_exp_log _).trans (exp_le_exp.mpr (h v (r,i,j,k,l)))

private lemma third_loss :
    ∃ e : Place ℚ → ℝ, Gauge.Light e ∧ (∀ v, 0 ≤ e v) ∧
    ∀ b c : ℤ, (∀ r, point b c r ≠ 0) → ∀ v : Place ℚ,
      (Finset.univ.filter fun i : Mark => e v < lam (point b c) v (mark i)).card ≤ 2 := by
  classical
  obtain ⟨g, hg, hpos, hg'⟩ := fixed_coefficients
  let E := log (Fintype.card (Fin 3))
  have hE : 0 ≤ E := log_nonneg (by norm_num)
  refine ⟨_, (Gauge.light_arch E).add hg, fun v =>
    add_nonneg (Gauge.arch_nonneg v hE) (hpos v), ?_⟩
  intro b c hn v
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  let a := point b c
  let t (l : Fin 3) := mark (triple i j k l)
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun l => v.abv (a (t l))) Finset.univ_nonempty
  have high : Gauge.arch v E + g v < lam a v (t u) := by
    fin_cases u
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
    · exact (Finset.mem_filter.mp hk).2
  obtain ⟨r, hr⟩ := v.exists_eq_abvMax (Set.finite_range a)
  have hbound : v.abvMax a ≤ exp (Gauge.arch v E + g v) * v.abv (a (t u)) := by
    rw [← hr, exp_add, mul_assoc]
    change v.abv (point b c r) ≤ _
    rw [recover r b c hij hik hjk]
    apply (Gauge.isSeminorm_abv v).sum_bound' (mul_nonneg (exp_pos _).le (v.abv.nonneg _))
    intro l
    rw [Gauge.abv_place, map_mul]
    exact mul_le_mul (hg' v r i j k l) (hu l (Finset.mem_univ l)) (v.abv.nonneg _) (exp_pos _).le
  have hp : 0 < v.abvMax a := (v.abv.pos (hn r)).trans_eq hr
  have hl := Gauge.log_le_of_le_exp_mul hp hbound
  exact high.not_ge (sub_le_iff_le_add'.mpr hl)

/-- After paying a fixed local error only the two largest losses matter. -/
theorem loss_estimate :
    ∃ e : Place ℚ → ℝ, Gauge.Light e ∧
    ∀ b c : ℤ, (∀ r, point b c r ≠ 0) → ∀ (v : Place ℚ) (m : Mark),
      (∀ i, lam (point b c) v (mark i) ≤ lam (point b c) v (mark m)) →
      ∑ i : Mark, lam (point b c) v (mark i) ≤
        2 * lam (point b c) v (mark m) + e v := by
  classical
  obtain ⟨g,hg,hpos,h⟩ := third_loss
  refine ⟨_, hg.const_mul 27, ?_⟩
  intro b c hn v m hm
  let f (i : Mark) := lam (point b c) v (mark i)
  let s := Finset.univ.filter fun i => g v < f i
  have hc : (s.card : ℝ) ≤ 2 := by exact_mod_cast h b c hn v
  have lo : 0 ≤ f m := lam_nonneg hn _ _
  calc
    ∑ i, f i ≤ ∑ i, ((if i ∈ s then f m else 0) + g v) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (hm i).trans (le_add_of_nonneg_right (hpos v))
      · rename_i hi
        simpa [s] using hi
    _ = (s.card : ℝ) * f m + 27 * g v := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Mark]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc lo) le_rfl

end
end Buchi.Forms

-- Source unit BuchiRadical.lean
/-!
# Charging the truncated radical

At a finite place every integral coordinate has absolute value at most one.
A nonunit square costs at least two value-group steps. The only other
possible nonunit, the linear coefficient, is always in the selected frame.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

private lemma small (v : FinPlace ℚ) (n : ℤ) : v.abv (n : ℚ) ≤ 1 :=
  v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
    (map_neg_eq_map v.abv)

private lemma one_step (v : FinPlace ℚ) {z : ℚ} (hz : z ≠ 0) (h : v.abv z < 1) :
    step v.place ≤ -Real.log (v.abv z) := by
  rw [step_eq_log, v.abv_eq_step hz, Real.log_zpow]
  rw [v.abv_eq_step hz, ← zpow_zero v.step, zpow_lt_zpow_iff_right₀ v.one_lt_step] at h
  have h' : ((WithZero.log (v.valuation ℚ z) : ℤ) : ℝ) ≤ -1 := by
    exact_mod_cast (show WithZero.log (v.valuation ℚ z) ≤ -1 by omega)
  have hh := mul_le_mul_of_nonneg_right h' (Real.log_pos v.one_lt_step).le
  linarith only [hh]

private lemma two_steps (v : FinPlace ℚ) {n : ℤ} (hs : IsSquare n)
    (hn : (n : ℚ) ≠ 0) (h : v.abv (n : ℚ) < 1) :
    2 * step v.place ≤ -Real.log (v.abv (n : ℚ)) := by
  obtain ⟨y, rfl⟩ := hs
  rw [Int.cast_mul] at hn h ⊢
  have hy := left_ne_zero_of_mul hn
  rw [map_mul] at h ⊢
  have hy' : v.abv (y : ℚ) < 1 := by
    by_contra! hx
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hx hx)
  rw [Real.log_mul (v.abv.pos hy).ne' (v.abv.pos hy).ne']
  linarith only [one_step v hy hy']

theorem charge_radical {b c : ℤ} (hn : ∀ r, point b c r ≠ 0)
    (sq : ∀ i, IsSquare (val b c (mark i))) (v : Place ℚ) (m : Mark)
    (hm : ∀ i, lam (point b c) v (mark i) ≤ lam (point b c) v (mark m)) :
    2 * localRad (point b c) v ≤
      2 * lam (point b c) v (some none) + lam (point b c) v (mark m) := by
  have hb := lam_nonneg hn v (some none)
  have hmax := lam_nonneg hn v (mark m)
  by_cases hall : ∀ i, v.abv (point b c i) = 1
  · rw [localRad_eq_zero (fun i j => (hall i).trans (hall j).symm)]
    linarith only [hb, hmax]
  push Not at hall
  obtain ⟨r,hr⟩ := hall
  cases v with
  | inf w => rw [localRad_inf]; linarith only [hb,hmax]
  | fin w =>
    have hunit : (Place.fin w).abvMax (point b c) = 1 := by
      apply le_antisymm
      · exact (Place.fin w).abvMax_le zero_le_one (fun i => small w (val b c i))
      · simpa [point, val] using
          (Place.fin w).le_abvMax (Set.finite_range (point b c)) none
    have hsmall := (small w (val b c r)).lt_of_ne hr
    have hrad := localRad_le (point b c) (Place.fin w)
    rcases r with _ | (_ | i)
    · simp [point,val] at hr
    · have h := one_step w (hn (some none)) hsmall
      rw [lam, hunit, Real.log_one, zero_sub, Place.abv_fin]
      linarith only [hrad,h,hmax]
    · have h := two_steps w (sq i) (hn (mark i)) hsmall
      have h' := hm i
      rw [lam, hunit, Real.log_one, zero_sub, Place.abv_fin] at h'
      exact (mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ) ≤ 2)).trans
        ((h.trans h').trans (le_add_of_nonneg_left (by positivity)))

end
end Buchi.Forms

-- Source unit BuchiHeight.lean
/-!
# A uniform height bound outside one proper hypersurface

The only deep input to this module is the linear forms bound. We apply it
over ℚ to coordinates containing 1. The field cost is therefore a constant.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

private lemma mean_lower :
    ∃ D : ℝ, ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      ∃ sel : Place ℚ → Mark,
        27 * projectiveHeight (point b c) + 4 * radical (point b c) ≤
          4 * Gauge.mean (fun v => ∑ j, lam (point b c) v (frame (sel v) j)) + D := by
  classical
  obtain ⟨e,he,hl⟩ := loss_estimate
  refine ⟨Gauge.mean e, ?_⟩
  intro b c hn sq
  let a := point b c
  choose sel _ hsel using fun v : Place ℚ =>
    Finset.exists_max_image Finset.univ (fun i => lam a v (mark i)) Finset.univ_nonempty
  have hrad : Gauge.HasMean (localRad a) (radical a) :=
    ⟨localRad_fin hn, (radical_eq_mean a).symm⟩
  have hsum : Gauge.HasMean (fun v => ∑ i : Mark, lam a v (mark i))
      (27 * projectiveHeight a) := by
    simpa [Mark] using Gauge.hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a (mark i))
  refine ⟨sel, (hsum.add (hrad.const_mul 4)).le
    (((light_sum_lam a (fun v => frame (sel v))).hasMean.const_mul 4).add he.hasMean) ?_⟩
  intro v
  have hm (i : Mark) := hsel v i (Finset.mem_univ i)
  have lr := charge_radical hn sq v (sel v) hm
  have ls := hl b c hn v (sel v) hm
  rw [Fin.sum_univ_three]
  change _ ≤ 4 * (lam a v none + lam a v (some none) + lam a v (mark (sel v))) + _
  dsimp only [a] at *
  linarith only [lr,ls,lam_nonneg hn v none]

private lemma b_le {b c : ℤ} {H : ℝ} (h : projectiveHeight (point b c) ≤ H) :
    ‖b‖ ≤ Real.exp H := by
  unfold point at h
  rw [projectiveHeight_intCast_of_one ℚ (Set.finite_range (val b c)) none rfl] at h
  exact (le_ciSup (Set.finite_range (fun r => ‖val b c r‖)).bddAbove (some none)).trans
    ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr h))

/-- All sufficiently large linear coefficients force the exceptional equation
when the entries are nonzero. The bound and equation are fixed first. -/
theorem height_bound {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ) (B : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      eval ![1,(b : ℚ),(c : ℚ)] P ≠ 0 → ‖b‖ ≤ B := by
  classical
  obtain ⟨_, bound⟩ := forms (Fin 3) Mark
  obtain ⟨P,hP,hd,h⟩ := bound Coord frame 0 change 26100 (by norm_num)
  obtain ⟨C, upper⟩ := h 1 (by norm_num)
  obtain ⟨D, lower⟩ := mean_lower
  refine ⟨_,P,Real.exp ((4 * (C * cost 1 ℚ) + D) / 11),hP,hd,?_⟩
  intro b c hn sq hp
  obtain ⟨s,hs⟩ := lower b c hn sq
  have he : aeval (point b c ∘ frame 0) P ≠ 0 := by
    rw [base, aeval_eq_eval]
    exact hp
  have hu := upper ℚ (point b c) he hn (relation b c) s
  have hf : factor (Fin 3) Coord 26100 = 4 := by
    norm_num [factor, Coord, Mark]
  rw [hf] at hu
  apply b_le (c := c)
  linarith only [hs,hu]

end
end Buchi.Forms

-- Source unit BuchiEquation.lean
/-!
# One homogeneous equation for all exceptional pairs

Add the finitely many small linear coefficients, and every possible zero
coordinate, to the exceptional locus. This gives non-density at length 27.
-/
namespace Buchi.Forms
noncomputable section
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

private abbrev Form := MvPolynomial (Fin 3) ℚ
private def line (t : ℤ) : Form := X 1 - C (t : ℚ) * X 0
private def test (i : Mark) : Form :=
  X 2 + C (i.val : ℚ) * X 1 + C ((i.val : ℚ)^2) * X 0

private lemma line_ne (t : ℤ) : line t ≠ 0 := by
  intro h
  have := congrArg (eval ![(0:ℚ),1,0]) h
  simp [line] at this

private lemma test_ne (i : Mark) : test i ≠ 0 := by
  intro h
  have := congrArg (eval ![(0:ℚ),0,1]) h
  simp [test] at this

private lemma test_eval (i : Mark) (b c : ℤ) :
    eval ![1,(b : ℚ),(c : ℚ)] (test i) = point b c (mark i) := by
  simp [test,point,val,mark]

private lemma absorb {d : ℕ} {P : Form} (B : ℝ) (hP : P ≠ 0) (hd : P.IsHomogeneous d)
    (bound : ∀ b c : ℤ, (∀ r, point b c r ≠ 0) →
      (∀ i, IsSquare (val b c (mark i))) →
      eval ![1,(b : ℚ),(c : ℚ)] P ≠ 0 → ‖b‖ ≤ B) :
    ∃ (D : ℕ) (Q : Form), Q ≠ 0 ∧ Q.IsHomogeneous D ∧
      ∀ b c : ℤ, (∀ i, IsSquare (val b c (mark i))) →
        eval ![1,(b : ℚ),(c : ℚ)] Q = 0 := by
  classical
  let s := (isCompact_closedBall (0 : ℤ) (max B 0)).finite_of_discrete.toFinset
  have hs (z : ℤ) (hz : ‖z‖ ≤ max B 0) : z ∈ s := by
    simpa [s,Metric.mem_closedBall] using hz
  have h₁ := IsHomogeneous.prod s line (fun _ => 1)
    (fun t _ => (isHomogeneous_X ℚ 1).sub (isHomogeneous_C_mul_X _ _))
  have h₂ := IsHomogeneous.prod Finset.univ test (fun _ => 1)
    (fun i _ => ((isHomogeneous_X ℚ 2).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _))
  refine ⟨_,_,mul_ne_zero (mul_ne_zero hP
    (Finset.prod_ne_zero_iff.mpr fun t _ => line_ne t))
    (Finset.prod_ne_zero_iff.mpr fun i _ => test_ne i), (hd.mul h₁).mul h₂,?_⟩
  intro b c sq
  by_contra he
  rw [map_mul, map_mul, map_prod, map_prod] at he
  have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he)
  have hp := left_ne_zero_of_mul (left_ne_zero_of_mul he)
  have hl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul he))
  have hb : b ∉ s := by
    intro h
    exact hl b h (by simp [line])
  apply hb
  refine hs b ((bound b c ?_ sq hp).trans (le_max_left _ _))
  rintro (_ | (_ | i))
  · simp [point,val]
  · have hn : b ≠ 0 := fun h => hb (h.symm ▸ hs 0 (by simp))
    simpa [point,val] using hn
  · change point b c (mark i) ≠ 0
    rw [← test_eval]
    exact ht i (Finset.mem_univ i)

theorem equation {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ x a : ℤ, (x, a) ∈ B27 → eval ![1,2 * (x : ℚ),(x : ℚ)^2 + (a : ℚ)] P = 0 := by
  obtain ⟨_,_,B,hP,hd,h⟩ := height_bound forms
  obtain ⟨D,Q,hQ,hD,hq⟩ := absorb B hP hd h
  refine ⟨D,Q,hQ,hD,?_⟩
  intro x a ha
  have sq (i : Mark) : IsSquare (val (2*x) (x^2+a) (mark i)) := by
    rw [show val (2*x) (x^2+a) (mark i) = (x + i.val)^2 + a by
      simp only [val, mark]; ring]
    exact ha.2 i.val (Finset.mem_range.mpr i.isLt)
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_pow] using hq _ _ sq

end
end Buchi.Forms

-- Source unit BuchiRoot.lean
/-!
# Büchi's problem over the integers

The arithmetic theorem of OpenAI is used over ℚ only. The intermediate
finite set is for a length obtained from a polynomial degree.
-/
namespace Buchi

/-- Finiteness at some length via non-density at 27 and translations. -/
theorem finite_long_blocks : ∃ N : ℕ, 27 ≤ N ∧ (badPairs N).Finite := by
  obtain ⟨d, P, hP, hd, h⟩ :=
    Forms.equation OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
  exact ⟨d * 2 + 27, Nat.le_add_left _ _, finite_badPairs_of_polynomial_escape hP hd h⟩

/-- The existential target from FormalConjectures.Wikipedia.Buchi, lines 42–43. -/
theorem buchi_problem :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M := by
  obtain ⟨N, hN, h⟩ := finite_long_blocks
  exact of_finite_badPairs (by omega) h

end Buchi
