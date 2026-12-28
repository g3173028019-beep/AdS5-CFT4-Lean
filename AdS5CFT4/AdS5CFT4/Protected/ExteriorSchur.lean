import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.Perm

/-! # Exterior Schur (subdeterminant) operators, including finite-rank exclusion
Every principal minor of the full complex matrix is a signed sum of distinct
square-free monomials in the independent *ordered entries*. The actual Gaussian
integral makes them orthogonal. This computes this whole Young diagram family
and its exact rank cutoff without assuming a formula for all Schur norms. -/
noncomputable section
namespace AdS5CFT4.Protected.Exterior
open MeasureTheory Finset MvPolynomial
open scoped Classical ComplexConjugate
abbrev Edge (N : ℕ) := Fin N × Fin N
abbrev Polys (N : ℕ) := MvPolynomial (Edge N) ℂ
variable {N : ℕ}

def entries (N : ℕ) : Matrix (Fin N) (Fin N) (Polys N) := Matrix.of (fun i j => X (i,j))

def minor (s : Finset (Fin N)) : Polys N :=
  ((entries N).submatrix (Subtype.val : s → Fin N) Subtype.val).det

def column (N k : ℕ) : Polys N :=
  ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, minor s

theorem charpoly_column (N k : ℕ) (hk : k ≤ N) :
    (entries N).charpoly.coeff (N-k) = (-1)^k * column N k := by
  simpa [column, minor] using (entries N).charpoly_coeff_eq_sum_minors k (by simpa)

def graph (s : Finset (Fin N)) (p : Equiv.Perm s) : Finset (Edge N) :=
  univ.image (fun i : s => ((p i : Fin N), (i : Fin N)))

theorem graph_columns (s : Finset (Fin N)) (p : Equiv.Perm s) :
    (graph s p).image Prod.snd = s := by ext i; simp [graph, Finset.image_image]

theorem graph_inj (s : Finset (Fin N)) : Function.Injective (graph s) := by
  intro p q hp
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have h : ((p i : Fin N),(i:Fin N)) ∈ graph s q := by
    rw [← hp]; exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  rcases Finset.mem_image.mp h with ⟨j,_,e⟩
  have hij : j=i := Subtype.ext (congrArg Prod.snd e)
  subst j
  exact (congrArg Prod.fst e).symm

def occ (t : Finset (Edge N)) : Edge N →₀ ℕ := Finsupp.indicator t (fun _ _ => 1)

theorem occ_inj : Function.Injective (occ (N:=N)) := by
  intro s t h
  ext e
  have H := DFunLike.congr_fun h e
  clear h
  by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [occ, Finsupp.indicator, hs, ht] at H ⊢

theorem unit_mult (t : Finset (Edge N)) : Gaussian.multiplicity (occ t) = 1 := by
  apply Finset.prod_eq_one
  intro e _
  by_cases h : e∈t <;> simp [occ, Finsupp.indicator, h]

private def sign {s : Finset (Fin N)} (p : Equiv.Perm s) : ℂ := ((p.sign : ℤ):ℂ)

private theorem sign_norm {s : Finset (Fin N)} (p : Equiv.Perm s) : conj (sign p) * sign p = 1 := by
  rcases Int.units_eq_one_or p.sign with h|h <;> simp [sign, h]

private theorem graph_monomial (s : Finset (Fin N)) (p : Equiv.Perm s) :
    (∏ i : s, (X ((p i : Fin N),(i : Fin N)) : Polys N)) =
      monomial (occ (graph s p)) 1 := by
  have eq : (∏ e ∈ graph s p, (X e : Polys N)) = ∏ i : s, X ((p i : Fin N),(i:Fin N)) := by
    apply Finset.prod_image
    intro a _ b _ h
    exact Subtype.ext (congrArg Prod.snd h)
  rw [← eq]
  simpa [occ] using MvPolynomial.prod_X_pow (R:=ℂ) (fun _ : Edge N => 1) (graph s p)

theorem minor_expansion (s : Finset (Fin N)) :
    minor s = ∑ p : Equiv.Perm s, monomial (occ (graph s p)) (sign p) := by
  rw [minor, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  change (((p.sign:ℤ) : Polys N) * ∏ i : s, X ((p i : Fin N),(i : Fin N))) = _
  rw [graph_monomial]
  have h : ((p.sign:ℤ):Polys N) = C (sign p) := by simp [sign]
  rw [h, C_mul_monomial, mul_one]

private lemma inner_finset {α β : Type*} (s : Finset α) (t : Finset β)
    (F : α → Polys N) (G : β → Polys N) :
    Gaussian.inner (∑ i ∈ s,F i) (∑ j ∈ t,G j) = ∑ i ∈ s,∑ j ∈ t,Gaussian.inner (F i) (G j) := by
  simp_rw [Gaussian.inner, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => Gaussian.integrable_pair (F i) (G j)))]
  simp_rw [integral_finsetSum _ (fun j _ => Gaussian.integrable_pair _ (G j))]

private lemma atom_inner (s t : Finset (Edge N)) (a b : ℂ) :
    Gaussian.inner (monomial (occ s) a : Polys N) (monomial (occ t) b) =
      if s=t then conj a*b else 0 := by
  have h (d : Edge N →₀ ℕ) (x : ℂ) (z : Edge N → ℂ) :
      eval z (monomial d x) = x*Gaussian.wave d z := by
    simp [eval_monomial, Gaussian.wave, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [Gaussian.inner, h, map_mul]
  rw [show (fun X : Edge N → ℂ => conj a * conj (Gaussian.wave (occ s) X) * (b * Gaussian.wave (occ t) X)) =
      fun X => (conj a*b)*(conj (Gaussian.wave (occ s) X)*Gaussian.wave (occ t) X) by funext; ring]
  rw [integral_const_mul, Gaussian.wave_moment]
  by_cases H : s=t <;> simp [occ_inj.eq_iff, unit_mult,H]

/-- Norms and orthogonality of all principal minors, with no factorization between
two minors sharing rows or columns assumed. -/
theorem minor_inner (s t : Finset (Fin N)) :
    Gaussian.inner (minor s) (minor t) = if s=t then (s.card.factorial:ℂ) else 0 := by
  rw [minor_expansion, minor_expansion, inner_finset]
  simp_rw [atom_inner]
  by_cases h : s=t
  · subst t
    simp [graph_inj s |>.eq_iff, sign_norm, Fintype.card_perm]
  · have ne (p : Equiv.Perm s) (q : Equiv.Perm t) : graph s p ≠ graph t q := by
      intro eq
      exact h ((graph_columns s p).symm.trans ((congrArg (Finset.image Prod.snd) eq).trans (graph_columns t q)))
    simp [ne,h]

theorem column_norm (N k : ℕ) :
    Gaussian.inner (column N k) (column N k) = (N.choose k * k.factorial : ℕ) := by
  rw [column, inner_finset]
  simp_rw [minor_inner]
  have eq (s : Finset (Fin N)) (hs : s ∈ (univ : Finset (Fin N)).powersetCard k) :
      (∑ t ∈ (univ : Finset (Fin N)).powersetCard k,
         if s=t then (s.card.factorial:ℂ) else 0) = (k.factorial:ℂ) := by
    simp [hs, (Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl eq]
  simp [Finset.card_powersetCard]

theorem column_exclusion (N k : ℕ) : column N k = 0 ↔ N < k := by
  rw [← Gaussian.inner_self_zero_iff, column_norm]
  simp [Nat.choose_eq_zero_iff, Nat.factorial_ne_zero]

end AdS5CFT4.Protected.Exterior
#print axioms AdS5CFT4.Protected.Exterior.charpoly_column
#print axioms AdS5CFT4.Protected.Exterior.column_norm
#print axioms AdS5CFT4.Protected.Exterior.column_exclusion
