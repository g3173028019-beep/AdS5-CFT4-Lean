import AdS5CFT4.Localization.SchurGasShift
import AdS5CFT4.Localization.SchurGasSlaterMixture
/-! # True Schur fundamental/conjugate Polyakov line insertion
At finite Fourier cutoff, multiply the original eigenvalue gas
determinant by the actual holonomy character pair Tr U Tr U†.
The pointwise mixture and measured shifted-orbital norms give a
finite occupation edge count, before the infinite Fourier cutoff.
The 4d line-index localization identification is external.
-/
noncomputable section
open Complex MeasureTheory Finset
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
variable {m:Type*} [Fintype m] [DecidableEq m] {n:ℕ}
def pairHol{n:ℕ}(x:Fin n→ℝ):ℂ:=hol x*conj (hol x)
def decoratedDensity(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):ℂ:=pairHol x*cutDensity p w x
def decoratedTerm{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):ℂ:=
  (hol x*slater a x)*conj (hol x*slater a x)
theorem decorated_mixture(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):
    (n.factorial:ℂ)*decoratedDensity p w x=
      ∑a:Fin n→m,occWeight w a*decoratedTerm (p∘a) x:=by
  unfold decoratedDensity
  calc
    _ = pairHol x*((n.factorial:ℂ)*cutDensity p w x):=by ring
    _ = _:=by
      rw [actual_mixture,mul_sum]
      apply sum_congr rfl;intro a _
      simp only [pairHol,decoratedTerm,map_mul]
      ring
theorem decoratedCut_i(p:m→ℤ)(w:m→ℂ)(n:ℕ):
    Integrable (decoratedDensity p w : (Fin n→ℝ)→ℂ) (angles n):=by
  have E:(decoratedDensity p w : (Fin n→ℝ)→ℂ)=(fun x↦(n.factorial:ℂ)⁻¹*
      ∑a:Fin n→m,occWeight w a*decoratedTerm (p∘a) x):=by
    funext x
    rw [←decorated_mixture]
    have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [N]
  rw [E]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro a _
  exact (decorated_i (p∘a)).const_mul _
theorem exits_bound{n:ℕ}(a:Fin n→ℤ):exits a≤n:=by
  unfold exits
  exact (card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
theorem zero_decorated_of_noninj{n:ℕ}(a:Fin n→ℤ)(H:¬Function.Injective a):
    (∫x,decoratedTerm a x ∂angles n)=0:=by
  have J:∀x,decoratedTerm a x=0:=by intro x;simp [decoratedTerm,slater_absent a H]
  simp_rw [J,integral_zero]
theorem decoratedCut_actual(p:m→ℤ)(P:Function.Injective p)(w:m→ℂ)(n:ℕ):
    (∫x,decoratedDensity p w x ∂angles n)=∑a:Fin n→m,
      if Function.Injective a then occWeight w a*(exits (p∘a):ℂ) else 0:=by
  classical
  have H:=congrArg (fun f:(Fin n→ℝ)→ℂ↦∫x,f x ∂angles n) (funext (decorated_mixture p w))
  change (∫x,(n.factorial:ℂ)*decoratedDensity p w x ∂angles n)=
    ∫x,∑a:Fin n→m,occWeight w a*decoratedTerm (p∘a) x ∂angles n at H
  have T:∀a:Fin n→m,Integrable (fun x↦occWeight w a*decoratedTerm (p∘a) x) (angles n):=
    fun a↦(decorated_i (p∘a)).const_mul _
  rw [integral_const_mul,integral_finsetSum _ (fun a _↦T a)] at H
  have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ N
  rw [H,mul_sum]
  apply sum_congr rfl;intro a _
  rw [integral_const_mul]
  by_cases A:Function.Injective a
  · rw [if_pos A]
    change occWeight w a*(∫x,decoratedTerm (p∘a) x ∂angles n)=_
    rw [show (∫x,decoratedTerm (p∘a) x ∂angles n)=(n.factorial:ℂ)*(exits (p∘a):ℂ) from actual_decorated (P.comp A)]
    ring
  · have E:¬Function.Injective (p∘a):=fun H↦A (fun i j J↦H (congrArg p J))
    rw [if_neg A,zero_decorated_of_noninj _ E,mul_zero,mul_zero]
#print axioms decoratedCut_i
#print axioms decoratedCut_actual
end AdS5CFT4.Localization.SchurGas
