import AdS5CFT4.Perturbative.NarainSelfDualRoots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Free chiral boson Wick input: normal-ordered monomials of
degrees m+r and n+r have choose(m+r,r) choose(n+r,r) r! ways to
make r cross contractions. This module performs the actual
factorial combinatorics and absolutely convergent analytic
generating sums of their symbols. No current algebra coefficient
is taken as input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex

def expTerm(A:ℂ)(n:ℕ):ℂ:=A^n/(n.factorial:ℂ)
def crossCount(m n r:ℕ):ℕ:=(m+r).choose r*(n+r).choose r*r.factorial

theorem fact_ne(n:ℕ):(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n

theorem chooseRatio(m r:ℕ):
    (((m+r).choose r):ℂ)/((m+r).factorial:ℂ)=
    1/((r.factorial:ℂ)*(m.factorial:ℂ)):=by
  apply (div_eq_div_iff (fact_ne _) (mul_ne_zero (fact_ne _) (fact_ne _))).mpr
  have H:=Nat.choose_mul_factorial_mul_factorial (n:=m+r) (k:=r) (by omega)
  rw [Nat.add_sub_cancel] at H
  simpa only [one_mul,mul_assoc] using (show (((m+r).choose r):ℂ)*(r.factorial:ℂ)*(m.factorial:ℂ)=
    ((m+r).factorial:ℂ) by exact_mod_cast H)

theorem cross_ratio(m n r:ℕ):
    (crossCount m n r:ℂ)/((m+r).factorial*(n+r).factorial:ℂ)=
      1/((m.factorial:ℂ)*(n.factorial:ℂ)*(r.factorial:ℂ)):=by
  unfold crossCount
  push_cast
  rw [show (((m+r).choose r):ℂ)*(((n+r).choose r):ℂ)*(r.factorial:ℂ)/
      (((m+r).factorial:ℂ)*((n+r).factorial:ℂ))=
      ((((m+r).choose r):ℂ)/((m+r).factorial:ℂ))*
      ((((n+r).choose r):ℂ)/((n+r).factorial:ℂ))*(r.factorial:ℂ) by
      field_simp [fact_ne] <;>ring,chooseRatio,chooseRatio]
  field_simp [fact_ne]
  <;>ring

/-- m,n are uncontracted degrees, r is the number of cross
contractions. A,B are the original exponential sources. -/
def wickTerm(A B C X Y:ℂ)(z:(ℕ×ℕ)×ℕ):ℂ:=
  (crossCount z.1.1 z.1.2 z.2:ℂ)/
    (((z.1.1+z.2).factorial:ℂ)*((z.1.2+z.2).factorial:ℂ))*
    A^(z.1.1+z.2)*B^(z.1.2+z.2)*C^z.2*X^z.1.1*Y^z.1.2

theorem wick_factor(A B C X Y:ℂ)(z:(ℕ×ℕ)×ℕ):
    wickTerm A B C X Y z=
      (expTerm (A*X) z.1.1*expTerm (B*Y) z.1.2)*expTerm (A*B*C) z.2:=by
  unfold wickTerm expTerm
  rw [cross_ratio]
  simp only [mul_pow,pow_add]
  field_simp [fact_ne]
  <;>ring

theorem expTerm_hasSum(A:ℂ):HasSum (expTerm A) (cexp A):=by
  unfold expTerm
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem expTerm_abs(A:ℂ):Summable (fun n:ℕ=>‖expTerm A n‖):=
  summable_norm_iff.mpr (expTerm_hasSum A).summable

theorem wick_abs(A B C X Y:ℂ):Summable (fun z=>‖wickTerm A B C X Y z‖):=by
  simp_rw [wick_factor]
  let f:ℕ×ℕ→ℂ:=fun z=>expTerm (A*X) z.1*expTerm (B*Y) z.2
  have F:Summable (fun z=>‖f z‖):=
    (expTerm_abs (A*X)).mul_norm (expTerm_abs (B*Y))
  exact Summable.mul_norm (f:=f) (g:=expTerm (A*B*C)) F (expTerm_abs (A*B*C))

theorem wick_exponential(A B C X Y:ℂ):
    (∑' z,wickTerm A B C X Y z)=cexp (A*X)*cexp (B*Y)*cexp (A*B*C):=by
  simp_rw [wick_factor]
  let f:ℕ×ℕ→ℂ:=fun z=>expTerm (A*X) z.1*expTerm (B*Y) z.2
  have F:Summable (fun z=>‖f z‖):=
    (expTerm_abs (A*X)).mul_norm (expTerm_abs (B*Y))
  rw [←tsum_mul_tsum_of_summable_norm (f:=f) (g:=expTerm (A*B*C)) F (expTerm_abs (A*B*C))]
  unfold f
  rw [←tsum_mul_tsum_of_summable_norm (expTerm_abs (A*X)) (expTerm_abs (B*Y)),
    (expTerm_hasSum _).tsum_eq,(expTerm_hasSum _).tsum_eq,(expTerm_hasSum _).tsum_eq]

#print axioms wick_abs
#print axioms wick_exponential
end AdS5CFT4.Perturbative.Narain
