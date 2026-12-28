import AdS5CFT4.SUSY.GaussEquation
/-! Exact coefficients of the lowest long defect block Δ=2
and its bosonic descendants Δ=2…6, independently from the
already proved actual ₂F₁ recurrence. Rational forms are used
only as proved readouts of Mathlib's hypergeometric series,
not as postulated conformal block functions. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine
open Blocks FormalMultilinearSeries

lemma nat_plus_nz(n k:ℕ)(hk:0<k):((n:ℂ)+(k:ℂ))≠0:=by
 have E:n+k≠0:=by omega
 exact_mod_cast E
lemma regular_nat(k:ℕ)(hk:0<k):Regular (k:ℂ):=by
 intro n;simpa only [add_comm] using nat_plus_nz n k hk
lemma gauss_coeff0(a b c:ℂ):(gauss a b c).coeff 0=1:=by
 simp [gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
theorem coeff_unique(a b c:ℂ)(hc:Regular c)(P:ℕ→ℂ)(h0:P 0=1)
 (step:∀n:ℕ,((n:ℂ)+1)*(c+n)*P (n+1)=(a+n)*(b+n)*P n):
 ∀n,(gauss a b c).coeff n=P n:=by
 intro n;induction n with
 | zero=>rw [gauss_coeff0,h0]
 | succ n ih=>
   have H:=gauss_step a b c hc n
   rw [ih] at H
   have nz:((n:ℂ)+1)≠0:=nat_plus_nz n 1 (by decide)
   exact mul_left_cancel₀ (mul_ne_zero nz (hc n)) (H.trans (step n).symm)

def pR {K:Type*}[Field K](n:K):K:=420*(n+1)*(n+2)/((n+4)*(n+5)*(n+6)*(n+7))
def q2 {K:Type*}[Field K](n:K):K:=6*(n+1)/((n+2)*(n+3))
def q3 {K:Type*}[Field K](n:K):K:=30*(n+1)*(n+2)/((n+3)*(n+4)*(n+5))
def q4 {K:Type*}[Field K](n:K):K:=140*(n+1)*(n+2)*(n+3)/((n+4)*(n+5)*(n+6)*(n+7))
def q5 {K:Type*}[Field K](n:K):K:=630*(n+1)*(n+2)*(n+3)*(n+4)/((n+5)*(n+6)*(n+7)*(n+8)*(n+9))
def q6 {K:Type*}[Field K](n:K):K:=2772*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)/((n+6)*(n+7)*(n+8)*(n+9)*(n+10)*(n+11))
lemma p_coeff(n:ℕ):(gauss 3 4 8).coeff n=pR (n:ℂ):=by
 apply coeff_unique 3 4 8 (regular_nat 8 (by decide)) (fun n=>pR (n:ℂ)) (by norm_num [pR]) _ n
 intro j
 have H:((j:ℝ)+1)*(8+j)*pR ((j+1:ℕ):ℝ)=(3+j)*(4+j)*pR (j:ℝ):=by
  unfold pR
  push_cast
  field_simp
  <;>ring
 unfold pR at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E
lemma q2_coeff(n:ℕ):(gauss 2 2 4).coeff n=q2 (n:ℂ):=by
 apply coeff_unique 2 2 4 (regular_nat 4 (by decide)) (fun n=>q2 (n:ℂ)) (by norm_num [q2]) _ n
 intro j
 have H:((j:ℝ)+1)*(4+j)*q2 ((j+1:ℕ):ℝ)=(2+j)*(2+j)*q2 (j:ℝ):=by
  unfold q2
  push_cast
  field_simp
  <;>ring
 unfold q2 at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E
lemma q3_coeff(n:ℕ):(gauss 3 3 6).coeff n=q3 (n:ℂ):=by
 apply coeff_unique 3 3 6 (regular_nat 6 (by decide)) (fun n=>q3 (n:ℂ)) (by norm_num [q3]) _ n
 intro j
 have H:((j:ℝ)+1)*(6+j)*q3 ((j+1:ℕ):ℝ)=(3+j)*(3+j)*q3 (j:ℝ):=by
  unfold q3
  push_cast
  field_simp
  <;>ring
 unfold q3 at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E
lemma q4_coeff(n:ℕ):(gauss 4 4 8).coeff n=q4 (n:ℂ):=by
 apply coeff_unique 4 4 8 (regular_nat 8 (by decide)) (fun n=>q4 (n:ℂ)) (by norm_num [q4]) _ n
 intro j
 have H:((j:ℝ)+1)*(8+j)*q4 ((j+1:ℕ):ℝ)=(4+j)*(4+j)*q4 (j:ℝ):=by
  unfold q4
  push_cast
  field_simp
  <;>ring
 unfold q4 at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E
lemma q5_coeff(n:ℕ):(gauss 5 5 10).coeff n=q5 (n:ℂ):=by
 apply coeff_unique 5 5 10 (regular_nat 10 (by decide)) (fun n=>q5 (n:ℂ)) (by norm_num [q5]) _ n
 intro j
 have H:((j:ℝ)+1)*(10+j)*q5 ((j+1:ℕ):ℝ)=(5+j)*(5+j)*q5 (j:ℝ):=by
  unfold q5
  push_cast
  field_simp
  <;>ring
 unfold q5 at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E
lemma q6_coeff(n:ℕ):(gauss 6 6 12).coeff n=q6 (n:ℂ):=by
 apply coeff_unique 6 6 12 (regular_nat 12 (by decide)) (fun n=>q6 (n:ℂ)) (by norm_num [q6]) _ n
 intro j
 have H:((j:ℝ)+1)*(12+j)*q6 ((j+1:ℕ):ℝ)=(6+j)*(6+j)*q6 (j:ℝ):=by
  unfold q6
  push_cast
  field_simp
  <;>ring
 unfold q6 at H ⊢
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) H
 push_cast at E
 simpa only [Nat.cast_add,Nat.cast_one] using E

#print axioms p_coeff
#print axioms q3_coeff
#print axioms q5_coeff
#print axioms q6_coeff
end AdS5CFT4.SUSY.DefectLine
