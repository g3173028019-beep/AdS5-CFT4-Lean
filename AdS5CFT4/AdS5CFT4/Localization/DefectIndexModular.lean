import AdS5CFT4.Localization.DefectIndexTheta
/-! # Exact modular phase of the actual 2d residue index
Eq.3.13,3.16 of 2306.05463 are the given localized (4,4) defect genus
input, not derived from a continuum gauge path integral. We keep all
four theta factors in each pair. The precise classical Jacobi
theta₀ S identity G.7, rather than any saddle conclusion, is the one
explicit additional mathematical hypothesis. The pair-independent
Bernoulli phase and both subsequent quasi-period shifts are proved
against the actual product-defined theta₀. -/
open Complex Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexModular
open DefectIndexTheta
def argA(σ τ d:ℂ):ℂ:=d+2*σ/3-τ/3+1/3
def argB(σ τ d:ℂ):ℂ:= -d+σ/3+τ/3+2/3
def argC(σ τ d:ℂ):ℂ:=d+σ/3-2*τ/3-1/3
def argD(d:ℂ):ℂ:= -d
def originalPair(σ τ d:ℂ):ℂ:=
  physical σ (argA σ τ d)*physical σ (argB σ τ d)/
    (physical σ (argC σ τ d)*physical σ (argD d))
def remainderPair(σ τ d:ℂ):ℂ:=
  physical (-1/σ) (argA σ τ d/σ-1/σ)*
  physical (-1/σ) (argB σ τ d/σ-1/σ-1)/
  (physical (-1/σ) (argC σ τ d/σ)*physical (-1/σ) (argD d/σ))
def bernoulli(σ u:ℂ):ℂ:= -((u+1)^2-(u+1)+1/6)/σ+(u+1/2)-σ/6
def phase(σ τ:ℂ):ℂ:=(σ+τ-1)^2/(9*σ)
def expπ(z:ℂ):ℂ:=Complex.exp ((Real.pi:ℂ)*Complex.I*z)
def JacobiS(σ:ℂ):Prop:=∀u:ℂ,physical σ u=expπ (bernoulli σ u)*physical (-1/σ) (u/σ)
theorem bernoulli_sum {σ:ℂ}(P:σ≠0)(τ d:ℂ):
    bernoulli σ (argA σ τ d)+bernoulli σ (argB σ τ d)-
    bernoulli σ (argC σ τ d)-bernoulli σ (argD d)=
      2*(σ+τ+2)*(σ+τ-4)/(9*σ):=by
  unfold bernoulli argA argB argC argD
  field_simp [P] <;>ring
theorem expπ_ratio(a b c d:ℂ):
    expπ a*expπ b/(expπ c*expπ d)=expπ (a+b-c-d):=by
  unfold expπ
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_sub]
  congr 1
  ring
theorem phase_combine {σ:ℂ}(P:σ≠0)(τ d:ℂ):
    expπ (2*(σ+τ+2)*(σ+τ-4)/(9*σ))*
     (exp2 (argA σ τ d/σ)*exp2 (argB σ τ d/σ))=exp2 (phase σ τ):=by
  have E:exp2 (1:ℂ)=1:=by unfold exp2;rw [mul_one];exact Complex.exp_two_pi_mul_I
  rw [←exp2_add]
  have X:(argA σ τ d/σ+argB σ τ d/σ)=(σ+1)/σ:=by unfold argA argB;ring
  rw [X]
  calc _=exp2 (phase σ τ+1):=by
         unfold expπ exp2 phase
         rw [←Complex.exp_add];congr 1;field_simp [P] <;>ring
       _=_:=by rw [exp2_add,E,mul_one]
theorem pair_transform {σ:ℂ}(P:σ≠0)(Q:0 < (-1/σ).im)(S:JacobiS σ)(τ d:ℂ):
    originalPair σ τ d=exp2 (phase σ τ)*remainderPair σ τ d:=by
  let a:=argA σ τ d
  let b:=argB σ τ d
  let c:=argC σ τ d
  let w:=argD d
  have A:physical (-1/σ) (a/σ)= -exp2 (a/σ)*physical (-1/σ) (a/σ-1/σ):=by
    have X:(a/σ+(-1/σ))=a/σ-1/σ:=by ring
    rw [←X]
    exact period_tau Q (a/σ)
  have B:physical (-1/σ) (b/σ)= -exp2 (b/σ)*physical (-1/σ) (b/σ-1/σ-1):=by
    have X:(b/σ+(-1/σ))=(b/σ-1/σ-1)+1:=by ring
    have J:=period_tau Q (b/σ)
    rw [X,period_one] at J
    exact J
  have T:expπ (bernoulli σ a)*expπ (bernoulli σ b)/
      (expπ (bernoulli σ c)*expπ (bernoulli σ w))*
       (exp2 (a/σ)*exp2 (b/σ))=exp2 (phase σ τ):=by
    rw [expπ_ratio];change expπ (bernoulli σ (argA σ τ d)+bernoulli σ (argB σ τ d)-
      bernoulli σ (argC σ τ d)-bernoulli σ (argD d))*_ =_
    rw [bernoulli_sum P]
    exact phase_combine P τ d
  simp only [a,b,c,w] at A B T
  unfold originalPair remainderPair
  rw [S (argA σ τ d),S (argB σ τ d),S (argC σ τ d),S (argD d),A,B,←T]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
def index {N:ℕ}(σ τ:ℂ)(u:Fin (N+1)→ℂ):ℂ:=
  ∑i,∏j∈univ.erase i,originalPair σ τ (u j-u i)
def normalized {N:ℕ}(σ τ:ℂ)(u:Fin (N+1)→ℂ):ℂ:=
  exp2 (-(N:ℂ)*phase σ τ)*index σ τ u
theorem exp2_nat(n:ℕ)(z:ℂ):exp2 ((n:ℂ)*z)=(exp2 z)^n:=by
  induction n with
  | zero=>simp [exp2]
  | succ n ih=>rw [Nat.cast_succ,add_mul,one_mul,exp2_add,ih,pow_succ]
theorem normalized_exact {σ:ℂ}(P:σ≠0)(Q:0 < (-1/σ).im)(S:JacobiS σ)
    {N:ℕ}(τ:ℂ)(u:Fin (N+1)→ℂ):
    normalized σ τ u=∑i,∏j∈univ.erase i,remainderPair σ τ (u j-u i):=by
  unfold normalized index
  simp_rw [pair_transform P Q S,prod_mul_distrib,prod_const]
  have F(i:Fin (N+1)):(univ.erase i).card=N:=by simp
  simp_rw [F]
  rw [←mul_sum,←exp2_nat,←mul_assoc,←exp2_add,show -(N:ℂ)*phase σ τ+(N:ℂ)*phase σ τ=0 by ring]
  simp [exp2]
#print axioms bernoulli_sum
#print axioms pair_transform
#print axioms normalized_exact
end AdS5CFT4.Localization.DefectIndexModular
