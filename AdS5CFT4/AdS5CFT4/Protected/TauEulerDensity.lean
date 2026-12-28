import AdS5CFT4.Protected.TauSigmaMetric
/-! Pointwise Euler–Lagrange divergence of the original axiodilaton
kinetic density. The argument holds for any actual differentiable
coordinate metric-density flux, retaining the derivative of b^{-2}
before the constant-background linearization. In the curved
ten-frame the scalar Laplacian itself is verified separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Finset Real
open scoped BigOperators
abbrev RChart(n:ℕ):=Fin n→ℝ
def direction{n:ℕ}(x:RChart n)(i:Fin n)(t:ℝ):RChart n:=fun j=>x j+if j=i then t else 0
def partR{n:ℕ}(f:RChart n→ℝ)(x:RChart n)(i:Fin n):ℝ:=deriv (fun t=>f (direction x i t)) 0
lemma direction_zero{n:ℕ}(x:RChart n)(i:Fin n):direction x i 0=x:=by funext j;simp [direction]
def fluxR{n:ℕ}(J:RChart n→Metric n)(f:RChart n→ℝ)(x:RChart n)(i:Fin n):ℝ:=
 ∑j:Fin n,J x i j*partR f x j
def divR{n:ℕ}(J:RChart n→Metric n)(f:RChart n→ℝ)(x:RChart n):ℝ:=
 ∑i:Fin n,partR (fun z=>fluxR J f z i) x i
def weightedDivR{n:ℕ}(J:RChart n→Metric n)(f b:RChart n→ℝ)(x:RChart n):ℝ:=
 ∑i:Fin n,partR (fun z=>fluxR J f z i/(b z)^2) x i
lemma actual_weighted_derivative{n:ℕ}(F b:RChart n→ℝ)(x:RChart n)(i:Fin n)
 (hb:b x≠0)(hF:DifferentiableAt ℝ (fun t=>F (direction x i t)) 0)
 (hB:DifferentiableAt ℝ (fun t=>b (direction x i t)) 0):
 partR (fun z=>F z/(b z)^2) x i=partR F x i/(b x)^2-2*F x*partR b x i/(b x)^3:=by
 have H:(b (direction x i 0))^2≠0:=by rw [direction_zero];exact pow_ne_zero _ hb
 have E:HasDerivAt (fun t:ℝ=>F (direction x i t)/(b (direction x i t))^2)
   ((partR F x i*(b x)^2-F x*(2*b x*partR b x i))/(b x)^4) 0:=by
   have A:=hF.hasDerivAt
   have B:=hB.hasDerivAt.pow 2
   convert A.fun_div B H using 1
   rw [direction_zero]
   unfold partR
   ring
 unfold partR
 rw [E.deriv]
 field_simp [hb] <;>ring
theorem weighted_divergence{n:ℕ}(J:RChart n→Metric n)(f b:RChart n→ℝ)(x:RChart n)
 (hb:b x≠0)
 (hF:∀i,DifferentiableAt ℝ (fun t=>fluxR J f (direction x i t) i) 0)
 (hB:∀i,DifferentiableAt ℝ (fun t=>b (direction x i t)) 0):
 weightedDivR J f b x=divR J f x/(b x)^2-
   2*contract (J x) (fun i=>partR b x i) (fun i=>partR f x i)/(b x)^3:=by
 unfold weightedDivR divR
 simp_rw [actual_weighted_derivative _ b x _ hb (hF _) (hB _),sum_sub_distrib,sum_div]
 unfold fluxR contract
 simp_rw [mul_sum]
 congr 1
 rw [←mul_sum]
 apply sum_congr rfl;intro i hi
 rw [mul_sum]
 apply sum_congr rfl;intro j hj;ring
/-- Pointwise variational Euler equations multiplied by b².
The b variation has the additional explicit denominator derivative
from sigma_first_variation, not a second independent assumption. -/
theorem original_euler{n:ℕ}(J:RChart n→Metric n)(a b:RChart n→ℝ)(x:RChart n)
 (hb:b x≠0)
 (hA:∀i,DifferentiableAt ℝ (fun t=>fluxR J a (direction x i t) i) 0)
 (hB:∀i,DifferentiableAt ℝ (fun t=>fluxR J b (direction x i t) i) 0)
 (hS:∀i,DifferentiableAt ℝ (fun t=>b (direction x i t)) 0)
 (hsym:∀i j,J x i j=J x j i):
 (b x)^2*weightedDivR J a b x=
   axionResidual (J x) (b x) (divR J a x) (fun i=>partR a x i) (fun i=>partR b x i) ∧
 (b x)^2*(weightedDivR J b b x+
   (contract (J x) (fun i=>partR a x i) (fun i=>partR a x i)+
    contract (J x) (fun i=>partR b x i) (fun i=>partR b x i))/(b x)^3)=
   dilatonResidual (J x) (b x) (divR J b x) (fun i=>partR a x i) (fun i=>partR b x i):=by
 rw [weighted_divergence J a b x hb hA hS,weighted_divergence J b b x hb hB hS]
 unfold axionResidual dilatonResidual
 rw [contract_symm (J x) (fun i=>partR b x i) (fun i=>partR a x i) hsym]
 constructor <;>field_simp [hb] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.weighted_divergence
#print axioms AdS5CFT4.Protected.Tau.original_euler
