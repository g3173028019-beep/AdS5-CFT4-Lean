import AdS5CFT4.Perturbative.QSCHahnDeformedBasis
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! True complex differentiable parameter jets of the finite
deformed hypergeometric coefficients. A deformF with d=1,e=0
is the first A deformation; with d=0,e=1 it is the analytic
function of η=δ² for the B deformation. Thus its first η-jet is
the quadratic δ coefficient, rather than an assigned source. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Filter
open scoped Topology

def weightJet(d e:ℂ)(S n:ℕ):ℂ:=
  ∑ k∈range n,(2*d/((S:ℂ)+k+1)-d/((k:ℂ)+1)+e/((k:ℂ)+1)^2)

theorem factor_hasDeriv(d e:ℂ)(S n:ℕ):
    HasDerivAt (factor d e · S n)
      (2*d/((S:ℂ)+n+1)-d/((n:ℂ)+1)+e/((n:ℂ)+1)^2) 0:=by
  let A:=((S:ℂ)+n+1)
  let B:=((n:ℂ)+1)
  have U:HasDerivAt (fun z:ℂ=>1+2*d*z/A) (2*d/A) 0:=by
    convert (((hasDerivAt_id (0:ℂ)).const_mul (2*d/A)).const_add 1) using 1
    · funext z;simp only [id,Pi.sub_apply];ring
    · simp
  have V:HasDerivAt (fun z:ℂ=>1+d*z/B-e*z/B^2) (d/B-e/B^2) 0:=by
    convert ((((hasDerivAt_id (0:ℂ)).const_mul (d/B)).const_add 1).sub
      ((hasDerivAt_id (0:ℂ)).const_mul (e/B^2))) using 1
    · funext z;simp only [id,Pi.sub_apply];ring
    · simp
  convert U.div V (by simp) using 1
  · funext z;rfl
  · simp [A,B];ring

theorem prod_factor_hasDeriv(d e:ℂ)(S n:ℕ):
    HasDerivAt (fun z:ℂ=>∏ k∈range n,factor d e z S k)
      (weightJet d e S n) 0:=by
  induction n with
  | zero=>simp [weightJet];exact hasDerivAt_const _ _
  | succ n ih=>
    have H:=ih.mul (factor_hasDeriv d e S n)
    convert H using 1
    · funext z
      simp only [prod_range_succ,Pi.mul_apply]
    · simp [factor,weightJet,sum_range_succ]

theorem coeff_hasDeriv(d e:ℂ)(S n:ℕ):
    HasDerivAt (fun z=>deformCoeff d e z S n)
      (coefficient S n*weightJet d e S n) 0:=
  (prod_factor_hasDeriv d e S n).const_mul (coefficient S n)

def deformJet(d e:ℂ)(S:ℕ)(x:ℂ):ℂ:=
  ∑ n∈range (S+1),coefficient S n*weightJet d e S n*rising n x

theorem deform_hasDeriv(d e:ℂ)(S:ℕ)(x:ℂ):
    HasDerivAt (fun z=>deformF d e z S x) (deformJet d e S x) 0:=by
  convert HasDerivAt.sum (u:=range (S+1)) (fun n _=>(coeff_hasDeriv d e S n).mul_const (rising n x)) using 1
  · funext z
    simp [deformF,deformPartial,Finset.sum_apply]
  · rfl

theorem eventual_regular_deform(d e:ℂ)(S:ℕ):
    ∀ᶠ z:ℂ in 𝓝 0,RegularDeform d e z S:=by
  have P(n:ℕ): ContinuousAt (fun z:ℂ=>1+d*z/((n:ℂ)+1)-e*z/((n:ℂ)+1)^2) 0:=by
    fun_prop (disch:=norm_num)
  have E(n:ℕ):∀ᶠ z:ℂ in 𝓝 0,1+d*z/((n:ℂ)+1)-e*z/((n:ℂ)+1)^2≠0:=
    (P n).eventually_ne (by simp)
  have H:∀ᶠ z:ℂ in 𝓝 0,∀ n∈range S,
      1+d*z/((n:ℂ)+1)-e*z/((n:ℂ)+1)^2≠0:= (eventually_all_finset (range S)).2 (fun n hn=>E n)
  exact H.mono (fun z hz n hn=>hz n (mem_range.mpr hn))

theorem actual_jet_difference(d e:ℂ)(S:ℕ)(x:ℂ):
    (S:ℂ)*(S+1:ℂ)*deformJet d e S x-D (deformJet d e S) x=
      d*(crossOp (f S) x-2*(S:ℂ)*f S x)-e*backwardOp (f S) x:=by
  have A:=deform_hasDeriv d e S (x+1)
  have B:=deform_hasDeriv d e S (x-1)
  have C:=deform_hasDeriv d e S x
  have H:=((A.sub C).const_mul (x^2)).add ((B.sub C).const_mul ((x-1)^2))
  have J:=((A.sub C).const_mul x).sub ((B.sub C).const_mul (x-1))
  have D1:=((hasDerivAt_id (0:ℂ)).const_mul d).mul J
  have D2:=((hasDerivAt_id (0:ℂ)).const_mul e).mul (B.sub C)
  have L:= (H.add D1).sub D2
  have LT:HasDerivAt (fun z=>deformOp d e z (deformF d e z S) x)
    (D (deformJet d e S) x+d*crossOp (f S) x-e*backwardOp (f S) x) 0:=by
    convert L using 1
    · funext z
      simp [deformOp,D,crossOp,backwardOp,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,id]
    · simp [D,crossOp,backwardOp,deformF_zero,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,id]

  have eigenD:HasDerivAt (deformEigenvalue d · S) (2*(S:ℂ)*d) 0:=by
    convert ((((hasDerivAt_id (0:ℂ)).const_mul (2*d)).const_add ((S:ℂ)+1)).const_mul (S:ℂ)) using 1
    · funext z;unfold deformEigenvalue;simp only [id]
    · ring
  have R0:=eigenD.mul C
  have RT:HasDerivAt (fun z=>deformEigenvalue d z S*deformF d e z S x)
    ((S:ℂ)*(S+1:ℂ)*deformJet d e S x+2*(S:ℂ)*d*f S x) 0:=by
    convert R0 using 1
    simp [deformEigenvalue,deformF_zero]
    ring
  have E:(fun z=>deformOp d e z (deformF d e z S) x)=ᶠ[𝓝 0]
      (fun z=>deformEigenvalue d z S*deformF d e z S x):=
    (eventual_regular_deform d e S).mono (fun z hz=>actual_deformed_hahn d e z S hz x)
  have eq:=(LT.congr_of_eventuallyEq E.symm).unique RT
  linear_combination -eq

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.deform_hasDeriv
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_jet_difference
