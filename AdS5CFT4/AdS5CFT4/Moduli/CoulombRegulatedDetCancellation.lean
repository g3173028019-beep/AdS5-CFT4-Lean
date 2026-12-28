import AdS5CFT4.Moduli.CoulombRegulatedOperators
import AdS5CFT4.Moduli.CoulombRegulatedDetJet
/-! Exact determinant-polynomial residual is of order at least three.
The Gaussian determinant weights are 1/2 for ten bosonic components,
−1 for the complex FP ghost and −1/4 for the complexified 16-component
Weyl squared operator (the Pfaffian modulus, not its phase). Raising
the normalized effective determinant to the fourth power gives this
literal integer-power determinant identity. -/
noncomputable section
open Matrix Polynomial BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ:Type*}[Fintype κ][DecidableEq κ]
theorem actual_cubic_det_residual(R:Curv κ)(hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],detJet (vectorInsertion R)^2-detJet (fermionInsertion R)=X^3*P:=by
 have ⟨v,f⟩:=actual_weighted_linear R hd
 have Q:=actual_weighted_ordered R R hs hd
 have V:=detJet_quadratic (vectorInsertion R)
 have F:=detJet_quadratic (fermionInsertion R)
 rw [v,zero_pow (by decide:2≠0),zero_sub] at V
 rw [f,zero_pow (by decide:2≠0),zero_sub,Q] at F
 have W:2*(detJet (vectorInsertion R)).coeff 2=(detJet (fermionInsertion R)).coeff 2:=by
  linear_combination V-F/2
 change (X:ℂ[X])^3 ∣ detJet (vectorInsertion R)^2-detJet (fermionInsertion R)
 rw [Polynomial.X_pow_dvd_iff]
 intro d hd'
 interval_cases d
 · simp [pow_two,detJet_const]
 · simp [pow_two,Polynomial.mul_coeff_one,detJet_const,detJet_linear,v,f]
 · rw [pow_two,Polynomial.coeff_sub,coeff_mul_two,detJet_const,detJet_linear,v]
   simp only [one_mul,mul_one,mul_zero,add_zero]
   linear_combination W
lemma actual_detJet_eval {n:Type*}[Fintype n][DecidableEq n](M:Matrix n n ℂ)(t:ℂ):
 (detJet M).eval t=(1+t • M).det:=by
 let f:ℂ[X]→+*ℂ:=Polynomial.evalRingHom t
 have H:((1:Matrix n n ℂ[X])+(X:ℂ[X]) • M.map C).map f=1+t • M:=by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
  change eval t ((1:Matrix n n ℂ[X]) i j)+eval t X*eval t (C (M i j))=_
  rw [eval_X,eval_C]
  by_cases h:i=j <;>simp [Matrix.one_apply,h]
 change f ((1+(X:ℂ[X]) • M.map C).det)=_
 rw [RingHom.map_det]
 exact congrArg Matrix.det H
lemma vector_det(K J:Mode κ)(R:Curv κ)(t:ℂ)(h:K*J=1):
 (vectorOp K R t).det=K.det^10*(detJet (vectorInsertion (leftCurv J R))).eval t:=by
 rw [actual_vector_factor K J R t h,Matrix.det_mul,Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul,
   actual_detJet_eval]
 rfl
lemma fermion_det(K J:Mode κ)(R:Curv κ)(t:ℂ)(h:K*J=1):
 (fermionOp K R t).det=K.det^16*(detJet (fermionInsertion (leftCurv J R))).eval t:=by
 rw [actual_fermion_factor K J R t h,Matrix.det_mul,Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul,
   actual_detJet_eval]
 rfl
theorem actual_unweighted_gaussian_residual(K J:Mode κ)(R:Curv κ)(h:K*J=1)
 (hs:∀i j,R j i= -R i j)(hd:∀i,R i i=0):
 ∃ P:ℂ[X],∀ t:ℂ,(vectorOp K R t).det^2-K.det^4*(fermionOp K R t).det=
  K.det^20*(t^3*P.eval t):=by
 obtain ⟨P,hP⟩:=actual_cubic_det_residual (leftCurv J R) (left_skew J R hs) (left_diag J R hd)
 refine ⟨P,?_⟩
 intro t
 have E:=congrArg (Polynomial.eval t) hP
 simp only [eval_sub,eval_pow,eval_mul,eval_X] at E
 rw [vector_det K J R t h,fermion_det K J R t h]
 rw [show (K.det^10*(detJet (vectorInsertion (leftCurv J R))).eval t)^2-
    K.det^4*(K.det^16*(detJet (fermionInsertion (leftCurv J R))).eval t)=
    K.det^20*((detJet (vectorInsertion (leftCurv J R))).eval t^2-
      (detJet (fermionInsertion (leftCurv J R))).eval t) by ring,E]
#print axioms actual_cubic_det_residual
#print axioms actual_unweighted_gaussian_residual
end AdS5CFT4.Moduli.RegulatedW

