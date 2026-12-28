import AdS5CFT4.Perturbative.SL2KonishiOneLoopCount

/-! Derivatives of the physical first-order logarithmic source and its
rank-one two-root determinant. Derivative is along the measured
stationary rapidity path, not at frozen u0. We retain only the source
analytic first-order model in x=g². -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real BetheFiniteG

def tau(u:ℝ):ℝ:= -1/den u
def P1Slope(u:ℝ):ℝ:=(1/2-6*u^2)/(den u)^3
def pSlope(x u:ℝ):ℝ:=tau u+x*P1Slope u
def reducedSlope(x u:ℝ):ℝ:=3*tau u+4*x*P1Slope u
def gaudinJet(x:ℝ):ℝ:=2*pSlope x (uPath x)*reducedSlope x (uPath x)

theorem den_deriv(u:ℝ):HasDerivAt den (2*u) u:=by
  unfold den
  convert ((hasDerivAt_id u).pow 2).add_const (1/4) using 1 <;>simp [pow_one] <;>ring

theorem tau_deriv(u:ℝ):HasDerivAt tau (pCoefficient u) u:=by
  unfold tau pCoefficient
  have A:HasDerivAt (fun x:ℝ=> -(1:ℝ)/den x) _ u:=
    (hasDerivAt_const u (-(1:ℝ))).div (den_deriv u) (denpos u).ne'
  convert A using 1 <;>ring

theorem pCoefficient_deriv(u:ℝ):HasDerivAt pCoefficient (P1Slope u) u:=by
  have A:HasDerivAt (fun x:ℝ=>2*x) 2 u:=by simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul 2
  have B:=A.div ((den_deriv u).pow 2) (pow_ne_zero _ (denpos u).ne')
  convert B using 1
  · rfl
  · change (1/2-6*u^2)/(den u)^3=(2*(den u)^2-2*u*(2*(den u)^1*(2*u)))/((den u)^2)^2
    unfold den
    have N:u^2+1/4≠0:=by positivity
    field_simp [N] <;>ring

theorem weakP_u_deriv(x u:ℝ)(U:u≠0):HasDerivAt (weakP x) (pSlope x u) u:=by
  have A:HasDerivAt pTree (tau u) u:=by
    convert pTree_deriv u U using 1
    unfold tau den
    field_simp <;>ring
  exact A.add ((pCoefficient_deriv u).const_mul x)

theorem weakCount_u_deriv(x u:ℝ)(U:u≠0):HasDerivAt (weakCount x) (reducedSlope x u) u:=by
  have A:HasDerivAt pTree (tau u) u:=by convert pTree_deriv u U using 1;unfold tau den;field_simp <;>ring
  have B:HasDerivAt (fun u=>3*pTree u+4*x*pCoefficient u) (3*tau u+4*x*P1Slope u) u:=
    (A.const_mul 3).add ((pCoefficient_deriv u).const_mul (4*x))
  convert B using 1
  · funext u;unfold weakCount weakPair weakP;ring
  · rfl

theorem p1Slope_u0:P1Slope u0=0:=by unfold P1Slope;rw [u0sq];norm_num
theorem tau_u0:tau u0= -3:=by unfold tau;rw [den_u0];norm_num

theorem gaudin_jet_hasDerivAt:HasDerivAt gaudinJet (-432) 0:=by
  have U:HasDerivAt uPath (4*Real.sqrt 3/3) 0:=u_tangent
  have Z:uPath 0=u0:=by simp [uPath]
  have A:HasDerivAt tau (3*Real.sqrt 3) (uPath 0):=by rw [Z,←pCoefficient_u0];exact tau_deriv _
  have B:HasDerivAt (fun x:ℝ=>tau (uPath x)) 12 0:=by
    have T:=A.comp 0 U
    convert T using 1
    · rfl
    · nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]
  have C:DifferentiableAt ℝ P1Slope (uPath 0):=by
    unfold P1Slope
    exact (by fun_prop:DifferentiableAt ℝ (fun u:ℝ=>1/2-6*u^2) (uPath 0)).div
      ((den_deriv _).differentiableAt.pow _) (pow_ne_zero _ (denpos _).ne')
  have F:HasDerivAt (fun x:ℝ=>x*P1Slope (uPath x)) 0 0:=by
    convert (hasDerivAt_id (0:ℝ)).mul (C.comp 0 U.differentiableAt).hasDerivAt using 1
    · rfl
    · simp [Z,p1Slope_u0]
  have P:HasDerivAt (fun x:ℝ=>pSlope x (uPath x)) 12 0:=by
    convert B.add F using 1 <;> first | rfl | norm_num
  have Q:HasDerivAt (fun x:ℝ=>reducedSlope x (uPath x)) 36 0:=by
    have T:HasDerivAt (fun x:ℝ=>3*tau (uPath x)+4*(x*P1Slope (uPath x))) (3*12+4*0) 0:=
      (B.const_mul 3).add (F.const_mul 4)
    convert T using 1
    · funext x;unfold reducedSlope;ring
    · norm_num
  have J:= (P.mul Q).const_mul 2
  convert J using 1
  · funext x;change 2*pSlope x (uPath x)*reducedSlope x (uPath x)=2*(pSlope x (uPath x)*reducedSlope x (uPath x));ring
  · simp [Z,pSlope,reducedSlope,tau_u0] <;>norm_num

theorem gaudinJet_zero:gaudinJet 0=54:=by simp [gaudinJet,pSlope,reducedSlope,uPath,tau_u0];norm_num

#print axioms weakCount_u_deriv
#print axioms gaudin_jet_hasDerivAt
end AdS5CFT4.Perturbative.SL2TreeHexagon
