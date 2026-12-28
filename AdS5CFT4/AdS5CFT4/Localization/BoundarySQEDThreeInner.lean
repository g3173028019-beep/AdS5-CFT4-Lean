import AdS5CFT4.Localization.BoundarySQEDThreeRational
/-! Original U(1) gauge node with three N=4 hypermultiplet
factors on the 3d shared sphere, zero FI, real masses.
This is the (1,2) linking-number Neumann-type boundary node,
not a second 4d hemisphere. Exact original change of variables
t=e^{πy}, full real-line integral, including both tails. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.BoundarySQED
open DefectQuarticCauchy
def f(a y:ℝ):ℝ:=(2*cosh (π*(y-a)))⁻¹
def node (a b c:ℝ):ℝ:=∫y:ℝ,f a y*f b y*f c y
def changeVar(y:ℝ):ℝ:=exp (π*y)
theorem changePos(y:ℝ):0<changeVar y:=exp_pos _
theorem changeDeriv(y:ℝ):HasDerivAt changeVar (π*changeVar y) y:=by
  unfold changeVar
  convert (((hasDerivAt_id' y).const_mul π).exp) using 1 <;>ring
theorem changeInj:Function.Injective changeVar:=by
  intro x y H
  unfold changeVar at H
  exact mul_left_cancel₀ pi_ne_zero (exp_injective H)
theorem changeImage:changeVar '' univ = Ioi 0:=by
  ext t;constructor
  · rintro ⟨y,_,rfl⟩;exact changePos _
  · intro T
    refine ⟨log t/π,mem_univ _,?_⟩
    unfold changeVar
    rw [show π*(log t/π)=log t by field_simp,exp_log T]
theorem f_exp(a y:ℝ):
    f a y=changeVar a*changeVar y*k1 (changeVar a) (changeVar y):=by
  unfold f changeVar k1 den
  rw [cosh_eq,show π*(y-a)=π*y-π*a by ring,exp_sub,neg_sub,exp_sub]
  have C:0<exp (π*y):=exp_pos _
  have D:0<exp (π*a):=exp_pos _
  field_simp [C.ne',D.ne',show exp (π*y)^2+exp (π*a)^2≠0 by positivity]
  <;>ring
theorem transformed(a b c:ℝ):
    node a b c=(changeVar a*changeVar b*changeVar c/π)*
      ∫t in Ioi (0:ℝ),three (changeVar a) (changeVar b) (changeVar c) t:=by
  have H:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _↦(changeDeriv y).hasDerivWithinAt) (changeInj.injOn (s:=univ))
    (fun t:ℝ↦(changeVar a*changeVar b*changeVar c/π)*three (changeVar a) (changeVar b) (changeVar c) t)
  rw [changeImage,setIntegral_univ,integral_const_mul] at H
  simp_rw [abs_of_pos (mul_pos pi_pos (changePos _)),smul_eq_mul] at H
  unfold node
  rw [H]
  apply integral_congr_ae
  apply ae_of_all;intro y
  change f a y*f b y*f c y=_
  rw [f_exp a y,f_exp b y,f_exp c y]
  unfold three two
  field_simp [pi_ne_zero]
  <;>ring
theorem exact_node {a b c:ℝ}(AB:a≠b)(AC:a≠c)(BC:b≠c):
    node a b c=changeVar a*changeVar b*changeVar c/
      (2*(changeVar a+changeVar b)*(changeVar a+changeVar c)*(changeVar b+changeVar c)):=by
  rw [transformed,halfExact (changePos a) (changePos b) (changePos c)
    (changeInj.ne AB) (changeInj.ne AC) (changeInj.ne BC)]
  field_simp [pi_ne_zero]
  <;>ring
#print axioms exact_node
end AdS5CFT4.Localization.BoundarySQED
