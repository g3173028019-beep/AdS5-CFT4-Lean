import AdS5CFT4.Moduli.CoulombWZFormLeibniz

/-! Actual symmetric mixed coordinate derivatives of the smooth
cutoff angular primitives. In the monomial exterior calculus this
checks d²α=0 without inverting the desired Euler identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open Real
open scoped BigOperators

def covPartial (amp:Fin 3→ℝ)(i:Fin 3)(j k:Ix):ℝ:=
    amp i*covector (sx i) j*covector (tx i) k

theorem actual_cut_composed_jet (i:Fin 3)(z:Chart)(l:Ix):
    HasDerivAt (fun t=>cut (rho i (Function.update z l t)))
      (deriv cut (rho i z)*rhoGrad i l) (z l):=by
  have H:HasDerivAt cut (deriv cut (rho i z)) (rho i z):=
    (cut_smooth (n:=1)).differentiable (by norm_num) _ |>.hasDerivAt
  have E:rho i (Function.update z l (z l))=rho i z:=by rw [Function.update_eq_self]
  rw [←E] at H
  simpa [Function.comp_def,E,mul_comm] using H.scomp (z l) (actual_rho_jet i z l)

theorem actual_cut_deriv_composed_jet (i:Fin 3)(z:Chart)(l:Ix):
    HasDerivAt (fun t=>deriv cut (rho i (Function.update z l t)))
      (deriv (deriv cut) (rho i z)*rhoGrad i l) (z l):=by
  have H:HasDerivAt (deriv cut) (deriv (deriv cut) (rho i z)) (rho i z):=
    (cut_smooth (n:=2)).differentiable_deriv_two _ |>.hasDerivAt
  have E:rho i (Function.update z l (z l))=rho i z:=by rw [Function.update_eq_self]
  rw [←E] at H
  simpa [Function.comp_def,E,mul_comm] using H.scomp (z l) (actual_rho_jet i z l)

def secondAlpha (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(l j k:Ix):ℝ:=
    deriv (deriv cut) (rho i z)*rhoGrad i l*rhoGrad i j*cov amp i z k+
    deriv cut (rho i z)*rhoGrad i j*covPartial amp i l k+
    deriv cut (rho i z)*rhoGrad i l*covPartial amp i j k

theorem alpha_second_jet (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(l j k:Ix):
    HasDerivAt (fun t=>alphaPartial amp i (Function.update z l t) j k)
      (secondAlpha amp i z l j k) (z l):=by
  have J:=((actual_cut_deriv_composed_jet i z l).mul_const (rhoGrad i j)).fun_mul
    (actual_cov_jet amp i z l k)
  have K:=(actual_cut_composed_jet i z l).mul_const (covPartial amp i j k)
  convert J.fun_add K using 1
  · funext t;unfold alphaPartial covPartial;ring
  · unfold secondAlpha covPartial
    rw [Function.update_eq_self] <;> ring

theorem actual_mixed_alpha (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(l j k:Ix):
    coordPartial (fun y=>coordPartial (fun v=>alphaCoeff amp i v k) y j) z l=
    coordPartial (fun y=>coordPartial (fun v=>alphaCoeff amp i v k) y l) z j:=by
  have E(a:Ix)(y:Chart):coordPartial (fun v=>alphaCoeff amp i v k) y a=
    alphaPartial amp i y a k:=(actual_alpha_jet amp i y a k).deriv
  simp_rw [E]
  unfold coordPartial
  rw [(alpha_second_jet amp i z l j k).deriv,(alpha_second_jet amp i z j l k).deriv]
  unfold secondAlpha
  ring

theorem local_d2_alpha (amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)(k:Ix):
    (∑l:Ix,∑j:Ix,coordPartial (fun y=>coordPartial (fun v=>alphaCoeff amp i v k) y j) z l •
      (basisForm l*basisForm j*wordForm (fun _ : Fin 1=>k)))=0:=
  dSquared_coefficient (fun v=>alphaCoeff amp i v k) (fun _ : Fin 1=>k) z
    (fun l j=>actual_mixed_alpha amp i z l j k)

#print axioms actual_mixed_alpha
#print axioms local_d2_alpha
end AdS5CFT4.Moduli.CoulombWZ.Angular
