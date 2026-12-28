import AdS5CFT4.Perturbative.SU2FoldedChart

/-! Ordinary global conformal-coordinate derivatives of
the actual two plane radii. The true inverse elliptic
chart is differentiable uniformly through each fold,
so the following are not formal radial derivatives.
These explicit jets give the constrained sigma-model
equation and spatial energy without a Jacobi elliptic
special-function assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real

variable {q:ℝ}

theorem r_chi(q x:ℝ):HasDerivAt (r q) (q*cos x) x:=(Real.hasDerivAt_sin x).const_mul q

theorem c_chi (Q:0 < q)(H:q < 1)(x:ℝ):
    HasDerivAt (c q) (-(r q x)*q*cos x/c q x) x:=by
  have A:=((hasDerivAt_const x (1:ℝ)).sub ((r_chi q x).pow 2)).sqrt
    ((c_argument_pos Q H x).ne')
  convert A using 1
  · rfl
  · change _=(0-2*(r q x)^(2-1)*(q*cos x))/(2*c q x)
    norm_num
    ring

def dsC(q x:ℝ):ℝ:= -w q*r q x*q*cos x
def dsR(q x:ℝ):ℝ:=w q*c q x*q*cos x
def ddC(q x:ℝ):ℝ:= -(w q)^2*c q x*(q^2-2*(r q x)^2)
def ddR(q x:ℝ):ℝ:= -(w q)^2*r q x*(1+q^2-2*(r q x)^2)

def physC (Q:0 < q)(H:q < 1)(s:ℝ):ℝ:=c q (theta Q H s)
def physR (Q:0 < q)(H:q < 1)(s:ℝ):ℝ:=r q (theta Q H s)

theorem physical_c_deriv(Q:0 < q)(H:q < 1)(s:ℝ):
    HasDerivAt (physC Q H) (dsC q (theta Q H s)) s:=by
  have A:=(c_chi Q H (theta Q H s)).comp s (theta_deriv Q H s)
  convert A using 1
  · rfl
  · unfold dsC
    field_simp [(c_pos Q H _).ne']
    <;>ring

theorem physical_r_deriv(Q:0 < q)(H:q < 1)(s:ℝ):
    HasDerivAt (physR Q H) (dsR q (theta Q H s)) s:=by
  have A:=(r_chi q (theta Q H s)).comp s (theta_deriv Q H s)
  convert A using 1
  · rfl
  · unfold dsR
    ring

theorem physical_c_second(Q:0 < q)(H:q < 1)(s:ℝ):
    HasDerivAt (fun u=>dsC q (theta Q H u)) (ddC q (theta Q H s)) s:=by
  let x:=theta Q H s
  have A:HasDerivAt (dsC q) (-(w q)*(q*cos x)*q*cos x+(-(w q)*r q x*q)*(-sin x)) x:=by
    convert (((r_chi q x).const_mul (-w q)).mul_const q).mul (Real.hasDerivAt_cos x) using 1
    · rfl
  have B:=A.comp s (theta_deriv Q H s)
  convert B using 1
  · rfl
  · change ddC q x=_* (w q*c q x)
    unfold ddC r
    linear_combination (w q)^2*c q x*q^2*(Real.sin_sq_add_cos_sq x)

theorem physical_r_second(Q:0 < q)(H:q < 1)(s:ℝ):
    HasDerivAt (fun u=>dsR q (theta Q H u)) (ddR q (theta Q H s)) s:=by
  let x:=theta Q H s
  have A:HasDerivAt (dsR q) ((w q)*(-(r q x)*q*cos x/c q x)*q*cos x+
       (w q*c q x*q)*(-sin x)) x:=by
    convert (((c_chi Q H x).const_mul (w q)).mul_const q).mul (Real.hasDerivAt_cos x) using 1
    · rfl
  have B:=A.comp s (theta_deriv Q H s)
  convert B using 1
  · rfl
  · change ddR q x=_*(w q*c q x)
    calc
      _= -(w q)^2*r q x*(q^2*cos x^2+c q x^2):=by
        unfold ddR
        rw [c_sq Q H x,show cos x^2=1-sin x^2 by nlinarith [sin_sq_add_cos_sq x]]
        unfold r;ring
      _=_:=by
        unfold r
        field_simp [(c_pos Q H x).ne']
        <;>ring

theorem actual_radius_speed(Q:0 < q)(H:q < 1)(x:ℝ):
    dsC q x^2+dsR q x^2=w q^2*q^2*cos x^2:=by
  unfold dsC dsR
  linear_combination (w q)^2*q^2*cos x^2*(c_sq Q H x)

theorem actual_horizontal(Q:0 < q)(H:q < 1)(x:ℝ):
    c q x*dsC q x+r q x*dsR q x=0:=by unfold dsC dsR;ring

#print axioms physical_c_second
#print axioms physical_r_second
#print axioms actual_radius_speed
end AdS5CFT4.Perturbative.SU2Folded
