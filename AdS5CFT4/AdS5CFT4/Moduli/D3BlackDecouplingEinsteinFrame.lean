import AdS5CFT4.Moduli.D3BlackDecouplingKG
/-! True five-dimensional Einstein-frame metric of the full
D3 deformation in string units, with the independently
derived e^(-10U/3) factor removed from external ten-space.
Compute its first e=α′² jets alongside the actual breathing
stress. No arbitrary off-shell metric redefinition is used.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real VolumeWarp
def fiveOuter(lam uH u e:ℝ):ℝ:=u^2/sqrt lam*exp (4*deformU lam uH u e/3)
def fiveRadial(lam uH u e:ℝ):ℝ:=sqrt lam/(u^2*blackf (uH^4) u)*exp (16*deformU lam uH u e/3)
theorem actual_W_breathing {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH u:ℝ):
    warpRadius lam uH u a=sqrt lam*exp (2*deformU lam uH u (a^2)):=by
  unfold warpRadius
  have p:0<a^2*u^4+reducedC lam uH a:=by positivity [reducedC_pos lp uH a]
  apply (sqrt_eq_iff_eq_sq p.le (by positivity)).mpr
  rw [mul_pow,sq_sqrt lp.le,←exp_natCast_mul]
  push_cast
  rw [show 2*(2*deformU lam uH u (a^2))=log ((a^2*u^4+reducedC lam uH a)/lam) by
      unfold deformU;rw [exact_deformC];ring,exp_log (by positivity)]
  field_simp [lp.ne']
theorem true_five_outer_factor {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH u:ℝ):
    exp (10*U (physicalL lam a) (physicalC lam uH a) (a*u)/3)*(u^2/warpRadius lam uH u a)=
      fiveOuter lam uH u (a^2):=by
  rw [original_radius_deformation lp ap,actual_W_breathing lp ap]
  unfold fiveOuter
  have e:exp (10*deformU lam uH u (a^2)/3)=exp (4*deformU lam uH u (a^2)/3)*exp (2*deformU lam uH u (a^2)):=by
    rw [←exp_add];congr 1;ring
  rw [e]
  field_simp [(exp_pos _).ne',(sqrt_pos.mpr lp).ne'] <;>ring
theorem true_five_radial_factor {lam a uH u:ℝ}(lp:0<lam)(ap:0<a)(hp:0≤uH)(hu:uH<u):
    exp (10*U (physicalL lam a) (physicalC lam uH a) (a*u)/3)*(warpRadius lam uH u a/(u^2*blackf (uH^4) u))=
      fiveRadial lam uH u (a^2):=by
  rw [original_radius_deformation lp ap,actual_W_breathing lp ap]
  unfold fiveRadial
  rw [show exp (16*deformU lam uH u (a^2)/3)=exp (10*deformU lam uH u (a^2)/3)*exp (2*deformU lam uH u (a^2)) by
    rw [←exp_add];congr 1;ring]
  ring
theorem five_outer_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (fiveOuter lam uH u) (u^2/sqrt lam*(4*leadingU lam uH u/3)) 0:=by
  unfold fiveOuter
  apply (((((true_deformU_jet lp uH u).const_mul 4).div_const 3).exp).const_mul (u^2/sqrt lam)).congr_deriv
  rw [deformU_at_zero lp uH u]
  ring_nf
  simp
theorem five_radial_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (fiveRadial lam uH u) (sqrt lam/(u^2*blackf (uH^4) u)*(16*leadingU lam uH u/3)) 0:=by
  unfold fiveRadial
  apply (((((true_deformU_jet lp uH u).const_mul 16).div_const 3).exp).const_mul
    (sqrt lam/(u^2*blackf (uH^4) u))).congr_deriv
  rw [deformU_at_zero lp uH u]
  ring_nf
  simp
theorem no_linear_potential_stress {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (fun e=>volumePotential (throatL lam) (deformU lam uH u e)-volumePotential (throatL lam) 0) 0 0:=by
  have P:=potential_jet (throatL lam) (deformU lam uH u 0)
  rw [deformU_at_zero lp uH u,force_zero,mul_zero] at P
  have C:=true_deformU_jet lp uH u
  have Q:HasDerivAt (volumePotential (throatL lam)) 0 (deformU lam uH u 0):=by rw [deformU_at_zero lp uH u];exact P
  have J:HasDerivAt (fun e=>volumePotential (throatL lam) (deformU lam uH u e)) (0*leadingU lam uH u) 0:=Q.comp 0 C
  simpa only [zero_mul] using J.sub_const (volumePotential (throatL lam) 0)
def deformRadialU(lam uH u e:ℝ):ℝ:=e*u^3/(e*u^4+deformC lam uH e)
theorem actual_radialU_jet {lam a u:ℝ}(lp:0<lam)(ap:0<a)(uH:ℝ):
    HasDerivAt (fun s=>deformU lam uH s (a^2)) (deformRadialU lam uH u (a^2)) u:=by
  have p:0<a^2*u^4+deformC lam uH (a^2):=by rw [exact_deformC];positivity [reducedC_pos lp uH a]
  unfold deformU deformRadialU
  apply ((((((hasDerivAt_pow 4 u).const_mul (a^2)).add_const (deformC lam uH (a^2))).div_const lam).log
    (div_ne_zero p.ne' lp.ne')).div_const 4).congr_deriv
  field_simp [lp.ne',p.ne'] <;>ring
theorem no_linear_gradient_stress {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (fun e=>(deformRadialU lam uH u e)^2) 0 0:=by
  have D:=((hasDerivAt_id (0:ℝ)).mul_const (u^4)).fun_add (true_deformC_jet lp uH)
  have j:=((hasDerivAt_id (0:ℝ)).mul_const (u^3)).div D
    (show 0*u^4+deformC lam uH 0≠0 by rw [deformC_at_zero lp uH];simp [lp.ne'])
  have P:HasDerivAt (deformRadialU lam uH u) (u^3/lam) 0:=by
    apply j.congr_deriv
    simp [deformC_at_zero lp uH]
    field_simp [lp.ne']
  have J:=P.pow 2
  change HasDerivAt (fun e=>(deformRadialU lam uH u e)^2) _ 0 at J
  have E:deformRadialU lam uH u 0=0:=by simp [deformRadialU]
  rw [E] at J
  simpa using J
#print axioms true_five_outer_factor
#print axioms true_five_radial_factor
#print axioms five_outer_jet
#print axioms five_radial_jet
#print axioms no_linear_potential_stress
#print axioms no_linear_gradient_stress
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
