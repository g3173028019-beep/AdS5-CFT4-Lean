import AdS5CFT4.Moduli.D3TwoCenterNullBranch
/-! True radial Hessian of the circular-orbit potential, including
the actual physical s-coordinate chain rule. Inner branch is a
minimum only within the reflection-symmetric transverse plane. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real Filter Set
open scoped Topology

def qd(a s:ℝ):ℝ:=2*s/a^2

theorem q_jet(a s:ℝ):HasDerivAt (q a) (qd a s) s:=by
  unfold q qd
  convert (hasDerivAt_pow 2 s).div_const (a^2) using 1 <;>norm_num

theorem F_pos {m x:ℝ}(mp:0<m)(xp:0<x):0<F m x:=by unfold F;positivity

def midVd(a C s:ℝ):ℝ:=
    - (a^2*Fd (μ a C) (q a s)*qd a s)/(a^2*F (μ a C) (q a s))^2

theorem actual_midVd {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s):
    HasDerivAt (fun s=>potential a C 0 s) (midVd a C s) s:=by
  have xp:0<q a s:=by unfold q;positivity
  have J:=(((actual_F_jet (μ a C) xp).comp s (q_jet a s)).const_mul (a^2))
  have D:0<a^2*F (μ a C) (q a s):=by
    rw [←actual_midplane_readout ap sp];exact potential_pos a 0 cp sp
  have R:HasDerivAt (fun s=> (a^2*F (μ a C) (q a s))⁻¹) _ s:=J.inv D.ne'
  have H:∀ᶠ t in 𝓝 s,potential a C 0 t=(a^2*F (μ a C) (q a t))⁻¹:=by
    filter_upwards [lt_mem_nhds sp] with t ht
    rw [potential,actual_midplane_readout ap ht]
  exact (R.congr_of_eventuallyEq H).congr_deriv (by unfold midVd;simp only [Function.comp_apply];ring)

theorem actual_midVdd_at_critical {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (crit:Fd (μ a C) (q a s)=0):
    HasDerivAt (midVd a C)
      (- (a^2*Fdd (μ a C) (q a s)*(qd a s)^2)/(a^2*F (μ a C) (q a s))^2) s:=by
  have xp:0<q a s:=by unfold q;positivity
  have J:=(((actual_F_jet (μ a C) xp).comp s (q_jet a s)).const_mul (a^2))
  have V:=((actual_Fd_jet (μ a C) xp).comp s (q_jet a s)).const_mul (a^2)
  have Q:HasDerivAt (qd a) (2/a^2) s:=by
    unfold qd;simpa using (((hasDerivAt_id' s).const_mul 2).div_const (a^2))
  have D:0<a^2*F (μ a C) (q a s):=by rw [←actual_midplane_readout ap sp];exact potential_pos a 0 cp sp
  unfold midVd
  apply (((V.mul Q).neg).div (J.pow 2) (pow_ne_zero _ D.ne')).congr_deriv
  simp only [Function.comp_apply,Pi.pow_apply,crit,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  field_simp [D.ne']
  <;>ring

theorem actual_radial_hessian {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (crit:Fd (μ a C) (q a s)=0):
    deriv (fun r=>deriv (fun r=>potential a C 0 r) r) s=
      -(a^2*Fdd (μ a C) (q a s)*(qd a s)^2)/(a^2*F (μ a C) (q a s))^2:=by
  have E:∀ᶠ t in 𝓝 s,deriv (fun r=>potential a C 0 r) t=midVd a C t:=by
    filter_upwards [lt_mem_nhds sp] with t ht
    exact (actual_midVd ap cp ht).deriv
  exact ((actual_midVdd_at_critical ap cp sp crit).congr_of_eventuallyEq E).deriv

theorem radial_hessian_inner {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (crit:Fd (μ a C) (q a s)=0)(inner:q a s<2):
    0<deriv (fun r=>deriv (fun r=>potential a C 0 r) r) s:=by
  rw [actual_radial_hessian ap cp sp crit]
  have fp:Fdd (μ a C) (q a s)<0:=by
    unfold Fdd
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by unfold μ;positivity) (sub_neg.mpr inner))
      (by unfold q;positivity)
  have Q:0<qd a s:=by unfold qd;positivity
  have D:0<a^2*F (μ a C) (q a s):=by rw [←actual_midplane_readout ap sp];exact potential_pos a 0 cp sp
  exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) fp) (sq_pos_of_pos Q)))
    (pow_pos D 2)

theorem radial_hessian_outer {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (crit:Fd (μ a C) (q a s)=0)(outer:2<q a s):
    deriv (fun r=>deriv (fun r=>potential a C 0 r) r) s<0:=by
  rw [actual_radial_hessian ap cp sp crit]
  have fp:0<Fdd (μ a C) (q a s):=by
    unfold Fdd μ
    positivity [sub_pos.mpr outer,show 0<q a s by unfold q;positivity]
  have Q:0<qd a s:=by unfold qd;positivity
  have D:0<a^2*F (μ a C) (q a s):=by rw [←actual_midplane_readout ap sp];exact potential_pos a 0 cp sp
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (by positivity) fp) (sq_pos_of_pos Q))) (pow_pos D 2)

#print axioms actual_midVd
#print axioms actual_radial_hessian
#print axioms radial_hessian_inner
#print axioms radial_hessian_outer
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
