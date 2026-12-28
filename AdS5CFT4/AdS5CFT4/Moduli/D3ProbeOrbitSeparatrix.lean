import AdS5CFT4.Moduli.D3ProbeOrbitCircular
/-! Exact critical-circle constants and the two radial separatrix
speed slopes. The local radial exponential rate is read from the
one-dimensional first-integral velocity; no global perturbed orbit
or behavior at the singular source is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter Set
open scoped Topology

def circleJ(L e:ℝ):ℝ:=
    angularP L (circularRadius L e) 0 (circularOmega L e (circularRadius L e))
theorem circle_C {L e:ℝ}(Lp:0<L)(ep:0<e):
    radialC L e=radialA e*(circularRadius L e)^4:=by
  rw [(circle_radius Lp ep).2]
  unfold radialC radialA
  field_simp [show e+2≠0 by positivity] <;>ring

theorem circle_J_sq {L e:ℝ}(Lp:0<L)(ep:0<e):
    circleJ L e^2=2*radialA e*(circularRadius L e)^2:=by
  let r:=circularRadius L e
  let w:=circularOmega L e r
  have R:=circle_radius Lp ep
  have S:=circular_state Lp ep R.1 R.2
  have J:=physical_first_integral R.1 S.2.1
  rw [S.2.2.2.1] at J
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at J
  change 0=radialNumerator L e (circleJ L e) r at J
  rw [radialNumerator,circle_C Lp ep] at J
  change 0=radialA e-(circleJ L e)^2/r^2+radialA e*r^4/r^4 at J
  have rp:0<r:=R.1
  rw [mul_div_assoc,div_self (pow_ne_zero _ rp.ne'),mul_one] at J
  have H:(circleJ L e)^2/r^2=2*radialA e:=by linarith
  exact (div_eq_iff (pow_ne_zero _ rp.ne')).mp H

theorem circular_is_exact_critical {L e:ℝ}(Lp:0<L)(ep:0<e):
    discriminant L e (circleJ L e)=0:=by
  rw [discriminant,show circleJ L e^4=((circleJ L e)^2)^2 by ring,circle_J_sq Lp ep,circle_C Lp ep]
  ring

theorem actual_separatrix_poly {L e x:ℝ}(Lp:0<L)(ep:0<e)(xp:0<x):
    radialNumerator L e (circleJ L e) x=radialA e*(1-(circularRadius L e)^2/x^2)^2:=by
  rw [radialNumerator,circle_C Lp ep,circle_J_sq Lp ep]
  field_simp [xp.ne'] <;>ring

def separatrixSpeed(L e x:ℝ):ℝ:=
    sqrt (radialA e)*|1-(circularRadius L e)^2/x^2|/(1+warp L x*e)

theorem true_separatrix_speed {L e x u w:ℝ}(Lp:0<L)(ep:0<e)(xp:0<x)
    (phys:0<branch L x u w)(E:energy L x u w=e)(J:angularP L x u w=circleJ L e):
    |u|=separatrixSpeed L e x:=by
  have h:=physical_first_integral xp phys
  rw [E,J,actual_separatrix_poly Lp ep xp] at h
  have gp:0<gamma L x u w:=inv_pos.mpr (sqrt_pos.mpr phys)
  have sq:=congrArg sqrt h
  rw [←mul_pow,sqrt_sq_eq_abs,abs_mul,abs_of_pos gp,sqrt_mul (radialA_pos ep).le,sqrt_sq_eq_abs] at sq
  rw [energy_gamma_readout phys,E] at sq
  unfold separatrixSpeed
  have g:0<1+warp L x*e:=add_pos zero_lt_one (mul_pos (warp_pos L x) ep)
  exact (eq_div_iff g.ne').mpr (by simpa only [mul_comm] using sq)

theorem true_rate_ratio {L e x:ℝ}(Lp:0<L)(ep:0<e)(xp:0<x)(xn:x≠circularRadius L e):
    separatrixSpeed L e x/|x-circularRadius L e|=
      sqrt (radialA e)*(x+circularRadius L e)/(x^2*(1+warp L x*e)):=by
  let r:=circularRadius L e
  have R:=circle_radius Lp ep
  change (sqrt (radialA e)*|1-r^2/x^2|/(1+warp L x*e))/|x-r|=
      sqrt (radialA e)*(x+r)/(x^2*(1+warp L x*e))
  have E:1-r^2/x^2=(x-r)*(x+r)/x^2:=by field_simp [xp.ne'];ring
  rw [E,abs_div,abs_mul,abs_of_pos (add_pos xp R.1),abs_of_pos (sq_pos_of_pos xp)]
  have a:0 < |x-r|:=abs_pos.mpr (sub_ne_zero.mpr xn)
  have g:0<1+warp L x*e:=add_pos zero_lt_one (mul_pos (warp_pos L x) ep)
  have g':0 < |x-r| + |x-r| * warp L x*e:=add_pos a (mul_pos (mul_pos a (warp_pos L x)) ep)
  field_simp [xp.ne',a.ne',g.ne',g'.ne'] <;>ring

theorem true_separatrix_rate {L e:ℝ}(Lp:0<L)(ep:0<e):
    Tendsto (fun x=>separatrixSpeed L e x/|x-circularRadius L e|)
      (𝓝[≠] (circularRadius L e))
      (𝓝 (2*sqrt (radialA e)/(circularRadius L e*circularGamma e))) :=by
  let r:=circularRadius L e
  have R:=circle_radius Lp ep
  let f:ℝ→ℝ:=fun x=>sqrt (radialA e)*(x+r)/(x^2*(1+warp L x*e))
  have W:ContinuousAt (warp L) r:=(actual_warp_jet R.1 L).continuousAt
  have cD:ContinuousAt (fun x:ℝ=>x^2*(1+warp L x*e)) r:=
    (continuousAt_id.pow 2).mul (continuousAt_const.add (W.mul continuousAt_const))
  have C:ContinuousAt f r:=(by fun_prop : ContinuousAt (fun x:ℝ=>sqrt (radialA e)*(x+r)) r).div
    cD (mul_ne_zero (pow_ne_zero _ R.1.ne') (ne_of_gt (add_pos zero_lt_one (mul_pos (warp_pos L r) ep))))
  have F:f r=2*sqrt (radialA e)/(r*circularGamma e):=by
    unfold f
    rw [circular_warp Lp ep R.2]
    unfold circularGamma
    field_simp [ep.ne',R.1.ne',show 2*e+3≠0 by positivity] <;>ring
  rw [←F]
  apply (C.continuousWithinAt.tendsto).congr'
  have p:∀ᶠ x in 𝓝[≠] r,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds R.1)
  filter_upwards [p,self_mem_nhdsWithin (s:=({r}ᶜ:Set ℝ))] with x xp xn
  exact (true_rate_ratio Lp ep xp xn).symm
#print axioms circle_J_sq
#print axioms circular_is_exact_critical
#print axioms true_separatrix_speed
#print axioms true_separatrix_rate
end AdS5CFT4.Moduli.ProbeOrbit
