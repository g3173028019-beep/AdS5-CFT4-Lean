import AdS5CFT4.Gauge.CurrentCylinderAbelPacket
/-! Selected unit Hopf Killing vector (ℓ=1 transverse harmonic).
At x=e0, K(x)=e1, and for y=(u,v,w,z)∈S³ the exact
K(y)=(-v,u,-z,w). This is one of the two quaternionic Killing
families, with the independently checked coexact λ=4 bulk tower.
Measure the actual opposite-point parity-even inversion tensor
on this harmonic, not the longitudinal charge projector. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing
open Real Set Filter Finset MeasureTheory
open scoped BigOperators Interval
def point(u v w z:ℝ):V:=![u,v,w,z]
def hopf(u v w z:ℝ):V:=![-v,u,-z,w]
def sep(r u v w z:ℝ):V:=![r-u,-v,-w,-z]
def e1:V:=![0,1,0,0]
def inv(r u v w z:ℝ)(i j:Fin 4):ℝ:=
    (if i=j then 1 else 0)-2*sep r u v w z i*sep r u v w z j/dot (sep r u v w z) (sep r u v w z)
def raw(C r u v w z:ℝ):ℝ:=
    C*r^3*(∑i,∑j,e1 i*inv r u v w z i j*hopf u v w z j)/(dot (sep r u v w z) (sep r u v w z))^3
lemma unit_hopf(u v w z:ℝ)(H:u^2+v^2+w^2+z^2=1):
    dot (hopf u v w z) (point u v w z)=0 ∧ dot (hopf u v w z) (hopf u v w z)=1:=by
  constructor
  · simp [dot,hopf,point,Fin.sum_univ_four];ring
  · simp [dot,hopf,point,Fin.sum_univ_four];linear_combination H
lemma sep_norm(r u v w z:ℝ)(H:u^2+v^2+w^2+z^2=1):
    dot (sep r u v w z) (sep r u v w z)=r^2+1-2*r*u:=by
  simp [dot,sep,Fin.sum_univ_four]
  linear_combination H
lemma contraction(r u v w z:ℝ)(H:u^2+v^2+w^2+z^2=1)(ne:r^2+1-2*r*u≠0):
    (∑i,∑j,e1 i*inv r u v w z i j*hopf u v w z j)=u-2*r*v^2/(r^2+1-2*r*u):=by
  unfold inv
  simp only [sep_norm r u v w z H]
  generalize hD:r^2+1-2*r*u=Q at ne ⊢
  norm_num [e1,sep,hopf,Fin.sum_univ_four]
  field_simp [ne] <;>ring
theorem physical_hopf {s:ℝ}(sp:0<s)(C u v w z:ℝ)(H:u^2+v^2+w^2+z^2=1):
    raw C (exp s) u v w z=C/8*(u/(cosh s-u)^3-v^2/(cosh s-u)^4):=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  have up:u≤1:=by nlinarith
  have d:0<cosh s-u:=sub_pos.mpr (up.trans_lt cp)
  have ep:0<exp s:=exp_pos _
  have E:exp s^2+1-2*exp s*u=2*exp s*(cosh s-u):=by
    rw [cosh_eq,exp_neg];field_simp [ep.ne'] <;>ring
  have ne:exp s^2+1-2*exp s*u≠0:=by rw [E];positivity
  unfold raw
  rw [contraction _ _ _ _ _ H ne,sep_norm _ _ _ _ _ H,E]
  field_simp [d.ne',ep.ne'] <;>ring

def polar(C c θ φ:ℝ):ℝ:=C/8*(cos θ/(D c θ)^3-sin θ^2*cos φ^2/(D c θ)^4)
def I1(c:ℝ):ℝ:=∫θ in (0:ℝ)..π,cos θ*sin θ^2/(D c θ)^3
def I2(c:ℝ):ℝ:=∫θ in (0:ℝ)..π,sin θ^4/(D c θ)^4
def project(C c:ℝ):ℝ:=2*π*(∫θ in (0:ℝ)..π,sin θ^2*(∫φ in (0:ℝ)..π,sin φ*polar C c θ φ))

theorem actual_polar {s:ℝ}(sp:0<s)(C θ φ χ:ℝ):
    raw C (exp s) (cos θ) (sin θ*cos φ) (sin θ*sin φ*cos χ) (sin θ*sin φ*sin χ)=polar C (cosh s) θ φ:=by
  have H:cos θ^2+(sin θ*cos φ)^2+(sin θ*sin φ*cos χ)^2+(sin θ*sin φ*sin χ)^2=1:=by
    nlinarith [sin_sq_add_cos_sq θ,
      congrArg (fun x:ℝ=>sin θ^2*x) (sin_sq_add_cos_sq φ),
      congrArg (fun x:ℝ=>sin θ^2*sin φ^2*x) (sin_sq_add_cos_sq χ)]
  rw [physical_hopf sp _ _ _ _ _ H]
  unfold polar D;ring

lemma polar_moment:(∫φ in (0:ℝ)..π,sin φ*cos φ^2)=2/3:=by
  have A(t:ℝ):HasDerivAt (fun φ=> -(cos φ)^3/3) (sin t*cos t^2) t:=by
    convert (((hasDerivAt_cos t).pow 3).neg.div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>A t) (by apply Continuous.intervalIntegrable;fun_prop)]
  norm_num [cos_pi]
theorem actual_projection_formula {c:ℝ}(cp:1<c)(C:ℝ):
    project C c=C*π/2*(I1 c-I2 c/3):=by
  have inner(θ:ℝ):(∫φ in (0:ℝ)..π,sin φ*polar C c θ φ)=
      C/4*(cos θ/(D c θ)^3-sin θ^2/(3*(D c θ)^4)):=by
    calc
      _=(C/8*cos θ/(D c θ)^3)*(∫φ in (0:ℝ)..π,sin φ)-
        (C/8*sin θ^2/(D c θ)^4)*(∫φ in (0:ℝ)..π,sin φ*cos φ^2):=by
        rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
          ←intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
            (by apply Continuous.intervalIntegrable;fun_prop)]
        apply intervalIntegral.integral_congr;intro φ _;unfold polar;ring
      _=_:=by rw [integral_sin,polar_moment];norm_num [cos_pi];ring
  have cont:Continuous (D c):=continuous_const.sub continuous_cos
  have F:IntervalIntegrable (fun θ=>cos θ*sin θ^2/(D c θ)^3) volume 0 π:=
    (((continuous_cos.mul (continuous_sin.pow 2)).div (cont.pow 3) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')).intervalIntegrable ..)
  have G:IntervalIntegrable (fun θ=>sin θ^4/(D c θ)^4) volume 0 π:=
    (((continuous_sin.pow 4).div (cont.pow 4) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')).intervalIntegrable ..)
  unfold project I1 I2
  simp_rw [inner]
  have E:(∫θ in (0:ℝ)..π,sin θ^2*(C/4*(cos θ/(D c θ)^3-sin θ^2/(3*(D c θ)^4))))=
      C/4*((∫θ in (0:ℝ)..π,cos θ*sin θ^2/(D c θ)^3)-(∫θ in (0:ℝ)..π,sin θ^4/(D c θ)^4)/3):=by
    rw [←intervalIntegral.integral_div,
      ←intervalIntegral.integral_sub F (G.div_const 3),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro θ _;ring
  rw [E]
  ring
#print axioms physical_hopf
#print axioms actual_polar
#print axioms actual_projection_formula
end AdS5CFT4.Gauge.CurrentCylinder.Killing
