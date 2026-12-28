import AdS5CFT4.Perturbative.SU2FoldedWorldsheet

/-! Actual integrated Noether charges of the two spinning
planes and normalized spatial energy, measured on the
genuine conformal circle. Pull back that circle using
its proved positive Jacobian; neither elliptic charge
formula nor long-wave energy is posited. The classical
string normalization is Ephysical=√λ κ, Jphysical=√λ J. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real MeasureTheory Set
open scoped Interval
variable {q:ℝ}

theorem theta_left(Q:0 < q)(H:q < 1)(x:ℝ):theta Q H (sigma q x)=x:=by
  change (chart Q H).symm ((chart Q H) x)=x
  exact (chart Q H).symm_apply_apply x

theorem physical_measure(Q:0 < q)(H:q < 1)(F:ℝ→ℝ)(CF:Continuous F):
    (∫ s in 0..2*π,F s)=∫ x in 0..2*π,F (sigma q x)*jac q x:=by
  have A:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=2*π) (g:=F)
    (fun x _=>sigma_deriv Q H x) (jac_cont Q H).continuousOn CF
  have Z:sigma q 0=0:=by simp [sigma]
  have P:sigma q (2*π)=2*π:=by simpa [Z] using actual_chart_period Q H 0
  rw [Z,P] at A
  simpa [Function.comp_def] using A.symm

theorem physC_cont(Q:0 < q)(H:q < 1):Continuous (physC Q H):=
  (c_cont q).comp (chart Q H).symm.continuous
theorem physR_cont(Q:0 < q)(H:q < 1):Continuous (physR Q H):=by
  exact (by unfold r;fun_prop : Continuous (r q)).comp (chart Q H).symm.continuous

theorem c_integral(Q:0 < q)(H:q < 1):(∫ s in 0..2*π,physC Q H s^2)=4*E q/w q:=by
  rw [physical_measure Q H (fun s=>physC Q H s^2) ((physC_cont Q H).pow 2)]
  have C:(fun x=>physC Q H (sigma q x)^2*jac q x)=fun x=>c q x/w q:=by
    funext x
    unfold physC
    rw [theta_left]
    unfold jac
    field_simp [(w_pos Q H).ne',(c_pos Q H x).ne']
  rw [C,intervalIntegral.integral_div,GKP.fourfold (c q) (c_cont q) (c_shift q) (c_reflect q)]
  rfl

theorem r_integral(Q:0 < q)(H:q < 1):(∫ s in 0..2*π,physR Q H s^2)=2*π-4*E q/w q:=by
  have Cc:Continuous (fun s=>physC Q H s^2):=(physC_cont Q H).pow 2
  have Cr:Continuous (fun s=>physR Q H s^2):=(physR_cont Q H).pow 2
  have A: (∫ s in 0..2*π,physC Q H s^2)+(∫ s in 0..2*π,physR Q H s^2)=2*π:=by
    rw [←intervalIntegral.integral_add (Cc.intervalIntegrable 0 (2*π))
       (Cr.intervalIntegrable 0 (2*π))]
    have C:(fun s=>physC Q H s^2+physR Q H s^2)=fun _=> (1:ℝ):=by
      funext s;unfold physC physR;rw [c_sq Q H];ring
    rw [C,intervalIntegral.integral_const]
    simp
  rw [c_integral Q H] at A
  linarith

def J1(Q:0 < q)(H:q < 1)(ω:ℝ):ℝ:=ω/(2*π)*(∫ s in 0..2*π,physC Q H s^2)
def J2(Q:0 < q)(H:q < 1)(ω:ℝ):ℝ:=omega2 q ω/(2*π)*(∫ s in 0..2*π,physR Q H s^2)
def fillC(q:ℝ):ℝ:=E q/K q
def fillR(q:ℝ):ℝ:=1-fillC q

theorem J1_density(Q:0 < q)(H:q < 1)(ω t s:ℝ):
    X Q H ω t s 0*Vt Q H ω t s 1-X Q H ω t s 1*Vt Q H ω t s 0=ω*physC Q H s^2:=by
  simp [X,Vt,f,amp,frequency,CircularString.wave]
  linear_combination ω*physC Q H s^2*(sin_sq_add_cos_sq (ω*t))

theorem J2_density(Q:0 < q)(H:q < 1)(ω t s:ℝ):
    X Q H ω t s 2*Vt Q H ω t s 3-X Q H ω t s 3*Vt Q H ω t s 2=omega2 q ω*physR Q H s^2:=by
  simp [X,Vt,f,amp,frequency,CircularString.wave]
  linear_combination omega2 q ω*physR Q H s^2*(sin_sq_add_cos_sq (omega2 q ω*t))

theorem true_charges(Q:0 < q)(H:q < 1)(ω:ℝ):
    J1 Q H ω=ω*fillC q ∧ J2 Q H ω=omega2 q ω*fillR q:=by
  constructor
  · rw [J1,c_integral Q H,fillC,w]
    field_simp [Real.pi_ne_zero,(K_pos Q H).ne']
    <;>ring
  · rw [J2,r_integral Q H,fillR,fillC,w]
    field_simp [Real.pi_ne_zero,(K_pos Q H).ne']
    <;>ring

def speed(Q:0 < q)(H:q < 1)(s:ℝ):ℝ:=
  dsC q (theta Q H s)^2+dsR q (theta Q H s)^2
def LL(Q:0 < q)(H:q < 1):ℝ:=(∫ s in 0..2*π,speed Q H s)/(4*π)

theorem speed_formula(Q:0 < q)(H:q < 1)(s:ℝ):
    speed Q H s=w q^2*(q^2-physR Q H s^2):=by
  unfold speed
  rw [actual_radius_speed Q H]
  unfold physR r
  linear_combination (w q)^2*q^2*sin_sq_add_cos_sq (theta Q H s)

theorem measured_LL(Q:0 < q)(H:q < 1):
    LL Q H=w q^2/2*(q^2-fillR q):=by
  have Cr:Continuous (fun s=>physR Q H s^2):=(physR_cont Q H).pow 2
  unfold LL
  simp_rw [speed_formula Q H]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (2*π)) (Cr.intervalIntegrable 0 (2*π)),
      intervalIntegral.integral_const,r_integral Q H]
  simp only [sub_zero,smul_eq_mul]
  unfold fillR fillC w
  field_simp [Real.pi_ne_zero,(K_pos Q H).ne']
  <;>ring

theorem elliptic_LL(Q:0 < q)(H:q < 1):
    LL Q H=2*K q*(E q-(1-q^2)*K q)/π^2:=by
  rw [measured_LL Q H]
  unfold w fillR fillC
  field_simp [Real.pi_ne_zero,(K_pos Q H).ne']
  <;>ring

#print axioms physical_measure
#print axioms true_charges
#print axioms elliptic_LL
end AdS5CFT4.Perturbative.SU2Folded
