import AdS5CFT4.Gauge.CylinderSphaleronAction
/-! Actual Euclidean thermal sphaleron Hessian in the one-coordinate
spatially homogeneous SU(2) sector. A zero of a nonzero Matsubara
eigenvalue is only a local bifurcation diagnostic, not a theorem of
the dominant periodic tunnelling solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Real MeasureTheory
open scoped Interval
def quadratic(R h d:ℝ):ℝ:=d^2-2/R^2*h^2
theorem exact_perturbation(R g h d ε:ℝ)(hr:R≠0)(hg:g≠0):
    energy R g (1/2+ε*h) (ε*d)=
      3*π^2/(g^2*R)+inertia R g*ε^2*quadratic R h d+
      48*π^2/(g^2*R)*ε^4*h^4:=by
  rw [(actual_action R g _ _ hr hg).2]
  unfold inertia potential quadratic
  field_simp [hr,hg] <;>ring
def matsubara(β:ℝ)(n:ℕ):ℝ:=2*π*n/β
def mode(β:ℝ)(n:ℕ)(a b t:ℝ):ℝ:=a*cos (matsubara β n*t)+b*sin (matsubara β n*t)
def modeD(β:ℝ)(n:ℕ)(a b t:ℝ):ℝ:=matsubara β n*(-a*sin (matsubara β n*t)+b*cos (matsubara β n*t))
theorem mode_jet(β:ℝ)(n:ℕ)(a b t:ℝ):HasDerivAt (mode β n a b) (modeD β n a b t) t:=by
  have Z:HasDerivAt (fun t:ℝ=>matsubara β n*t) (matsubara β n) t:=by simpa using (hasDerivAt_id' t).const_mul (matsubara β n)
  apply (((Z.cos.const_mul a).add (Z.sin.const_mul b))).congr_deriv
  unfold modeD
  ring
theorem mode_period {β:ℝ}(hp:0<β)(n:ℕ)(a b:ℝ):
    mode β n a b β=mode β n a b 0∧modeD β n a b β=modeD β n a b 0:=by
  have E:matsubara β n*β=2*π*n:=by unfold matsubara;field_simp [hp.ne']
  have S:sin (2*π*n)=0:=by rw [mul_comm]; simpa using Real.sin_add_nat_mul_two_pi 0 n
  have C:cos (2*π*n)=1:=by rw [mul_comm];exact Real.cos_nat_mul_two_pi n
  simp [mode,modeD,E,S,C]
theorem second_mode_jet(β:ℝ)(n:ℕ)(a b t:ℝ):
    HasDerivAt (modeD β n a b) (-(matsubara β n)^2*mode β n a b t) t:=by
  have Z:HasDerivAt (fun t:ℝ=>matsubara β n*t) (matsubara β n) t:=by simpa using (hasDerivAt_id' t).const_mul (matsubara β n)
  apply ((((Z.sin.const_mul (-a)).add (Z.cos.const_mul b)).const_mul (matsubara β n))).congr_deriv
  unfold mode
  ring
theorem actual_mode_quadratic {β:ℝ}(hp:0<β)(R:ℝ)(n:ℕ)(a b:ℝ):
    (∫t in 0..β,quadratic R (mode β n a b t) (modeD β n a b t))=
      ((matsubara β n)^2-2/R^2)*(∫t in 0..β,(mode β n a b t)^2):=by
  have A:Continuous (mode β n a b):=continuous_iff_continuousAt.2 (fun t=>(mode_jet β n a b t).continuousAt)
  have D:Continuous (modeD β n a b):=continuous_iff_continuousAt.2 (fun t=>(second_mode_jet β n a b t).continuousAt)
  have A2:Continuous (fun t=>(mode β n a b t)^2):=A.pow 2
  have D2:Continuous (fun t=>(modeD β n a b t)^2):=D.pow 2
  have H:∀t:ℝ,HasDerivAt (fun s=>mode β n a b s*modeD β n a b s)
      ((modeD β n a b t)^2-(matsubara β n)^2*(mode β n a b t)^2) t:=by
    intro t
    apply ((mode_jet β n a b t).mul (second_mode_jet β n a b t)).congr_deriv
    ring
  have I:(∫t in 0..β,((modeD β n a b t)^2-(matsubara β n)^2*(mode β n a b t)^2))=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t)
      ((D2.sub (A2.const_mul ((matsubara β n)^2))).intervalIntegrable 0 β)]
    obtain ⟨P,Q⟩:=mode_period hp n a b
    rw [P,Q,sub_self]
  rw [intervalIntegral.integral_sub (D2.intervalIntegrable 0 β)
      ((A2.const_mul ((matsubara β n)^2)).intervalIntegrable 0 β),intervalIntegral.integral_const_mul] at I
  unfold quadratic
  rw [intervalIntegral.integral_sub (D2.intervalIntegrable 0 β)
    ((A2.const_mul (2/R^2)).intervalIntegrable 0 β),intervalIntegral.integral_const_mul]
  linarith
theorem first_threshold {R β:ℝ}(hr:0<R)(hb:0<β):
    (matsubara β 1)^2-2/R^2=0↔β=sqrt 2*π*R:=by
  have P:0<sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have Q:(sqrt (2:ℝ))^2=2:=Real.sq_sqrt (by norm_num)
  have H:matsubara β 1=2*π/β:=by unfold matsubara;norm_num
  rw [H]
  constructor
  · intro E
    have W:β^2=2*π^2*R^2:=by
      field_simp [hr.ne',hb.ne'] at E
      linarith
    have V:β^2=(sqrt 2*π*R)^2:=by rw [W];ring_nf;rw [Q] <;>ring
    exact (sq_eq_sq₀ hb.le (by positivity)).1 V
  · intro E
    rw [E]
    field_simp [hr.ne',pi_ne_zero,P.ne']
    nlinarith [Q]
#print axioms exact_perturbation
#print axioms actual_mode_quadratic
#print axioms first_threshold
end AdS5CFT4.Gauge.CylinderSphaleron
