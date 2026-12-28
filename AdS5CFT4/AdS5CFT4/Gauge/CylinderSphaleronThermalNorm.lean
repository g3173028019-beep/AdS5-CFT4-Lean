import AdS5CFT4.Gauge.CylinderSphaleronThermal
/-! Actual normalized selected thermal Fourier Hessian: no
assumed harmonic norm, and first nonstatic sign changes at the
physical dimensionless circumference. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Real MeasureTheory
open scoped Interval
theorem actual_mode_norm {β:ℝ}(hp:0<β){n:ℕ}(hn:0<n)(a b:ℝ):
    (∫t in 0..β,(mode β n a b t)^2)=β*(a^2+b^2)/2:=by
  have C:Continuous (fun t=>(mode β n a b t)^2):=
    (continuous_iff_continuousAt.2 (fun t=>(mode_jet β n a b t).continuousAt)).pow 2
  have D:Continuous (fun t=>(modeD β n a b t)^2):=
    (continuous_iff_continuousAt.2 (fun t=>(second_mode_jet β n a b t).continuousAt)).pow 2
  have P:=actual_mode_quadratic hp 1 n a b
  unfold quadratic at P
  rw [intervalIntegral.integral_sub (D.intervalIntegrable 0 β) ((C.const_mul (2/(1:ℝ)^2)).intervalIntegrable 0 β),
      intervalIntegral.integral_const_mul] at P
  have E:(∫t in 0..β,(modeD β n a b t)^2)=(matsubara β n)^2*∫t in 0..β,(mode β n a b t)^2:=by
    norm_num at P
    linarith
  have H(t:ℝ):(matsubara β n)^2*(mode β n a b t)^2+(modeD β n a b t)^2=
      (matsubara β n)^2*(a^2+b^2):=by
    unfold mode modeD
    ring_nf
    linear_combination ((a^2+b^2)*(matsubara β n)^2)*(Real.sin_sq_add_cos_sq (matsubara β n*t))
  have I:(∫t in 0..β,(matsubara β n)^2*(mode β n a b t)^2+(modeD β n a b t)^2)=
      β*((matsubara β n)^2*(a^2+b^2)):=by
    simp_rw [H]
    simp [intervalIntegral.integral_const] <;>ring
  rw [intervalIntegral.integral_add ((C.const_mul ((matsubara β n)^2)).intervalIntegrable 0 β) (D.intervalIntegrable 0 β),
      intervalIntegral.integral_const_mul,E] at I
  have W : 0 < matsubara β n:=by unfold matsubara;positivity
  apply (mul_left_cancel₀ (sq_pos_of_pos W).ne')
  linear_combination I/2
theorem first_sign {R β:ℝ}(hr:0<R)(hb:0<β):
    (0<(matsubara β 1)^2-2/R^2↔β<sqrt 2*π*R)∧
    ((matsubara β 1)^2-2/R^2<0↔sqrt 2*π*R<β):=by
  have H:matsubara β 1=2*π/β:=by unfold matsubara;norm_num
  have C:sqrt 2*π*R>0:=by positivity
  have S:(sqrt 2*π*R)^2=2*π^2*R^2:=by rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))] <;>ring
  have E:(matsubara β 1)^2-2/R^2=2*((sqrt 2*π*R)^2-β^2)/(β^2*R^2):=by
    rw [H,S]
    field_simp [hr.ne',hb.ne'] <;>ring
  rw [E]
  have p:0<β^2*R^2:=by positivity
  constructor
  · rw [div_pos_iff_of_pos_right p,mul_pos_iff_of_pos_left (by norm_num:0<(2:ℝ)),sub_pos]
    exact sq_lt_sq₀ hb.le C.le
  · rw [div_lt_iff₀ p,zero_mul]
    constructor
    · intro h
      apply (sq_lt_sq₀ C.le hb.le).1
      linarith
    · intro h
      have V: (sqrt 2*π*R)^2<β^2:=(sq_lt_sq₀ C.le hb.le).2 h
      linarith
#print axioms actual_mode_norm
#print axioms first_sign
end AdS5CFT4.Gauge.CylinderSphaleron
