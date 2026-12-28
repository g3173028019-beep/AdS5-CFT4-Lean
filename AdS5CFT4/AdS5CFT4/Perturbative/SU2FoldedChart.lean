import AdS5CFT4.Perturbative.GKPGlobalChart

/-! Actual two-spin folded S³ string at the global AdS
center, Frolov–Tseytlin hep-th/0306143. Let q∈(0,1)
be the turning radius sin θ₀. Use a smooth angular
coordinate χ around the entire fold:
r=q sinχ, c=√(1−r²). The positive conformal Jacobian
dσ/dχ=(w c)⁻¹ includes all four arcs, with w=2K(q²)/π.
Prove a genuine global invertible winding-one chart;
no singular radial differentiation at the turning
points and no elliptic formula assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real Set MeasureTheory Filter
open scoped Interval Topology

def r(q x:ℝ):ℝ:=q*sin x
def c(q x:ℝ):ℝ:=sqrt (1-(r q x)^2)
def K(q:ℝ):ℝ:=∫x in 0..π/2,1/c q x
def E(q:ℝ):ℝ:=∫x in 0..π/2,c q x
def w(q:ℝ):ℝ:=2*K q/π
def jac(q x:ℝ):ℝ:=1/(w q*c q x)
def sigma(q x:ℝ):ℝ:=∫u in 0..x,jac q u

theorem c_argument_pos {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):0 < 1-(r q x)^2:=by
  have W:sin x^2≤1:=by nlinarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  have U:q^2<1:=by nlinarith
  unfold r
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left W (sq_nonneg q)]

theorem c_pos {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):0 < c q x:=
  sqrt_pos.mpr (c_argument_pos Q H x)
theorem c_sq {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):c q x^2=1-(r q x)^2:=
  sq_sqrt (c_argument_pos Q H x).le
theorem c_cont(q:ℝ):Continuous (c q):=by unfold c r;fun_prop

theorem K_pos {q:ℝ}(Q:0 < q)(H:q < 1):0 < K q:=by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (continuous_const.div (c_cont q) (fun x=>(c_pos Q H x).ne')).intervalIntegrable _ _
  · exact fun x _=>div_pos zero_lt_one (c_pos Q H x)
  · positivity

theorem w_pos {q:ℝ}(Q:0 < q)(H:q < 1):0 < w q:=by unfold w;have P:=K_pos Q H;positivity
theorem jac_pos {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):0 < jac q x:=by
  unfold jac
  exact div_pos zero_lt_one (mul_pos (w_pos Q H) (c_pos Q H x))
theorem jac_cont {q:ℝ}(Q:0 < q)(H:q < 1):Continuous (jac q):=
  continuous_const.div (continuous_const.mul (c_cont q))
    (fun x=>mul_ne_zero (w_pos Q H).ne' (c_pos Q H x).ne')

theorem c_shift (q x:ℝ):c q (x+π)=c q x:=by simp [c,r,Real.sin_add_pi]
theorem c_reflect (q x:ℝ):c q (π-x)=c q x:=by simp [c,r,Real.sin_pi_sub]
theorem r_shift (q x:ℝ):r q (x+2*π)=r q x:=by simp [r,Real.sin_add_two_pi]
theorem c_shift2(q x:ℝ):c q (x+2*π)=c q x:=by rw [show x+2*π=x+π+π by ring,c_shift,c_shift]

theorem sigma_deriv {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):HasDerivAt (sigma q) (jac q x) x:=
  intervalIntegral.integral_hasDerivAt_right ((jac_cont Q H).intervalIntegrable 0 x)
    (jac_cont Q H).aestronglyMeasurable.stronglyMeasurableAtFilter (jac_cont Q H).continuousAt

theorem sigma_mono {q:ℝ}(Q:0 < q)(H:q < 1):StrictMono (sigma q):=
  strictMono_of_deriv_pos (fun x=>by rw [(sigma_deriv Q H x).deriv];exact jac_pos Q H x)

theorem actual_period_integral {q:ℝ}(Q:0 < q)(H:q < 1):
    (∫x in 0..2*π,jac q x)=2*π:=by
  rw [GKP.fourfold (jac q) (jac_cont Q H) (fun x=>by simp [jac,c_shift])
      (fun x=>by simp [jac,c_reflect])]
  unfold GKP.quarter
  have F:(fun x=>jac q x)=fun x=>(1/c q x)/w q:=by
    funext x
    unfold jac
    ring
  rw [F,intervalIntegral.integral_div]
  change 4*(K q/w q)=2*π
  unfold w
  field_simp [Real.pi_ne_zero,(K_pos Q H).ne']
  <;>ring

theorem actual_chart_period {q:ℝ}(Q:0 < q)(H:q < 1)(x:ℝ):
    sigma q (x+2*π)=sigma q x+2*π:=by
  have P:Function.Periodic (jac q) (2*π):=fun x=>by simp [jac,c_shift2]
  have E:=P.intervalIntegral_add_eq_add 0 x (fun a b=>(jac_cont Q H).intervalIntegrable a b)
  simpa [sigma,zero_add,actual_period_integral Q H] using E

theorem sigma_onto {q:ℝ}(Q:0 < q)(H:q < 1):Function.Surjective (sigma q):=by
  have p:Function.Periodic (fun θ=>sigma q θ-θ) (2*π):=fun θ=>by
    dsimp only;rw [actual_chart_period Q H];ring
  have m(i:ℤ):sigma q ((i:ℝ)*(2*π))=(i:ℝ)*(2*π):=by
    have e:=(p.zsmul i) 0
    simpa [sigma,sub_eq_zero,zsmul_eq_mul] using e
  have C:Continuous (sigma q):=continuous_iff_continuousAt.mpr
    (fun x=>(sigma_deriv Q H x).continuousAt)
  intro s
  obtain ⟨n,h⟩:=exists_nat_gt |s|
  let A:ℝ:=(n:ℝ)*(2*π)
  have B:|s|≤A:=by
    dsimp [A]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤2*π-1 by linarith [Real.pi_gt_three]),h.le]
  have L:=m (-(n:ℤ))
  have R:=m (n:ℤ)
  change sigma q A=A at R
  have l:sigma q (-A)= -A:=by simpa [A] using L
  have left: -A≤A:=by linarith [abs_nonneg s]
  have t:s∈Icc (sigma q (-A)) (sigma q A):=by rw [l,R];exact abs_le.mp B
  obtain ⟨θ,_,e⟩:=(intermediate_value_Icc left C.continuousOn) t
  exact ⟨θ,e⟩

def chart {q:ℝ}(Q:0 < q)(H:q < 1):ℝ≃oℝ:=
  (sigma_mono Q H).orderIsoOfSurjective (sigma q) (sigma_onto Q H)
def theta {q:ℝ}(Q:0 < q)(H:q < 1)(s:ℝ):ℝ:=(chart Q H).symm s

theorem theta_inverse {q:ℝ}(Q:0 < q)(H:q < 1)(s:ℝ):
    sigma q (theta Q H s)=s:=
  (sigma_mono Q H).orderIsoOfSurjective_self_symm_apply (sigma q) (sigma_onto Q H) s

theorem theta_period {q:ℝ}(Q:0 < q)(H:q < 1)(s:ℝ):
    theta Q H (s+2*π)=theta Q H s+2*π:=by
  apply (sigma_mono Q H).injective
  rw [theta_inverse,actual_chart_period Q H,theta_inverse]
theorem theta_deriv {q:ℝ}(Q:0 < q)(H:q < 1)(s:ℝ):
    HasDerivAt (theta Q H) (w q*c q (theta Q H s)) s:=by
  have E:HasDerivAt (theta Q H) (jac q (theta Q H s))⁻¹ s:=
    HasDerivAt.of_local_left_inverse (f:=sigma q) (g:=theta Q H)
      (chart Q H).symm.continuous.continuousAt (sigma_deriv Q H _)
      (jac_pos Q H _).ne' (Eventually.of_forall (theta_inverse Q H))
  simpa [jac] using E

#print axioms actual_chart_period
#print axioms theta_deriv
end AdS5CFT4.Perturbative.SU2Folded
