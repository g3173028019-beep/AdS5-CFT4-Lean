import AdS5CFT4.Moduli.D3NullGreatCircle
import AdS5CFT4.Moduli.D3NullGeodesicBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Explicit actual affine null geodesic reaching its strictly positive
Poincaré turning depth, for an arbitrary positive S5 angular momentum
and any timelike parallel direction. Parametrize by z0, ν and a parallel
direction (T,P) of Minkowski norm −z0²; this avoids assuming a root of the
radial constraint. The physical charges are recovered from the original
geodesic momenta. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter
open scoped Topology

structure TurnParams where
  L:ℝ
  z₀:ℝ
  ν:ℝ
  T:ℝ
  P:D3Parallel
  circle:OrthoPair
  Lp:0<L
  zp:0<z₀
  np:0<ν
  Tp:0<T
  mass:T^2=‖P‖^2+z₀^2

namespace TurnParams
def domain(A:TurnParams):Set ℝ:=Ioo (-(π/2)/A.ν) ((π/2)/A.ν)
def angle(A:TurnParams)(s:ℝ):ℝ:=A.ν*s
def r(A:TurnParams)(s:ℝ):ℝ:=A.z₀/cos (A.angle s)
def t(A:TurnParams)(s:ℝ):ℝ:=A.T*tan (A.angle s)
def x(A:TurnParams)(s:ℝ):D3Parallel:=tan (A.angle s) • A.P
def speed(A:TurnParams)(s:ℝ):ℝ:=A.ν/cos (A.angle s)^2
def dt(A:TurnParams)(s:ℝ):ℝ:=A.T*A.speed s
def dx(A:TurnParams)(s:ℝ):D3Parallel:=A.speed s • A.P
def dr(A:TurnParams)(s:ℝ):ℝ:=A.z₀*sin (A.angle s)*A.speed s

theorem angle_window(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    A.angle s∈Ioo (-(π/2)) (π/2):=by
  constructor
  · exact (by simpa [angle,mul_comm] using (div_lt_iff₀ A.np).mp hs.1)
  · exact (by simpa [angle,mul_comm] using (lt_div_iff₀ A.np).mp hs.2)
theorem cosine_positive(A:TurnParams){s:ℝ}(hs:s∈A.domain):0<cos (A.angle s):=
  cos_pos_of_mem_Ioo (A.angle_window hs)
theorem r_positive(A:TurnParams){s:ℝ}(hs:s∈A.domain):0<A.r s:=div_pos A.zp (A.cosine_positive hs)
theorem speed_positive(A:TurnParams){s:ℝ}(hs:s∈A.domain):0<A.speed s:=div_pos A.np (pow_pos (A.cosine_positive hs) 2)
theorem zero_domain(A:TurnParams):(0:ℝ)∈A.domain:=by
  constructor
  · exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) A.np
  · exact div_pos (by positivity) A.np
theorem angle_jet(A:TurnParams)(s:ℝ):HasDerivAt A.angle A.ν s:=by
  change HasDerivAt (fun q:ℝ=>A.ν*q) A.ν s
  convert (hasDerivAt_id s).const_mul A.ν using 1 <;> simp [id_eq]
theorem tan_jet(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    HasDerivAt (fun y=>tan (A.angle y)) (A.speed s) s:=by
  have P:=(hasDerivAt_tan (A.cosine_positive hs).ne').comp s (A.angle_jet s)
  apply P.congr_deriv
  unfold speed
  ring
theorem t_jet(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    HasDerivAt A.t (A.dt s) s:=(A.tan_jet hs).const_mul _
theorem x_jet(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    HasDerivAt A.x (A.dx s) s:=(A.tan_jet hs).smul_const A.P
theorem r_jet(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    HasDerivAt A.r (A.dr s) s:=by
  have C:=(hasDerivAt_cos (A.angle s)).comp s (A.angle_jet s)
  have P:=(hasDerivAt_const s A.z₀).div C (A.cosine_positive hs).ne'
  apply P.congr_deriv
  unfold dr speed
  simp only [Function.comp_def]
  ring

theorem cyclic_values(A:TurnParams){s:ℝ}(hs:s∈A.domain)(μ:Fin 4):
    cyclicMomentum A.L (A.r s) (fourVelocity (A.dt s) (A.dx s)) μ=
      A.L^2*A.ν/A.z₀^2*sign μ*fourVelocity A.T A.P μ:=by
  have cp:=A.cosine_positive hs
  refine Fin.cases ?_ (fun i=>?_) μ
  · simp [cyclicMomentum,fourVelocity,sign,dt,speed,r]
    field_simp [cp.ne',A.zp.ne'] <;>ring
  · simp [cyclicMomentum,fourVelocity,sign,dx,speed,r,PiLp.smul_apply,smul_eq_mul]
    field_simp [cp.ne',A.zp.ne'] <;>ring

theorem radial_value(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    radialMomentum A.L (A.r s) (A.dr s)=A.L^2*A.ν/A.z₀*sin (A.angle s):=by
  unfold radialMomentum r dr speed
  field_simp [(A.cosine_positive hs).ne',A.zp.ne'] <;>ring

theorem actual_ads_kinetic (A:TurnParams){s:ℝ}(hs:s∈A.domain):
    minkowski4 (fourVelocity (A.dt s) (A.dx s)) (fourVelocity (A.dt s) (A.dx s))+(A.dr s)^2=
      -(A.r s)^2*A.ν^2:=by
  rw [minkowski_velocity,dx,norm_smul,Real.norm_eq_abs,abs_of_pos (A.speed_positive hs)]
  have C:sin (A.angle s)^2=1-cos (A.angle s)^2:=by linarith [sin_sq_add_cos_sq (A.angle s)]
  calc
    _=(A.speed s)^2*(‖A.P‖^2-A.T^2+A.z₀^2*sin (A.angle s)^2):=by unfold dt dr;ring
    _=(A.speed s)^2*(-A.z₀^2*cos (A.angle s)^2):=by rw [A.mass,C];ring
    _=_:=by unfold speed r;field_simp [(A.cosine_positive hs).ne'] <;>ring

theorem actual_null(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    productThroatMetric A.L (A.r s) (fourVelocity (A.dt s) (A.dx s))
      (fourVelocity (A.dt s) (A.dx s)) (A.dr s) (A.dr s)
      (circleV A.circle A.ν s) (circleV A.circle A.ν s)=0:=by
  rw [productThroatMetric,←pow_two (A.dr s),A.actual_ads_kinetic hs,
    real_inner_self_eq_norm_sq,circle_speed _ A.np]
  field_simp [(A.r_positive hs).ne'] <;>ring

theorem true_radial_EL(A:TurnParams){s:ℝ}(hs:s∈A.domain):
    HasDerivAt (fun t=>radialMomentum A.L (A.r t) (A.dr t))
      (-(A.L^2/(A.r s)^3)*(minkowski4 (fourVelocity (A.dt s) (A.dx s))
        (fourVelocity (A.dt s) (A.dx s))+(A.dr s)^2)) s:=by
  have S:=(hasDerivAt_sin (A.angle s)).comp s (A.angle_jet s)
  have H:=S.const_mul (A.L^2*A.ν/A.z₀)
  have E:HasDerivAt (fun t=>radialMomentum A.L (A.r t) (A.dr t))
      (A.L^2*A.ν/A.z₀*(cos (A.angle s)*A.ν)) s:=by
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact A.radial_value ht
  apply E.congr_deriv
  rw [A.actual_ads_kinetic hs]
  unfold r
  field_simp [(A.cosine_positive hs).ne',A.zp.ne'] <;>ring

theorem true_cyclic_EL(A:TurnParams){s:ℝ}(hs:s∈A.domain)(μ:Fin 4):
    HasDerivAt (fun t=>cyclicMomentum A.L (A.r t) (fourVelocity (A.dt t) (A.dx t)) μ) 0 s:=by
  apply (hasDerivAt_const s (A.L^2*A.ν/A.z₀^2*sign μ*fourVelocity A.T A.P μ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact A.cyclic_values ht μ

/-- All original affine worldline Euler-Lagrange equations are actually
satisfied on the domain, including the radial equation not needed to
prove the general barrier. -/
def trajectory(A:TurnParams):ProductGeo A.L A.domain where
  time:=A.t
  parallel:=A.x
  radial:=A.r
  sphere:=greatCircle A.circle A.ν
  dt:=A.dt
  dx:=A.dx
  dz:=A.dr
  u:=circleV A.circle A.ν
  au:=circleA A.circle A.ν
  jt:=fun _ hs=>A.t_jet hs
  jx:=fun _ hs=>A.x_jet hs
  jz:=fun _ hs=>A.r_jet hs
  js:=fun s _=>greatCircle_jet A.circle A.ν s
  ju:=fun s _=>greatCircle_second A.circle A.ν s
  positive:=fun _ hs=>A.r_positive hs
  future:=fun _ hs=>mul_nonneg A.Tp.le (A.speed_positive hs).le
  parallelEL:=fun μ _ hs=>A.true_cyclic_EL hs μ
  radialEL:=fun _ hs=>A.true_radial_EL hs
  sphereEL:=fun t _=>circle_EL A.circle A.L A.ν t
  null:=fun _ hs=>A.actual_null hs

theorem attained_turning (A:TurnParams):A.trajectory.radial 0=A.z₀ ∧ A.trajectory.dz 0=0 ∧
    ∀s∈A.domain,A.z₀≤A.trajectory.radial s:=by
  refine ⟨by simp [trajectory,r,angle],by simp [trajectory,dr,angle],?_⟩
  intro s hs
  change A.z₀≤A.r s
  unfold r
  apply (le_div_iff₀ (A.cosine_positive hs)).mpr
  simpa using (mul_le_of_le_one_right A.zp.le (cos_le_one (A.angle s)))

theorem turning_matches_bound(A:TurnParams):
    A.trajectory.J 0/Real.sqrt (A.trajectory.E 0^2-‖A.trajectory.P 0‖^2)=A.z₀:=by
  let D:=A.trajectory
  have hp:0<D.radial 0:=D.positive 0 A.zero_domain
  have Jp:0<D.J 0:=by
    change 0<A.L^2*‖circleV A.circle A.ν 0‖
    rw [circle_speed _ A.np];exact mul_pos (pow_pos A.Lp 2) A.np
  have E:=true_null_constraint A.Lp hp (D.dt 0) (D.dz 0) (D.dx 0) (D.u 0) (D.null 0 A.zero_domain)
  change (D.radial 0)^2*(D.E 0^2-‖D.P 0‖^2)=(D.J 0)^2+A.L^4/(D.radial 0)^2*(D.dz 0)^2 at E
  rw [A.attained_turning.1,A.attained_turning.2.1] at E
  simp only [zero_pow (by decide:2≠0),mul_zero,add_zero] at E
  have Aeq:D.E 0^2-‖D.P 0‖^2=(D.J 0/A.z₀)^2:=by
    apply (mul_left_cancel₀ (pow_ne_zero 2 A.zp.ne'))
    rw [E]
    field_simp [A.zp.ne']
  change D.J 0/Real.sqrt (D.E 0^2-‖D.P 0‖^2)=A.z₀
  rw [Aeq,Real.sqrt_sq (div_nonneg Jp.le A.zp.le),div_div_eq_mul_div,mul_div_cancel_left₀ A.z₀ Jp.ne']

end TurnParams
#print axioms TurnParams.trajectory
#print axioms TurnParams.attained_turning
#print axioms TurnParams.turning_matches_bound
end AdS5CFT4.Moduli.Causal
