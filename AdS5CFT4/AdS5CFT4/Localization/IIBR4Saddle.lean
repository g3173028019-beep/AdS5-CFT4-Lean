import AdS5CFT4.Localization.IIBR4Heat
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! # Gaussian saddle of the true K₁ integral
The global chart r=√v−1/√v sends v+v⁻¹ to r²+2 *exactly*.
The large axiodilaton limit is dominated on the full real line, not
inferred from evaluating the integrand at the classical stationary point. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Saddle
open IIBR4Heat

def rad (r : ℝ) := sqrt (r^2+4)
def a (r : ℝ) := (r+rad r)/2
def p (r : ℝ) := (a r)^2
def diff (r : ℝ) := r+(r^2+2)/rad r
def edge (z t : ℝ) := exp (-t^2)*diff (sqrt (2/z)*t)

theorem rpos (r : ℝ) : 0<rad r := by unfold rad;positivity
theorem rsq (r : ℝ) : (rad r)^2=r^2+4 := sq_sqrt (by positivity)
theorem rlarge (r : ℝ) : |r|<rad r := by have := rsq r;have := rpos r;have := sq_abs r;nlinarith only [‹(rad r)^2=r^2+4›,‹0<rad r›,sq_abs r,abs_nonneg r]
theorem apos (r : ℝ) : 0<a r := by unfold a;linarith [rlarge r,neg_le_abs r]
theorem ainv (r : ℝ) : 1/a r=(rad r-r)/2 := by have h := apos r;field_simp [h.ne'];unfold a;linear_combination -(rsq r)/2

theorem inv_p (r : ℝ) : sqrt (p r)-1/sqrt (p r)=r := by rw [p,sqrt_sq (apos r).le,ainv];unfold a;ring
theorem imageP : p '' univ=Ioi 0 := by
  ext v;constructor
  · rintro ⟨t,_,rfl⟩;exact sq_pos_of_pos (apos t)
  · intro hv;have h := hv.out;let s := sqrt v;have sp : 0<s := sqrt_pos.2 h
    have R : rad (s-1/s)=s+1/s := by
      unfold rad;rw [←sqrt_sq (show 0≤s+1/s by positivity)];congr 1;field_simp [sp.ne'];ring
    refine ⟨s-1/s,mem_univ _,?_⟩;unfold p a;rw [R,show (s-1/s+(s+1/s))/2=s by ring];exact sq_sqrt h.le

theorem dp (r : ℝ) : HasDerivAt p (diff r) r := by
  have B : HasDerivAt (fun t : ℝ ↦t^2+4) (2*r) r := by convert (((hasDerivAt_id' r).pow 2).add_const 4) using 1;simp
  have R : HasDerivAt rad ((1/(2*rad r))*(2*r)) r := (Real.hasDerivAt_sqrt (by positivity : r^2+4≠0)).comp r B
  apply ((((hasDerivAt_id' r).fun_add R).div_const 2).pow 2).congr_deriv
  unfold diff;simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one];field_simp [(rpos r).ne'];nlinarith only [rsq r]

theorem diff_pos (r : ℝ) : 0<diff r := by
  have P := rpos r;have Q := apos r
  have E : diff r=2*(a r)^2/rad r := by unfold diff a;field_simp [P.ne'];linear_combination -(rsq r)
  rw [E];positivity

theorem p_cost (r : ℝ) : p r+1/p r=r^2+2 := by
  have E := congrArg (fun t : ℝ ↦t^2) (inv_p r)
  simp only [p,sqrt_sq (apos r).le] at E ⊢;field_simp [(apos r).ne'] at E ⊢;linear_combination E

theorem normalized {z : ℝ} (hz : 0<z) : exp z*sqrt (2*z)*K₁ z=∫t : ℝ,edge z t := by
  have J := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ ↦(dp t).hasDerivWithinAt) (show InjOn p univ from (fun x _ t _ eq ↦(inv_p x).symm.trans ((congrArg (fun z : ℝ ↦sqrt z-1/sqrt z) eq).trans (inv_p t)))) (fun v : ℝ ↦exp (-(z/2)*(v+1/v)))
  rw [imageP,setIntegral_univ] at J
  simp only [abs_of_pos (diff_pos _),p_cost,smul_eq_mul] at J
  let F (r : ℝ) := exp (-(z/2)*r^2)*diff r
  have C (r : ℝ) : diff r*exp (-(z/2)*(r^2+2))=exp (-z)*F r := by unfold F;rw [show -(z/2)*(r^2+2)= -z+ (-(z/2)*r^2) by ring,exp_add];ring
  simp_rw [C] at J;rw [integral_const_mul] at J
  let s := sqrt (2/z)
  have S : s^2=2/z := sq_sqrt (by positivity)
  have sp : 0<s := sqrt_pos.2 (by positivity)
  have X := Measure.integral_comp_mul_left F s
  have EQ (t : ℝ) : F (s*t)=edge z t := by unfold F edge;rw [mul_pow,S,show -(z/2)*(2/z*t^2)= -t^2 by field_simp [hz.ne'] <;>ring]
  simp_rw [EQ] at X;rw [abs_of_pos (inv_pos.mpr sp),smul_eq_mul] at X
  rw [K₁,J,X,Real.exp_neg];field_simp [(exp_pos _).ne',sp.ne']
  have Q : sqrt (2*z)*s=2 := by unfold s;rw [←sqrt_mul (by positivity),show 2*z*(2/z)=4 by field_simp <;>norm_num];norm_num
  linear_combination (∫ r,F r)*Q

theorem diff_bound (r : ℝ) : diff r≤2*|r|+2 := by
  have P := rpos r
  have R : rad r≤|r|+2 := by have := rsq r;nlinarith only [rsq r,sq_abs r,abs_nonneg r,P]
  have V : (r^2+2)/rad r≤rad r := (div_le_iff₀ P).2 (by nlinarith only [rsq r]);unfold diff;linarith [le_abs_self r]

@[fun_prop] theorem cdiff : Continuous diff := by
  exact continuous_id.add (((continuous_id.pow 2).add continuous_const).div (by fun_prop) (fun r ↦ (rpos r).ne'))

theorem limit : Tendsto (fun z : ℝ ↦ exp z*sqrt (2*z)*K₁ z) atTop (𝓝 (sqrt π)) := by
  have Ig : Integrable (fun t : ℝ ↦exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have IW : Integrable (fun t : ℝ ↦exp (-t^2)*(2*|t|+2)) := by
    have J := ((integrable_mul_exp_neg_mul_sq (b:=1) zero_lt_one).norm.const_mul 2).add (Ig.const_mul 2)
    apply J.congr;filter_upwards with t;simp [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _ )];ring
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=(atTop:Filter ℝ)) (F:=edge)
    (f:=fun t : ℝ ↦exp (-t^2)) (fun t : ℝ ↦exp (-t^2)*(2*|t|+2)) (Eventually.of_forall (fun z ↦by unfold edge;fun_prop)) ?_ IW ?_
  · have V : (∫ t : ℝ,exp (-t^2))=sqrt π := by simpa using integral_gaussian 1
    rw [V] at H;exact H.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun z hz ↦(normalized hz).symm))
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz;filter_upwards with t
    have zp : 0<z := by linarith
    have s : sqrt (2/z)≤1 := by rw [Real.sqrt_le_one];exact (div_le_one zp).2 hz
    unfold edge;rw [norm_eq_abs,abs_of_pos (mul_pos (exp_pos _) (diff_pos _))];gcongr
    have B := diff_bound (sqrt (2/z)*t);rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at B
    linarith only [B,mul_le_mul_of_nonneg_right s (abs_nonneg t)]
  · apply Eventually.of_forall;intro t
    have H : Tendsto (fun z : ℝ ↦sqrt (2/z)*t) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun z : ℝ ↦2/z) atTop (𝓝 0)).sqrt.mul_const t)
    have E := ((cdiff.continuousAt.tendsto.comp H).const_mul (exp (-t^2)))
    have Z : diff 0=1 := by norm_num [diff,rad]
    simpa only [edge,Function.comp_apply,Z,mul_one] using E
#print axioms limit
end AdS5CFT4.Localization.IIBR4Saddle
