import AdS5CFT4.Perturbative.BFKLAzimuth
import AdS5CFT4.Perturbative.WheelRadialPeriod

/-! # Noncompact radial transfer at all transverse sizes

Log-radius u=log r treats small and large daughter dipoles together.
Control the collinear threshold at u=0 by a Lipschitz difference, and the
tails by a genuine integrable exponential majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Set Filter MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false

def base (u:ℝ):=2*π/(1+exp |u|)
def transfer (u:ℝ):=2*π*exp (-|u|)/(1-(exp (-|u|))^2)
def major (u:ℝ):=π*(1+2*|u|)*exp (-|u|)

theorem log_base (u:ℝ):exp u*radialC (exp u)=base u:=by
  unfold radialC base;split_ifs with H
  · have N:u<0:=exp_lt_one_iff.mp H
    rw [abs_of_neg N,exp_neg];field_simp [(exp_pos _).ne',show 1+exp u≠0 by positivity];ring
  · have N:0≤u:=le_of_not_gt (fun z=>H (exp_lt_one_iff.mpr z))
    rw [abs_of_nonneg N];field_simp [(exp_pos _).ne',show 1+exp u≠0 by positivity]

theorem log_transfer (u:ℝ):exp u*radialA (exp u)=transfer u:=by
  unfold radialA transfer
  rcases lt_trichotomy u 0 with N|rfl|N
  · have E:=exp_lt_one_iff.mpr N
    rw [abs_of_neg N,neg_neg,abs_of_pos (show 0<1-(exp u)^2 by nlinarith [mul_lt_mul_of_pos_left E (exp_pos u)])];ring
  · norm_num
  · have E:=one_lt_exp_iff.mpr N
    have Q:1-(exp u)^2<0:=by nlinarith [mul_lt_mul_of_pos_left E (exp_pos u)]
    have U:0<1-(exp u)⁻¹^2:=by rw [←exp_neg];have P:=exp_lt_one_iff.mpr (neg_lt_zero.mpr N);nlinarith [mul_lt_mul_of_pos_left P (exp_pos (-u))]
    rw [abs_of_nonneg N.le,exp_neg,abs_of_neg Q,←mul_div_assoc,div_eq_div_iff (neg_ne_zero.mpr Q.ne) U.ne'];field_simp [(exp_pos u).ne'];ring

theorem transfer_nonneg (u:ℝ):0≤transfer u:=by
  have E:=exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
  unfold transfer;apply div_nonneg (by positivity);nlinarith [mul_le_mul_of_nonneg_left E (exp_pos (-|u|)).le]
theorem collinear_major (u:ℝ): |u| *transfer u≤major u:=by
  let v:=|u|
  by_cases Z:v=0
  · simp [transfer,major,show |u|=0 from Z,pi_nonneg]
  have V:0<v:=lt_of_le_of_ne (abs_nonneg _) (Ne.symm Z)
  have E:=exp_lt_one_iff.mpr (neg_lt_zero.mpr V)
  have Q:0<1-(exp (-v))^2:=by nlinarith [mul_lt_mul_of_pos_left E (exp_pos (-v))]
  have P:(1+2*v)*(exp (-v))^2≤1:=by
    rw [←exp_natCast_mul];norm_num only [Nat.cast_ofNat];rw [show 2*(-v)= -(2*v) by ring,exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp (2*v)]
  change v*(2*π*exp (-v)/(1-exp (-v)^2))≤π*(1+2*v)*exp (-v)
  rw [←mul_div_assoc,div_le_iff₀ Q]
  have T:=mul_le_mul_of_nonneg_left P (mul_nonneg pi_pos.le (exp_pos (-v)).le)
  nlinarith only [T]
theorem base_L1 : Integrable base:=by
  have mb:Measurable base:=by unfold base;fun_prop
  apply ((Wheel.green_integrable (k:=1) (by norm_num)).const_mul (2*π)).mono' mb.aestronglyMeasurable
  apply Eventually.of_forall;intro u
  change ‖2*π/(1+exp |u|)‖≤2*π*exp (-1*|u|)
  rw [Real.norm_of_nonneg (by positivity),neg_one_mul,exp_neg,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (exp_pos _) (by linarith)

theorem major_L1 : Integrable major:=by
  have W:∀n:ℕ,Integrable (fun x:ℝ=>Wheel.tailMoment 1 n |x|):=by
    intro n;apply Integrable.of_integral_ne_zero;rw [integral_comp_abs,(Wheel.tail_value (r:=1) (by norm_num) n).2];positivity
  have H:=((W 0).add ((W 1).const_mul 2)).const_mul π
  apply H.congr;filter_upwards with x;unfold major Wheel.tailMoment;simp only [Pi.add_apply];ring

theorem base_mass : (∫u:ℝ,base u)=4*π*log 2:=by
  let P:ℝ→ℝ:=fun u=> -log (1+exp (-u))
  have J (u:ℝ):HasDerivAt P (1/(1+exp u)) u:=by
    apply ((((hasDerivAt_id u).neg.exp.const_add 1).log (by dsimp;positivity)).neg).congr_deriv
    change -(exp (-u)* -1/(1+exp (-u)))=1/(1+exp u);rw [exp_neg];field_simp [(exp_pos _).ne'];ring
  have T:Tendsto P atTop (𝓝 0):=by
    have K: Tendsto (fun u:ℝ=>1+exp (-u)) atTop (𝓝 (1+0)):=tendsto_exp_neg_atTop_nhds_zero.const_add 1
    have F:=K.log (by norm_num);simpa only [P,add_zero,log_one,neg_zero] using F.neg
  have M:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun u _=>J u) (fun u _=>by positivity) T
  change (∫u:ℝ,(fun v=>2*π/(1+exp v)) |u|)=_
  rw [integral_comp_abs (f:=fun v:ℝ=>2*π/(1+exp v)),show (fun u:ℝ=>2*π/(1+exp u))=(fun u=>2*π*(1/(1+exp u))) from funext (fun _=>by ring),integral_const_mul,M]
  simp [P];ring

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.base_mass
#print axioms AdS5CFT4.Perturbative.Regge.collinear_major
