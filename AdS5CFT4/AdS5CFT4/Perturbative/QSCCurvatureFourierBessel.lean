import AdS5CFT4.Perturbative.QSCCurvatureBesselScale
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual normalized odd Bessel Laurent tail on the physical
unit circle. The power series is locally uniformly absolutely
convergent in c and the angular variable, including c=0.
The genuine Fourier moments are measured by full-circle
integration and an absolutely justified sum/integral exchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Real Complex MeasureTheory Set Filter
open scoped Topology Interval

def mode(k:ℤ)(θ:ℝ):ℂ:=Complex.exp ((k:ℂ)*(θ:ℂ)*Complex.I)
def circle(θ:ℝ):ℂ:=mode 1 θ
abbrev circleMeasure:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (2*π))

theorem mode_norm(k:ℤ)(θ:ℝ):‖mode k θ‖=1:=by
  unfold mode
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
theorem mode_add(k j:ℤ)(θ:ℝ):mode (k+j) θ=mode k θ*mode j θ:=by
  unfold mode
  push_cast
  rw [show ((k:ℂ)+(j:ℂ))*(θ:ℂ)*Complex.I=
    (k:ℂ)*(θ:ℂ)*Complex.I+(j:ℂ)*(θ:ℂ)*Complex.I by ring,Complex.exp_add]
theorem mode_pow(k:ℤ)(θ:ℝ):circle θ^k=mode k θ:=by
  unfold circle mode
  simp only [Int.cast_one,one_mul]
  rw [←Complex.exp_intCast_mul]
  congr 1
  ring

def M(R:ℝ):ℝ:=∑'m:ℕ,(R^2)^m/(m.factorial:ℝ)
theorem M_nonneg(R:ℝ):0≤M R:=tsum_nonneg (fun _=>by positivity)

theorem oddScaled_nonneg(c:ℝ)(k:ℕ):0≤oddScaled c k:=tsum_nonneg (odd_nonneg c k)

theorem scaled_bound{c R:ℝ}(H:|c|≤R)(k:ℕ):
    oddScaled c k≤M R*((R^2)^k/(k.factorial:ℝ)):=by
  unfold oddScaled M
  rw [←tsum_mul_right]
  exact (odd_summable c k).tsum_le_tsum (fun m=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (odd_nonneg c k m)] using odd_bound H k m)
    ((Real.summable_pow_div_factorial (R^2)).mul_right _)

theorem scaled_series_summable(c:ℝ):Summable (oddScaled c):=by
  apply Summable.of_nonneg_of_le (oddScaled_nonneg c) (fun k=>scaled_bound (c:=c) le_rfl k)
    ((Real.summable_pow_div_factorial (|c|^2)).mul_left (M |c|))

def hNum(c θ:ℝ):ℂ:=∑'k:ℕ,(oddScaled c k:ℂ)*mode (-(2*(k:ℤ)+1)) θ
def h(c θ:ℝ):ℂ:=hNum c θ/(scale c:ℂ)
def tRatio(c:ℝ):ℂ:=(oddScaled c 0/scale c:ℝ)
def sRatio(c:ℝ):ℂ:=(oddScaled c 1/scale c:ℝ)

theorem scale_ge_one(c:ℝ):1≤scale c:=by
  unfold scale
  rw [(d_summable c).tsum_eq_zero_add]
  have D : dTerm c 0 = 1 := by norm_num [dTerm]
  rw [D]
  exact le_add_of_nonneg_right (tsum_nonneg (fun _=>d_nonneg _ _))

theorem hNum_abs(c θ:ℝ):
    Summable (fun k:ℕ=>‖(oddScaled c k:ℂ)*mode (-(2*(k:ℤ)+1)) θ‖):=by
  simpa only [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (oddScaled_nonneg _ _)] using scaled_series_summable c

theorem hNum_bound{c R:ℝ}(H:|c|≤R)(θ:ℝ):‖hNum c θ‖≤(M R)^2:=by
  unfold hNum
  apply (norm_tsum_le_tsum_norm (hNum_abs c θ)).trans
  have E:Summable (fun k:ℕ=>M R*((R^2)^k/(k.factorial:ℝ))):=
    (Real.summable_pow_div_factorial (R^2)).mul_left _
  have V:∑'k:ℕ,M R*((R^2)^k/(k.factorial:ℝ))=(M R)^2:=by
    rw [tsum_mul_left,←show M R=∑'k:ℕ,(R^2)^k/(k.factorial:ℝ) by rfl]
    ring
  rw [←V]
  apply (hNum_abs c θ).tsum_le_tsum _ E
  intro k
  simp only [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (oddScaled_nonneg _ _)]
  exact scaled_bound H k

theorem hNum_continuousOn(R:ℝ)(H:0≤R):ContinuousOn (fun p:ℝ×ℝ=>hNum p.1 p.2) ((Icc (-R) R)×ˢ (univ:Set ℝ)):=by
  unfold hNum
  have C (k:ℕ):ContinuousOn (fun p:ℝ×ℝ=>(oddScaled p.1 k:ℂ)*mode (-(2*(k:ℤ)+1)) p.2)
      ((Icc (-R) R)×ˢ (univ:Set ℝ)):=by
    have A:ContinuousOn (fun p:ℝ×ℝ=>oddScaled p.1 k) ((Icc (-R) R)×ˢ (univ:Set ℝ)):=
      (odd_continuousOn R H k).comp continuous_fst.continuousOn (fun p hp=>hp.1)
    exact (Complex.continuous_ofReal.continuousOn.comp A (fun _ _=>mem_univ _)).mul
      (show Continuous (fun p:ℝ×ℝ=>mode (-(2*(k:ℤ)+1)) p.2) by unfold mode;fun_prop).continuousOn
  apply continuousOn_tsum C ((Real.summable_pow_div_factorial (R^2)).mul_left (M R))
  intro k p P
  simp only [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (oddScaled_nonneg _ _)]
  exact scaled_bound (abs_le.mpr P.1) k

theorem h_zero(θ:ℝ):h 0 θ=mode (-1) θ:=by
  unfold h hNum
  rw [scale_zero,Complex.ofReal_one,div_one,tsum_eq_single 0]
  · simp [odd_zero]
  · intro k H;simp [odd_zero,H]

theorem t_zero:tRatio 0=1:=by simp [tRatio,odd_zero,scale_zero]
theorem s_zero:sRatio 0=0:=by simp [sRatio,odd_zero,scale_zero]

def avg(f:ℝ→ℂ):ℂ:=(1/(2*(π:ℂ)))*∫ θ,f θ ∂circleMeasure

theorem circleMass:(circleMeasure univ).toReal=2*π:=by
  simp [circleMeasure,Measure.restrict_apply,Real.volume_Ioc,pi_pos.le]

theorem mode_L1(k:ℤ):Integrable (mode k) circleMeasure:=by
  apply (integrable_const (1:ℝ)).mono'
  · exact (show Continuous (mode k) by unfold mode;fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun θ=>by rw [mode_norm])

theorem actual_mode_average(k:ℤ):avg (mode k)=(if k=0 then 1 else 0):=by
  by_cases H:k=0
  · subst k
    unfold avg
    rw [show mode 0=fun _=>1 by funext θ;simp [mode],integral_const]
    change 1/(2*(π:ℂ))*(((circleMeasure univ).toReal:ℂ)*1)=(if (0:ℤ)=0 then 1 else 0)
    rw [circleMass]
    push_cast
    have P : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    norm_num
    field_simp
  · have T:(k:ℂ)*Complex.I≠0:=mul_ne_zero (by exact_mod_cast H) Complex.I_ne_zero
    unfold avg mode
    rw [if_neg H]
    rw [←intervalIntegral.integral_of_le (by positivity:0≤2*π)]
    have E:(fun θ:ℝ=>Complex.exp ((k:ℂ)*(θ:ℂ)*Complex.I))=
        fun θ:ℝ=>Complex.exp (((k:ℂ)*Complex.I)*(θ:ℂ)):=by funext θ;congr 1;ring
    rw [E,integral_exp_mul_complex T]
    have V:Complex.exp (((k:ℂ)*Complex.I)*(↑(2*π:ℝ)))=1:=by
      rw [show ((k:ℂ)*Complex.I)*↑(2*π:ℝ)=(k:ℂ)*(2*(π:ℂ)*Complex.I) by push_cast;ring,
        Complex.exp_int_mul_two_pi_mul_I]
    push_cast at V
    simp [V]

-- The actual normalized Laurent coefficient readout, including all tails.
theorem mean_h_mode(c:ℝ)(j:ℤ):
    avg (fun θ=>h c θ*mode j θ)=
      ∑'k:ℕ,(oddScaled c k/scale c:ℝ)*(if j=2*(k:ℤ)+1 then (1:ℂ) else 0):=by
  let Ck(k:ℕ):ℂ:=(oddScaled c k/scale c:ℝ)
  have Cnon(k:ℕ):0≤oddScaled c k/scale c:=div_nonneg (oddScaled_nonneg _ _) (scale_pos _).le
  have A:Summable (fun k:ℕ=>oddScaled c k/scale c):=(scaled_series_summable c).div_const _
  have I(k:ℕ):Integrable (fun θ=>Ck k*mode (j-(2*(k:ℤ)+1)) θ) circleMeasure:=
    (mode_L1 _).const_mul _
  have U:Summable (fun k:ℕ=>∫ θ,‖Ck k*mode (j-(2*(k:ℤ)+1)) θ‖ ∂circleMeasure):=by
    simp only [norm_mul,mode_norm,mul_one,integral_const,Measure.real_def,circleMass]
    simpa only [Ck,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Cnon _),smul_eq_mul] using A.mul_left (2*π)
  have E:(fun θ=>h c θ*mode j θ)=
      fun θ=>∑' k:ℕ,Ck k*mode (j-(2*(k:ℤ)+1)) θ:=by
    funext θ
    unfold h hNum
    rw [div_eq_mul_inv,←tsum_mul_right,←tsum_mul_right]
    apply tsum_congr
    intro k
    unfold Ck
    rw [Complex.ofReal_div,show j-(2*(k:ℤ)+1)= -(2*(k:ℤ)+1)+j by omega,mode_add]
    ring
  unfold avg
  rw [E,←integral_tsum_of_summable_integral_norm I U,←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [integral_const_mul]
  have J:=actual_mode_average (j-(2*(k:ℤ)+1))
  unfold avg at J
  rw [mul_left_comm,J]
  by_cases E : j=2*(k:ℤ)+1
  · simp [E,Ck]
  · simp [E,sub_ne_zero.mpr E]

theorem hMode_pos(c:ℝ)(k:ℕ):
    avg (fun θ=>h c θ*mode (2*(k:ℤ)+1) θ)=(oddScaled c k/scale c:ℝ):=by
  rw [mean_h_mode,tsum_eq_single k]
  · simp
  · intro l H
    have N:2*(k:ℤ)+1≠2*(l:ℤ)+1:=by
      intro E
      have :k=l:=by omega
      exact H this.symm
    simp [N]

theorem hMode_nonpos(c:ℝ)(j:ℤ)(J:j≤0):
    avg (fun θ=>h c θ*mode j θ)=0:=by
  rw [mean_h_mode]
  have E(k:ℕ):j≠2*(k:ℤ)+1:=by omega
  simp [E]

theorem h_bound{c R:ℝ}(H:|c|≤R)(θ:ℝ):‖h c θ‖≤(M R)^2:=by
  unfold h
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (scale_pos _).le]
  exact (div_le_self (norm_nonneg _) (scale_ge_one c)).trans (hNum_bound H θ)

theorem h_continuousOn(R:ℝ)(H:0≤R):
    ContinuousOn (fun p:ℝ×ℝ=>h p.1 p.2) ((Icc (-R) R)×ˢ (univ:Set ℝ)):=by
  have S:ContinuousOn (fun p:ℝ×ℝ=>scale p.1) ((Icc (-R) R)×ˢ (univ:Set ℝ)):=
    (scale_continuousOn R H).comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  unfold h
  apply (hNum_continuousOn R H).div (Complex.continuous_ofReal.continuousOn.comp S (fun _ _=>mem_univ _))
  intro p _
  change (scale p.1:ℂ)≠0
  exact_mod_cast (scale_pos p.1).ne'

theorem h_fixed_continuous(c:ℝ):Continuous (h c):=by
  apply continuousOn_univ.mp
  have C:Continuous (fun θ:ℝ=>(c,θ)):=by fun_prop
  have P:MapsTo (fun θ:ℝ=>(c,θ)) univ ((Icc (-|c|) |c|)×ˢ (univ:Set ℝ)):=by
    intro z _
    exact ⟨abs_le.mp le_rfl,mem_univ _⟩
  simpa only [Function.comp_def] using (h_continuousOn |c| (abs_nonneg c)).comp C.continuousOn P

theorem h_c_continuousAt_zero(θ:ℝ):ContinuousAt (fun c=>h c θ) 0:=by
  have J:Continuous (fun c:ℝ=>(c,θ)):=by fun_prop
  have P:MapsTo (fun c:ℝ=>(c,θ)) (Icc (-1:ℝ) 1) ((Icc (-1:ℝ) 1)×ˢ (univ:Set ℝ)):=
    fun _ P=>⟨P,mem_univ _⟩
  have C:ContinuousOn (fun c=>h c θ) (Icc (-1:ℝ) 1):=by
    simpa only [Function.comp_def] using (h_continuousOn 1 (by norm_num)).comp J.continuousOn P
  exact (C 0 (by norm_num)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

theorem ratio_continuous(k:ℕ):Continuous (fun c:ℝ=>((oddScaled c k/scale c:ℝ):ℂ)):=by
  have A:Continuous (fun c=>oddScaled c k):=by
    apply continuous_iff_continuousAt.mpr
    intro c
    let R:=|c|+1
    have P: -R<c ∧ c<R:=by
      dsimp [R]
      constructor <;> linarith [le_abs_self c,neg_abs_le c]
    exact (odd_continuousOn R (by dsimp [R]; positivity) k c ⟨P.1.le,P.2.le⟩).continuousAt (Icc_mem_nhds P.1 P.2)
  have B:Continuous scale:=by
    apply continuous_iff_continuousAt.mpr
    intro c
    let R:=|c|+1
    have P: -R<c ∧ c<R:=by
      dsimp [R]
      constructor <;> linarith [le_abs_self c,neg_abs_le c]
    exact (scale_continuousOn R (by dsimp [R]; positivity) c ⟨P.1.le,P.2.le⟩).continuousAt (Icc_mem_nhds P.1 P.2)
  exact Complex.continuous_ofReal.comp (A.div B (fun c=>(scale_pos c).ne'))

theorem t_continuous:Continuous tRatio:=ratio_continuous 0
theorem s_continuous:Continuous sRatio:=ratio_continuous 1
theorem t_continuousAt_zero:ContinuousAt tRatio 0:=t_continuous.continuousAt
theorem s_continuousAt_zero:ContinuousAt sRatio 0:=s_continuous.continuousAt

#print axioms hNum_continuousOn
#print axioms actual_mode_average
#print axioms mean_h_mode
end AdS5CFT4.Perturbative.QSC.Curvature
