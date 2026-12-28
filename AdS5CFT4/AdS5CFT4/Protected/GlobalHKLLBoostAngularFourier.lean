import AdS5CFT4.Protected.GlobalHKLLBoostLogFactor
import AdS5CFT4.Protected.GlobalCylinderAngularNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.AdjointRegge (coeff mode diskLog actual_log_fourier coeff_abs)
open AdS5CFT4.Protected.GlobalCylinder (int_cos_zero)
open scoped Interval Topology

def logMode(r t:ℝ)(n:ℕ)(θ:ℝ):ℝ:=2*coeff r n*cos ((n+1:ℕ)*t)*cos ((n+1:ℕ)*θ)
theorem pair_series{r:ℝ}(R:0≤r)(H:r<1)(t θ:ℝ):HasSum (fun n=>logMode r t n θ) (pairLog r t θ):=by
 have A:=((actual_log_fourier R H (θ-t)).add (actual_log_fourier R H (-θ-t))).mul_left (1/2:ℝ)
 convert A using 1
 · funext n;unfold logMode mode
   rw [show ((n+1:ℕ):ℝ)*(θ-t)=(n+1:ℕ)*θ-(n+1:ℕ)*t by ring,
       show ((n+1:ℕ):ℝ)*(-θ-t)=-((n+1:ℕ)*θ+(n+1:ℕ)*t) by ring,cos_neg,cos_sub,cos_add];ring
 · unfold pairLog;ring
lemma cos_pair(n l:ℕ):(∫θ in (0:ℝ)..π,cos ((n+1:ℕ)*θ)*cos ((l:ℝ)*θ))=if n+1=l then π/2 else 0:=by
 have E:(∫θ in (0:ℝ)..π,cos ((n+1:ℕ)*θ)*cos ((l:ℝ)*θ))=
  (1/2:ℝ)*(∫θ in (0:ℝ)..π,cos ((((n:ℤ)+1-l:ℤ):ℝ)*θ)+cos ((((n:ℤ)+1+l:ℤ):ℝ)*θ)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr;intro θ _
   push_cast
   rw [show ((n:ℝ)+1-l)*θ=(n+1)*θ-(l:ℝ)*θ by ring,
    show ((n:ℝ)+1+l)*θ=(n+1)*θ+(l:ℝ)*θ by ring,cos_sub,cos_add];ring
 rw [E,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),int_cos_zero _ (by omega : ((n:ℤ)+1+l)≠0),add_zero]
 by_cases h:n+1=l
 · rw [if_pos h]
   have Z:((n:ℤ)+1-l)=0:=by omega
   rw [Z];simp [intervalIntegral.integral_const,smul_eq_mul] <;>ring
 · rw [if_neg h,int_cos_zero _ (by omega : ((n:ℤ)+1-l)≠0),mul_zero]
lemma logMode_bound(r t θ:ℝ)(n l:ℕ):‖logMode r t n θ*cos ((l:ℝ)*θ)‖≤2*|coeff r n|:=by
 simp only [Real.norm_eq_abs,logMode,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
 calc
  _ ≤ 2 * |coeff r n| * 1 * 1 * 1:=by gcongr <;>exact abs_cos_le_one _
  _=_:=by ring

def angularμ:Measure ℝ:=volume.restrict (Ioc 0 π)
lemma angular_mass:angularμ univ=ENNReal.ofReal π:=by simp [angularμ,Measure.restrict_apply_univ,Real.volume_Ioc]
lemma angular_mass_real:angularμ.real univ=π:=by rw [Measure.real,angular_mass,ENNReal.toReal_ofReal pi_pos.le]
lemma mode_integrable(r t:ℝ)(n l:ℕ):Integrable (fun θ=>logMode r t n θ*cos ((l:ℝ)*θ)) angularμ:=by
 have H:IntervalIntegrable (fun θ=>logMode r t n θ*cos ((l:ℝ)*θ)) volume 0 π:=by unfold logMode;apply Continuous.intervalIntegrable;fun_prop
 exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp H
lemma mode_integral(r t:ℝ)(n l:ℕ):(∫θ,logMode r t n θ*cos ((l:ℝ)*θ) ∂angularμ)=if n+1=l then π*coeff r n*cos ((n+1:ℕ)*t) else 0:=by
 change (∫θ in Ioc (0:ℝ) π,logMode r t n θ*cos ((l:ℝ)*θ))=_
 rw [←intervalIntegral.integral_of_le pi_pos.le]
 have E:(fun θ=>logMode r t n θ*cos ((l:ℝ)*θ))=fun θ=>(2*coeff r n*cos ((n+1:ℕ)*t))*(cos ((n+1:ℕ)*θ)*cos ((l:ℝ)*θ)):=by funext θ;unfold logMode;ring
 rw [E,intervalIntegral.integral_const_mul,cos_pair];split_ifs <;>ring
/-- Actual L¹ Fourier projection of the boost log pair, not a formal expansion. -/
theorem actual_pair_projection{r:ℝ}(R:0≤r)(H:r<1)(t:ℝ)(l:ℕ):
 (∫θ in (0:ℝ)..π,pairLog r t θ*cos ((l:ℝ)*θ))=if l=0 then 0 else π*coeff r (l-1)*cos ((l:ℝ)*t):=by
 let F(n:ℕ)(θ:ℝ):ℝ:=logMode r t n θ*cos ((l:ℝ)*θ)
 letI:IsFiniteMeasure angularμ:=⟨by rw [angular_mass];exact ENNReal.ofReal_lt_top⟩
 have I(n:ℕ):Integrable (F n) angularμ:=mode_integrable r t n l
 have B(n:ℕ):(∫θ,‖F n θ‖ ∂angularμ)≤(2*π)*|coeff r n|:=by
  have E:=integral_mono_ae (I n).norm (integrable_const (2*|coeff r n|)) (Filter.Eventually.of_forall (fun θ=>logMode_bound r t θ n l))
  rw [integral_const,smul_eq_mul,angular_mass_real] at E
  linarith
 have S:Summable (fun n=>∫θ,‖F n θ‖ ∂angularμ):= ((coeff_abs R H).mul_left (2*π)).of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)) B
 have U:=hasSum_integral_of_summable_integral_norm I S
 have E:(fun θ=>∑'n,F n θ)=fun θ=>pairLog r t θ*cos ((l:ℝ)*θ):=by
  funext θ;exact ((pair_series R H t θ).mul_right (cos ((l:ℝ)*θ))).tsum_eq
 rw [E] at U
 change HasSum (fun n=>∫θ,logMode r t n θ*cos ((l:ℝ)*θ) ∂angularμ) (∫θ in Ioc (0:ℝ) π,pairLog r t θ*cos ((l:ℝ)*θ)) at U
 rw [←intervalIntegral.integral_of_le pi_pos.le] at U
 simp_rw [mode_integral] at U
 cases l with
 | zero=>
   simp only [Nat.succ_ne_zero,if_false] at U
   rw [if_pos rfl];exact U.unique hasSum_zero
 | succ l=>
   rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
   have Hs:HasSum (fun n:ℕ=>if n+1=l+1 then π*coeff r n*cos ((n+1:ℕ)*t) else 0) (π*coeff r l*cos ((l+1:ℕ)*t)):=by
    convert hasSum_ite_eq l (π*coeff r l*cos ((l+1:ℕ)*t)) using 1
    funext n;by_cases h:n=l <;> simp [h]
   exact U.unique Hs
#print axioms pair_series
#print axioms cos_pair
#print axioms actual_pair_projection
end AdS5CFT4.Protected.GlobalKKHKLL
