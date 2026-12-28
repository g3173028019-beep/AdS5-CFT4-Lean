import AdS5CFT4.Protected.ScalarKLRetardedTail
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine complex Cauchy transform of the subtracted spectral
density. The imaginary part is the actual Lorentzian Poisson
kernel. Its potentially divergent real part, multiplied by ε,
vanishes by a separate dominated-convergence argument; thus the
complex subtraction prefactor cannot create a spurious cut. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex Filter
open scoped Topology

def retDen(s e μ:ℝ):ℂ:=((μ-s:ℝ):ℂ)-Complex.I*(e:ℂ)
def coreCauchy(n:ℕ)(d M s e μ:ℝ):ℂ:=(spectralWeight n d M μ:ℂ)/retDen s e μ
def coreTransform(n:ℕ)(d M s e:ℝ):ℂ:=∫μ,coreCauchy n d M s e μ ∂posMeasure
lemma den_re(s e μ:ℝ):(retDen s e μ).re=μ-s:=by simp [retDen,Complex.mul_re]
lemma den_im(s e μ:ℝ):(retDen s e μ).im= -e:=by simp [retDen,Complex.mul_im]
lemma den_lower(s e μ:ℝ)(he:0<e):
    |μ-s|≤‖retDen s e μ‖ ∧ e≤‖retDen s e μ‖:=by
  constructor
  · simpa [den_re] using Complex.abs_re_le_norm (retDen s e μ)
  · simpa [den_im,abs_of_pos he] using Complex.abs_im_le_norm (retDen s e μ)
lemma core_bound(n:ℕ)(d M s e μ:ℝ)(hd:1<d)(hM:0<M)(hs:0<s)(he:0<e)(hμ:0<μ):
    ‖coreCauchy n d M s e μ‖≤(1+(s+M)/e)*spectralBase n d M μ:=by
  have E:=den_lower s e μ he
  have D:0<‖retDen s e μ‖:=he.trans_le E.2
  have X:μ+M≤(1+(s+M)/e)*‖retDen s e μ‖:=by
    have A:μ+M≤|μ-s|+(s+M):=by linarith [le_abs_self (μ-s)]
    have Y:s+M≤(s+M)/e*‖retDen s e μ‖:=by
      have T:=mul_le_mul_of_nonneg_left E.2 (show 0≤(s+M)/e by positivity)
      calc _=(s+M)/e*e:=by field_simp [he.ne']
           _≤_:=T
    linarith [E.1,Y]
  rw [coreCauchy,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos n d M μ hd hM hμ).le,
    weight_base n d M μ hM hμ,mul_div_assoc]
  calc _≤spectralBase n d M μ*(1+(s+M)/e):=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ D).2 X) (base_pos n d M μ hd hM hμ).le
       _=_:=mul_comm _ _
lemma core_meas(n:ℕ)(d M s e:ℝ):Measurable (coreCauchy n d M s e):=by
  unfold coreCauchy
  exact (Complex.continuous_ofReal.measurable.comp (weight_meas n d M)).div (by unfold retDen;fun_prop)
lemma core_L1(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    Integrable (coreCauchy n d M s e) posMeasure:=by
  apply ((base_L1 n d M hd hn hM).const_mul (1+(s+M)/e)).mono' (core_meas n d M s e).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
  exact core_bound n d M s e μ hd hM hs he hμ
lemma actual_core_im(n:ℕ)(d M s e μ:ℝ):
    (coreCauchy n d M s e μ).im=fullPoisson n d M s e μ:=by
  rw [coreCauchy,Complex.div_im,Complex.normSq_apply,den_re,den_im,Complex.ofReal_re,Complex.ofReal_im]
  unfold fullPoisson poisson
  ring
lemma transform_im(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    (coreTransform n d M s e).im=∫μ,fullPoisson n d M s e μ ∂posMeasure:=by
  have H:=Complex.imCLM.integral_comp_comm (core_L1 n d M s e hd hn hM hs he)
  change (∫μ,(coreCauchy n d M s e μ).im ∂posMeasure)=(coreTransform n d M s e).im at H
  rw [←H]
  simp_rw [actual_core_im]
theorem core_im_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(coreTransform n d M s e).im) (𝓝[>] 0)
      (𝓝 (π*spectralWeight n d M s)):=by
  apply (actual_poisson_spectral_limit n d M s hd hn hM hs).congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (transform_im n d M s e hd hn hM hs he).symm
set_option maxHeartbeats 600000 in
lemma scaled_core_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(e:ℂ)*coreTransform n d M s e) (𝓝[>] 0) (𝓝 0):=by
  have H:Tendsto (fun e:ℝ=>∫μ,(e:ℂ)*coreCauchy n d M s e μ ∂posMeasure)
      (𝓝[>] 0) (𝓝 (∫μ:ℝ,(0:ℂ) ∂posMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun μ=> (1+s+M)*spectralBase n d M μ)
    · exact Eventually.of_forall fun e=>((core_meas n d M s e).const_mul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with e he h1
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
      have he0:0<e:=he
      have C:=core_bound n d M s e μ hd hM hs he0 hμ
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le]
      calc _≤e*((1+(s+M)/e)*spectralBase n d M μ):=mul_le_mul_of_nonneg_left C he.le
           _=(e+s+M)*spectralBase n d M μ:=by field_simp [he0.ne'] <;> ring
           _≤_:=mul_le_mul_of_nonneg_right (by linarith) (base_pos n d M μ hd hM hμ).le
    · exact (base_L1 n d M hd hn hM).const_mul _
    · have N:∀ᵐ μ:ℝ ∂posMeasure,μ≠s:=by rw [ae_iff];simp [posMeasure]
      filter_upwards [N] with μ hμ
      have D:ContinuousAt (fun e:ℝ=>retDen s e μ) 0:=by unfold retDen;fun_prop
      have J:retDen s 0 μ≠0:=by
        have T:((μ-s:ℝ):ℂ)≠0:=by exact_mod_cast sub_ne_zero.mpr hμ
        simpa only [retDen,Complex.ofReal_zero,mul_zero,sub_zero] using T
      have C:ContinuousAt (fun e:ℝ=>(e:ℂ)*coreCauchy n d M s e μ) 0:=
        Complex.continuous_ofReal.continuousAt.mul (continuousAt_const.div D J)
      have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      simpa using T
  rw [integral_zero] at H
  apply H.congr'
  filter_upwards with e
  rw [integral_const_mul,coreTransform]
#print axioms core_L1
#print axioms core_im_limit
#print axioms scaled_core_limit
end AdS5CFT4.Protected.ScalarKL
