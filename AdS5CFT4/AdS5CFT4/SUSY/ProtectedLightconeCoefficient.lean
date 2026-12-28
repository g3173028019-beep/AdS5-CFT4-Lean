import AdS5CFT4.SUSY.ExchangeTwistFour

/-! # Closed protected O(U) coefficient of the tree correlator
The term removed before the anomalous-dimension limit is not a fitted
counterterm. Its exact value follows from the remaining genuine q inverse,
including the separate regular endpoint V=1. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier Hahn

def w (V y:ℝ):=1-(1-V)*y
def kernel (V y:ℝ):=(1-y)^2/(w V y)^2
def primitive (V y:ℝ):= -(w V y-2*V*log (w V y)-V^2/(w V y))/(1-V)^3

theorem wpos {V y:ℝ}(v:0<V)(h:y∈Icc (0:ℝ) 1):0<w V y:=by
  unfold w
  rcases le_total V 1 with a|a
  · have B: (1-V)*y≤(1-V):=mul_le_of_le_one_right (sub_nonneg.mpr a) h.2
    linarith
  · have B: (1-V)*y≤0:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) h.1;linarith

theorem kernel_cont {V:ℝ}(v:0<V):ContinuousOn (kernel V) (Icc 0 1):=by
  have A:Continuous (fun y:ℝ↦(1-y)^2):=by fun_prop
  have B:Continuous (fun y:ℝ↦(w V y)^2):=by unfold w;fun_prop
  exact A.continuousOn.div B.continuousOn (fun x h↦pow_ne_zero 2 (wpos v h).ne')

theorem sig_kernel {V:ℝ}(v:0<V)(t:ℝ):profile 0 2 t*profile 1 1 (t+log V)=
    ((V*(sigmoid t*(1-sigmoid t)*kernel V (sigmoid t)):ℝ):ℂ):=by
  rw [show profile 0 2 t=(Hahn.density 0 2 t:ℝ) from nat_profile 0 2 t,
     show profile 1 1 (t+log V)=(Hahn.density 1 1 (t+log V):ℝ) from nat_profile 1 1 _,
     ←Complex.ofReal_mul];congr 1;unfold Hahn.density;rw [pow_zero,one_mul,pow_one,pow_one,sigmoid_shift,exp_log v]
  have W:0<w V (sigmoid t):=wpos v ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
  unfold w at W
  have K:1-V*sigmoid t/(1-(1-V)*sigmoid t)=(1-sigmoid t)/(1-(1-V)*sigmoid t):=by
    apply (eq_div_iff W.ne').mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ W.ne'];ring
  rw [K];unfold kernel w;rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,←inv_pow];ring

theorem interval {V:ℝ}(v:0<V):leading V= -(V:ℂ)⁻¹*((∫y in (0:ℝ)..1,kernel V y:ℝ):ℂ):=by
  rw [first_protected,glue4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have G:Gamma ((1+p₀)+(1-p₀))=1 ∧ Gamma (p₀+b₀)=1:=by
    norm_num [show (1+p₀)+(1-p₀)=(2:ℝ) by ring,show p₀+b₀=(2:ℝ) by norm_num,
      show Gamma (2:ℝ)=1 by norm_num [show (2:ℝ)=(1:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]]
  rw [G.1,G.2];simp only [Complex.ofReal_one,one_mul]
  have tilt (t:ℝ):profile p₀ b₀ t*profile (1-p₀) (1+p₀) (t+log V)=
    Complex.exp ((-p₀*log V:ℝ):ℂ)*(profile 0 2 t*profile 1 1 (t+log V)):=by
    convert tilt_product 1 1 0 2 p₀ (log V) t using 1 <;> norm_num
  simp_rw [tilt];rw [integral_const_mul,neg_mul,←mul_assoc,normV v]
  have T:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=univ) MeasurableSet.univ
    (fun t _↦(hasDerivAt_sigmoid t).hasDerivWithinAt) (sigmoid_strictMono.monotone.monotoneOn univ) (kernel V)
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at T
  have J:(∫t,profile 0 2 t*profile 1 1 (t+log V))=
    (V:ℂ)*((∫y in (0:ℝ)..1,kernel V y:ℝ):ℂ):=by
    simp_rw [sig_kernel v];rw [integral_complex_ofReal (f:=fun t:ℝ↦V*(sigmoid t*(1-sigmoid t)*kernel V (sigmoid t))),integral_const_mul,Complex.ofReal_mul]
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,T];rfl
  rw [J];field_simp [Complex.ofReal_ne_zero.mpr v.ne']

theorem ftc {V:ℝ}(v:0<V)(h:V≠1):
    (∫y in (0:ℝ)..1,kernel V y)=(1-V^2+2*V*log V)/(1-V)^3:=by
  have b:1-V≠0:=sub_ne_zero.mpr h.symm
  have der (y:ℝ)(hy:y∈uIcc (0:ℝ) 1):HasDerivAt (primitive V) (kernel V y) y:=by
    rw [uIcc_of_le zero_le_one] at hy
    have P:=wpos v hy
    have W:HasDerivAt (w V) (-(1-V)) y:=by unfold w;simpa using (((hasDerivAt_id y).const_mul (1-V)).const_sub 1)
    have F:=(((W.sub ((W.log P.ne').const_mul (2*V))).sub ((hasDerivAt_const y (V^2)).div W P.ne')).neg).div_const ((1-V)^3)
    unfold primitive kernel;convert F using 1 <;> first | rfl | (field_simp [b,P.ne'];unfold w;ring)
  have I:IntervalIntegrable (kernel V) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le zero_le_one];exact kernel_cont v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der I]
  unfold primitive w;simp only [mul_zero,sub_zero,log_one,mul_one,sub_sub_cancel,one_pow,div_one]
  field_simp [b,v.ne'];ring

theorem at_one:leading 1= -(1/3:ℂ):=by
  rw [interval zero_lt_one]
  have K:(∫y in (0:ℝ)..1,kernel 1 y)=1/3:=by
    have d(t:ℝ):HasDerivAt (fun t:ℝ↦ -(1-t)^3/3) (kernel 1 t) t:=by
      convert (((((hasDerivAt_id t).const_sub 1).pow 3).neg).div_const 3) using 1 <;> first | rfl | (simp [kernel,w] <;>ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _↦d t) (by apply Continuous.intervalIntegrable;unfold kernel w;norm_num <;>fun_prop)]
    norm_num
  rw [K];norm_num

theorem protected_formula {V:ℝ}(v:0<V)(h:V≠1):leading V=
    (-((1-V^2+2*V*log V)/(V*(1-V)^3)):ℝ):=by
  rw [interval v,ftc v h];push_cast;field_simp [Complex.ofReal_ne_zero.mpr v.ne',show (1:ℂ)-V≠0 by exact_mod_cast sub_ne_zero.mpr h.symm] <;>ring

#print axioms protected_formula
#print axioms at_one
end AdS5CFT4.SUSY.ExchangeLC
