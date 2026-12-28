import AdS5CFT4.Perturbative.BESCuspKernelLimits
/-! # The actual doubled BES dressing convolution.
In hep-th/0610251v2 (4.5),(4.7),(A.1), the final physical kernel is
K₀+K₁+8g²(K₁*z*K₀), where z(t)=t/(exp t−1). We use that explicit
integral equation input, not the variant canceling odd zeta terms.
The convolution is integrable and continuous, with global and sharper
polynomial bounds from the ordinary Bessel integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
set_option maxHeartbeats 800000
def z (s:ℝ):ℝ:=boseMoment 1 s
def moment (n:ℕ):ℝ:=(n.factorial:ℝ)*zeta (n+1)
theorem moment_pos (n:ℕ) (N:0<n):0<moment n:=mul_pos (by positivity) (zetaPos (by omega))
theorem z_L1:IntegrableOn z (Ioi (0:ℝ)):=bose_L1 1 (by decide)
theorem z_int:(∫t in Ioi (0:ℝ),z t)=moment 1:=bose_eval 1 (by decide)
theorem z_pos {s:ℝ} (S:0<s):0≤z s:=bose_nonneg 1 S
theorem z_meas:Measurable z:=by unfold z boseMoment;fun_prop
theorem thermal_L1 {f:ℝ→ℝ} (F:Measurable f) (B:ℝ) (H:∀ t,|f t|≤B):
    IntegrableOn (fun t=>z t*f t) (Ioi (0:ℝ)):=by
  apply (z_L1.const_mul B).mono' (z_meas.mul F).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  change |z t*f t|≤B*z t
  rw [abs_mul,abs_of_nonneg (z_pos T)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (H t) (z_pos T)
theorem thermal_bound {f:ℝ→ℝ} (B:ℝ) (H:∀ t,|f t|≤B):
    |∫t in Ioi (0:ℝ),z t*f t|≤B*moment 1:=by
  have E:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖z t*f t‖≤B*z t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos T)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (H t) (z_pos T)
  have J:=norm_integral_le_of_norm_le (z_L1.const_mul B) E
  rwa [Real.norm_eq_abs,integral_const_mul,z_int] at J
theorem thermal_power (n:ℕ) (t:ℝ):z t*t^n=boseMoment (n+1) t:=by unfold z boseMoment;rw [pow_succ];ring
def Kd (g t s:ℝ):ℝ:=8*g^2*(∫r in Ioi (0:ℝ),z r*(K1 g t r*K0 g r s))
def Kmain (g t s:ℝ):ℝ:=K0 g t s+K1 g t s
def Kfull (g t s:ℝ):ℝ:=Kmain g t s+Kd g t s
def major (g:ℝ):ℝ:=1+2*g^2*moment 1
theorem K1_right_cont (g t:ℝ):Continuous (K1 g t):=by
  have E:Continuous ((fun p:ℝ×ℝ=>K1 g p.1 p.2) ∘ (fun r:ℝ=>(t,r))):=
    (continuous_K1 g).comp (continuous_const.prodMk continuous_id)
  exact E
theorem K0_left_cont (g s:ℝ):Continuous (fun r=>K0 g r s):=by
  have E:Continuous ((fun p:ℝ×ℝ=>K0 g p.1 p.2) ∘ (fun r:ℝ=>(r,s))):=
    (continuous_K0 g).comp (continuous_id.prodMk continuous_const)
  exact E
theorem K1_left_cont (g r:ℝ):Continuous (fun t=>K1 g t r):=by
  have E:Continuous ((fun p:ℝ×ℝ=>K1 g p.1 p.2) ∘ (fun t:ℝ=>(t,r))):=
    (continuous_K1 g).comp (continuous_id.prodMk continuous_const)
  exact E
theorem K0_right_cont (g r:ℝ):Continuous (K0 g r):=by
  have E:Continuous ((fun p:ℝ×ℝ=>K0 g p.1 p.2) ∘ (fun s:ℝ=>(r,s))):=
    (continuous_K0 g).comp (continuous_const.prodMk continuous_id)
  exact E
theorem Kd_integrable (g t s:ℝ):IntegrableOn (fun r=>z r*(K1 g t r*K0 g r s)) (Ioi (0:ℝ)):=by
  have C:Continuous (fun r=>K1 g t r*K0 g r s):=(K1_right_cont g t).mul (K0_left_cont g s)
  exact thermal_L1 C.measurable (1/4) (fun r=>by rw [abs_mul];exact (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
theorem Kd_bound (g t s:ℝ):|Kd g t s|≤2*g^2*moment 1:=by
  have J:=thermal_bound (f:=fun r=>K1 g t r*K0 g r s) (1/4) (fun r=>by
    rw [abs_mul];exact (mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  unfold Kd;rw [abs_mul,abs_of_nonneg (by positivity)]
  calc _≤(8*g^2)*((1/4)*moment 1):=mul_le_mul_of_nonneg_left J (by positivity)
       _=_:=by ring
theorem Kmain_bound (g t s:ℝ):|Kmain g t s|≤1:=by
  unfold Kmain
  exact (abs_add_le ..).trans ((add_le_add (K0_bound _ _ _) (K1_bound _ _ _)).trans (by norm_num))
theorem Kfull_bound (g t s:ℝ):|Kfull g t s|≤major g:=by
  unfold Kfull major
  exact (abs_add_le ..).trans (add_le_add (Kmain_bound _ _ _) (Kd_bound _ _ _))
theorem Kd_zero_left (g s:ℝ):Kd g 0 s=0:=by simp [Kd,K1_zero_left]
theorem Kfull_zero_zero (g:ℝ):Kfull g 0 0=1/2:=by simp [Kfull,Kmain,Kd_zero_left,K0_zero_zero,K1_zero_left]
theorem continuous_Kd (g:ℝ):Continuous (fun p:ℝ×ℝ=>Kd g p.1 p.2):=by
  unfold Kd;apply Continuous.const_mul
  apply MeasureTheory.continuous_of_dominated (bound:=fun r:ℝ=>(1/4)*z r)
  · intro p
    have C:Continuous (fun r=>K1 g p.1 r*K0 g r p.2):=(K1_right_cont g p.1).mul (K0_left_cont g p.2)
    exact (z_meas.mul C.measurable).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (z_pos R)]
    have F:|K1 g p.1 r| *|K0 g r p.2|≤1/4:=(mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    calc _=z r*(|K1 g p.1 r| *|K0 g r p.2|):=by ring
         _≤z r*(1/4):=mul_le_mul_of_nonneg_left F (z_pos R)
         _=_:=by ring
  · exact z_L1.const_mul _
  · apply ae_of_all;intro r
    exact continuous_const.mul (((K1_left_cont g r).comp continuous_fst).mul ((K0_right_cont g r).comp continuous_snd))
theorem continuous_Kmain (g:ℝ):Continuous (fun p:ℝ×ℝ=>Kmain g p.1 p.2):=(continuous_K0 g).add (continuous_K1 g)
theorem continuous_Kfull (g:ℝ):Continuous (fun p:ℝ×ℝ=>Kfull g p.1 p.2):=(continuous_Kmain g).add (continuous_Kd g)
theorem Kd_small (g t s:ℝ):|Kd g t s|≤g^4*|t| *moment 2:=by
  unfold Kd
  have E:∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),‖z r*(K1 g t r*K0 g r s)‖≤(g^2*|t| /8)*boseMoment 2 r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (z_pos R)]
    have F:|K1 g t r| *|K0 g r s|≤(g^2*|t*r| /4)*(1/2):=
      mul_le_mul (K1_small _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by positivity)
    calc _=z r*(|K1 g t r| *|K0 g r s|):=by ring
         _≤z r*((g^2*|t*r| /4)*(1/2)):=mul_le_mul_of_nonneg_left F (z_pos R)
         _=(g^2*|t| /8)*(z r*r):=by rw [abs_mul,abs_of_nonneg R.out.le];ring
         _=_:=by rw [show z r*r=boseMoment 2 r from by simpa using thermal_power 1 r]
  have H:=norm_integral_le_of_norm_le ((bose_L1 2 (by decide)).const_mul (g^2*|t| /8)) E
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 2 (by decide)] at H
  rw [abs_mul,abs_of_nonneg (by positivity)]
  calc _≤8*g^2*(g^2*|t| /8*((Nat.factorial 2:ℝ)*zeta 3)):=mul_le_mul_of_nonneg_left H (by positivity)
       _=_:=by unfold moment;ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.Kfull_bound
#print axioms AdS5CFT4.Perturbative.BES.Cusp.Kd_small
