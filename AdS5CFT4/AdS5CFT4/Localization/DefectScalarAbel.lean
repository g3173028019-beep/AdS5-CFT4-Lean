import AdS5CFT4.Localization.DefectScalarString
/-! # Independently normalized separated massless scalar defect two-point
The real cosine source has mean square 1/2 per period. Divide the true
NG area Hessian by this factor before Fourier inversion. Then the
log-weight Hessian has sign −T|k|, and its Abel inverse away from
coincidence gives +T/(πs²), unlike the displacement's |k|³.
We use the elementary first-degree complex Laplace integration by
parts, as in the generic math of DefectKernel, without recompiling
its entire heavy circular-loop dependency closure. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectScalarAbel
open DefectScalarString
def tension (L:ℝ):ℝ:=L/(2*π)
def meanSquare(k:ℝ):ℝ:=(∫t in (0:ℝ)..2*π/k,cos (k*t)^2)/(2*π/k)
theorem average {k:ℝ}(K:0< k):meanSquare k=1/2:=by
  have D(t:ℝ):HasDerivAt (fun x:ℝ ↦x/2+sin (2*k*x)/(4*k)) (cos (k*t)^2) t:=by
    convert ((hasDerivAt_id t).div_const 2).add (((hasDerivAt_id t).const_mul (2*k)).sin.div_const (4*k)) using 1
    · funext x;simp only [Pi.add_apply,id_eq] <;>ring
    · simp only [id_eq,mul_one];rw [show 2*k*t=2*(k*t) by ring,cos_two_mul];field_simp [K.ne'] <;> ring
  have C:Continuous (fun t:ℝ ↦cos (k*t)^2):=by fun_prop
  unfold meanSquare
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦D t) (C.intervalIntegrable _ _)]
  rw [show 2*k*(2*π/k)=4*π by field_simp [K.ne'] <;>ring,
      show 4*π=2*(2*π) by ring,sin_two_mul,sin_two_pi]
  simp;field_simp [K.ne',pi_ne_zero] <;> ring
theorem symbol(L:ℝ){k:ℝ}(K:0< k):
    Tendsto (fun a:ℝ ↦ -(tension L)*(2*(∫z in Ioi (0:ℝ),shift a k z)/a^2)/meanSquare k)
      (𝓝[≠] 0) (𝓝 (-(tension L)*k)):=by
  rw [average K]
  convert ((hessian K).const_mul (-tension L)).div_const 2⁻¹ using 1
  · funext a;ring
  · ring
def lap1(A:ℂ)(x:ℝ):ℂ:=(x:ℂ)*Complex.exp (A*x)
theorem lap_norm (A:ℂ){x:ℝ}(X:0≤x):‖lap1 A x‖=x*exp (A.re*x):=by
  simp [lap1,Complex.norm_exp,Complex.mul_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X]
theorem lap_L1 {A:ℂ}(H:A.re<0):IntegrableOn (lap1 A) (Ioi (0:ℝ)):=by
  have I:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1)
    (by norm_num) (by norm_num) (neg_pos.mpr H)
  apply I.mono' (by unfold lap1;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
  simp [lap_norm A X.le]
theorem lap_end {A:ℂ}(H:A.re<0):Tendsto (lap1 A) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have V:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-A.re) (neg_pos.mpr H)
  apply V.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
  simp [lap_norm A X]
theorem lap_derivative (A:ℂ)(x:ℝ):
    HasDerivAt (lap1 A) (Complex.exp (A*x)+A*lap1 A x) x:=by
  have D:HasDerivAt (fun x:ℝ ↦(x:ℂ)) 1 x:=by simpa using (hasDerivAt_id' x).ofReal_comp
  apply (D.fun_mul (D.const_mul A).cexp).congr_deriv
  simp [lap1];ring
def laplace (A:ℂ):ℂ:=∫x in Ioi (0:ℝ),lap1 A x
theorem exact_laplace {A:ℂ}(H:A.re<0):laplace A=1/A^2:=by
  have N:A≠0:=by intro E;rw [E] at H;simp at H
  have I0:=integrableOn_exp_mul_complex_Ioi H (0:ℝ)
  have I1:IntegrableOn (fun x:ℝ ↦A*lap1 A x) (Ioi (0:ℝ)):=(lap_L1 H).const_mul _
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ))
    (fun x _ ↦lap_derivative A x) (I0.add I1) (lap_end H)
  rw [integral_add I0 I1,integral_exp_mul_complex_Ioi H,integral_const_mul] at E
  simp only [laplace,lap1,Complex.ofReal_zero,mul_zero,Complex.exp_zero,zero_mul,sub_zero] at E
  unfold laplace lap1
  field_simp [N] at E ⊢
  linear_combination E
def Abel(η s:ℝ):ℝ:=(laplace (-(η:ℂ)+(s:ℂ)*Complex.I)).re/π
theorem Abel_exact {η:ℝ}(H:0< η)(s:ℝ):
    Abel η s=(1/((η:ℂ)-(s:ℂ)*Complex.I)^2).re/π:=by
  unfold Abel
  rw [exact_laplace (by simpa using neg_lt_zero.mpr H),
      show -(η:ℂ)+(s:ℂ)*Complex.I= -((η:ℂ)-(s:ℂ)*Complex.I) by ring,neg_sq]
theorem Abel_limit {s:ℝ}(S:s≠0):
    Tendsto (fun η:ℝ ↦Abel η s) (𝓝[>] 0) (𝓝 (-1/(π*s^2))) :=by
  have N:(-(s:ℂ)*Complex.I)≠0:=mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast S)) Complex.I_ne_zero
  have C:ContinuousAt (fun η:ℝ ↦(1/((η:ℂ)-(s:ℂ)*Complex.I)^2).re/π) 0:=by
    fun_prop (disch:=simp_all [neg_mul])
  have E: (1/(((0:ℝ):ℂ)-(s:ℂ)*Complex.I)^2).re/π= -1/(π*s^2):=by
    rw [show (((0:ℝ):ℂ)-(s:ℂ)*Complex.I)^2=((-(s^2):ℝ):ℂ) by push_cast;rw [zero_sub,neg_sq,mul_pow,Complex.I_sq];ring]
    rw [←Complex.ofReal_one,←Complex.ofReal_div,Complex.ofReal_re]
    ring
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [E] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with η H
  exact (Abel_exact H s).symm
theorem position (L:ℝ){s:ℝ}(S:s≠0):
    Tendsto (fun η:ℝ ↦ -tension L*Abel η s) (𝓝[>] 0) (𝓝 (L/(2*π^2*s^2))):=by
  convert (Abel_limit S).const_mul (-tension L) using 1
  unfold tension;ring
theorem leading_dictionary :
    (∀ L:ℝ,Tendsto (fun η:ℝ ↦ -tension L*Abel η 1) (𝓝[>] 0) (𝓝 (L/(2*π^2)))) ∧
    Tendsto (fun L:ℝ ↦DefectTopOPE.scalarNorm L/L) atTop (𝓝 (1/(2*π^2))):=by
  exact ⟨fun L ↦by simpa using position L (by norm_num: (1:ℝ)≠0),DefectTopOPE.norm_limit⟩
#print axioms symbol
#print axioms position
#print axioms leading_dictionary
end AdS5CFT4.Localization.DefectScalarAbel
