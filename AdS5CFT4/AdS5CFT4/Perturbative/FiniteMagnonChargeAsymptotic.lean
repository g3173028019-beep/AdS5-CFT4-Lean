import AdS5CFT4.Perturbative.FiniteMagnonComboMass

/-! Actual finite travelling R×S² one-magnon segment charge
integrals, in the quarter-phase chart with a=1−ω⁻² and fixed 0<v<1.
These are the same regular elliptic charge densities as
FiniteMagnonCharges, reparametrized by q=π/2−θ.
The first energy deviation is measured against the actual finite
angle, not the infinite-angle approximation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval

def c(v:ℝ):ℝ:=1-v^2
def measuredE(v a:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),energyDensity v a (w (c v) θ)
def measuredP(v a:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),momentumDensity v a (w (c v) θ)
def Pzero(v:ℝ):ℝ:=∫ θ in (0:ℝ)..(Real.pi/2),momentumZero v (w (c v) θ)

theorem c_data{v:ℝ}(V:0<v)(U:v<1):0<c v ∧ c v<1:=by unfold c;constructor <;> nlinarith

theorem chart_cont{v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1):
    ContinuousOn (fun θ=>energyDensity v a (w (c v) θ)) (Icc (0:ℝ) (Real.pi/2)) ∧
    ContinuousOn (fun θ=>momentumDensity v a (w (c v) θ)) (Icc (0:ℝ) (Real.pi/2)) ∧
    ContinuousOn (fun θ=>momentumZero v (w (c v) θ)) (Icc (0:ℝ) (Real.pi/2)):=by
  obtain ⟨C,D⟩:=c_data V U
  have W:Continuous (w (c v)):=by unfold w;fun_prop
  have ZC:Continuous (fun θ:ℝ=>Z a (w (c v) θ)):= (show Continuous (Z a) by unfold Z;fun_prop).comp W
  have DC:Continuous (fun θ:ℝ=>1-(w (c v) θ)^2):=continuous_const.sub (W.pow 2)
  have ZB:∀ θ∈Icc (0:ℝ) (Real.pi/2),Z a (w (c v) θ)≠0:=fun θ _=>(Z_pos A B _).ne'
  have X:∀ θ∈Icc (0:ℝ) (Real.pi/2),1-(w (c v) θ)^2≠0:=by
    intro θ Θ
    obtain ⟨K,L⟩:=local_w_bound C D Θ
    nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold energyDensity
    exact ZC.continuousOn.add (continuousOn_const.div ZC.continuousOn ZB)
  · unfold momentumDensity
    exact (continuous_const.mul (W.pow 2)).continuousOn.div
      (ZC.mul DC).continuousOn (fun θ Θ=>mul_ne_zero (ZB θ Θ) (X θ Θ))
  · unfold momentumZero
    exact (continuous_const.mul W).continuousOn.div DC.continuousOn X

theorem Pzero_value {v:ℝ}(V:0<v)(U:v<1):
    Pzero v=arctan (sqrt (c v)/v):=by
  obtain ⟨C,D⟩:=c_data V U
  have P:0 ≤ Real.pi/2:=by positivity
  have S:sqrt (c v)≠0:=sqrt_ne_zero'.mpr C
  let g:ℝ→ℝ:=fun t=> -(v/sqrt (c v))/((v/sqrt (c v))^2+t^2)
  have G:Continuous g:=by
    unfold g
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x=>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos V (sqrt_pos.mpr C))) (sq_nonneg x)).ne')
  have E:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi/2)
    (g:=g) (fun θ _=>hasDerivAt_cos θ) continuous_sin.neg.continuousOn G
  rw [cos_zero,cos_pi_div_two] at E
  have F:(∫ θ in (0:ℝ)..(Real.pi/2),momentumZero v (w (c v) θ))=
      ∫ θ in (0:ℝ)..(Real.pi/2),g (cos θ)*(-sin θ):=by
    apply intervalIntegral.integral_congr
    intro θ Θ
    rw [uIcc_of_le P] at Θ
    obtain ⟨X,Y⟩:=local_w_bound C D Θ
    have M:1-(w (c v) θ)^2≠0:=by nlinarith
    have J:(w (c v) θ)^2=c v*sin θ^2:=by unfold w;rw [mul_pow,sq_sqrt C.le]
    change v*w (c v) θ/(1-(w (c v) θ)^2)=g (cos θ)*(-sin θ)
    rw [J]
    unfold g w
    have K:1-c v*sin θ^2=v^2+c v*cos θ^2:=by unfold c;linear_combination -(1-v^2)*(sin_sq_add_cos_sq θ)
    rw [K]
    have H:v^2+c v*cos θ^2≠0:=by positivity
    have T:(v/sqrt (c v))^2+cos θ^2≠0:=by positivity
    field_simp [S,H,T]
    rw [sq_sqrt C.le] <;>ring
  unfold Pzero
  simp only [Function.comp_def] at E
  rw [F,E,intervalIntegral.integral_symm]
  unfold g
  simp_rw [neg_div,intervalIntegral.integral_neg]
  rw [neg_neg,integral_div_sq_add_sq]
  simp [div_div_eq_mul_div]

theorem Pzero_trig{v:ℝ}(V:0<v)(U:v<1):sin (Pzero v)=sqrt (c v) ∧ cos (Pzero v)=v:=by
  obtain ⟨C,D⟩:=c_data V U
  rw [Pzero_value V U,sin_arctan,cos_arctan]
  have H:1+(sqrt (c v)/v)^2=(1/v)^2:=by
    rw [div_pow,sq_sqrt C.le]
    unfold c
    field_simp [V.ne'] <;>ring
  rw [H,sqrt_sq_eq_abs,abs_of_pos (by positivity)]
  constructor <;>field_simp [V.ne'] <;>ring

theorem angle_scale {v:ℝ}(V:0<v)(U:v<1):
    Tendsto (fun a=>(measuredP v a-Pzero v)/sqrt a) rightZero (𝓝 0):=by
  obtain ⟨C,D⟩:=c_data V U
  have H:=(angle_error_integral_limit V C D).neg
  simp only [neg_zero] at H
  refine H.congr' ?_
  filter_upwards [right_small] with a A
  have ⟨EC,PC,QC⟩:=chart_cont V U A.1 A.2
  have P:0 ≤ Real.pi/2:=by positivity
  unfold measuredP Pzero
  rw [←intervalIntegral.integral_sub (PC.intervalIntegrable_of_Icc P) (QC.intervalIntegrable_of_Icc P),
    ←intervalIntegral.integral_div,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ Θ
  rw [uIcc_of_le P] at Θ
  obtain ⟨X,Y⟩:=local_w_bound C D Θ
  change -angleError v a (w (c v) θ)=
    (momentumDensity v a (w (c v) θ)-momentumZero v (w (c v) θ))/sqrt a
  rw [←neg_sub,neg_div,momentum_sub v a _ A.1 A.2 X Y]
  unfold angleError
  have S:sqrt a≠0:=sqrt_ne_zero'.mpr A.1
  have JT:Z a (w (c v) θ)≠0:=(Z_pos A.1 A.2 _).ne'
  have K:Z a (w (c v) θ)+w (c v) θ≠0:=by linarith [Z_pos A.1 A.2 (w (c v) θ)]
  field_simp [S,JT,K]
  rw [sq_sqrt A.1.le] <;>ring

theorem combo_difference {v:ℝ}(V:0<v)(U:v<1):
    Tendsto (fun a=>(measuredE v a-v*measuredP v a-(sqrt (c v)-v*Pzero v))/a)
      rightZero (𝓝 (-sqrt (c v)/4)):=by
  obtain ⟨C,D⟩:=c_data V U
  have H:=actual_combo_first_order V U
  refine H.congr' ?_
  filter_upwards [right_small] with a A
  have ⟨EC,PC,QC⟩:=chart_cont V U A.1 A.2
  have P:0 ≤ Real.pi/2:=by positivity
  have W:Continuous (w (c v)):=by unfold w;fun_prop
  have J:(∫ θ in (0:ℝ)..(Real.pi/2),w (c v) θ)=sqrt (c v):=by
    unfold w
    rw [intervalIntegral.integral_const_mul,integral_sin]
    simp
  unfold measuredE measuredP Pzero
  rw [←J,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (EC.intervalIntegrable_of_Icc P) ((PC.const_mul v).intervalIntegrable_of_Icc P),
    ←intervalIntegral.integral_sub (W.intervalIntegrable ..) ((QC.const_mul v).intervalIntegrable_of_Icc P),
    ←intervalIntegral.integral_sub,
    ←intervalIntegral.integral_div]
  · rfl
  · exact (EC.sub (PC.const_mul v)).intervalIntegrable_of_Icc P
  · exact (W.continuousOn.sub (QC.const_mul v)).intervalIntegrable_of_Icc P

theorem sine_remainder(v t d:ℝ)(H:cos t=v)(D:|d| ≤ 1):
    |sin (t+d)-sin t-v*d| ≤ d^2:=by
  have A:|cos d-1| ≤ |d|^2/2:=by simpa [Nat.factorial] using abs_cos_sub_sum_range_le D 1
  have B:|sin d-d| ≤ |d|^3/6:=by simpa [Nat.factorial] using abs_sin_sub_sum_range_le D 1
  have E:sin (t+d)-sin t-v*d=sin t*(cos d-1)+cos t*(sin d-d):=by rw [sin_add,H];ring
  rw [E]
  calc
    _ ≤ |sin t*(cos d-1)|+|cos t*(sin d-d)|:=abs_add_le _ _
    _ ≤ |cos d-1|+|sin d-d|:=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    _ ≤ d^2:=by
      have K:=mul_le_mul_of_nonneg_left D (sq_nonneg |d|)
      rw [sq_abs] at K A
      have J:|d|^3 ≤ d^2:=by rw [pow_succ,sq_abs];simpa only [mul_one] using K
      linarith only [A,B,J,sq_nonneg d]

theorem physical_relative_first_order{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (fun a=>(measuredE v a-sin (measuredP v a))/a)
      rightZero (𝓝 (-sqrt (c v)/4)):=by
  have H:=angle_scale V U
  have J:Tendsto (fun a:ℝ=>sqrt a) rightZero (𝓝 0):=by
    simpa using continuous_sqrt.continuousAt (x:=0).tendsto.mono_left
      (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have D:Tendsto (fun a=>measuredP v a-Pzero v) rightZero (𝓝 0):=by
    have E:=H.mul J
    simp only [zero_mul] at E
    apply E.congr'
    filter_upwards [right_small] with a A
    exact div_mul_cancel₀ _ (sqrt_ne_zero'.mpr A.1)
  have ⟨S,C⟩:=Pzero_trig V U
  have K:Tendsto (fun a=>(sin (measuredP v a)-sin (Pzero v)-v*(measuredP v a-Pzero v))/a)
      rightZero (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have T:=H.pow 2
    simp only [zero_pow (by norm_num:2≠0)] at T
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
      (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    filter_upwards [right_small,D.eventually (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with a A E
    have F:|measuredP v a-Pzero v| ≤ 1:=abs_le.mpr ⟨E.1.le,E.2.le⟩
    have B:=sine_remainder v (Pzero v) (measuredP v a-Pzero v) C F
    rw [show Pzero v+(measuredP v a-Pzero v)=measuredP v a by ring] at B
    rw [Real.norm_eq_abs,abs_div,abs_of_pos A.1,div_pow,sq_sqrt A.1.le]
    exact div_le_div_of_nonneg_right B A.1.le
  have E:=(combo_difference V U).sub K
  simp only [sub_zero] at E
  refine E.congr ?_
  intro a
  rw [S]
  ring

#print axioms physical_relative_first_order
end AdS5CFT4.Perturbative.FiniteMagnonEdge
