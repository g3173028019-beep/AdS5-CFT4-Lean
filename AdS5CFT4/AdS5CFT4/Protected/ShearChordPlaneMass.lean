import AdS5CFT4.Protected.ShearChordEquation
/-! # Integrate the propagating shear kernel over its actual transverse plane
Includes z=r: there the point source is locally singular, but the improper
radial integral is finite. The result reproduces the independently derived
Einstein zero-mode Dirichlet Green kernel, not a new fit at zero momentum. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearChord
open Real MeasureTheory Set Filter
open scoped Topology
def prim (x:ℝ):=x*d x-x^2
private lemma pder {x:ℝ} (h:1<x):HasDerivAt prim (F x) x:=by
  apply (((hasDerivAt_id x).mul (dd h)).sub (hasDerivAt_pow 2 x)).congr_deriv
  unfold F;dsimp;field_simp [(dp h).ne'];nlinarith only [dsq h.le]
private lemma prim_stable {x:ℝ} (h:1≤x):prim x= -1/(1+√(1-(x⁻¹)^2)):=by
  have X:0<x:=by linarith
  have D:√(1-x⁻¹^2)=d x/x:=by
    rw [show 1-x⁻¹^2=(x^2-1)/x^2 by field_simp [X.ne'] <;> ring,sqrt_div (by nlinarith),sqrt_sq X.le,d]
  have Q:0<x+d x:=add_pos_of_pos_of_nonneg X (sqrt_nonneg _)
  unfold prim;rw [D,show 1+d x/x=(x+d x)/x by field_simp [X.ne']]
  field_simp [X.ne',Q.ne'];nlinarith only [times h,congrArg (fun y:ℝ=>x*y) (times h)]
private theorem prim_top:Tendsto prim atTop (𝓝 (-(1/2):ℝ)):=by
  have T:Tendsto (fun x:ℝ=>√(1-(x⁻¹)^2)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (continuous_sqrt.tendsto (1-0^2:ℝ)).comp (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.pow 2))
  have H: Tendsto (fun x:ℝ=> -1/(1+√(1-x⁻¹^2))) atTop (𝓝 (-(1/2):ℝ)):=by
    convert (tendsto_const_nhds (x:=(-1:ℝ))).div (T.const_add (1:ℝ)) (by norm_num) using 1 <;> norm_num
  apply H.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using (prim_stable hx).symm
private lemma lower {z r:ℝ} (hz:0<z) (hr:0<r) (le:z≤r):prim (chord z r 0 0)= -(z^2+r^2)/(2*r^2):=by
  have Q:0≤r^2-z^2:=by nlinarith only [sq_nonneg (r-z),mul_nonneg (sub_nonneg.mpr le) hz.le]
  have D:d (chord z r 0 0)=(r^2-z^2)/(2*z*r):=by
    have e:chord z r 0 0^2-1=((r^2-z^2)/(2*z*r))^2:=by unfold chord;field_simp [hz.ne',hr.ne'];ring
    rw [d,e,sqrt_sq (div_nonneg Q (by positivity))]
  unfold prim;rw [D,chord];field_simp [hz.ne',hr.ne'] <;> ring
lemma Ksymm (z r t u:ℝ):K z r t u=K r z t u:=by
  have Q:chord z r t u=chord r z t u:=by unfold chord;ring
  unfold K;rw [Q];ring
private lemma radial_total {z r:ℝ} (hz:0<z) (hr:0<r) (le:z≤r):
    (∫ s in Ioi (0:ℝ),s*K z r s 0)=z^4/(8*π):=by
  let V:=fun s:ℝ=>prim (chord z r s 0)
  have D (s:ℝ) (hs:0<s):HasDerivAt V ((4*π/(z^2*r^2))*(s*K z r s 0)) s:=by
    have A:=chord_pos hz hr (u:=0) (t:=s) (by positivity)
    change HasDerivAt (fun w=>prim (chord z r w 0)) _ s
    have E:F (chord z r s 0)*X₁ z r s=(4*π/(z^2*r^2))*(s*K z r s 0):=by unfold X₁ K;field_simp [hz.ne',hr.ne',pi_ne_zero] <;> ring
    rw [←E];exact (pder A).comp (h:=fun w=>chord z r w 0) s (xderiv hz hr s 0)
  have C:Continuous V:=by unfold V prim d chord;fun_prop
  have U:Tendsto V atTop (𝓝 (-(1/2):ℝ)):=by
    apply prim_top.comp
    have E (s:ℝ):chord z r s 0=(z^2+r^2+s^2)/(2*z*r):=by simp [chord]
    simp_rw [E];exact ((tendsto_atTop_add_const_left atTop (z^2+r^2) (tendsto_pow_atTop (by decide:(2:ℕ)≠0))).atTop_div_const (by positivity))
  have pos (s:ℝ) (hs:0<s):0≤ (4*π/(z^2*r^2))*(s*K z r s 0):=by
    have A:=Fpos (chord_pos hz hr (u:=0) (t:=s) (by positivity))
    unfold K;positivity
  have H:=integral_Ioi_of_hasDerivAt_of_nonneg (a:=(0:ℝ)) C.continuousAt.continuousWithinAt D pos U
  rw [integral_const_mul] at H
  dsimp only [V] at H;rw [lower hz hr le] at H
  field_simp [hz.ne',hr.ne',pi_ne_zero] at H ⊢;nlinarith only [H]
private theorem plane_when_le {z r:ℝ} (hz:0<z) (hr:0<r) (le:z≤r):
    (∫ p:ℝ×ℝ,K z r p.1 p.2)=z^4/4:=by
  rw [←integral_comp_polarCoord_symm,polarCoord_target]
  have R (p:ℝ×ℝ):p.1 • K z r (polarCoord.symm p).1 (polarCoord.symm p).2=
     (p.1*K z r p.1 0)*(fun _:ℝ=>1) p.2:=by
    simp only [polarCoord_symm_apply,smul_eq_mul,mul_one,K,chord]
    rw [mul_pow,mul_pow];simp only [zero_pow (by decide:(2:ℕ)≠0),add_zero]
    rw [show z^2+r^2+p.1^2*cos p.2^2+p.1^2*sin p.2^2=z^2+r^2+p.1^2 by nlinarith only [congrArg (fun x:ℝ=>p.1^2*x) (cos_sq_add_sin_sq p.2)]]
  simp_rw [R];rw [Measure.volume_eq_prod,setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun s:ℝ=>s*K z r s 0) (fun _:ℝ=>1),radial_total hz hr le,integral_const]
  simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])];field_simp [pi_ne_zero];ring
theorem exact_zero_mode {z r:ℝ} (hz:0<z) (hr:0<r):
    (∫ p:ℝ×ℝ,K z r p.1 p.2)=EinsteinShear.green z r:=by
  rcases le_total z r with le|le
  · rw [plane_when_le hz hr le,EinsteinShear.green,min_eq_left (by gcongr)]
  · simp_rw [Ksymm z r];rw [plane_when_le hr hz le,EinsteinShear.green,min_eq_right (by gcongr)]
end AdS5CFT4.Protected.Witten.ShearChord
#print axioms AdS5CFT4.Protected.Witten.ShearChord.exact_zero_mode
