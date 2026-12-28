import AdS5CFT4.Gauge.TensorStaticOperator
/-! Actual normalized static tensor field for 0≤p=k²≤1 via a
genuine contraction. Horizon regular current is imposed by the
integral law, UV source by the primitive at s=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
def staticStep (p:ℝ):Hop:=-(p:ℂ)•staticOp
theorem staticStep_bound {p:ℝ} (hp:0≤p):‖staticStep p‖≤p/2:=by
  unfold staticStep
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left staticOp_norm hp).trans_eq (by ring)
def staticMode (p:ℝ):S:=Ring.inverse (1-staticStep p) (ContinuousMap.const _ 1)
theorem staticMode_fixed {p:ℝ} (h:p∈Icc (0:ℝ) 1):
    staticMode p=ContinuousMap.const _ 1+staticStep p (staticMode p):=by
  let T:=staticStep p
  have b:‖T‖<1:=(staticStep_bound h.1).trans_lt (by linarith [h.2])
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T b];exact (Units.oneSub T b).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:staticMode p-T (staticMode p)=ContinuousMap.const _ 1:=E
  exact sub_eq_iff_eq_add.mp A
theorem mode_cap {p:ℝ} (h:p∈Icc (0:ℝ) 1):‖staticMode p‖≤2:=by
  have A:‖staticMode p‖≤1+(p/2)*‖staticMode p‖:=by
    nth_rw 1 [staticMode_fixed h]
    refine (norm_add_le _ _).trans ?_
    have B:‖staticStep p (staticMode p)‖≤(p/2)*‖staticMode p‖:=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (staticStep_bound h.1) (norm_nonneg _))
    simpa using add_le_add (show ‖ContinuousMap.const (Seg) (1:ℂ)‖≤1 by simp) B
  have H:=mul_le_mul_of_nonneg_right h.2 (norm_nonneg (staticMode p))
  nlinarith
def staticField (p s:ℝ):ℂ:=extn (staticMode p) s
def staticCurrent (p s:ℝ):ℂ:=-(p:ℂ)*innerTail (staticMode p) s
theorem field_law {p:ℝ} (h:p∈Icc (0:ℝ) 1) {s:ℝ} (hs:s∈Icc (0:ℝ) 1):
    staticField p s=1-(p:ℂ)*accumulated (staticMode p) s:=by
  let x:Seg:=⟨s,hs⟩
  have V:=congrArg (fun U:S=>U x) (staticMode_fixed h)
  rw [show staticField p s=staticMode p x from ext_val _ x]
  change staticMode p x=1+(-(p:ℂ))*accumulated (staticMode p) s at V
  linear_combination V
theorem static_field_d {p:ℝ} (h:p∈Icc (0:ℝ) 1) {s:ℝ} (hs:s∈Ioo (0:ℝ) 1):
    HasDerivAt (staticField p) ((s^3/black s:ℝ)*staticCurrent p s) s:=by
  have A:=((accumulated_d (staticMode p) hs).const_mul (-(p:ℂ))).const_add 1
  have V:HasDerivAt (fun t=>1+(-(p:ℂ))*accumulated (staticMode p) t) ((s^3/black s:ℝ)*staticCurrent p s) s:=by
    apply A.congr_deriv
    unfold staticDensity staticCurrent;rw [if_pos hs];ring
  apply V.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [field_law h (Ioo_subset_Icc_self ht)];ring
theorem static_current_d (p:ℝ) {s:ℝ} (hs:s∈Ioo (0:ℝ) 1):
    HasDerivAt (staticCurrent p) ((p:ℂ)*staticField p s/(s:ℂ)^3) s:=by
  apply ((inner_tail_d (staticMode p) hs).const_mul (-(p:ℂ))).congr_deriv
  unfold innerFn staticField;ring
def staticPair (p s:ℝ):UP:=(staticField p s,staticCurrent p s)
theorem actual_static_solves (k:ℝ) (h:k^2≤1):Solves 0 k (staticPair (k^2)):=by
  intro s hs
  have p:k^2∈Icc (0:ℝ) 1:=⟨sq_nonneg _,h⟩
  apply (static_field_d p hs).prodMk (static_current_d (k^2) hs) |>.congr_deriv
  unfold staticPair canonicalRow
  ext1 <;>simp only [Prod.fst,Prod.snd,zero_pow (by norm_num:2≠0),zero_div,zero_add] <;>push_cast <;>ring
theorem static_source {p:ℝ} (h:p∈Icc (0:ℝ) 1):
    Tendsto (staticField p) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have A:staticField p 0=1:=by rw [field_law h (by norm_num)];simp [accumulated]
  rw [←A]
  exact ((ext_cont (staticMode p)).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem static_current_horizon (p:ℝ):Tendsto (staticCurrent p) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun s:ℝ=>‖staticMode p‖*((1/s^2-1)/2)) 1:=
    continuousAt_const.mul (((continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)).sub continuousAt_const).div_const 2)
  have T:Tendsto (fun s:ℝ=>‖staticMode p‖*((1/s^2-1)/2)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have H:Tendsto (fun s=>innerTail (staticMode p) s) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply squeeze_zero_norm' _ T
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s p q
    exact inner_bound _ q p.le
  change Tendsto (fun s=>-(p:ℂ)*innerTail (staticMode p) s) _ _
  simpa only [mul_zero] using H.const_mul (-(p:ℂ))
theorem static_field_small {p:ℝ} (h:p∈Icc (0:ℝ) 1) {s:ℝ} (hs:s∈Icc (0:ℝ) 1):
    ‖staticField p s-1‖≤p*s^2/2:=by
  rw [field_law h hs,show 1-(p:ℂ)*accumulated (staticMode p) s-1= -( (p:ℂ)*accumulated (staticMode p) s) by ring,
    norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  have A:=mul_le_mul_of_nonneg_left (accumulated_small (staticMode p) hs) h.1
  refine A.trans ?_
  nlinarith [mul_nonneg h.1 (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (mode_cap h)))]
#print axioms actual_static_solves
#print axioms static_source
#print axioms static_current_horizon
#print axioms static_field_small
end AdS5CFT4.Gauge.TensorMomentum.Static
