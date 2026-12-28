import AdS5CFT4.Gauge.TensorMomentumJostEquation
import AdS5CFT4.Gauge.ShearComplexHorizon
/-! Actual damped nonzero-k ingoing horizon chart and original
canonical equation; its regular leading coefficient and zero work
endpoint are independently verified. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
def kHorPair (k:ℝ) (q:ℂ) (h:0<q.re) (t:ℝ):UP:=
  fromOptical (narrowK k q h) (kWave k q h) (kMomentum k q h) t
def kHorChart (k:ℝ) (q:ℂ) (h:0<q.re) (s:ℝ):UP:=
  kHorPair k q h ((s-(narrowK k q h).a)/width (narrowK k q h))
theorem kHorChart_d (k:ℝ) {q:ℂ} (h:0<q.re) {s:ℝ} (p:s∈Ioo (narrowK k q h).a 1):
    HasDerivAt (kHorChart k q h) (canonicalRow q k s (kHorChart k q h s)) s:=by
  let B:=narrowK k q h
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr p.1) w,(div_lt_one w).mpr (by unfold width;linarith [p.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by
    simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (kHorChart k q h) _ s:=(kCanonical_row k h T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  unfold kHorChart
  change (1/width B:ℝ)•((width B:ℝ)•canonicalRow q k (rad B ((s-B.a)/width B)) (kHorPair k q h ((s-B.a)/width B)))=_
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨p.1.le,p.2⟩),smul_smul,one_div_mul_cancel w.ne',one_smul]
theorem kHorPair_cont (k:ℝ) (q:ℂ) (h:0<q.re):
    ContinuousOn (kHorPair k q h) (Ico (0:ℝ) 1):=by
  let B:=narrowK k q h
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (kEnv k q h) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (halfDC q B) (Ico (0:ℝ) 1):=by
    intro t ht
    have p:=rad_interior B ht.2
    have C:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp R.continuousAt
    exact (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp C).const_mul (-q))).continuousWithinAt
  have Z:ContinuousOn (kPrime k q h) (Ico (0:ℝ) 1):=(growTailC_cont h B (weightMap k B*tensorMode k q h)).neg.mono Ico_subset_Icc_self
  have U:ContinuousOn (kWave k q h) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (kMomentum k q h) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (-q)).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem kHorChart_cont (k:ℝ) (q:ℂ) (h:0<q.re):
    ContinuousOn (kHorChart k q h) (Ico (narrowK k q h).a 1):=by
  have D:Continuous (fun x:ℝ=>(x-(narrowK k q h).a)/width (narrowK k q h)):=(continuous_id.sub continuous_const).div_const _
  exact (kHorPair_cont k q h).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem kEnv_limit (k:ℝ) {q:ℂ} (h:0<q.re):
    Tendsto (fun s=>kEnv k q h ((s-(narrowK k q h).a)/width (narrowK k q h))) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have N:Tendsto (kEnv k q h) (𝓝 (1:ℝ)) (𝓝 1):=by
    have M:Continuous (kEnv k q h):=ext_cont _
    simpa only [kMode_horizon] using (M.continuousAt (x:=(1:ℝ))).tendsto
  exact N.comp (Euclidean.coord_horizon _)
theorem kPrime_limit (k:ℝ) {q:ℂ} (h:0<q.re):
    Tendsto (fun s=>kPrime k q h ((s-(narrowK k q h).a)/width (narrowK k q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=narrowK k q h
  let U:=weightMap k B*tensorMode k q h
  have N:=((growTailC_cont h B U) 1 (by norm_num)).tendsto.neg
  change Tendsto (kPrime k q h) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (-(growTailC q B U 1))) at N
  simp only [growTailC,tail_end,mul_zero,neg_zero] at N
  exact N.comp (Euclidean.coord_horizon_within _)
theorem kHor_scaled (k:ℝ) {q:ℂ} (h:0<q.re):
    Tendsto (fun s=>Complex.exp (q*(T s:ℂ))*(kHorChart k q h s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  let B:=narrowK k q h
  let t:=fun s:ℝ=>(s-B.a)/width B
  have C:Continuous (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)
  have A:Tendsto (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have K:=A.mul (kEnv_limit k h);simp only [mul_one] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
  have r:=horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)
  unfold kHorChart kHorPair fromOptical kWave
  change (↑(s*Real.sqrt s):ℂ)*kEnv k q h (t s)=Complex.exp (q*(T s:ℂ))*(↑(scale B (t s))*(halfDC q B (t s)*kEnv k q h (t s)))
  have E':Complex.exp (q*(T s:ℂ))*halfDC q B (t s)=1:=by
    unfold halfDC t;rw [r,←Complex.exp_add];simp
  rw [show scale B (t s)=s*Real.sqrt s by unfold scale t;rw [r]]
  linear_combination -(↑(s*Real.sqrt s):ℂ)*kEnv k q h (t s)*E'
theorem kHor_optical_decay (k:ℝ) {q:ℂ} (h:0<q.re):
    Tendsto (fun s=>kWave k q h ((s-(narrowK k q h).a)/width (narrowK k q h))) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>kMomentum k q h ((s-(narrowK k q h).a)/width (narrowK k q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=narrowK k q h
  let t:=fun s:ℝ=>(s-B.a)/width B
  have D:=halfC_decay h
  have E:Tendsto (fun s=>halfDC q B (t s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
    unfold halfDC t;rw [horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)]
  constructor
  · simpa only [kWave,zero_mul] using E.mul (kEnv_limit k h)
  · simpa only [kMomentum,zero_mul] using E.mul (((kEnv_limit k h).const_mul (-q)).add (kPrime_limit k h))
theorem kHor_decay (k:ℝ) {q:ℂ} (h:0<q.re):
    Tendsto (fun s=>(kHorChart k q h s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>(kHorChart k q h s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=narrowK k q h
  obtain ⟨W,P⟩:=kHor_optical_decay k h
  have R:=rad_cont B
  have S:Continuous (scale B):=R.mul (Real.continuous_sqrt.comp R)
  have I':Continuous (invScale B):=continuous_const.div S (fun t=>(scale_pos B t).ne')
  have M':Continuous (mix B):=continuous_const.mul (((continuous_const.sub (R.pow 4)).mul (Real.continuous_sqrt.comp R)).div (R.pow 3) (fun t=>pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne'))
  have A:=((Complex.continuous_ofReal.comp S).continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have I0:=((Complex.continuous_ofReal.comp I').continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have M0:=((Complex.continuous_ofReal.comp M').continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have F:=A.mul W;have J:=(I0.mul P).add (M0.mul W)
  simp only [mul_zero,add_zero] at F J
  exact ⟨F,J⟩
#print axioms kHorChart_d
#print axioms kHor_scaled
#print axioms kHor_decay
end AdS5CFT4.Gauge.TensorMomentum

