import AdS5CFT4.Gauge.ShearEuclMatching
import AdS5CFT4.Gauge.ShearRealGlobalChart
/-! The actual Euclidean solution in one geometric inverse radius.
Both charts produce φ_s=s³J/f, J_s=Q²φ/(fs³). -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (clip)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
attribute [local irreducible] narrow boundaryPairE ingoingE
def physicalVectorE (ω s:ℝ) (W:UP):UP:=
  ((s:ℂ)^3/(black s:ℂ)*W.2,(ω:ℂ)^2/((black s:ℂ)*(s:ℂ)^3)*W.1)
def uvChartE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) (s:ℝ):UP:=
  boundaryPairE M (s/(narrow ω h).a)
def horChartE (ω:ℝ) (h:0<ω) (s:ℝ):UP:=
  horPairE ω h ((s-(narrow ω h).a)/width (narrow ω h))
theorem uvChartE_d {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) {s:ℝ} (q:s∈Ioo (0:ℝ) (narrow ω h).a):
    HasDerivAt (uvChartE M) (physicalVectorE ω s (uvChartE M s)) s:=by
  let B:=narrow ω h
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (uvChartE M) _ s:=(boundary_solvesE M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorE ω B (s/B.a) (boundaryPairE M (s/B.a))=physicalVectorE ω s (boundaryPairE M (s/B.a))
  unfold uvVectorE physicalVectorE;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem horPairE_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (horPairE ω h) ((speed (narrow ω h) t*(rad (narrow ω h) t)^3:ℝ)*canonicalE ω h t,
      (ω:ℂ)^2*(speed (narrow ω h) t:ℂ)*tensorE ω h t/(rad (narrow ω h) t:ℂ)^3) t:=
  (tensorE_d h ht).prodMk (canonicalE_d h ht)
theorem horChartE_d {ω:ℝ} (h:0<ω) {s:ℝ} (q:s∈Ioo (narrow ω h).a 1):
    HasDerivAt (horChartE ω h) (physicalVectorE ω s (horChartE ω h s)) s:=by
  let B:=narrow ω h
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (horChartE ω h) _ s:=(horPairE_d h T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•_ = physicalVectorE ω s (horPairE ω h ((s-B.a)/width B))
  unfold physicalVectorE horPairE speed
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩)]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr w.ne'] <;>ring
theorem uvChartE_contAt {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) {s:ℝ} (p:0<s):
    ContinuousAt (uvChartE M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/(narrow ω h).a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (boundaryPairE M) (s/(narrow ω h).a):=boundary_contE M (div_pos p (band_a_pos (narrow ω h)))
  unfold uvChartE
  exact C.comp' (f:=fun x:ℝ=>x/(narrow ω h).a) (x:=s) R
theorem horPairE_cont (ω:ℝ) (h:0<ω):ContinuousOn (horPairE ω h) (Ico (0:ℝ) 1):=by
  let B:=narrow ω h
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (envlE ω h) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (fun t=>(halfD ω B t:ℂ)) (Ico (0:ℝ) 1):=by
    intro t ht
    have p:=rad_interior B ht.2
    have C:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp R.continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp (C.const_mul (-ω)))).continuousWithinAt
  have Z:ContinuousOn (envPrimeE ω h) (Ico (0:ℝ) 1):=(growTail_cont h B (ingoingE ω h)).neg.mono Ico_subset_Icc_self
  have U:ContinuousOn (waveE ω h) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (momentumE ω h) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (-(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem horChartE_cont (ω:ℝ) (h:0<ω):ContinuousOn (horChartE ω h) (Ico (narrow ω h).a 1):=by
  have D:Continuous (fun x:ℝ=>(x-(narrow ω h).a)/width (narrow ω h)):=(continuous_id.sub continuous_const).div_const _
  exact (horPairE_cont ω h).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem meetE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):uvChartE M (narrow ω h).a=horChartE ω h (narrow ω h).a:=by
  unfold uvChartE horChartE
  rw [div_self (band_a_pos (narrow ω h)).ne',sub_self,zero_div]
  unfold boundaryPairE
  exact M.matching
#print axioms uvChartE_d
#print axioms horChartE_d
#print axioms meetE
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
