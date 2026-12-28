import AdS5CFT4.Gauge.ShearComplexMatching
import AdS5CFT4.Gauge.ShearRealGlobalChart
/-! The actual Euclidean solution in one geometric inverse radius.
Both charts produce φ_s=s³J/f, J_s=Q²φ/(fs³). -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (clip)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
attribute [local irreducible] cBand boundaryPairC ingoingC
def physicalVectorC (ω:ℂ) (s:ℝ) (W:UP):UP:=
  ((s:ℂ)^3/(black s:ℂ)*W.2,ω^2/((black s:ℂ)*(s:ℂ)^3)*W.1)
def uvChartC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) (s:ℝ):UP:=
  boundaryPairC M (s/(cBand ω h).a)
def horChartC (ω:ℂ) (h:0<ω.re) (s:ℝ):UP:=
  horPairC ω h ((s-(cBand ω h).a)/width (cBand ω h))
theorem uvChartC_d {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) {s:ℝ} (q:s∈Ioo (0:ℝ) (cBand ω h).a):
    HasDerivAt (uvChartC M) (physicalVectorC ω s (uvChartC M s)) s:=by
  let B:=cBand ω h
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (uvChartC M) _ s:=(boundary_solvesC M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorC ω B (s/B.a) (boundaryPairC M (s/B.a))=physicalVectorC ω s (boundaryPairC M (s/B.a))
  unfold uvVectorC physicalVectorC;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem horPairC_d {ω:ℂ} (h:0<ω.re) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (horPairC ω h) ((speed (cBand ω h) t*(rad (cBand ω h) t)^3:ℝ)*canonicalC ω h t,
      ω^2*(speed (cBand ω h) t:ℂ)*tensorC ω h t/(rad (cBand ω h) t:ℂ)^3) t:=
  (tensorC_d h ht).prodMk (canonicalC_d h ht)
theorem horChartC_d {ω:ℂ} (h:0<ω.re) {s:ℝ} (q:s∈Ioo (cBand ω h).a 1):
    HasDerivAt (horChartC ω h) (physicalVectorC ω s (horChartC ω h s)) s:=by
  let B:=cBand ω h
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (horChartC ω h) _ s:=(horPairC_d h T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•_ = physicalVectorC ω s (horPairC ω h ((s-B.a)/width B))
  unfold physicalVectorC horPairC speed
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩)]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr w.ne'] <;>ring
theorem uvChartC_contAt {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) {s:ℝ} (p:0<s):
    ContinuousAt (uvChartC M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/(cBand ω h).a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (boundaryPairC M) (s/(cBand ω h).a):=boundary_contC M (div_pos p (band_a_pos (cBand ω h)))
  unfold uvChartC
  exact C.comp' (f:=fun x:ℝ=>x/(cBand ω h).a) (x:=s) R
theorem horPairC_cont (ω:ℂ) (h:0<ω.re):ContinuousOn (horPairC ω h) (Ico (0:ℝ) 1):=by
  let B:=cBand ω h
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (envlC ω h) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (halfDC ω B) (Ico (0:ℝ) 1):=by
    intro t ht
    have p:=rad_interior B ht.2
    have C:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp R.continuousAt
    exact (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp C).const_mul (-ω))).continuousWithinAt
  have Z:ContinuousOn (envPrimeC ω h) (Ico (0:ℝ) 1):=(growTailC_cont h B (ingoingC ω h)).neg.mono Ico_subset_Icc_self
  have U:ContinuousOn (waveC ω h) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (momentumC ω h) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (-(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem horChartC_cont (ω:ℂ) (h:0<ω.re):ContinuousOn (horChartC ω h) (Ico (cBand ω h).a 1):=by
  have D:Continuous (fun x:ℝ=>(x-(cBand ω h).a)/width (cBand ω h)):=(continuous_id.sub continuous_const).div_const _
  exact (horPairC_cont ω h).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem meetC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):uvChartC M (cBand ω h).a=horChartC ω h (cBand ω h).a:=by
  unfold uvChartC horChartC
  rw [div_self (band_a_pos (cBand ω h)).ne',sub_self,zero_div]
  unfold boundaryPairC
  exact M.matching
#print axioms uvChartC_d
#print axioms horChartC_d
#print axioms meetC
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
