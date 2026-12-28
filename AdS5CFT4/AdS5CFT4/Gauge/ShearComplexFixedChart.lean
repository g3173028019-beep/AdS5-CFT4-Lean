import AdS5CFT4.Gauge.ShearComplexFixedMatch
import AdS5CFT4.Gauge.ShearComplexGlobal
/-! Canonical physical chart matching for a fixed band, no frequency
dependent motion of the matching radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (clip)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
def fixedUVChart {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) (s:ℝ):UP:=
  fixedBoundaryPair M (s/J.band.a)
def fixedHorChart {ω:ℂ} (J:FixedJost ω) (s:ℝ):UP:=
  fixedHorPair J ((s-J.band.a)/width J.band)
theorem fixedUVChart_d {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) {s:ℝ} (q:s∈Ioo (0:ℝ) J.band.a):
    HasDerivAt (fixedUVChart M) (physicalVectorC ω s (fixedUVChart M s)) s:=by
  let B:=J.band
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (fixedUVChart M) _ s:=(fixedBoundary_solves M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorC ω B (s/B.a) (fixedBoundaryPair M (s/B.a))=physicalVectorC ω s (fixedBoundaryPair M (s/B.a))
  unfold uvVectorC physicalVectorC;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem fixedHorPair_d {ω:ℂ} (J:FixedJost ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fixedHorPair J) ((speed J.band t*(rad J.band t)^3:ℝ)*fixedCanonical J t,
      ω^2*(speed J.band t:ℂ)*fixedTensor J t/(rad J.band t:ℂ)^3) t:=
  (fixedTensor_d J ht).prodMk (fixedCanonical_d J ht)
theorem fixedHorChart_d {ω:ℂ} (J:FixedJost ω) {s:ℝ} (q:s∈Ioo J.band.a 1):
    HasDerivAt (fixedHorChart J) (physicalVectorC ω s (fixedHorChart J s)) s:=by
  let B:=J.band
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (fixedHorChart J) _ s:=(fixedHorPair_d J T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•_ = physicalVectorC ω s (fixedHorPair J ((s-B.a)/width B))
  unfold physicalVectorC fixedHorPair speed
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩)]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr w.ne'] <;>ring
theorem fixedUVChart_contAt {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) {s:ℝ} (p:0<s):
    ContinuousAt (fixedUVChart M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/J.band.a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (fixedBoundaryPair M) (s/J.band.a):=fixedBoundary_cont M (div_pos p (band_a_pos J.band))
  unfold fixedUVChart
  exact C.comp' (f:=fun x:ℝ=>x/J.band.a) (x:=s) R
theorem fixedHorPair_cont {ω:ℂ} (J:FixedJost ω):ContinuousOn (fixedHorPair J) (Ico (0:ℝ) 1):=by
  let B:=J.band
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (fixedEnvelope J) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (halfDC ω B) (Ico (0:ℝ) 1):=by
    intro t ht
    have p:=rad_interior B ht.2
    have C:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp R.continuousAt
    exact (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp C).const_mul (-ω))).continuousWithinAt
  have Z:ContinuousOn (fixedPrime J) (Ico (0:ℝ) 1):=(growTailC_cont J.pos B J.U).neg.mono Ico_subset_Icc_self
  have U:ContinuousOn (fixedWave J) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (fixedMomentum J) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (-(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem fixedHorChart_cont {ω:ℂ} (J:FixedJost ω):ContinuousOn (fixedHorChart J) (Ico J.band.a 1):=by
  have D:Continuous (fun x:ℝ=>(x-J.band.a)/width J.band):=(continuous_id.sub continuous_const).div_const _
  exact (fixedHorPair_cont J).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem fixedMeet {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):fixedUVChart M J.band.a=fixedHorChart J J.band.a:=by
  unfold fixedUVChart fixedHorChart
  rw [div_self (band_a_pos J.band).ne',sub_self,zero_div]
  unfold fixedBoundaryPair
  exact M.matching
#print axioms fixedUVChart_d
#print axioms fixedHorChart_d
#print axioms fixedMeet
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
