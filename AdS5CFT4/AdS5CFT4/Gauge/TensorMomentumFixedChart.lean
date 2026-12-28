import AdS5CFT4.Gauge.TensorMomentumFixedMatch
/-! Canonical physical chart matching for a fixed band, no frequency
dependent motion of the matching radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (clip)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
def kFixedUVChart {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J) (s:ℝ):UP:=
  kFixedBoundary M (s/J.band.a)
def kFixedHorChart {k:ℝ} {ω:ℂ} (J:KFixedJost k ω) (s:ℝ):UP:=
  kFixedHorPair J ((s-J.band.a)/width J.band)
theorem kFixedUVChart_d {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J) {s:ℝ} (q:s∈Ioo (0:ℝ) J.band.a):
    HasDerivAt (kFixedUVChart M) (canonicalRow ω k s (kFixedUVChart M s)) s:=by
  let B:=J.band
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (kFixedUVChart M) _ s:=(kFixedBoundary_row M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorK ω k B (s/B.a) (kFixedBoundary M (s/B.a))=canonicalRow ω k s (kFixedBoundary M (s/B.a))
  unfold uvVectorK canonicalRow;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem kFixedHorChart_d {k:ℝ} {ω:ℂ} (J:KFixedJost k ω) {s:ℝ} (q:s∈Ioo J.band.a 1):
    HasDerivAt (kFixedHorChart J) (canonicalRow ω k s (kFixedHorChart J s)) s:=by
  let B:=J.band
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (kFixedHorChart J) _ s:=(kFixedPair_d J T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•((width B:ℝ)•canonicalRow ω k (rad B ((s-B.a)/width B)) (kFixedHorPair J ((s-B.a)/width B)))=_
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩),smul_smul,one_div_mul_cancel w.ne',one_smul]
  rfl
theorem kFixedUVChart_contAt {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J) {s:ℝ} (p:0<s):
    ContinuousAt (kFixedUVChart M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/J.band.a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (kFixedBoundary M) (s/J.band.a):=kFixedBoundary_cont M (div_pos p (band_a_pos J.band))
  unfold kFixedUVChart
  exact C.comp' (f:=fun x:ℝ=>x/J.band.a) (x:=s) R
theorem kFixedHorPair_cont {k:ℝ} {ω:ℂ} (J:KFixedJost k ω):ContinuousOn (kFixedHorPair J) (Ico (0:ℝ) 1):=by
  let B:=J.band
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (kFixedEnv J) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (halfDC ω B) (Ico (0:ℝ) 1):=by
    intro t ht
    have p:=rad_interior B ht.2
    have C:ContinuousAt (fun x:ℝ=>T (rad B x)) t:=(dT ⟨by linarith [p.1],p.2⟩).continuousAt.comp R.continuousAt
    exact (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp C).const_mul (-ω))).continuousWithinAt
  have Z:ContinuousOn (kFixedPrime J) (Ico (0:ℝ) 1):=(growTailC_cont J.pos B (weightMap k B*J.U)).neg.mono Ico_subset_Icc_self
  have U:ContinuousOn (kFixedWave J) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (kFixedMomentum J) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (-(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem kFixedHorChart_cont {k:ℝ} {ω:ℂ} (J:KFixedJost k ω):ContinuousOn (kFixedHorChart J) (Ico J.band.a 1):=by
  have D:Continuous (fun x:ℝ=>(x-J.band.a)/width J.band):=(continuous_id.sub continuous_const).div_const _
  exact (kFixedHorPair_cont J).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem kFixedMeet {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J):kFixedUVChart M J.band.a=kFixedHorChart J J.band.a:=by
  unfold kFixedUVChart kFixedHorChart
  rw [div_self (band_a_pos J.band).ne',sub_self,zero_div]
  unfold kFixedBoundary
  exact M.matching
#print axioms kFixedUVChart_d
#print axioms kFixedHorChart_d
#print axioms kFixedMeet
end AdS5CFT4.Gauge.TensorMomentum
