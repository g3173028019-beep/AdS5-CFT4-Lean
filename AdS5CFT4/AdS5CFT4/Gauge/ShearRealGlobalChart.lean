import AdS5CFT4.Gauge.ShearRealScattering
/-! Convert the two independently constructed and matched finite
radial charts to the same physical geometric inverse radius s.
Their actual canonical first-order row is now identical. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter
open AdS5CFT4.Gauge.ShearVolterra (clip)
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
attribute [local irreducible] narrow boundaryPair ingoing
def physicalVector (ω s:ℝ) (W:UP):UP:=
  ((s:ℂ)^3/(black s:ℂ)*W.2,-(ω:ℂ)^2/((black s:ℂ)*(s:ℂ)^3)*W.1)
def uvChart {ω:ℝ} {h:0<ω} (M:Scattering ω h) (s:ℝ):UP:=
  boundaryPair M (s/(narrow ω h).a)
def horChart (ω:ℝ) (h:0<ω) (s:ℝ):UP:=
  horPair ω h ((s-(narrow ω h).a)/width (narrow ω h))
theorem uvChart_d {ω:ℝ} {h:0<ω} (M:Scattering ω h) {s:ℝ} (q:s∈Ioo (0:ℝ) (narrow ω h).a):
    HasDerivAt (uvChart M) (physicalVector ω s (uvChart M s)) s:=by
  let B:=narrow ω h
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (uvChart M) _ s:=(boundary_solves M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVector ω B (s/B.a) (boundaryPair M (s/B.a))=physicalVector ω s (boundaryPair M (s/B.a))
  unfold uvVector physicalVector;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem horPair_d {ω:ℝ} (h:0<ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (horPair ω h) ((speed (narrow ω h) t*(rad (narrow ω h) t)^3:ℝ)*canonical ω h t,
      -(ω:ℂ)^2*(speed (narrow ω h) t:ℂ)*tensor ω h t/(rad (narrow ω h) t:ℂ)^3) t:=
  (tensor_d h ht).prodMk (canonical_d h ht)
theorem horCoord {B:Band} {s:ℝ} (q:s∈Ico B.a 1):
    (s-B.a)/width B∈Ico (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr q.1) (width_pos B).le,(div_lt_one (width_pos B)).mpr (by unfold width;linarith [q.2])⟩
theorem horCoord_rad {B:Band} {s:ℝ} (q:s∈Ico B.a 1):rad B ((s-B.a)/width B)=s:=by
  have t:=horCoord q
  have e:(clip ((s-B.a)/width B):ℝ)=(s-B.a)/width B:=congrArg Subtype.val (projIcc_of_mem zero_le_one (show (s-B.a)/width B∈Icc (0:ℝ) 1 from ⟨t.1,t.2.le⟩))
  unfold rad;rw [e];field_simp [(width_pos B).ne'];ring
theorem horChart_d {ω:ℝ} (h:0<ω) {s:ℝ} (q:s∈Ioo (narrow ω h).a 1):
    HasDerivAt (horChart ω h) (physicalVector ω s (horChart ω h s)) s:=by
  let B:=narrow ω h
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (horChart ω h) _ s:=(horPair_d h T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•_ = physicalVector ω s (horPair ω h ((s-B.a)/width B))
  unfold physicalVector horPair speed
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩)]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr w.ne'] <;>ring
theorem uvChart_contAt {ω:ℝ} {h:0<ω} (M:Scattering ω h) {s:ℝ} (p:0<s):
    ContinuousAt (uvChart M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/(narrow ω h).a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (boundaryPair M) (s/(narrow ω h).a):=boundary_cont M (div_pos p (band_a_pos (narrow ω h)))
  unfold uvChart
  exact C.comp' (f:=fun x:ℝ=>x/(narrow ω h).a) (x:=s) R
theorem horPair_cont (ω:ℝ) (h:0<ω):ContinuousOn (horPair ω h) (Ico (0:ℝ) 1):=by
  let B:=narrow ω h
  have R:=rad_cont B
  have Q:=Real.continuous_sqrt.comp R
  have F:Continuous (fun t=>black (rad B t)):=continuous_const.sub (R.pow 4)
  have A:Continuous (scale B):=R.mul Q
  have I' :Continuous (invScale B):=continuous_const.div A (fun t=>(scale_pos B t).ne')
  have C:Continuous (mix B):=continuous_const.mul ((F.mul Q).div (R.pow 3) (fun t=> (show (rad B t)^3≠0 from pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne')))
  have E:ContinuousOn (envl ω h) (Ico (0:ℝ) 1):=(ext_cont _).continuousOn
  have P:ContinuousOn (phase ω B) (Ico (0:ℝ) 1):=fun t ht=>(band_phase_cont ht.2 ω B).continuousWithinAt
  have Z:= (envPrime_cont ω h).mono Ico_subset_Icc_self
  have U:ContinuousOn (wave ω h) (Ico (0:ℝ) 1):=P.mul E
  have V:ContinuousOn (momentum ω h) (Ico (0:ℝ) 1):=P.mul ((E.const_mul (I*(ω:ℂ))).add Z)
  exact (((Complex.continuous_ofReal.comp A).continuousOn).mul U).prodMk
    ((((Complex.continuous_ofReal.comp I').continuousOn).mul V).add (((Complex.continuous_ofReal.comp C).continuousOn).mul U))
theorem horChart_cont (ω:ℝ) (h:0<ω):ContinuousOn (horChart ω h) (Ico (narrow ω h).a 1):=by
  have D:Continuous (fun x:ℝ=>(x-(narrow ω h).a)/width (narrow ω h)):=(continuous_id.sub continuous_const).div_const _
  exact (horPair_cont ω h).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem meet {ω:ℝ} {h:0<ω} (M:Scattering ω h):uvChart M (narrow ω h).a=horChart ω h (narrow ω h).a:=by
  unfold uvChart horChart
  rw [div_self (band_a_pos (narrow ω h)).ne',sub_self,zero_div]
  unfold boundaryPair
  exact M.matching
#print axioms uvChart_d
#print axioms horChart_d
#print axioms meet
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

