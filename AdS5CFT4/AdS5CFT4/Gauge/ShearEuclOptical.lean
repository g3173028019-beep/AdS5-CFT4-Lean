import AdS5CFT4.Gauge.ShearEuclNonzero
import AdS5CFT4.Gauge.ShearSpectralFluxLimit
/-! Source-normalized actual real Euclidean fields on the stretched
optical half-line. All equations here use the original canonical
radial field rather than the variational minimizer by definition. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
def optR (Q x:ℝ):ℝ:=σ (x/Q)
theorem optR_d {Q x:ℝ} (h:0<Q) (p:0<x):HasDerivAt (optR Q) (black (optR Q x)/Q) x:=by
  have d:=(dσ (div_pos p h)).comp x ((hasDerivAt_id' x).div_const Q)
  apply d.congr_deriv;unfold optR;ring
theorem optR_pos {Q x:ℝ} (h:0<Q) (p:0<x):optR Q x∈exterior:=(inverse_spec (div_pos p h)).1
def optField {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (x:ℝ):ℝ:=(normalizedE M (optR Q x)).1.re
def optCurrent {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (x:ℝ):ℝ:=(normalizedE M (optR Q x)).2.re/Q^4
theorem normalizedE_row {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (hs:s∈exterior):
    HasDerivAt (normalizedE M) (physicalVectorE Q s (normalizedE M s)) s:=by
  apply ((actual_globalE M s hs).const_smul M.a⁻¹).congr_deriv
  unfold normalizedE physicalVectorE
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem optField_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {x:ℝ} (hx:0<x):
    HasDerivAt (optField M) ((y Q x)^3*optCurrent M x) x:=by
  have s:=optR_pos h hx
  have W:=normalizedE_row M s
  have D:HasDerivAt (fun s=>(normalizedE M s).1) (physicalVectorE Q (optR Q x) (normalizedE M (optR Q x))).1 (optR Q x):=by simpa using W.hasFDerivAt.fst.hasDerivAt
  have P:=D.scomp_of_eq x (optR_d h hx) (by rfl)
  apply (reCLM.hasFDerivAt.comp_hasDerivAt x P).congr_deriv
  have f:0<black (optR Q x):=bpos ⟨s.1.le,s.2⟩
  have C:((optR Q x:ℂ)^3/(black (optR Q x):ℂ))=(optR Q x^3/black (optR Q x):ℝ):=by push_cast;rfl
  unfold physicalVectorE
  rw [C];simp only [Complex.real_smul,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,optCurrent]
  change _=(Q*optR Q x)^3*((normalizedE M (optR Q x)).2.re/Q^4)
  field_simp [f.ne',h.ne'] <;>ring
theorem optCurrent_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {x:ℝ} (hx:0<x):
    HasDerivAt (optCurrent M) (wt Q x*optField M x) x:=by
  have s:=optR_pos h hx
  have W:=normalizedE_row M s
  have D:HasDerivAt (fun s=>(normalizedE M s).2) (physicalVectorE Q (optR Q x) (normalizedE M (optR Q x))).2 (optR Q x):=by simpa using W.hasFDerivAt.snd.hasDerivAt
  have P:=D.scomp_of_eq x (optR_d h hx) (by rfl)
  apply ((reCLM.hasFDerivAt.comp_hasDerivAt x P).div_const (Q^4)).congr_deriv
  have f:0<black (optR Q x):=bpos ⟨s.1.le,s.2⟩
  have C:((Q:ℂ)^2/((black (optR Q x):ℂ)*(optR Q x:ℂ)^3))=(Q^2/(black (optR Q x)*(optR Q x)^3):ℝ):=by push_cast;rfl
  unfold physicalVectorE
  rw [C];simp only [Complex.real_smul,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,optField]
  unfold wt
  change _=1/(Q*optR Q x)^3*(normalizedE M (optR Q x)).1.re
  field_simp [f.ne',s.1.ne',h.ne'] <;>ring
def remainderE {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (x:ℝ):ℝ:=optField M x-U x
theorem remainderE_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {x:ℝ} (hx:0<x):
    HasDerivAt (remainderE M) ((y Q x)^3*optCurrent M x-V x) x:=(optField_d M hx).sub (vacuum_wave hx).1
theorem thermal_current {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {x:ℝ} (hx:0<x):
    thermalFlux Q (remainderE M) x=optCurrent M x:=by
  rw [thermalFlux,(remainderE_d M hx).deriv]
  have r:0<y Q x:=(scaled_inverse h hx).1.1
  unfold wt;field_simp [r.ne'];ring
theorem actual_stationary {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {x:ℝ} (hx:0<x):
    HasDerivAt (thermalFlux Q (remainderE M)) (wt Q x*(U x+remainderE M x)) x:=by
  have D:HasDerivAt (optCurrent M) (wt Q x*(U x+remainderE M x)) x:=by
    apply (optCurrent_d M hx).congr_deriv;unfold remainderE;ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact thermal_current M ht
#print axioms actual_stationary
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

