import AdS5CFT4.Gauge.RenyiDisplacementGeometry
import AdS5CFT4.Localization.ReplicaBlackHole
/-! Bind the original normalized Ricci jets to literal ordinary
derivatives of the physical diagonal metric. Reuse the already
checked hyperbolic f and its true first/second derivatives; no
independent assumption of the replica background lapse. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real Matrix AdS5CFT4.Localization.ReplicaBlackHole
def physical(m:ℝ)(k kd kdd:ℝ→ℝ)(amp r τ ρ:ℝ):Jet:=
  shapeJet r ρ (f m r) (fd m r) (fdd m r) (k r) (kd r) (kdd r) τ amp
def halfLog(m:ℝ)(k:ℝ→ℝ)(amp r τ ρ:ℝ)(i:I):ℝ:=
  (![ -log (f m r)/2,log (f m r)/2,log r-log ρ,
     log r-log ρ+amp*k r*ρ*cos τ,
     log r-log ρ-amp*k r*ρ*cos τ]:I→ℝ) i
theorem actual_metric {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}
    (hr:0<r)(hu:0<ρ)(hf:0<f m r)(i:I):
    g (physical m k kd kdd amp r τ ρ) i=exp (2*halfLog m k amp r τ ρ i):=by
  have A:exp (2*(log r-log ρ))=r^2/ρ^2:=by
    rw [show 2*(log r-log ρ)=(log r+log r)-(log ρ+log ρ) by ring,exp_sub,exp_add,exp_add,exp_log hr,exp_log hu]
    ring
  fin_cases i
  · change (f m r)⁻¹=exp (2*(-log (f m r)/2))
    rw [show 2*(-log (f m r)/2)= -log (f m r) by ring,exp_neg,exp_log hf]
  · change f m r=exp (2*(log (f m r)/2))
    rw [show 2*(log (f m r)/2)=log (f m r) by ring,exp_log hf]
  · exact A.symm
  · change r^2/ρ^2*exp (2*amp*k r*ρ*cos τ)=exp (2*(log r-log ρ+amp*k r*ρ*cos τ))
    rw [show 2*(log r-log ρ+amp*k r*ρ*cos τ)=2*(log r-log ρ)+2*amp*k r*ρ*cos τ by ring,exp_add,A]
  · change r^2/ρ^2/exp (2*amp*k r*ρ*cos τ)=exp (2*(log r-log ρ-amp*k r*ρ*cos τ))
    rw [show 2*(log r-log ρ-amp*k r*ρ*cos τ)=2*(log r-log ρ)-2*amp*k r*ρ*cos τ by ring,exp_sub,A]

lemma radial_log_jet {m r:ℝ}(hr:0<r)(hf:0<f m r):
    HasDerivAt (fun r=>log (f m r)/2) (fd m r/(2*f m r)) r:=by
  apply (((f_der hr m).log hf.ne').div_const 2).congr_deriv
  ring
lemma radial_log_second {m r:ℝ}(hr:0<r)(hf:0<f m r):
    HasDerivAt (fun r=>fd m r/(2*f m r))
      (fdd m r/(2*f m r)-(fd m r)^2/(2*(f m r)^2)) r:=by
  apply ((fd_der hr m).div ((f_der hr m).const_mul 2) (by positivity)).congr_deriv
  field_simp [hf.ne'] <;>ring

theorem measured_radial_D {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}
    (hr:0<r)(hf:0<f m r)(K:HasDerivAt k (kd r) r)(i:I):
    HasDerivAt (fun r=>halfLog m k amp r τ ρ i)
      (D (physical m k kd kdd amp r τ ρ) 0 i) r:=by
  have F:=radial_log_jet hr hf
  have R:HasDerivAt (fun r=>log r-log ρ) (1/r) r:=by
    simpa [one_div] using (hasDerivAt_log hr.ne').sub_const (log ρ)
  have U:=((K.const_mul amp).mul_const ρ).mul_const (cos τ)
  fin_cases i
  · change HasDerivAt (fun r=> -log (f m r)/2) (-(fd m r)/(2*f m r)) r
    convert F.neg using 1 <;> first | funext x;simp only [Pi.neg_apply];ring | ring
  · exact F
  · exact R
  · exact R.add U
  · exact R.sub U
theorem measured_radial_DD {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}
    (hr:0<r)(hf:0<f m r)(K:HasDerivAt kd (kdd r) r)(i:I):
    HasDerivAt (fun r=>D (physical m k kd kdd amp r τ ρ) 0 i)
      (DD (physical m k kd kdd amp r τ ρ) 0 i) r:=by
  have F:=radial_log_second hr hf
  have R:HasDerivAt (fun r:ℝ=>1/r) (-1/r^2) r:=by
    convert (hasDerivAt_inv hr.ne') using 1 <;>simp [one_div,neg_div]
  have U:=((K.const_mul amp).mul_const ρ).mul_const (cos τ)
  fin_cases i
  · change HasDerivAt (fun r=> -fd m r/(2*f m r)) (-(fdd m r/(2*f m r)-(fd m r)^2/(2*(f m r)^2))) r
    convert F.neg using 1 <;> first | funext x;simp only [Pi.neg_apply];ring | ring
  · exact F
  · exact R
  · exact R.add U
  · exact R.sub U
theorem measured_time_D {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}(i:I):
    HasDerivAt (fun τ=>halfLog m k amp r τ ρ i)
      (D (physical m k kd kdd amp r τ ρ) 1 i) τ:=by
  have S:HasDerivAt (fun τ=>amp*k r*ρ*cos τ) (-amp*k r*ρ*sin τ) τ:=by
    convert (hasDerivAt_cos τ).const_mul (amp*k r*ρ) using 1 <;>ring
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact S.const_add _
  · exact S.const_sub _
theorem measured_time_DD {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}(i:I):
    HasDerivAt (fun τ=>D (physical m k kd kdd amp r τ ρ) 1 i)
      (DD (physical m k kd kdd amp r τ ρ) 1 i) τ:=by
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_sin τ).const_mul (-amp*k r*ρ)
  · convert (hasDerivAt_sin τ).const_mul (amp*k r*ρ) using 1 <;>simp [D,DD,physical,shapeJet]
theorem measured_rho_D {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}(hu:0<ρ)(i:I):
    HasDerivAt (fun ρ=>halfLog m k amp r τ ρ i)
      (D (physical m k kd kdd amp r τ ρ) 2 i) ρ:=by
  have R:HasDerivAt (fun ρ=>log r-log ρ) (-1/ρ) ρ:=by
    convert ((hasDerivAt_log hu.ne').const_sub (log r)) using 1 <;>simp [one_div,neg_div]
  have U:HasDerivAt (fun ρ=>amp*k r*ρ*cos τ) (amp*k r*cos τ) ρ:=by
    simpa using (((hasDerivAt_id ρ).const_mul (amp*k r)).mul_const (cos τ))
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact R
  · exact R.add U
  · exact R.sub U
theorem measured_rho_DD {m r τ ρ amp:ℝ}{k kd kdd:ℝ→ℝ}(hu:0<ρ)(i:I):
    HasDerivAt (fun ρ=>D (physical m k kd kdd amp r τ ρ) 2 i)
      (DD (physical m k kd kdd amp r τ ρ) 2 i) ρ:=by
  have R:HasDerivAt (fun ρ:ℝ=> -1/ρ) (1/ρ^2) ρ:=by
    convert ((hasDerivAt_inv hu.ne').neg) using 1 <;>first | funext x;simp [one_div,neg_div] | simp [one_div,neg_div]
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact R
  · change HasDerivAt (fun ρ=> -1/ρ+amp*k r*cos τ) (1/ρ^2+0) ρ
    simpa using R.add_const (amp*k r*cos τ)
  · change HasDerivAt (fun ρ=> -1/ρ-amp*k r*cos τ) (1/ρ^2-0) ρ
    simpa using R.sub_const (amp*k r*cos τ)

#print axioms actual_metric
#print axioms measured_radial_DD
#print axioms measured_time_DD
#print axioms measured_rho_DD
end AdS5CFT4.Gauge.RenyiDisplacement
