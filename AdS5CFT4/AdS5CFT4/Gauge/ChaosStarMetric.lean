import AdS5CFT4.Gauge.ChaosStarOnShell
import AdS5CFT4.Gauge.BulkSoundMetricEinstein
import AdS5CFT4.Gauge.BulkSoundMetricMode
/-! # Actual metric reconstruction at the exceptional complex wave vector
No abstract master-field-to-metric surjectivity postulate is used: on
every 0≤u≤R<1 we reuse the actual radial ADM/finite-interval transfer.
EF smoothness of the master and the local vv rank are separate results.
The Schwarzschild radial gauge itself is singular at u=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.BulkSound.Raw
open scoped Topology
def phys (a b:ℂ) (t:ℝ):=ing I t*wave a b t
def physD (a b:ℂ) (t:ℝ):=ing I t*(waveD a b t+ingLog I t*wave a b t)
def physDD (a b:ℂ) (t:ℝ):=ing I t*(waveDD a b t+2*ingLog I t*waveD a b t+
  (ingLog' I t+(ingLog I t)^2)*wave a b t)
theorem true_master {q:ℂ} (Q:q^2= -3/2) (a b:ℂ) {t:ℝ} (p:t∈Ioo (0:ℝ) 1):
    HasDerivAt (phys a b) (physD a b t) t ∧ HasDerivAt (physD a b) (physDD a b t) t ∧
    master I q t (phys a b t) (physD a b t) (physDD a b t)=0:=by
  have G:=ing_deriv p I
  have Y:=wD a b p.1;have D:=wDD a b p
  have Q0:q≠0:=by rintro rfl;norm_num at Q
  have W:(I/q)*q=I:=div_mul_cancel₀ _ Q0
  have F:f (t:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-t^2≠0 by nlinarith [mul_pos (sub_pos.mpr p.2) (show 0<1+t by linarith [p.1])])
  have P:1+(t:ℂ)≠0:=by exact_mod_cast (show 1+t≠0 by linarith [p.1])
  refine ⟨?_,?_,?_⟩
  · apply (G.mul Y).congr_deriv;unfold physD;ring
  · apply (G.mul (D.add ((ingLog_deriv p I).mul Y))).congr_deriv;unfold physDD;simp only [Pi.add_apply,Pi.mul_apply];ring
  · have eq:=remove_ingoing F P q (I/q) (ing I t) (wave a b t) (waveD a b t) (waveDD a b t)
    rw [W,original_regular Q a b ⟨p.1,p.2.le⟩,mul_zero] at eq;exact eq
theorem physical_chart {q:ℂ} (Q:q^2= -3/2) {R:ℝ} (P:0≤R) (B:R<1) (v:V4) (b:ℂ):
    let a:= Z I q 0 (pack v)
    ∃H D:ℝ→V4,Continuous H ∧ H 0=v ∧ (∀r∈Icc (0:ℝ) R,Z I q r (pack (H r))=phys a b r) ∧
       ∀r∈Ioo (0:ℝ) R, HasDerivAt H (D r) r ∧ ∃e:V4,HasDerivAt D e r ∧
        let s:=pack (H r);let d:=pack (D r);let j:=pack e
        ein I q r s d j Ix.t Ix.t=0 ∧ ein I q r s d j Ix.t Ix.z=0 ∧ ein I q r s d j Ix.z Ix.z=0 ∧
        ein I q r s d j Ix.x Ix.x=0 ∧ Euu I q r s d j=0 ∧ Ec I q r s d=0 ∧ E0r I q r s d=0 ∧ E1r I q r s d=0 :=by
  let a:=Z I q 0 (pack v)
  have f0 {x:ℝ} (m:x∈Icc (0:ℝ) R):0<1-x^2:=by nlinarith [mul_pos (show 0<1-x by linarith [m.2]) (show 0<1+x by linarith [m.1])]
  have fn {x:ℝ} (m:x∈Icc (0:ℝ) R):f (x:ℂ)≠0:=by unfold f;exact_mod_cast (f0 m).ne'
  have cn:ContinuousOn (ing I) (Icc (0:ℝ) R):=by
    intro x hx;apply ContinuousAt.continuousWithinAt;unfold ing;fun_prop (disch:=exact (f0 hx).ne')
  have CL:ContinuousOn (fun x:ℝ=>ingLog I x) (Icc (0:ℝ) R):=by
    intro x hx;apply ContinuousAt.continuousWithinAt;unfold ingLog;unfold f at *;fun_prop (disch:=exact fn hx)
  apply true_metric_chart P I q v (Q:=phys a b) (T:=physD a b) (U:=physDD a b)
  · simp [phys,ing,wave0,a]
  · exact cn.mul (wave_con a b).continuousOn
  · exact cn.mul ((waveD_con a b).continuousOn.add (CL.mul (wave_con a b).continuousOn))
  · intro r e;exact true_master Q a b ⟨e.1,e.2.trans B⟩
  · intro r;exact fn r.property
  · intro r;rw [Q,I_sq];have E:((-3/2:ℂ)*(((r:ℝ):ℂ)^2-3)+3*(-1))=3/2*f (r:ℝ):=by unfold f;ring
    rw [E];exact mul_ne_zero (by norm_num) (fn r.property)
#print axioms true_master
#print axioms physical_chart
end AdS5CFT4.Gauge.Chaos.Star
