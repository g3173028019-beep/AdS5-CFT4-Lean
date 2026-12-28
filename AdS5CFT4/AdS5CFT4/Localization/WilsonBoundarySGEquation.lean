import AdS5CFT4.Localization.WilsonBoundarySGTime
import AdS5CFT4.Localization.WilsonBoundarySGSpace
import AdS5CFT4.Localization.WilsonBoundarySGPhaseJets
/-! True local SG equation of the actual stationary triple tau
on the half-line. The remaining numerator is precisely
(R²−I²) times the imaginary bilinear residual minus
2RI times the real residual. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonBoundarySG

theorem phase_equation_algebra
    (s r i rt it rx ix rtt itt rxx ixx:ℝ)(R:0<r)
    (H:r*(vv s*rtt-rxx)-i*(vv s*itt-ixx)-vv s*(rt^2-it^2)+(rx^2-ix^2)=0)
    (J:r*(vv s*itt-ixx)+i*(vv s*rtt-rxx)-2*vv s*rt*it+2*rx*ix+s^2*r*i=0):
    vv s*j2 r i rt it rtt itt-j2 r i rx ix rxx ixx+s^2*Real.sin (4*Real.arctan (i/r))=0:=by
  rw [sine_phase R]
  unfold j2
  field_simp [(N_pos R (i:=i)).ne']
  unfold N
  linear_combination 4*(r^2-i^2)*J-8*r*i*H

lemma field_DT{s x:ℝ}(S:0<s)(H:s<1)(X:0≤x)(t:ℝ):
    HasDerivAt (field s x) (j (realPart s x t) (imagPart s x t) (realT s x t) (imagT s x t)) t:=
  phase_D (R_pos S H X t) (R_DT s x t) (I_DT s x t)
lemma field_DX{s x:ℝ}(S:0<s)(H:s<1)(X:0≤x)(t:ℝ):
    HasDerivAt (fun y:ℝ=>field s y t) (j (realPart s x t) (imagPart s x t) (realX s x t) (imagX s x t)) x:=
  phase_D (R_pos S H X t) (R_DX s x t) (I_DX s x t)
lemma field_DTT{s x:ℝ}(S:0<s)(H:s<1)(X:0≤x)(t:ℝ):
    HasDerivAt (fun v:ℝ=>deriv (field s x) v)
      (j2 (realPart s x t) (imagPart s x t) (realT s x t) (imagT s x t) (realTT s x t) (imagTT s x t)) t:=by
  have J:=jet_D (R_pos S H X t) (R_DT s x t) (I_DT s x t) (R_DTT s x t) (I_DTT s x t)
  apply J.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y=>(field_DT S H X y).deriv)
lemma field_DXX{s x:ℝ}(S:0<s)(H:s<1)(X:0<x)(t:ℝ):
    HasDerivAt (fun v:ℝ=>deriv (fun y:ℝ=>field s y t) v)
      (j2 (realPart s x t) (imagPart s x t) (realX s x t) (imagX s x t) (realXX s x t) (imagXX s x t)) x:=by
  have P:0<(fun y:ℝ=>realPart s y t) x:=R_pos S H X.le t
  have J:=jet_D (R:=fun y:ℝ=>realPart s y t) (I:=fun y:ℝ=>imagPart s y t)
    (DR:=fun y:ℝ=>realX s y t) (DI:=fun y:ℝ=>imagX s y t) (t:=x)
    P (R_DX s x t) (I_DX s x t) (R_DXX s x t) (I_DXX s x t)
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds X] with y Y
  exact (field_DX S H (le_of_lt Y) t).deriv

theorem actual_halfline_sg{s x:ℝ}(S:0<s)(H:s<1)(X:0<x)(t:ℝ):
    vv s*deriv (fun v:ℝ=>deriv (field s x) v) t-
      deriv (fun v:ℝ=>deriv (fun y:ℝ=>field s y t) v) x+s^2*Real.sin (field s x t)=0:=by
  rw [(field_DTT S H X.le t).deriv,(field_DXX S H X t).deriv]
  unfold field
  apply phase_equation_algebra _ _ _ _ _ _ _ _ _ _ _ (R_pos S H X.le t)
  · exact tau_bilinear_re S (u s x t) (w s x t) (z s x)
  · have J:=tau_bilinear_im S (u s x t) (w s x t) (z s x)
    unfold realPart imagPart realT imagT realX imagX realTT imagTT realXX imagXX
    linarith

#print axioms actual_halfline_sg
end AdS5CFT4.Localization.WilsonBoundarySG
