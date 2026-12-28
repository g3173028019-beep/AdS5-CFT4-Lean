import AdS5CFT4.Gauge.LightconeMaxwellGeometry
import AdS5CFT4.Moduli.D3BlackEinstein
/-! Actual finite-momentum transverse Maxwell equation in ingoing EF
coordinates, with complex frequency and momentum (needed for local
Matsubara degeneracy). Fourier phase is exp(q_P v+i k_P z), q=−iωL²/H.
No boundary pole or global analytic structure is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Complex Real Filter Set
open scoped Topology
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Gauge.Lightcone (originalDensity true_EF_rows)
open AdS5CFT4.Moduli.Black.Ix
def physicalQ(L H:ℝ)(q:ℂ):ℂ:=q*(H:ℂ)/(L:ℂ)^2
def physicalK(L H:ℝ)(k:ℂ):ℂ:=k*(H:ℂ)/(L:ℂ)^2
def radialRow(L H r:ℝ)(q k A D DD:ℂ):ℂ:=
  (r*lapse L H r:ℝ)*DD+
  ((r*lapseD L H r+lapse L H r:ℝ)+2*(r:ℂ)*q)*D+
  (q-(L:ℂ)^2/(r:ℂ)*k^2)*A
theorem actual_lapse_derivative(L H:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (lapse L H) (lapseD L H r) r:=by
  have J:=((hasDerivAt_pow 2 r).sub
      ((hasDerivAt_const r (H^4)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne'))).div_const (L^2)
  apply J.congr_deriv
  unfold lapseD
  norm_num
  field_simp [hr.ne'] <;>ring
def densityMode(L H g2:ℝ)(q k:ℂ)(A D:ℝ→ℂ)(r:ℝ)(i j:Ix):ℂ:=
  originalDensity L g2 r (lapse L H r) (q*A r) (D r) (I*k*A r) i j
/-- The independently raised physical 2-form includes the spatial curl.
The actual radial derivative and the other two Fourier derivatives
give the stated original ∂μ(√−g F^{μx}/g²) row. -/
theorem actual_transverse_row {L H g2 r:ℝ}(hL:0<L)(hr:0<r)(hg:0<g2)
    (q k:ℂ){A D:ℝ→ℂ}{DD:ℂ}(J:HasDerivAt A (D r) r)(K:HasDerivAt D DD r):
    (L*g2:ℝ)*(deriv (fun t=>densityMode L H g2 q k A D t .r (.x 0)) r+
        q*densityMode L H g2 q k A D r .v (.x 0)+
        I*k*densityMode L H g2 q k A D r (.x 2) (.x 0))=
      radialRow L H r q k (A r) (D r) DD:=by
  have V:=true_EF_rows hL hr (lapse L H r) g2 (q*A r) (D r) (I*k*A r)
  have E:(fun t=>densityMode L H g2 q k A D t .r (.x 0))=ᶠ[𝓝 r]
      fun t:ℝ=>((t:ℂ)/(L:ℂ)/(g2:ℂ))*(q*A t+(lapse L H t:ℂ)*D t):=by
    filter_upwards [eventually_gt_nhds hr] with t ht
    unfold densityMode
    rw [(true_EF_rows hL ht (lapse L H t) g2 (q*A t) (D t) (I*k*A t)).2.1]
    push_cast;rfl
  have R:=(((hasDerivAt_id' r).ofReal_comp.div_const (L:ℂ)).div_const (g2:ℂ)).fun_mul
    ((J.const_mul q).fun_add ((actual_lapse_derivative L H hr).ofReal_comp.fun_mul K))
  rw [E.deriv_eq,R.deriv]
  unfold densityMode
  rw [V.1,V.2.2]
  unfold radialRow
  push_cast
  field_simp [ofReal_ne_zero.mpr hr.ne',ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hg.ne']
  simp [Complex.I_sq] <;>ring

def P(x:ℂ):ℂ:=(1-x)-(1-x)^5
def Q(q x:ℂ):ℂ:=1+3*(1-x)^4+2*q*(1-x)
def R(q κ x:ℂ):ℂ:=q-κ*(1-x)
def horizonRow(q κ x A D DD:ℂ):ℂ:=P x*DD+Q q x*D+R q κ x*A
/-- Physical s=H/r, x=1−s. D and DD are true x-coordinate jet slots;
the chain is D_r=s² D/H and D_rr=s⁴ DD/H²−2s³D/H².
No extrapolation from the tensor equation. -/
theorem actual_compact_row {L H s:ℝ}(hL:0<L)(hH:0<H)(hs:0<s)(q k A D DD:ℂ):
    radialRow L H (H/s) (physicalQ L H q) (physicalK L H k)
      A ((s:ℂ)^2/(H:ℂ)*D) ((s:ℂ)^4/(H:ℂ)^2*DD-2*(s:ℂ)^3/(H:ℂ)^2*D)=
       (H:ℂ)/(L:ℂ)^2*horizonRow q (k^2) (1-(s:ℂ)) A D DD:=by
  unfold radialRow physicalQ physicalK horizonRow P Q R lapse lapseD
  push_cast
  field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hs.ne'] <;>ring
theorem first_jet {H r:ℝ}(h:0<r){A:ℝ→ℂ}{D:ℂ}
    (J:HasDerivAt A D (1-H/r)):
    HasDerivAt (fun t=>A (1-H/t)) (((H/r^2:ℝ):ℂ)*D) r:=by
  have F:=((hasDerivAt_const r H).div (hasDerivAt_id' r) h.ne').const_sub 1
  have F':HasDerivAt (fun t:ℝ=>1-H/t) (H/r^2) r:=by
    apply F.congr_deriv;norm_num;ring
  apply (J.scomp r F').congr_deriv
  simp [Complex.real_smul] <;>ring
theorem second_jet {H r:ℝ}(h:0<r){D:ℝ→ℂ}{DD:ℂ}
    (J:HasDerivAt D DD (1-H/r)):
    HasDerivAt (fun t=>((H/t^2:ℝ):ℂ)*D (1-H/t))
      (((H/r^2:ℝ):ℂ)^2*DD-((2*H/r^3:ℝ):ℂ)*D (1-H/r)) r:=by
  have F:=((hasDerivAt_const r H).div (hasDerivAt_id' r) h.ne').const_sub 1
  have F':HasDerivAt (fun t:ℝ=>1-H/t) (H/r^2) r:=by
    apply F.congr_deriv;norm_num;ring
  have M:HasDerivAt (fun t:ℝ=>H/t^2) (-2*H/r^3) r:=by
    apply ((hasDerivAt_const r H).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h.ne')).congr_deriv
    norm_num;field_simp [h.ne'] <;>ring
  apply (M.ofReal_comp.mul (J.scomp r F')).congr_deriv
  simp only [Complex.real_smul,Function.comp_apply];push_cast;ring
#print axioms actual_transverse_row
#print axioms actual_compact_row
#print axioms first_jet
#print axioms second_jet
end AdS5CFT4.Gauge.CurrentHorizon
