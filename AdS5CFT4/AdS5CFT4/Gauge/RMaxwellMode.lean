import AdS5CFT4.Gauge.RDiffusionPhysical
import AdS5CFT4.Gauge.RMaxwellDC

/-! # All three longitudinal bulk Maxwell equations at the genuine diffusion pole
No membrane ansatz for the dynamics. We use the potentials reconstructed
from the radial charge, evaluate the actual metric canonical flux, then
check Gauss, evolution and constraint at each point. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter AdS5CFT4.Moduli.Black
open RCurrent (density maxwell_rows)
open BulkSound (extn ext_val)
open ShearVolterra (Seg)
open scoped Topology

private theorem xder (H:ℝ) {r:ℝ} (hr:0<r) : HasDerivAt (fun s:ℝ=>H/s) (-H/r^2) r := by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv;ring
theorem av_d {L H g2:ℝ} (hH:0<H) {r:ℝ} (h:H≤r) (l p:ℂ):
    HasDerivAt (av L H g2 l p) ((g2:ℂ)*((L:ℂ)/(r:ℂ))^3*charge l p (H/r)) r := by
  have pos:=hH.trans_le h
  let x:Seg:=⟨H/r,(div_pos hH pos).le,(div_le_one pos).mpr h⟩
  have A:extn (Q l p) (H/r)=charge l p (H/r):=(ext_val _ x).trans (q_at _ _ x).symm
  apply ((mD (Q l p) (H/r)).scomp r (xder H pos)).const_mul _ |>.congr_deriv
  rw [A];simp only [Complex.real_smul];push_cast;field_simp [ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr pos.ne'] <;> ring
theorem az_d {L H g2:ℝ} (hH:0<H) {r:ℝ} (h:H≤r) {k:ℂ} (nk:k≠0) (l p:ℂ):
    HasDerivAt (az L H g2 k l p) ((g2:ℂ)*L/(I*k*r)*(H:ℂ)/(r:ℂ)^2*extn (W l p) (H/r)) r := by
  have pos:=hH.trans_le h
  apply ((mD (W l p) (H/r)).scomp r (xder H pos)).const_mul _ |>.congr_deriv
  simp only [Complex.real_smul];push_cast;field_simp [I_ne_zero,nk,ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr pos.ne'] <;> ring

def phys (L H g2:ℝ) (k l:ℂ) (u:ℝ) (a b:Ix) :=
  RCurrent.density L g2 u (lapse L H u) (deriv (av L H g2 l (pDim L H k)) u)
    (deriv (az L H g2 k l (pDim L H k)) u) (electric L H g2 k l (pDim L H k) u) a b
def rho (L H g2:ℝ) (k l:ℂ) (u:ℝ):= -phys L H g2 k l u .r .v
def current (L H g2:ℝ) (k l:ℂ) (u:ℝ):= -phys L H g2 k l u .r (.x 0)

theorem current_values {L H g2 u:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (hu:H≤u) {k l:ℂ} (nk:k≠0)
    (ok:regular l (pDim L H k)) (e:ev l (pDim L H k)=0) :
    rho L H g2 k l u=charge l (pDim L H k) (H/u) ∧
    I*k*current L H g2 k l u= -sDim L H l*charge l (pDim L H k) (H/u) ∧
    phys L H g2 k l u .v (.x 0)=((H:ℂ)/(u:ℂ)^2/(I*k))*extn (W l (pDim L H k)) (H/u) := by
  have pos:=hH.trans_le hu
  let x:Seg:=⟨H/u,(div_pos hH pos).le,(div_le_one pos).mpr hu⟩
  let p:=pDim L H k
  have j:=electric_src hL hH g2 nk l u
  have s:source l p (H/u)=((H/u:ℝ):ℂ)*(l*charge l p (H/u)-(1-((H/u:ℝ):ℂ)^4)*extn (W l p) (H/u)):=(compact_mode ok e x).1
  change I*k*L*electric L H g2 k l p u=g2*source l p (H/u) at j
  rw [s] at j
  have ev:electric L H g2 k l p u= ((g2:ℂ)*(((H/u:ℝ):ℂ)*(l*charge l p (H/u)-(1-((H/u:ℝ):ℂ)^4)*extn (W l p) (H/u))))/(I*k*L) := (eq_div_iff (mul_ne_zero (mul_ne_zero I_ne_zero nk) (ofReal_ne_zero.mpr hL.ne'))).mpr (by linear_combination j)
  let f:=lapse L H u
  let V:=deriv (av L H g2 l p) u
  let Z:=deriv (az L H g2 k l p) u
  let E:=electric L H g2 k l p u
  change -RCurrent.density L g2 u f V Z E .r .v=_ ∧ I*k*(-RCurrent.density L g2 u f V Z E .r (.x 0))=_ ∧ RCurrent.density L g2 u f V Z E .v (.x 0)=_
  obtain ⟨a,b,c⟩:=maxwell_rows hL pos g2 f V Z E
  rw [a,b,c];dsimp only [f,V,Z,E];rw [(av_d hH hu l p).deriv,(az_d hH hu nk l p).deriv,ev]
  unfold sDim lapse;push_cast;change _=charge l p (H/u) ∧ _= -((H:ℂ)*l/(L:ℂ)^2)*charge l p (H/u) ∧ _=_
  refine ⟨?_,?_,?_⟩ <;> field_simp [I_ne_zero,nk,ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hg.ne',ofReal_ne_zero.mpr pos.ne'] <;> ring


theorem maxwell_on_shell {L H g2 u:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (hu:H<u) {k l:ℂ} (nk:k≠0)
    (ok:regular l (pDim L H k)) (e:ev l (pDim L H k)=0) :
    deriv (rho L H g2 k l) u= -I*k*phys L H g2 k l u .v (.x 0) ∧
    deriv (current L H g2 k l) u=sDim L H l*phys L H g2 k l u .v (.x 0) ∧
    sDim L H l*rho L H g2 k l u+I*k*current L H g2 k l u=0 := by
  let p:=pDim L H k
  have vals:=current_values hL hH hg hu.le nk ok e
  have rd:rho L H g2 k l=ᶠ[𝓝 u] fun r=>charge l p (H/r):=by
    filter_upwards [eventually_gt_nhds hu] with r hr;exact (current_values hL hH hg hr.le nk ok e).1
  have jd:current L H g2 k l=ᶠ[𝓝 u] fun r=>(-sDim L H l)*charge l p (H/r)/(I*k):=by
    filter_upwards [eventually_gt_nhds hu] with r hr;apply (eq_div_iff (mul_ne_zero I_ne_zero nk)).mpr
    linear_combination (current_values hL hH hg hr.le nk ok e).2.1
  have d:=(qD l p (H/u)).scomp u (xder H (hH.trans hu))
  rw [(d.congr_of_eventuallyEq rd).deriv,(((d.const_mul _).div_const _).congr_of_eventuallyEq jd).deriv,vals.2.2,vals.1,vals.2.1]
  simp only [Complex.real_smul];push_cast;refine ⟨?_,?_,?_⟩ <;> field_simp [I_ne_zero,nk] <;> ring
#print axioms maxwell_on_shell
end AdS5CFT4.Gauge.RDiff
