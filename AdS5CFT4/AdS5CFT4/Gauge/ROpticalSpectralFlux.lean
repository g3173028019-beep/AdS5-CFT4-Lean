import AdS5CFT4.Gauge.ROpticalIngoing
import Mathlib.Analysis.Calculus.MeanValue

/-! # Genuine real-frequency optical absorption, no UV contact ambiguity
The conserved imaginary part of the canonical on-shell Maxwell flux
survives the four-dimensional logarithmic counterterm. At the horizon
its value is ωσ_DC in the chosen ingoing normalization; divide by the
actual boundary source amplitude squared to obtain the dissipative AC
conductivity. This is the fixed-frequency k=0 channel, not DC/finite k. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Set Filter AdS5CFT4.Moduli.Black
open scoped Topology ComplexConjugate

def omega (L H w:ℝ):=2*H*w/L^2
def A (H w r:ℝ):=spatialA H (field (w:ℂ)) r
def J (L H g2 w r:ℝ):=opticalJ L H g2 (lam (w:ℂ)) (field (w:ℂ)) r
def powerFlux (L H g2 w r:ℝ):=(conj (A H w r)*J L H g2 w r).im
def dissipative (L H g2 w r:ℝ):=(J L H g2 w r/A H w r).im/omega L H w

theorem adv {w:ℝ} (nw:w≠0):admissible (w:ℂ):=by
  have e (z:ℂ) (h:z.im≠0):clear z:=by intro j q;apply h;rw [q];simp
  refine ⟨e _ ?_,e _ ?_,e _ ?_⟩ <;>
    simp [aOpt,bOpt,mul_im,div_ofNat_im] <;> intro h <;> apply nw <;> linarith
private theorem s_val (L H w:ℝ):RDiff.sDim L H (lam w)= -I*(omega L H w:ℂ):=by
  unfold RDiff.sDim lam omega;push_cast;ring
private theorem phase_unit (w x:ℝ):Complex.normSq (efactor (lam w) x)=1:=by
  rw [←Complex.sq_norm];unfold efactor;rw [norm_exp];simp [lam,mul_re,mul_im]
private theorem xder (H:ℝ) {r:ℝ} (p:0<r):HasDerivAt (fun t:ℝ=>H/t) (-H/r^2) r:=by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) p.ne').congr_deriv;ring

private theorem conservative (a d:ℂ) (B F ω:ℝ):
    (conj d*(-(B:ℂ)*((-I*(ω:ℂ))*a+(F:ℂ)*d))+conj a*((-I*(ω:ℂ))*((B:ℂ)*d))).im=0:=by
  simp [mul_im,mul_re];ring

theorem power_deriv {L H g2 w r:ℝ} (hL:0<L) (hH:0<H) (w0:w≠0) (g:0<g2) (pr:0<r):
    HasDerivAt (powerFlux L H g2 w) 0 r:=by
  have a:HasDerivAt (A H w) (deriv (A H w) r) r:=((all_jet (adv w0) (div_pos hH pr)).1.scomp r (xder H pr)).differentiableAt.hasDerivAt
  have d:=full_Maxwell hL hH g (adv w0) pr
  have c:HasDerivAt (fun t=>conj (A H w t)) (conj (deriv (A H w) r)) r:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r a
  have U:=imCLM.hasFDerivAt.comp_hasDerivAt r (c.mul d)
  apply U.congr_deriv
  let F:=lapse L H r;let Z:=deriv (A H w) r;let V:=A H w r;let s:=RDiff.sDim L H (lam (w:ℂ))
  have b:=RCurrent.maxwell_rows hL pr g2 F 0 Z (s*V)
  change (conj Z*(-RCurrent.density L g2 r F 0 Z (s*V) .r (.x 0))+conj V*(s*RCurrent.density L g2 r F 0 Z (s*V) .v (.x 0))).im=0
  rw [b.2.1,b.2.2];dsimp only [s];rw [s_val]
  exact conservative V Z (r/L/g2) F (omega L H w)

theorem conserved_power {L H g2 w r:ℝ} (hL:0<L) (hH:0<H) (w0:w≠0) (hg:0<g2) (hr:H≤r):
    powerFlux L H g2 w r=omega L H w*RCurrent.sigmaDC L H g2:=by
  have const:=constant_of_has_deriv_right_zero (a:=H) (b:=r) (f:=powerFlux L H g2 w)
    (fun x hx=>(power_deriv hL hH w0 hg (hH.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx=>(power_deriv hL hH w0 hg (hH.trans_le hx.1)).hasDerivWithinAt)
  rw [const r ⟨hr,le_rfl⟩]
  let a:=A H w H
  let z:=deriv (A H w) H
  let s:=RDiff.sDim L H (lam (w:ℂ))
  have aH:a=efactor (lam w) 1:=by change field (w:ℂ) (H/H)=_;rw [div_self hH.ne',(endpoints (adv w0)).1]
  have n:Complex.normSq a=1:=aH ▸ phase_unit w 1
  have b:=(RCurrent.maxwell_rows hL hH g2 (lapse L H H) 0 z (s*a)).2.1
  change (conj a*(-RCurrent.density L g2 H (lapse L H H) 0 z (s*a) .r (.x 0))).im=_
  rw [b,show lapse L H H=0 by unfold lapse;field_simp [hH.ne'];ring,ofReal_zero,zero_mul,add_zero]
  dsimp only [s];rw [s_val];unfold RCurrent.sigmaDC
  have iden:conj a*(-((H/L/g2:ℝ):ℂ)*((-I*(omega L H w:ℂ))*a))=I*((H/L/g2:ℝ):ℂ)*(omega L H w:ℂ)*((a*conj a)):=by ring
  rw [iden,mul_conj,n];simp [mul_im,mul_re];ring

theorem adm_source_ne {w:ℂ} (hw:admissible w):connection (aOpt w) (bOpt w)≠0:=
  div_ne_zero (Gamma_ne_zero hw.2.2) (mul_ne_zero (Gamma_ne_zero hw.1) (Gamma_ne_zero hw.2.1))

theorem absorption {L H g2 w:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (nw:w≠0):
    Tendsto (dissipative L H g2 w) atTop (𝓝 (RCurrent.sigmaDC L H g2/Complex.normSq (connection (aOpt w) (bOpt w)))):=by
  let S:=connection (aOpt w) (bOpt w)
  have C:S≠0:=adm_source_ne (adv nw)
  have x:Tendsto (fun r:ℝ=>H/r) atTop (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr;exact div_pos hH hr
  have U:Tendsto (A H w) atTop (𝓝 S):=(endpoints (adv nw)).2.comp x
  have q:=tendsto_const_nhds (x:=RCurrent.sigmaDC L H g2) |>.div (continuous_normSq.continuousAt.tendsto.comp U) (mt normSq_eq_zero.mp C)
  apply q.congr';filter_upwards [eventually_ge_atTop H,U.eventually_ne C] with r hr n
  let V:=A H w r;let j:=J L H g2 w r;let ω:=omega L H w
  have ne:ω≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hH.ne') nw) (pow_ne_zero _ hL.ne')
  have e:(conj V*j).im=ω*RCurrent.sigmaDC L H g2:=conserved_power hL hH nw hg hr
  change RCurrent.sigmaDC L H g2/normSq V=(j/V).im/ω
  have val:(j/V).im=(conj V*j).im/normSq V:=by
    rw [Complex.div_im];simp [mul_im];ring
  have sq:normSq V≠0:=mt normSq_eq_zero.mp n
  rw [val,e];field_simp [sq,ne]
#print axioms conserved_power
#print axioms absorption
end AdS5CFT4.Gauge.ROptics.Source
