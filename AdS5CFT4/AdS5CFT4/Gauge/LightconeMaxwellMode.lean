import AdS5CFT4.Gauge.LightconeMaxwellGeometry
import AdS5CFT4.Gauge.LightconeFlux
/-! Actual areal transverse Maxwell equation and physical UV flux.
We differentiate the genuine analytic Gauss mode through the actual
u=(H/r)^2 map, and recompute the radial divergence and time/spatial
wave weight. The lightlike current has the physical Maxwell prefactor
2H²/(g5²L³), not the shear prefactor or k=0 source coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter Set AdS5CFT4.Moduli.Black
open scoped Topology ComplexConjugate

theorem compact_range {H r:ℝ}(hp:0<H)(hr:H<r):0<compact H r ∧ compact H r<1:=by
  have rp:=hp.trans hr
  have Q:0<H/r:=div_pos hp rp
  have P:H/r<1:=(div_lt_one rp).mpr hr
  unfold compact
  exact ⟨sq_pos_of_pos Q,by nlinarith [mul_pos Q (sub_pos.mpr P)]⟩

def arealMode(H w r:ℝ):ℂ:=mode w (compact H r)
theorem areal_jet {H w r:ℝ}(hp:0<H)(hr:H<r)(wp:0<w):
    HasDerivAt (arealMode H w) (((-2*compact H r/r:ℝ):ℂ)*first w (compact H r)) r:=by
  obtain ⟨P,Q⟩:=compact_range hp hr
  have D:HasDerivAt (arealMode H w) ((-2*compact H r/r:ℝ) • first w (compact H r)) r:=
    (mode_jet wp (by linarith) Q).1.scomp r (compact_jet (hp.trans hr))
  simpa [Complex.real_smul] using D

theorem compact_momentum_jet {w u:ℝ}(wp:0<w)(up:0<u)(u1:u<1):
    HasDerivAt (fun u:ℝ=>(fr u:ℂ)*first w u)
      (-((w^2*u/fr u:ℝ):ℂ)*mode w u) u:=by
  have F0:0<fr u:=by unfold fr;nlinarith
  have fR:HasDerivAt fr (-2*u) u:=by unfold fr;convert (hasDerivAt_pow 2 u).const_sub 1 using 1 <;>ring
  have B:HasDerivAt (fun u:ℝ=>(fr u:ℂ)) (-2*(u:ℂ)) u:=by simpa using fR.ofReal_comp
  have P:=mode_jet wp (by linarith) u1
  have D:=B.fun_mul P.2
  apply D.congr_deriv
  have O:=original_lightlike_ode wp (by linarith) u1
  have T:f (u:ℂ)=(fr u:ℂ):=by unfold f fr;push_cast;ring
  rw [T] at O
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr F0.ne']
  linear_combination O

def radialMomentum(L H g2 w r:ℝ):ℂ:=
  ((r/L/g2:ℝ):ℂ)*(lapse L H r:ℂ)*deriv (arealMode H w) r
def radialScale(L H g2:ℝ):ℝ:=2*H^2/(g2*L^3)
def frequency(L H w:ℝ):ℝ:=2*H*w/L^2

theorem actual_radialMomentum {L H g2 w r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(wp:0<w):
    radialMomentum L H g2 w r= -((radialScale L H g2:ℝ):ℂ)*(fr (compact H r):ℂ)*first w (compact H r):=by
  unfold radialMomentum
  rw [(areal_jet hp hr wp).deriv,←mul_assoc,physical_radial_flux lp hp (hp.trans hr)]
  unfold radialScale compactF fr
  push_cast;ring

theorem actual_areal_equation {L H g2 w r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(wp:0<w):
    deriv (radialMomentum L H g2 w) r+
      ((r/(L*g2*lapse L H r)*(frequency L H w)^2-L/(g2*r)*(frequency L H w)^2:ℝ):ℂ)*arealMode H w r=0:=by
  obtain ⟨P,Q⟩:=compact_range hp hr
  have rp:=hp.trans hr
  have E:radialMomentum L H g2 w =ᶠ[𝓝 r]
      (fun r=> -((radialScale L H g2:ℝ):ℂ)*(fr (compact H r):ℂ)*first w (compact H r)):=by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact actual_radialMomentum lp hp hs wp
  rw [E.deriv_eq]
  have D:HasDerivAt (fun r=> -((radialScale L H g2:ℝ):ℂ)*(fr (compact H r):ℂ)*first w (compact H r))
      (-((radialScale L H g2:ℝ):ℂ)*((-2*compact H r/r:ℝ) •
      (-((w^2*compact H r/fr (compact H r):ℝ):ℂ)*mode w (compact H r)))) r:=by
    convert ((compact_momentum_jet wp P Q).scomp r (compact_jet rp)).const_mul
      (-((radialScale L H g2:ℝ):ℂ)) using 1
    funext x;simp only [Function.comp_def];ring
  rw [D.deriv,lightlike_weight lp hp hr g2 (frequency L H w)]
  have M:dimFreq L H (frequency L H w)=w:=by unfold dimFreq frequency;field_simp [lp.ne',hp.ne'] <;> ring
  rw [M]
  unfold fr radialScale arealMode
  simp [Complex.real_smul]
  push_cast;ring

/-- Static radial Maxwell boundary ratio. This sign is the same retarded
choice as −J/A in the homogeneous positive absorption convention.
Current normalization is the physical source coefficient g5². -/
def responseAt(L H g2 w r:ℝ):ℂ:=radialMomentum L H g2 w r/arealMode H w r
def boundaryResponse(L H g2 w:ℝ):ℂ:=-((radialScale L H g2:ℝ):ℂ)*first w 0/source w

theorem response_uv {L H g2 w:ℝ}(lp:0<L)(hp:0<H)(wp:0<w):
    Tendsto (responseAt L H g2 w) atTop (𝓝 (boundaryResponse L H g2 w)):=by
  have U:Tendsto (compact H) atTop (𝓝 (0:ℝ)):=by
    change Tendsto (fun r:ℝ=>(H/r)^2) atTop (𝓝 0)
    simpa using ((tendsto_const_nhds (x:=H)).div_atTop tendsto_id).pow 2
  have M:=((mode_jet wp (by norm_num:-1<(0:ℝ)) (by norm_num:(0:ℝ)<1)).1.continuousAt.tendsto).comp U
  have D:=((mode_jet wp (by norm_num:-1<(0:ℝ)) (by norm_num:(0:ℝ)<1)).2.continuousAt.tendsto).comp U
  have F:Continuous (fun x:ℝ=>(fr x:ℂ)):=by unfold fr;fun_prop
  have E:=F.continuousAt.tendsto.comp U
  have B:=((E.mul D).const_mul (-((radialScale L H g2:ℝ):ℂ))).div M (source_nonzero wp)
  have Z:fr 0=1:=by norm_num [fr]
  apply (show Tendsto (fun r=>-((radialScale L H g2:ℝ):ℂ)*(fr (compact H r):ℂ)*first w (compact H r)/
      arealMode H w r) atTop (𝓝 (boundaryResponse L H g2 w)) by
        simp only [Z,Function.comp_def,boundaryResponse,source,arealMode,Complex.ofReal_one,one_mul] at B
        convert B using 1
        · funext r
          simp only [Pi.div_apply,Pi.mul_apply,Pi.neg_apply,Function.comp_def,arealMode]
          ring
        · rfl).congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  unfold responseAt
  rw [actual_radialMomentum lp hp hr wp]

theorem physical_spectral {L H g2 w:ℝ}(wp:0<w):
    -2*(boundaryResponse L H g2 w).im=
      2*radialScale L H g2*w*Real.exp (-w*Real.log 2)/Complex.normSq (source w):=by
  have E:=uv_flux wp
  change fr 0*(conj (source w)*first w 0).im=w*Real.exp (-w*Real.log 2) at E
  have J: (first w 0/source w).im=(conj (source w)*first w 0).im/Complex.normSq (source w):=by
    rw [Complex.div_im];simp [Complex.mul_im];ring
  unfold boundaryResponse
  rw [show -((radialScale L H g2:ℝ):ℂ)*first w 0/source w=
      -((radialScale L H g2:ℝ):ℂ)*(first w 0/source w) by ring,
    Complex.mul_im,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    neg_zero,zero_mul,add_zero,J]
  rw [show fr 0=1 by norm_num [fr],one_mul] at E
  rw [E]
  ring

#print axioms actual_areal_equation
#print axioms response_uv
#print axioms physical_spectral
end AdS5CFT4.Gauge.Lightcone
