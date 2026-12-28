import AdS5CFT4.Gauge.LightconeMaxwellMode
import AdS5CFT4.Gauge.SKShearWeights
import AdS5CFT4.Gauge.SKShearFDT
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Selected equilibrium photon emission from weakly gauging a
nonanomalous R-symmetry U(1); this is a probe, not a dynamical photon
inside unmodified N=4 SYM. External physical input Caron-Huot et al
hep-th/0607237 Eq(1.1), plus KMS and the stated Ward/axial-isotropy
conditions. Keep the actual unit SO(2) generator normalization from
KKVectorSourceUnit (not the half-strength R source used in that paper).
The rigorous denominator evaluates the Gauss function inside its disk,
not a continued endpoint at z=-1. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli
open AdS5CFT4.Gauge.SKShear (thermalQ q_range n wightman_actual)
open AdS5CFT4.Protected.KK.RVector

abbrev Space:=Fin 4
def kCov(ω:ℝ):Space→ℝ:=![-ω,0,0,ω]
def lorentzTrace(χ:Space→Space→ℝ):ℝ:=
  ∑i:Space,(![-1,1,1,1]:Space→ℝ) i*χ i i

theorem lightlike_trace {ω:ℝ}(wp:0<ω)(χ:Space→Space→ℝ)
    (leftWard:∀j:Space,∑i:Space,kCov ω i*χ i j=0)
    (rightWard:∀i:Space,∑j:Space,χ i j*kCov ω j=0)
    (transverseIso:χ 1 1=χ 2 2):
    lorentzTrace χ=2*χ 1 1:=by
  have A:=leftWard 0
  have B:=rightWard 3
  norm_num [Fin.sum_univ_succ,kCov] at A B
  have E:ω*(χ 3 0-χ 0 0)=0:=by linear_combination A
  have F:ω*(χ 3 3-χ 3 0)=0:=by linear_combination B
  have Z:χ 0 0=χ 3 3:=by
    have X:χ 3 0=χ 0 0:=sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left wp.ne')
    have Y:χ 3 3=χ 3 0:=sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_left wp.ne')
    linarith
  norm_num [lorentzTrace,Fin.sum_univ_succ]
  linarith

def traceSpectral(L H g2 w:ℝ):ℝ:= -4*(boundaryResponse L H g2 w).im

theorem true_lightlike_trace {L H g2 w:ℝ}(wp:0<w):
    traceSpectral L H g2 w=
      4*radialScale L H g2*w*exp (-w*log 2)/Complex.normSq (gauss w (1/2)):=by
  rw [←source_value w]
  unfold traceSpectral
  have E:=physical_spectral (L:=L) (H:=H) (g2:=g2) wp
  linear_combination 2*E

theorem trace_positive {L H g2 w:ℝ}(lp:0<L)(hp:0<H)(gp:0<g2)(wp:0<w):
    0<traceSpectral L H g2 w:=by
  rw [true_lightlike_trace wp,←source_value]
  have Q:=Complex.normSq_pos.mpr (source_nonzero wp)
  unfold radialScale;positivity

def photonRate(L H g2 e w:ℝ):ℝ:=
  e^2/(2*frequency L H w*(2*π)^3)*n (thermalQ w)*traceSpectral L H g2 w

theorem true_wightman_trace {L H g2 w:ℝ}(wp:0<w):
    2*(SKShear.less (thermalQ w) (boundaryResponse L H g2 w)).re=
      n (thermalQ w)*traceSpectral L H g2 w:=by
  obtain ⟨q0,q1⟩:=q_range wp
  rw [(wightman_actual q0 q1 (boundaryResponse L H g2 w)).1,Complex.ofReal_re]
  unfold SKShear.spectral traceSpectral
  ring

theorem photon_nonnegative {L H g2 e w:ℝ}(lp:0<L)(hp:0<H)(gp:0<g2)(wp:0<w):
    0≤photonRate L H g2 e w:=by
  obtain ⟨a,b⟩:=q_range wp
  have X:0≤n (thermalQ w):=(SKShear.n_relations a b).1
  have T:=trace_positive lp hp gp wp
  unfold photonRate frequency
  positivity

theorem unit_plane_D3_trace {gs α L G10 G5 H r g2 w:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G5)(hr:0<r)(hp:0<H)(gp:0<g2)(wp:0<w)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5)
    (sourceUnit:L/g2=inverseCoupling L G5):
    traceSpectral L H g2 w=(N:ℝ)^2*(hawkingT L H)^2*w*exp (-w*log 2)/
      Complex.normSq (gauss w (1/2)):=by
  have A: L/g2=(N:ℝ)^2/(8*π^2):=sourceUnit.trans (physical_source hg ha hl ht hG hr N flux iib red).1
  have E:4*radialScale L H g2=(N:ℝ)^2*(hawkingT L H)^2:=by
    calc
      _=8*π^2*(hawkingT L H)^2*(L/g2):=by
        unfold radialScale hawkingT
        field_simp [Real.pi_ne_zero,hl.ne',gp.ne'] <;> ring
      _=_:=by rw [A];field_simp [Real.pi_ne_zero] <;> ring
  rw [true_lightlike_trace wp,E]

theorem unit_plane_D3_photon_rate {gs α L G10 G5 H r g2 w e:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G5)(hr:0<r)(hp:0<H)(gp:0<g2)(wp:0<w)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5)
    (sourceUnit:L/g2=inverseCoupling L G5):
    photonRate L H g2 e w=e^2/(2*frequency L H w*(2*π)^3)*
      (1/(exp (2*π*w)-1))*((N:ℝ)^2*(hawkingT L H)^2*w*exp (-w*log 2)/
      Complex.normSq (gauss w (1/2))):=by
  rw [photonRate,SKShear.physical_bose wp,
    unit_plane_D3_trace hg ha hl ht hG hr hp gp wp N flux iib red sourceUnit]

#print axioms lightlike_trace
#print axioms unit_plane_D3_trace
#print axioms unit_plane_D3_photon_rate
end AdS5CFT4.Gauge.Lightcone
