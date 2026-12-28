import AdS5CFT4.Protected.IIBExternalHarmonicNorm
import AdS5CFT4.Moduli.D3Newton

/-! Absolute normalization of the selected compact two-form sector.
At fixed gs, axion zero, take P=Bphys+i gs Cphys and define compact
period-2π potentials b,c by Bphys=2πα' b, Cphys=2πα' c. This source
unit is independently fixed by fundamental F1/D1 WZ coupling (input).
The original canonical G3 kinetic coefficient 1/(32πG10), and
16πG10=(2π)^7 gs² α'^4, are physical string-frame IIB inputs already
used by the genuine harmonic and Newton reductions. m=4/L is the
actual RR coefficient of the k=0 equation; its relation to measured
magnetic F5 is checked below. No N factor in this definition. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Real

def β(α:ℝ):ℝ:=2*π*α
def vol5(L:ℝ):ℝ:=L^5*externalAngularNorm 0
def η(L G10:ℝ):ℝ:=vol5 L/(32*π*G10)
def aB(L G10 α:ℝ):ℝ:=2*η L G10*(β α)^2
def aC(L G10 α gs:ℝ):ℝ:=aB L G10 α*gs^2
def level(L G10 α gs:ℝ):ℝ:=aB L G10 α*(4/L)*gs
lemma measured_volume(L:ℝ):vol5 L=π^3*L^5:=by unfold vol5;rw [external_measured_norm];norm_num;ring
lemma aB_pos{L G10 α:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α):0<aB L G10 α:=by unfold aB η β;rw [measured_volume];positivity
lemma aC_pos{L G10 α gs:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs):0<aC L G10 α gs:=by unfold aC;exact mul_pos (aB_pos hL h10 hα) (sq_pos_of_pos hg)
lemma level_pos{L G10 α gs:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs):0<level L G10 α gs:=by unfold level;exact mul_pos (mul_pos (aB_pos hL h10 hα) (div_pos (by norm_num) hL)) hg
/-- Literal physical magnetic integral (not simply a volume chosen to yield N). -/
theorem actual_flux_volume{L gs r:ℝ}(hL:0<L)(hg:0<gs)(hr:0<r):
 Moduli.magneticFiveFlux gs 1 (L^4) r=(4/L)/gs*vol5 L:=by
 rw [Moduli.integrated_five_flux gs 1 (L^4) hr,measured_volume]
 field_simp [hL.ne',hg.ne'] <;>ring

theorem actual_level_flux{L G10 α gs r:ℝ}(hL:0<L)(h10:0<G10)(hg:0<gs)(hr:0<r):
 level L G10 α gs=(β α)^2*gs^2/(16*π*G10)*Moduli.magneticFiveFlux gs 1 (L^4) r:=by
 rw [actual_flux_volume hL hg hr]
 unfold level aB η
 field_simp [h10.ne',hL.ne',hg.ne',pi_ne_zero] <;>ring

theorem actual_compact_level{L G10 α gs r:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs)(hr:0<r)(N:ℕ)
 (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4):level L G10 α gs=N/(2*π):=by
 rw [actual_level_flux hL h10 hg hr,quantized,iib]
 unfold β
 field_simp [pi_ne_zero,hg.ne',hα.ne'] <;>ring

theorem actual_mass_from_kinetics{L G10 α gs:ℝ}(hL:0<L)(h10:0<G10)(hα:0<α)(hg:0<gs):
 level L G10 α gs/Real.sqrt (aB L G10 α*aC L G10 α gs)=4/L:=by
 have H:=aB_pos hL h10 hα
 have E:aB L G10 α*aC L G10 α gs=(aB L G10 α*gs)^2:=by unfold aC;ring
 rw [E,Real.sqrt_sq (mul_nonneg H.le hg.le)];unfold level
 field_simp [H.ne',hg.ne',hL.ne'] <;>ring
#print axioms actual_flux_volume
#print axioms actual_compact_level
#print axioms actual_mass_from_kinetics
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
