import AdS5CFT4.Perturbative.GiantMagnonFluctJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # Exact reduced GS fermion modes at p=π.
Input: arXiv:0704.2389 equations (3.13),(3.16),(3.17), with
G=sech u at p=π in its actual Γ_{φθ} eigenspace ±i.
After removing the scalar spin-frame phase, the two first-order
components mix into a free mode and its Darboux partner. We solve
the reduced system and reinstate the genuine spin connection,
not assume an effective free fermion or the final scattering phase.
The full ten-dimensional κ/Majorana projection and eight physical
positive-frequency polarizations remain the source's physics input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real

def fermH (k : ℂ) (u : ℝ) : ℂ := plane k u
def fermG (k o : ℂ) (u : ℝ) : ℂ := (k+I*W u)/o*plane k u

theorem reduced_h (k o : ℂ) (O : o≠0) (u : ℝ) :
    HasDerivAt (fermH k) (W u*fermH k u+I*o*fermG k o u) u := by
  apply (plane_jet k u).congr_deriv
  unfold fermH fermG
  field_simp [O]
  linear_combination -(W u*plane k u)*Complex.I_sq

theorem reduced_g (k o : ℂ) (O : o≠0) (S : o^2=k^2+1) (u : ℝ) :
    HasDerivAt (fermG k o) (-W u*fermG k o u+I*o*fermH k u) u := by
  have J:=((((Wjet u).const_mul I).const_add k).div_const o).mul (plane_jet k u)
  convert J using 1
  · funext x;unfold fermG;dsimp <;>ring
  · unfold fermH fermG
    field_simp [O]
    linear_combination I*plane k u*S-I*plane k u*unit u-
      k*W u*plane k u*Complex.I_sq

def phi (k o : ℂ) (u : ℝ) := (fermH k u+fermG k o u)/2
def psi (k o : ℂ) (u : ℝ) := (fermH k u-fermG k o u)/2

theorem phi_jet (k o : ℂ) (O : o≠0) (S : o^2=k^2+1) (u : ℝ) :
    HasDerivAt (phi k o) (I*o*phi k o u+W u*psi k o u) u := by
  apply (((reduced_h k o O u).add (reduced_g k o O S u)).div_const 2).congr_deriv
  unfold phi psi;ring
theorem psi_jet (k o : ℂ) (O : o≠0) (S : o^2=k^2+1) (u : ℝ) :
    HasDerivAt (psi k o) (W u*phi k o u-I*o*psi k o u) u := by
  apply (((reduced_h k o O u).sub (reduced_g k o O S u)).div_const 2).congr_deriv
  unfold phi psi;ring

/-- Spin-frame angle in source (3.38) at p=π, choosing its continuous
branch with χ(+∞)=0, χ(−∞)=π/2. -/
def chi (u : ℝ) : ℝ := Real.arctan (Real.exp (-u))
theorem chi_jet (u : ℝ) : HasDerivAt chi (-h u/2) u := by
  have D:=((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)
  have E:=(Real.hasDerivAt_arctan (Real.exp (-u))).comp u D
  apply E.congr_deriv
  unfold h
  rw [Real.cosh_eq,Real.exp_neg]
  field_simp [Real.exp_ne_zero u] <;>ring

def spinPhase (s : ℂ) (u : ℝ) := Complex.exp (I*s*(chi u:ℂ))
theorem spinPhase_jet (s : ℂ) (u : ℝ) :
    HasDerivAt (spinPhase s) (-I*s*H u/2*spinPhase s u) u := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (chi_jet u)
  have E:=(D.const_mul (I*s)).cexp
  convert E using 1
  · funext x;rfl
  · simp [H,spinPhase,Function.comp_def];ring

def physicalPhi (s k o : ℂ) (u : ℝ) := spinPhase s u*phi k o u
def physicalPsi (s k o : ℂ) (u : ℝ) := spinPhase s u*psi k o u

theorem actual_GS_reduced (s k o : ℂ) (O : o≠0) (S : o^2=k^2+1) (u : ℝ) :
    HasDerivAt (physicalPhi s k o)
      (I*(o-s*H u/2)*physicalPhi s k o u+W u*physicalPsi s k o u) u ∧
    HasDerivAt (physicalPsi s k o)
      (W u*physicalPhi s k o u-I*(o+s*H u/2)*physicalPsi s k o u) u := by
  constructor
  · apply ((spinPhase_jet s u).mul (phi_jet k o O S u)).congr_deriv
    unfold physicalPhi physicalPsi;ring
  · apply ((spinPhase_jet s u).mul (psi_jet k o O S u)).congr_deriv
    unfold physicalPhi physicalPsi;ring

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_GS_reduced
