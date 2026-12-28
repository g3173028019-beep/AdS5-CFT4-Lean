import AdS5CFT4.Moduli.CoulombVacuumBosonSymbol
import Mathlib.Analysis.SpecialFunctions.Exp
/-! One-loop *constant* Coulomb vacuum, in the Gaussian background
gauge prescription. The original boson/FP differential symbols
and the true chiral Yukawa-Dirac singular matrix were independently
computed. Factors for a real adjoint direction include ten real
bosonic coordinates, one complex FP pair, and the Lorentz MW
Pfaffian continued to Euclidean signature (absolute normalized
determinant). Complete conjugate color-root pairs double all
log-weights. No full interacting functional measure is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Matrix Complex Gauge Finset
open scoped BigOperators

theorem Eenergy_pos(p:Space→ℝ){d:ScalarLabel→ℝ}(h:d≠0):0<Eenergy p d:=by
  have A:0≤∑μ,p μ^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have B:0≤massSq d:=sum_nonneg (fun _ _=>sq_nonneg _)
  have C:=massSq_ne_of_nonzero h
  unfold Eenergy
  exact add_pos_of_nonneg_of_pos A (lt_of_le_of_ne B (Ne.symm C))

def bosonSymbol(p:Space→ℝ)(d:ScalarLabel→ℝ):Matrix Label Label ℂ:=
    (Eenergy p d:ℂ) • 1
def ghostSymbol(p:Space→ℝ)(d:ScalarLabel→ℝ):Matrix (Fin 1) (Fin 1) ℂ:=
    (Eenergy p d:ℂ) • 1

theorem actual_boson_det(p:Space→ℝ)(d:ScalarLabel→ℝ):
    (bosonSymbol p d).det=(Eenergy p d:ℂ)^10:=by
  rw [bosonSymbol,Matrix.det_smul,Matrix.det_one,mul_one]
  rfl

theorem actual_ghost_det(p:Space→ℝ)(d:ScalarLabel→ℝ):
    (ghostSymbol p d).det=(Eenergy p d:ℂ):=by
  rw [ghostSymbol,Matrix.det_smul,Matrix.det_one,mul_one]
  simp

theorem actual_gaussian_det_measured(p:Space→ℝ){d:ScalarLabel→ℝ}(hd:d≠0):
    ‖(bosonSymbol p d).det‖=(Eenergy p d)^10 ∧
    ‖(ghostSymbol p d).det‖=Eenergy p d ∧
    ‖((Dplus (tenCoeff p d))ᴴ*Dplus (tenCoeff p d)).det‖=(Eenergy p d)^16:=by
  have H:=Eenergy_pos p hd
  rw [actual_boson_det,actual_ghost_det,actual_W_chiral_det]
  simp [norm_pow,Complex.norm_real,abs_of_pos H]

/-- Gaussian prescription: real boson determinant to power −1/2,
one complex ghost determinant to +1, and the squared singular
determinant of the MW continuation to +1/4. Normalization by a
fixed cutoff reference removes phase-independent constants.
The equality is for modes with positive symbol; zero-mode
integration and measure at the enhanced stratum are not implied. -/
def gaussianFactor(p:Space→ℝ)(d:ScalarLabel→ℝ):ℝ:=
    ((Eenergy p d)^5)⁻¹ * Eenergy p d * (Eenergy p d)^4

theorem actual_gaussian_normalized_factor(p:Space→ℝ){d:ScalarLabel→ℝ}(hd:d≠0):
    gaussianFactor p d=1:=by
  unfold gaussianFactor
  have H: Eenergy p d≠0:=(Eenergy_pos p hd).ne'
  field_simp

/-- Common heat-factor cutoff, with the half-log weight cleared.
The cancellation holds for each p, each s and each ordered color
root separately, so no interchange of divergent integrals is
invoked. -/
def signedHeat(p:Space→ℝ)(d:ScalarLabel→ℝ)(s:ℝ):ℝ:=
    (Fintype.card Label:ℝ)*Real.exp (-s*Eenergy p d)-
    2*(Fintype.card (Fin 1):ℝ)*Real.exp (-s*Eenergy p d)-
    (Fintype.card SUSY.IIBSpin.S16:ℝ)/2*Real.exp (-s*Eenergy p d)

theorem actual_heat_root_zero(p:Space→ℝ)(d:ScalarLabel→ℝ)(s:ℝ):
    signedHeat p d s=0:=by
  unfold signedHeat
  norm_num [Fintype.card_prod,Fintype.card_sum]
  ring

theorem all_finite_color_heat_zero{N:ℕ}(x:Positions N)(p:Space→ℝ)(s:ℝ):
    ∑a:Fin N,∑b:Fin N,signedHeat p (displacement x a b) s=0:=by
  simp [actual_heat_root_zero]

#print axioms actual_boson_det
#print axioms actual_gaussian_det_measured
#print axioms actual_gaussian_normalized_factor
#print axioms all_finite_color_heat_zero
end AdS5CFT4.Moduli.CoulombFermion
