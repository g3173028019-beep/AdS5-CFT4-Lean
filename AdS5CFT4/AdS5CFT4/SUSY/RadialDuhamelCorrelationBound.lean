import AdS5CFT4.SUSY.RadialDuhamelResponseBounds
/-! For the actual normalized reflection-channel regulated radial
source, the physical coupling derivative is bounded by the direct
renormalized external source jet and measured marginal insertion.
Only a lower spectral-energy bound is used; the source can move
through degeneracies without isolating spectral lines. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix Real Complex FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

def physicalRadialRealJet(H:ℝ→HMat I)(C:HMat I)(v:ℝ→Option I→ℂ)(w:Option I→ℂ)(τ t:ℝ):ℝ:=
  2*(mixedRead (v t) (physicalRadial H τ t) w).re+
  (mixedRead (v t) ((2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) (v t)).re

theorem actual_radial_real_jet_bound(H:ℝ→HMat I)(C:HMat I)(v:ℝ→Option I→ℂ)(w:Option I→ℂ)
    (τ t a:ℝ)(hτ:0≤τ)(h:(H t).IsHermitian)
    (G:∀i,a≤h.eigenvalues i)(N:normVecSq (v t)=1):
    |physicalRadialRealJet H C v w τ t|≤
      Real.exp (-τ*a)*(2*stateSize w+2*Real.pi^2*τ*measuredMatrixSize C):=by
  have A:=actual_radial_transfer_bound (H t) h τ a hτ G (v t) w
  have B:=actual_marginal_insertion_bound (H t) h C τ a hτ G (v t) (v t)
  have V:stateSize (v t)=1:=by simp [stateSize,N]
  rw [V,mul_one] at A
  rw [V,mul_one,mul_one] at B
  change ‖mixedRead (v t) (physicalRadial H τ t) w‖≤_ at A
  unfold physicalRadialRealJet
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num :0<(2:ℝ))]
  have P:=mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans A) (by norm_num :0≤(2:ℝ))
  have Q:|(mixedRead (v t) ((2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) (v t)).re|≤
      2*Real.pi^2*τ*Real.exp (-τ*a)*measuredMatrixSize C:=(Complex.abs_re_le_norm _).trans B
  linarith

#print axioms actual_radial_real_jet_bound
end AdS5CFT4.SUSY.RadialDuhamel
