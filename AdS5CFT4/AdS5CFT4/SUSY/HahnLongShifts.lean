import AdS5CFT4.SUSY.HahnEulerWave
import AdS5CFT4.SUSY.HahnDoublePole
import AdS5CFT4.SUSY.WorldsheetNormalization
import AdS5CFT4.SUSY.StrongContactMoments

/-! # Lowest-twist long-double-trace projections of the string contact terms
The minus sign corresponds to closing the Mellin p contour to the right
at the first double pole p=2. We extract this genuine local Mellin
residue and prove its complete collinear Gauss-block decomposition.
Using it as a perturbative anomalous dimension presupposes the usual
Mellin/OPE contour matching and the independently specified tree
curvature completions and mean-field norms; no other spins are silently
set to zero. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open PositiveBlock BetaContour StrongIntegrated Localization.IIBR4Constant

def M0:Amp:=fun _ _ _↦1
def M2:Amp:=fun p q r↦quadratic p q r-3
def M3:Amp:=fun p q r↦cubic p q r-quadratic p q r/4-4
def coeffLog (M:Amp)(V:ℝ):ℂ:= -(V:ℂ)⁻¹^2*∫t,W 2 2 (log V) t*M 2 (freq t) (-freq t)
def block0 (z:ℝ):ℝ:=series 4 z
def block2 (z:ℝ):ℝ:=z^2*series 6 z

theorem residue_split {M:Amp}{A B:ℝ}(h:∀q:ℂ,M 2 q (-q)=(A:ℂ)+B*(q^2+4/9))
    {V:ℝ}(P:0<V)(L:V≤1):coeffLog M V=
    -(A:ℂ)*(9/35)*(block0 (1-V):ℝ)-(B:ℂ)*(40/693)*(block2 (1-V):ℝ):=by
  have E:coeffLog M V= -(V:ℂ)⁻¹^2*polyLog A B (log V):=by unfold coeffLog polyLog;simp_rw [h]
  have H2:=gauss_wave 2 3 (by decide) (by decide) P L
  have H3:=gauss_wave 3 5 (by decide) (by decide) P L
  norm_num at H2 H3
  rw [E,projection,H2,H3,wave20,wave30]
  rw [←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_exp,Real.exp_neg,exp_log P]
  unfold block0 block2
  have N:(V:ℂ)≠0:=Complex.ofReal_ne_zero.mpr P.ne'
  norm_num;push_cast;field_simp [N];ring

theorem splitR {V:ℝ}(P:0<V)(L:V≤1):coeffLog M0 V= -(9/35:ℂ)*(block0 (1-V):ℝ):=by
  rw [residue_split (A:=1) (B:=0) (by intro q;simp [M0]) P L];norm_num
theorem splitD4 {V:ℝ}(P:0<V)(L:V≤1):coeffLog M2 V=
    -(17/7:ℂ)*(block0 (1-V):ℝ)-(320/693:ℂ)*(block2 (1-V):ℝ):=by
  rw [residue_split (A:=85/9) (B:=8) (by intro q;unfold M2 quadratic;push_cast;ring) P L];push_cast;ring
theorem splitD6 {V:ℝ}(P:0<V)(L:V≤1):coeffLog M3 V=(80/77:ℂ)*(block2 (1-V):ℝ):=by
  rw [residue_split (A:=0) (B:= -18) (by intro q;unfold M3 cubic quadratic;push_cast;ring) P L];push_cast;ring

/-- The disconnected even-spin coefficients in eq.(4.9) of Aprile et al.
(arXiv:1706.02822), specialized to the nondegenerate twist-four family.
Their derivation from the complete free superconformal OPE is an input. -/
def disconnected (l:ℕ):ℝ:=
  2*((l+3).factorial:ℝ)^2*(2:ℝ)^2*(l+1)*(l+6)/(24*((2*l+6).factorial:ℝ))

theorem norms:disconnected 0=1/10 ∧ disconnected 2=2/63:=by norm_num [disconnected]

/-- The coefficient of log U is a⁽⁰⁾γ/2 because a change in the
dimension shifts U^{τ/2}. The nominal prefactor 1/c and powers of 
λ are stripped from these separate tree corrections. -/
def spectral (g₀ g₂ z:ℝ):ℝ:=disconnected 0*g₀/2*block0 z+disconnected 2*g₂/2*block2 z

theorem R4_data {V:ℝ}(P:0<V)(L:V≤1):
    (120*zeta 3:ℝ)*coeffLog M0 V=(spectral (-4320*zeta 3/7) 0 (1-V):ℝ):=by
  rw [splitR P L];unfold spectral;rw [norms.1,norms.2];push_cast;ring
theorem D4_data {V:ℝ}(P:0<V)(L:V≤1):
    (630*zeta 5:ℝ)*coeffLog M2 V=(spectral (-30600*zeta 5) (-201600*zeta 5/11) (1-V):ℝ):=by
  rw [splitD4 P L];unfold spectral;rw [norms.1,norms.2];push_cast;ring
theorem D6_data {V:ℝ}(P:0<V)(L:V≤1):
    (5040*(zeta 3)^2:ℝ)*coeffLog M3 V=(spectral 0 (3628800*(zeta 3)^2/11) (1-V):ℝ):=by
  rw [splitD6 P L];unfold spectral;rw [norms.1,norms.2];push_cast;ring

#print axioms splitD4
#print axioms D6_data
end AdS5CFT4.SUSY.Hahn
