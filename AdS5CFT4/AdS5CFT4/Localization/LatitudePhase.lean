import AdS5CFT4.Localization.LatitudePairing
import AdS5CFT4.Localization.LatitudeMatsubara
/-! # The independently supplied GS Jost data, integrated
In a relative determinant all c-independent phases drop. The retained
c-dependent Dirichlet bosons have masses c+1, c,c,c; the 8 spinors
supply 8 half-phases of mass c+1/2. The coth and tanh weights distinguish
the two spin structures. No value of the determinant is taken as input. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudePhase
open LatitudeResolvent LatitudePairing LatitudeMatsubara
def phase (s p : ℝ) := coth (π*p)*(arctan (p/(s+1))+3*arctan (p/s))-4*tanh (π*p)*arctan (p/(s+1/2))
def J (s p : ℝ) := p*(4*tanh (π*p)*den (s+1/2) p-coth (π*p)*den (s+1) p-3*coth (π*p)*den s p)
def zeroMode (s p : ℝ) := (1/π)*(den (s+1) p+3*den s p)
private theorem ader {s : ℝ} (h : 0<s) (r p : ℝ) (hr : 0≤r) :
    HasDerivAt (fun t ↦arctan (p/(t+r))) (-p*den (s+r) p) s := by
  have B:=add_pos_of_pos_of_nonneg h hr
  have d:=(Real.hasDerivAt_arctan _).comp s ((hasDerivAt_const s p).div ((hasDerivAt_id' s).add_const r) B.ne')
  apply d.congr_deriv;unfold den;simp only [Pi.div_apply]
  field_simp [B.ne',show 1+(p/(s+r))^2≠0 by positivity,show p^2+(s+r)^2≠0 by positivity];ring
theorem slope {s : ℝ} (h : 0<s) (p : ℝ) : HasDerivAt (fun t ↦phase t p) (J s p) s := by
  have D:=ader h 0 p le_rfl;simp only [add_zero] at D
  have B:=((ader h 1 p zero_le_one).add (D.const_mul 3)).const_mul (coth (π*p))
  have A:=(ader h (1/2) p (by norm_num)).const_mul (4*tanh (π*p))
  apply (B.sub A).congr_deriv;unfold J;ring
private theorem toG {s r p v : ℝ} (H : HasSum (mode r p) v) :
    HasSum (fun n ↦G r s n p) ((2/π)*p^2*den s p*v) := by
  apply (H.mul_left ((2/π)*p^2*den s p)).congr_fun
  intro n;unfold G K mode den;ring
theorem spectral {s p : ℝ} (hp : 0<p) : HasSum (fun n ↦F s n p) (J s p+zeroMode s p) := by
  have A:=((toG (s:=s+1/2) (fermion hp)).mul_left 4).sub (toG (s:=s+1) (boson hp))
  have B:=A.sub ((toG (s:=s) (boson hp)).mul_left 3)
  convert B using 1
  · rfl
  unfold J zeroMode;field_simp [hp.ne',pi_ne_zero];ring
theorem zero_i {s : ℝ} (h : 0<s) : IntegrableOn (zeroMode s) (Ioi 0) :=
  ((den_int (show 0<s+1 by positivity)).add ((den_int h).const_mul 3)).const_mul (1/π)
theorem integral_slope {s : ℝ} (h : 0<s) :
    (∫ p in Ioi (0:ℝ), J s p)=1/(2*(1+s))-3/(2*s) := by
  let R:=fun p : ℝ ↦∑' n,F s n p
  have Ri : IntegrableOn R (Ioi 0) := Integrable.of_integral_ne_zero (by change (∫ p in Ioi (0:ℝ),∑' n,F s n p)≠0;rw [integrated h];positivity)
  have E {p : ℝ} (hp : 0<p) : J s p=R p-zeroMode s p := by simpa [R,(spectral (s:=s) hp).tsum_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp ↦E hp),integral_sub Ri (zero_i h)]
  unfold R zeroMode
  rw [integrated h,integral_const_mul,integral_add (den_int (show 0<s+1 by positivity)) ((den_int h).const_mul 3),
    integral_const_mul,den_val (show 0<s+1 by positivity),den_val h];field_simp [pi_ne_zero,h.ne',show s+1≠0 by positivity,show 1+s≠0 by positivity];ring
#print axioms integral_slope
end AdS5CFT4.Localization.LatitudePhase

