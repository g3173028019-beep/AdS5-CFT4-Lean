import AdS5CFT4.SUSY.D3KSEWarpNecessity
import AdS5CFT4.SUSY.SchurIIBKillingPatch
/-! Pure single-center throat H=L⁴/r⁴. The actual full D3
warp amplitude is sqrt(r/L); after z=L²/r it is the
normalized radial z^(−1/2) branch of the independently
verified product KSE. Local selected gamma frame comparison
is radial/amplitude only; no global spin atlas inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Real
lemma throat_amplitude{L r:ℝ}(l:0<L)(rr:0<r):
 exp (-(log (L^4/r^4)/4)/2)=sqrt (r/L):=by
 rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos rr l),Real.log_div (pow_ne_zero 4 l.ne') (pow_ne_zero 4 rr.ne'),
  Real.log_pow,Real.log_pow,Real.log_div rr.ne' l.ne']
 congr 1
 ring
lemma poincare_normalization{L r:ℝ}(l:0<L)(rr:0<r):
 sqrt (r/L)=sqrt L*(L^2/r)^(-1/2:ℝ):=by
 rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos rr l),Real.rpow_def_of_pos l,
 Real.rpow_def_of_pos (div_pos (sq_pos_of_pos l) rr),←Real.exp_add,
 Real.log_div rr.ne' l.ne',Real.log_div (pow_ne_zero 2 l.ne') rr.ne',Real.log_pow]
 congr 1
 ring
theorem actual_poincare_amplitude{L r:ℝ}(l:0<L)(rr:0<r)(b:V4)(x:Boundary):
 exp (-(log (L^4/r^4)/4)/2) • b=
 sqrt L • IIBSpin.wave 0 b x (L^2/r):=by
 rw [throat_amplitude l rr,poincare_normalization l rr]
 unfold IIBSpin.wave bx
 simp [smul_smul]
/-- Prior verified product AdS5/S5 KSE permits arbitrary
positive Weyl initial components, while the x-independent
full warp sector is genuinely projected, thus 16→32
on the selected near-horizon product patch. -/
theorem throat_initial_count:Module.finrank ℝ V16=32∧Module.finrank ℝ selected=16:=
 ⟨real_initial_dim,actual_16⟩
theorem throat_actual_RR_equations{L z:ℝ}(l:0<L)(hz:0<z)(f:V16)(x:Boundary)(j:Fin 5):
 packedA L f x z j+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GALower j *ᵥ packed f x z))=0∧
 packedS L f x z j+(1/2:ℂ) • (rrPhysical (4/L) *ᵥ (GS j *ᵥ packed f x z))=0:=
 ⟨packed_adS l hz f x j,packed_sphere l hz f x j⟩
#print axioms actual_poincare_amplitude
#print axioms throat_initial_count
#print axioms throat_actual_RR_equations
end AdS5CFT4.SUSY.IIBSpin.WarpD3
