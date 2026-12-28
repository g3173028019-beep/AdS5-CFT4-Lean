import AdS5CFT4.SUSY.SchurIIBHarmonicJet
import AdS5CFT4.SUSY.SchurAdS5Dirac
/-! Selected Kaluza-Klein spinor mass towers obtained from an
independently defined ten-dimensional linear dilatino equation,
arXiv:2004.02909 (15), rather than assuming the mass spectrum.
The constant axio-dilaton and only background F5 are part of this
linearization. The two mass towers are not the complete IIB
fermionic spectrum (no gravitino mixing is included). -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin
/-- Unit-radius equations on the actual nonzero selected harmonic
at its regular north-pole coframe. D_A is the independently
specified AdS covariant first-jet contraction. -/
theorem heavy_reduction(k:ℕ)(v:V4)(A:Fin 5→V4):
 dilatino (heavyU k) v A (heavyS k)=0 ↔
 dA A+((k:ℂ)+7/2) • v=0:=by
 rw [reduced _ _ _ _ _ (heavy_eigen k) (heavy_nonzero k)]
 have E:Complex.I*(-Complex.I*((k:ℂ)+5/2))+1=(k:ℂ)+7/2:=by
  rw [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul];ring
 rw [E]
theorem light_reduction(k:ℕ)(v:V4)(A:Fin 5→V4):
 dilatino (lightU k) v A (lightS k)=0 ↔
 dA A-((k:ℂ)+3/2) • v=0:=by
 rw [reduced _ _ _ _ _ (light_eigen k) (light_nonzero k)]
 have E:Complex.I*(Complex.I*((k:ℂ)+5/2))+1= -((k:ℂ)+3/2):=by
  rw [←mul_assoc,Complex.I_mul_I,neg_one_mul];ring
 rw [E,neg_smul,←sub_eq_add_neg]
/-- Restore physical radius. The geometric first derivatives and
rescaled five-form have the common inverse-radius factor; mass
sign follows the checked chiral EOM. Standard AdS5 dimension comes
from the actual radial differential equation proved separately. -/
def lightMass(k:ℕ)(L:ℝ):ℝ:=((k:ℝ)+3/2)/L
def heavyMass(k:ℕ)(L:ℝ):ℝ:= -((k:ℝ)+7/2)/L
theorem dimension(k:ℕ){L:ℝ}(h:0<L):
 SchurKK.standardDim (lightMass k L) L=(k:ℝ)+7/2 ∧
 SchurKK.standardDim (heavyMass k L) L=(k:ℝ)+11/2:=by
 simp only [SchurKK.standard_mass_dim,lightMass,heavyMass,div_mul_cancel₀ _ h.ne']
 have H:(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
 rw [abs_of_nonneg (show 0≤(k:ℝ)+3/2 by linarith),
     abs_of_nonpos (show -((k:ℝ)+7/2)≤0 by linarith)]
 constructor<;>ring
#print axioms light_reduction
#print axioms heavy_reduction
#print axioms dimension
end AdS5CFT4.SUSY.IIBSpin
