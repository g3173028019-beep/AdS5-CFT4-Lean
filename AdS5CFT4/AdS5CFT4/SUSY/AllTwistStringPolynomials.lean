import AdS5CFT4.SUSY.ScalarMellinCasimirBasis
import AdS5CFT4.SUSY.StringPoleNormalization

/-! # Reconstruct both complete scalar one-loop Mellin pole polynomials
Solve the charge-resolved mixed unitarity sum in the intertwining
Casimir basis, instead of continuing the s=4,6 numbers by interpolation.
The comparison keeps the normalized 0|3+3|0 and identical 3|3 terms
separate. No local crossing polynomial follows from this construction. -/
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open MixedString

def triangle (a:ℕ→ℝ):=480*a 0+5760*a 1+10080*a 2+4480*a 3+504*a 4
def bubble (a:ℕ→ℝ):=259200/7*a 0+26438400/7*a 1+36741600*a 2+87264000*a 3+
    71928000*a 4+23794560*a 5+3195720*a 6+142560*a 7

theorem spectral_ratio (n:ℕ):
    s₁ n=norm₀ n*((spec n+5)*(spec n+8)^2*(spec n+9)/6) ∧
    s₂ n=norm₀ n*((spec n+5)^2*(spec n+8)^3*(spec n+9)^2/28):=by
  unfold s₁ s₂ norm₀ spec k5;constructor <;>field_simp <;>ring

theorem spectral_polynomials (n:ℕ):
    triangle (rho n)=s₁ n ∧ bubble (rho n)=s₂ n:=by
  rw [(spectral_ratio n).1,(spectral_ratio n).2]
  unfold triangle bubble rho;norm_num [relative,node];constructor <;>ring

theorem from_charge_data (n:ℕ):
    triangle (rho n)=∑p∈Finset.range (n+3),single n p ∧ bubble (rho n)=∑p∈Finset.range (n+3),square n p:=by
  rw [(all_charges n).1,(all_charges n).2];exact spectral_polynomials n

/-- One quarter of the scalar Mellin basis combination multiplies ψ.
Drummond–Paul (3.14) has two ordered triangle terms in the raw convention
and one bubble term; raw 2² external normalization times (4c)²=64c². -/
theorem reconstructed (s:ℝ):
    ((triangle (fun q↦M q s)/4:ℝ):ℂ)=2/64*pubT s ∧
    ((bubble (fun q↦M q s)/4:ℝ):ℂ)=1/64*pubB s:=by
  unfold triangle bubble M pubT pubB;norm_num [fall];push_cast;constructor <;>ring

/-- Now every S-channel pole, not just the first two. This uses the
specified source tree projections for higher twist. Crossed and regular
contact terms are not being inferred from the S-channel alone. -/
theorem every_pole (n:ℕ):
    Filter.Tendsto (fun h:ℂ↦2*h*polar pubT 2 (4+2*n+2*h)) OneLoopLC.hole
      (nhds ((triangle (fun q↦M q (4+2*n))/2:ℝ):ℂ)) ∧
    Filter.Tendsto (fun h:ℂ↦2*h*polar pubB 1 (4+2*n+2*h)) OneLoopLC.hole
      (nhds ((bubble (fun q↦M q (4+2*n))/2:ℝ):ℂ)):=by
  have A:=reconstructed (4+2*(n:ℝ));push_cast at A ⊢
  constructor
  · convert residue (f:=pubT) 2 n (by unfold pubT;fun_prop) using 2
    linear_combination 2*A.1
  · convert residue (f:=pubB) 1 n (by unfold pubB;fun_prop) using 2
    linear_combination 2*A.2

#print axioms from_charge_data
#print axioms reconstructed
#print axioms every_pole
end AdS5CFT4.SUSY.StringTowers
