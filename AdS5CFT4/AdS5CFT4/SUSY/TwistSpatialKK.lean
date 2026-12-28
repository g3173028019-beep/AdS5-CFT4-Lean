import AdS5CFT4.SUSY.TwistSpatialWeights
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! Genuine Fourier modes on the spatial circle of radius R,
using dimensionless angle t with period 2π. Twisted covariant
derivative derives the signed mass shift, not merely matching
an absolute spectrum. Source arXiv:2405.03739 §2.2. -/
noncomputable section
open Complex Real
namespace AdS5CFT4.SUSY.SpatialTwist
def waveKK(n:ℤ)(σ:ℝ)(t:ℝ):ℂ:=Complex.exp (Complex.I*((n:ℂ)+(σ:ℂ))*(t:ℂ))
lemma literal_derivative(n:ℤ)(σ t:ℝ):
 HasDerivAt (waveKK n σ) (Complex.I*((n:ℂ)+(σ:ℂ))*waveKK n σ t) t:=by
 have E:=(((hasDerivAt_id (t:ℂ)).const_mul (Complex.I*((n:ℂ)+(σ:ℂ)))).cexp).comp_ofReal
 unfold waveKK
 simpa [mul_comm,mul_left_comm,mul_assoc] using E
theorem periodic(n:ℤ)(t:ℝ):waveKK n 0 (t+2*π)=waveKK n 0 t:=by
 unfold waveKK
 push_cast
 simp only [ofReal_zero,add_zero]
 rw [show Complex.I*(n:ℂ)*((t:ℂ)+2*π)=Complex.I*(n:ℂ)*(t:ℂ)+(n:ℂ)*(2*π*Complex.I) by ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
theorem antiperiodic(n:ℤ)(t:ℝ):waveKK n (1/2) (t+2*π)= -waveKK n (1/2) t:=by
 unfold waveKK
 push_cast
 rw [show Complex.I*((n:ℂ)+1/2)*((t:ℂ)+2*π)=
    Complex.I*((n:ℂ)+1/2)*(t:ℂ)+((n:ℂ)*(2*π*Complex.I)+π*Complex.I) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul,mul_neg,mul_one]
def covKK(R Q q:ℝ)(n:ℤ)(σ t:ℝ):ℂ:=
 (1/(R:ℂ))*deriv (waveKK n σ) t-Complex.I*(q*Q:ℝ)*waveKK n σ t
def mass(R Q q:ℝ)(n:ℤ)(σ:ℝ):ℝ:=((n:ℝ)+σ)/R-q*Q
theorem cov_actual(R Q q:ℝ)(n:ℤ)(σ t:ℝ):
 covKK R Q q n σ t=Complex.I*(mass R Q q n σ:ℝ)*waveKK n σ t:=by
 rw [covKK,(literal_derivative n σ t).deriv,mass]
 push_cast;ring
theorem massless_iff(R Q q:ℝ)(n:ℤ)(σ t:ℝ):
 covKK R Q q n σ t=0 ↔ mass R Q q n σ=0:=by
 rw [cov_actual]
 simp [Complex.I_ne_zero,waveKK,Complex.exp_ne_zero]
def holonomy(R Q:ℝ):ℝ:=2*π*R*Q
theorem matched_holonomy{R:ℝ}(hR:0<R):holonomy R (1/(3*R))=2*π/3:=by
 unfold holonomy;field_simp [hR.ne'] <;>ring
def gaugino(R:ℝ)(n:ℤ):ℝ:=mass R (1/(3*R)) (3/2) n (1/2)
def tripletF(R:ℝ)(n:ℤ):ℝ:=mass R (1/(3*R)) (-1/2) n (1/2)
def tripletB(R:ℝ)(n:ℤ):ℝ:=mass R (1/(3*R)) 1 n 0
theorem gauginomass{R:ℝ}(hR:0<R)(n:ℤ):gaugino R n=(n:ℝ)/R:=by
 unfold gaugino mass
 field_simp [hR.ne'] <;>ring
theorem triplet_mass{R:ℝ}(hR:0<R)(n:ℤ):
 tripletF R n=((n:ℝ)+2/3)/R ∧ tripletB R n=((n:ℝ)-1/3)/R:=by
 unfold tripletF tripletB mass
 constructor<;>field_simp [hR.ne']<;>ring
theorem triplet_pairing{R:ℝ}(hR:0<R)(n:ℤ):tripletF R n=tripletB R (n+1):=by
 rw [(triplet_mass hR n).1,(triplet_mass hR (n+1)).2]
 push_cast;ring
theorem no_triplet_zero{R:ℝ}(hR:0<R)(n:ℤ):tripletF R n≠0 ∧ tripletB R n≠0:=by
 rw [(triplet_mass hR n).1,(triplet_mass hR n).2]
 constructor
 · intro H
   have E:3*(n:ℝ)+2=0:=by nlinarith only [(div_eq_zero_iff.mp H).resolve_right hR.ne']
   have K:3*n+2=0:=by exact_mod_cast E
   omega
 · intro H
   have E:3*(n:ℝ)-1=0:=by nlinarith only [(div_eq_zero_iff.mp H).resolve_right hR.ne']
   have K:3*n-1=0:=by exact_mod_cast E
   omega
theorem only_gaugino_zero{R:ℝ}(hR:0<R)(n:ℤ):gaugino R n=0 ↔ n=0:=by
 rw [gauginomass hR];simp [hR.ne']
/-- Mixed gauge-R anomaly cancels between four adjoints. The cubic
R-charge sum does not vanish (a global 't Hooft anomaly remains). -/
theorem R_sums:
 (3/2:ℝ)+3*(-1/2)=0 ∧ (3/2:ℝ)^3+3*(-1/2)^3=3:=by norm_num
#print axioms literal_derivative
#print axioms periodic
#print axioms antiperiodic
#print axioms cov_actual
#print axioms no_triplet_zero
#print axioms triplet_pairing
end AdS5CFT4.SUSY.SpatialTwist
