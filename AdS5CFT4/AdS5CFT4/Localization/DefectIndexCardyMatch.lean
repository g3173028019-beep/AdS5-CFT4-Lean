import AdS5CFT4.Localization.DefectIndexModular
import AdS5CFT4.Localization.DefectIndexCardyProduct
/-! # Fixed-rank selected Cardy limit of the actual decorated SCI
The exact localized index (not a guessed saddle weight) is evaluated
on a fixed scaled-holonomy family. Given the classical Jacobi
S identity G.7, the original residue sum normalized by its complete
Bernoulli/quasiperiod exponent tends to 1. The rank shift N-1 arises
from the literal product over all other colors, not an inserted
large-N replacement. No claim of contour-saddle dominance.
-/
open Complex Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexCardyMatch
open DefectIndexTheta DefectIndexModular DefectIndexCardyProduct
theorem sigma_ne {e:ℝ}(E:0 < e):sigma e≠0:=
  mul_ne_zero (by exact_mod_cast E.ne') Complex.I_ne_zero
theorem inverse_sigma {e:ℝ}(E:0 < e):-1/sigma e=kappa e:=by
  unfold sigma kappa
  have Z:(e:ℂ)≠0:=by exact_mod_cast E.ne'
  field_simp [Z,Complex.I_ne_zero]
  exact Complex.I_sq.symm
theorem kappa_im {e:ℝ}(E:0 < e):0 < (kappa e).im:=by
  unfold kappa
  rw [Complex.div_ofReal_im,Complex.I_im]
  positivity
theorem strip {e ρ:ℝ}(E:0 < e)(R:0 < ρ)(S:2*ρ < 1):
    0 < 2*((ρ:ℂ)*sigma e).im ∧ 2*((ρ:ℂ)*sigma e).im < (sigma e).im:=by
  unfold sigma
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_zero,zero_mul,mul_one,zero_add,add_zero]
  constructor
  · positivity
  · nlinarith [mul_pos E (show 0 < 1-2*ρ by linarith)]
theorem pair_specialize {e:ℝ}(E:0 < e)(ρ:ℝ)(d:ℂ):
    remainderPair (sigma e) ((ρ:ℂ)*sigma e) (sigma e*d)=pair ρ d e:=by
  have Z:=sigma_ne E
  have K:=inverse_sigma E
  have A:argA (sigma e) ((ρ:ℂ)*sigma e) (sigma e*d)/sigma e-1/sigma e =
    d+2/3-(ρ:ℂ)/3+Complex.I*(2/3)/(e:ℂ):=by
    calc _=d+2/3-(ρ:ℂ)/3+(2/3)*(-1/sigma e):=by unfold argA;field_simp [Z] <;>ring
         _=_:=by rw [K];unfold kappa;ring
  have B:argB (sigma e) ((ρ:ℂ)*sigma e) (sigma e*d)/sigma e-1/sigma e-1 =
    -d-2/3+(ρ:ℂ)/3+Complex.I*(1/3)/(e:ℂ):=by
    calc _= -d-2/3+(ρ:ℂ)/3+(1/3)*(-1/sigma e):=by unfold argB;field_simp [Z] <;>ring
         _=_:=by rw [K];unfold kappa;ring
  have C:argC (sigma e) ((ρ:ℂ)*sigma e) (sigma e*d)/sigma e =
    d+1/3-2*(ρ:ℂ)/3+Complex.I*(1/3)/(e:ℂ):=by
    calc _=d+1/3-2*(ρ:ℂ)/3+(1/3)*(-1/sigma e):=by unfold argC;field_simp [Z] <;>ring
         _=_:=by rw [K];unfold kappa;ring
  have D:argD (sigma e*d)/sigma e= -d:=by unfold argD;field_simp [Z] <;>ring
  unfold remainderPair pair shifted
  rw [A,B,C,D,K]
  push_cast
  ring
theorem actual_normalized {e:ℝ}(E:0 < e)(S:JacobiS (sigma e)){N:ℕ}(ρ:ℝ)(v:Fin (N+1)→ℂ):
    normalized (sigma e) ((ρ:ℂ)*sigma e) (fun i ↦sigma e*v i)=DefectIndexCardyProduct.residual ρ v e:=by
  have Q:0 < (-1/sigma e).im:=by rw [inverse_sigma E];exact kappa_im E
  rw [normalized_exact (sigma_ne E) Q S]
  unfold DefectIndexCardyProduct.residual
  apply sum_congr rfl;intro i _
  apply prod_congr rfl;intro j _
  rw [show sigma e*v j-sigma e*v i=sigma e*(v j-v i) by ring,pair_specialize E]
theorem cardy {N:ℕ}(ρ:ℝ)(v:Fin (N+1)→ℂ)
    (H:Function.Injective (fun i ↦exp2 (v i)))(S:∀e:ℝ,0 < e →JacobiS (sigma e)):
    Tendsto (fun e:ℝ ↦normalized (sigma e) ((ρ:ℂ)*sigma e) (fun i ↦sigma e*v i))
      (𝓝[>] 0) (𝓝 1):=by
  apply (residual_limit ρ v H).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  exact (actual_normalized (show 0 < e from E) (S e E) ρ v).symm
#print axioms pair_specialize
#print axioms actual_normalized
#print axioms cardy
end AdS5CFT4.Localization.DefectIndexCardyMatch
