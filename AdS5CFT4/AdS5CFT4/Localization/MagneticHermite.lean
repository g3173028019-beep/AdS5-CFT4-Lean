import AdS5CFT4.Localization.WilsonMultiplicative
import Mathlib.Algebra.Polynomial.Taylor
/-! # Complex displacement in the real Gaussian oscillator basis
The phase rotation behind electric/magnetic duality is not a contour
shift assertion. Resolve a real eigenvalue translated by a complex
source in the actual real Gaussian orthogonal Hermite basis. -/
open Polynomial Finset MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticHermite
open WilsonMultiplicative
def H (n : ℕ) : ℂ[X] := (hermiteR n).map Complex.ofRealHom
theorem degree (n : ℕ) : (H n).natDegree=n := ((hermiteR_monic n).natDegree_map Complex.ofRealHom).trans (hermiteR_natDegree n)
theorem monic (n : ℕ) : (H n).Monic := (hermiteR_monic n).map _
theorem at_real (n : ℕ) (x : ℝ) : (H n).eval (x:ℂ)=(hfun n x:ℂ) := by
  unfold H hfun;rw [eval_map];exact eval₂_hom _ _
theorem lower (n : ℕ) : (H (n+1)).derivative=C ((n+1:ℕ):ℂ)*H n := by
  unfold H;rw [derivative_map,hermiteR_lower];simp

theorem derivatives (n k : ℕ) (le : k≤n) :
    (Polynomial.derivative^[k]) (H n)=C (n.descFactorial k:ℂ)*H (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have K : k≤n := by omega
    obtain ⟨j,J⟩ : ∃j,n-k=j+1 := ⟨n-(k+1),by omega⟩
    rw [Function.iterate_succ_apply',ih K,derivative_C_mul,J,lower,show n-(k+1)=j by omega,Nat.descFactorial_succ,Nat.cast_mul,J,map_mul]
    ring

def coeff (n k : ℕ) : ℂ := (n.descFactorial k:ℂ)/(k.factorial:ℂ)
theorem hc (n k : ℕ) (le : k≤n) (x : ℝ) :
    (hasseDeriv k (H n)).eval (x:ℂ)=coeff n k*(hfun (n-k) x:ℂ) := by
  have P := congrFun (factorial_smul_hasseDeriv (R:=ℂ) k) (H n)
  change k.factorial • (hasseDeriv k (H n))= _ at P
  have D := congrArg (fun p : ℂ[X] ↦p.eval (x:ℂ)) (P.trans (derivatives n k le))
  simp only [LinearMap.smul_apply,Polynomial.eval_smul,nsmul_eq_mul,eval_mul,eval_natCast,eval_C,at_real] at D
  unfold coeff;field_simp [show (k.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero k];linear_combination D

def shift (n : ℕ) (z : ℂ) (x : ℝ) := (H n).eval (x+z)
def amp (n k : ℕ) (z : ℂ) := coeff n k*z^k
theorem expansion (n : ℕ) (z : ℂ) (x : ℝ) :
    shift n z x=∑k∈range (n+1),amp n k z*(hfun (n-k) x:ℂ) := by
  unfold shift;rw [add_comm,←taylor_eval]
  rw [(taylor (x:ℂ) (H n)).eval_eq_sum_range' (n:=n+1) (by rw [natDegree_taylor,degree];omega) z]
  apply sum_congr rfl;intro k hk;rw [taylor_coeff,hc n k (mem_range_succ_iff.mp hk) x,amp];ring

theorem orth_i (n m : ℕ) : Integrable (fun x ↦(hfun n x:ℂ)*(hfun m x:ℂ)) stdGaussian := by
  have I := integrable_gaussianPoly (hermiteR n*hermiteR m) 0
  simpa [hfun] using (I.ofReal (𝕜:=ℂ))

theorem orth (n m : ℕ) : (∫x,(hfun n x:ℂ)*(hfun m x:ℂ) ∂stdGaussian)=if n=m then (n.factorial:ℂ) else 0 := by
  simp_rw [←Complex.ofReal_mul];rw [integral_complex_ofReal]
  have Q := hermiteGram_zero_source n m
  simp [hermiteGram,gaussianPoly] at Q
  unfold hfun;rw [Q];split <;>simp

#print axioms expansion
#print axioms orth
end AdS5CFT4.Localization.MagneticHermite
