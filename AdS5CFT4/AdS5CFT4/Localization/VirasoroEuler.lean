import AdS5CFT4.Localization.IIBR4Constant
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Euler limit of the actual four-graviton tree Gamma ratio
The independently supplied Virasoro–Shapiro world-sheet amplitude is used
only as the scattering input. The three logarithmic regulator terms
2x log n cancel because s+t+u=0; none is simply discarded. -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.VirasoroEuler

def amplitude (x y z : ℝ) := (Gamma (1-x)*Gamma (1-y)*Gamma (1-z))/(Gamma (1+x)*Gamma (1+y)*Gamma (1+z))
def p (n : ℕ) : ℝ := n+1
def row (q : ℝ) (j : ℕ) := log ((1+q/p j)/(1-q/p j))
def ls (q : ℝ) (N : ℕ) := log (GammaSeq (1-q) N)-log (GammaSeq (1+q) N)

theorem small {q : ℝ} (h : |q|≤1/2) : 0<1-q ∧ 0<1+q := by have := abs_le.mp h;constructor <;>linarith

theorem log_seq {s : ℝ} (h : 0<s) {N : ℕ} (n : 0<N) :
    log (GammaSeq s N)=s*log N+log (N.factorial)-∑ j∈range (N+1),log (s+j) := by
  have n' : 0<(N:ℝ) := by exact_mod_cast n
  have f : 0<(N.factorial:ℝ) := by positivity
  have D : 0<∏ j∈range (N+1),(s+j) := prod_pos (fun j _ ↦by positivity)
  unfold GammaSeq;rw [log_div (mul_pos (rpow_pos_of_pos n' _) f).ne' D.ne',log_mul (rpow_pos_of_pos n' _).ne' f.ne',log_rpow n',log_prod (fun j _ ↦by positivity)]

theorem ls_eq {q : ℝ} (h : |q|≤1/2) {N : ℕ} (hn : 0<N) :
    ∑ j∈range (N+1),row q j=2*q*log N+ls q N := by
  have b := small h
  have Q (j : ℕ) : row q j=log (1+q+j)-log (1-q+j) := by
    have P : 0<p j := by unfold p;positivity
    have a : 0<1+q+j := add_pos_of_pos_of_nonneg b.2 (Nat.cast_nonneg _)
    have c : 0<1-q+j := add_pos_of_pos_of_nonneg b.1 (Nat.cast_nonneg _)
    have D : 1-q/p j=(1-q+j)/p j := by unfold p;field_simp;ring
    have A : 1+q/p j=(1+q+j)/p j := by unfold p;field_simp;ring
    rw [row,A,D,div_div_div_cancel_right₀ P.ne',log_div a.ne' c.ne']
  simp_rw [Q];rw [sum_sub_distrib,ls,log_seq b.1 hn,log_seq b.2 hn];ring

theorem euler_limit {x y z : ℝ} (h : x+y+z=0) (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) :
    Tendsto (fun n : ℕ ↦∑ j∈range (n+1),(row x j+row y j+row z j)) atTop (𝓝 (log (amplitude x y z))) := by
  have C {q : ℝ} (H : |q|≤1/2) : Tendsto (ls q) atTop (𝓝 (log (Gamma (1-q))-log (Gamma (1+q)))) := by
    exact ((GammaSeq_tendsto_Gamma _).log (Gamma_pos_of_pos (small H).1).ne').sub
      ((GammaSeq_tendsto_Gamma _).log (Gamma_pos_of_pos (small H).2).ne')
  have T := ((C hx).add (C hy)).add (C hz)
  have A : log (amplitude x y z)=(log (Gamma (1-x))-log (Gamma (1+x)))+(log (Gamma (1-y))-log (Gamma (1+y)))+(log (Gamma (1-z))-log (Gamma (1+z))) := by
    unfold amplitude
    have nx := (Gamma_pos_of_pos (small hx).1).ne';have ny := (Gamma_pos_of_pos (small hy).1).ne';have nz := (Gamma_pos_of_pos (small hz).1).ne'
    have px := (Gamma_pos_of_pos (small hx).2).ne';have py := (Gamma_pos_of_pos (small hy).2).ne';have pz := (Gamma_pos_of_pos (small hz).2).ne'
    rw [log_div (by positivity) (by positivity),log_mul (mul_ne_zero nx ny) nz,log_mul nx ny,log_mul (mul_ne_zero px py) pz,log_mul px py];ring
  rw [A];apply T.congr';filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_add_distrib,sum_add_distrib,ls_eq hx hn,ls_eq hy hn,ls_eq hz hn];linear_combination -2*log (n:ℝ)*h

theorem amplitude_pos {x y z : ℝ} (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) : 0<amplitude x y z := by
  unfold amplitude;apply div_pos <;>apply mul_pos <;>first | apply Gamma_pos_of_pos;linarith [(small hx).1,(small hy).1,(small hz).1,(small hx).2,(small hy).2,(small hz).2] | apply mul_pos <;>apply Gamma_pos_of_pos <;>linarith [(small hx).1,(small hy).1,(small hz).1,(small hx).2,(small hy).2,(small hz).2]
#print axioms euler_limit
end AdS5CFT4.Localization.VirasoroEuler
