import AdS5CFT4.Localization.WallRadialDerivative
import AdS5CFT4.Localization.JanusComplexMoments
import AdS5CFT4.Localization.TTStarLaguerreTower
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The true S-wall Fourier moments of arbitrary radial degree are
exactly the same monic Laguerre family as the previously independently
measured S⁴ protected radial tower. This follows by real-measure
holomorphic parameter differentiation, with actual DCT already proved.
-/
noncomputable section
open MeasureTheory Filter Complex Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere

def αr (n : ℕ) : ℝ := ((n:ℝ)^2-1)/2
def αc (n : ℕ) : ℂ := (αr n:ℂ)
def LP (n k : ℕ) : ℂ[X] := (TTStarLaguerreTower.P (αr n) k).map Complex.ofRealHom

@[simp] lemma LP_zero (n : ℕ) : LP n 0=1:=by simp [LP,TTStarLaguerreTower.P]

theorem LP_raise (n k : ℕ) (u : ℂ) :
    (LP n (k+1)).eval u=(u-αc n-k)*(LP n k).eval u-u*(LP n k).derivative.eval u:=by
  unfold LP
  rw [TTStarLaguerreTower.P]
  simp [map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.derivative_map,αc]
  ring

def base {n : ℕ} (s : ℂ) (m : C n) : ℂ :=
  Complex.I^(n.choose 2)*(s⁻¹)^(αc n)*packet s⁻¹ m

lemma base_read {n : ℕ} (N : 0<n) {s : ℂ} (S : 0<s.re) (m : C n) :
    moment 0 s m=base s m := by
  have H:s≠0:=JanusRadialCorrelation.b_nonzero S
  have D:(αc n)=((n:ℂ)^2-1)/2:=by unfold αc αr;push_cast;rfl
  have E:(Complex.I/s)^(n.choose 2)*z n s=Complex.I^(n.choose 2)*(s⁻¹)^(αc n):=by
    rw [D,←dimension n N,Complex.cpow_add _ _ (inv_ne_zero H),Complex.cpow_natCast]
    unfold z;rw [div_eq_mul_inv,mul_pow];ring
  unfold moment jet base
  simp only [pow_zero,one_mul,packet]
  rw [polynomial S m,E]

lemma inv_re_pos {s : ℂ} (S : 0<s.re) : 0<Complex.re (s⁻¹) := by
  rw [Complex.inv_re]
  exact div_pos S (Complex.normSq_pos.mpr (JanusRadialCorrelation.b_nonzero S))

lemma cpow_inv_D {s : ℂ} (S : 0<s.re) (a : ℂ) :
    HasDerivAt (fun u:ℂ ↦(u⁻¹)^a) (-a*(s⁻¹)^a/s) s:=by
  have H:s≠0:=JanusRadialCorrelation.b_nonzero S
  have K:s⁻¹∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (inv_re_pos S))
  have T:=(hasDerivAt_inv H).cpow_const (c:=a) K
  convert T using 1
  rw [Complex.cpow_sub _ _ (inv_ne_zero H),Complex.cpow_one]
  field_simp [H] <;>ring

lemma qdiv_D {n : ℕ} {s : ℂ} (S : s≠0) (m : C n) :
    HasDerivAt (fun u:ℂ ↦(qrad m:ℂ)/u) (-(qrad m:ℂ)/s^2) s:=by
  convert (hasDerivAt_const s (qrad m:ℂ)).div (hasDerivAt_id s) S using 1
  · rfl
  · simp

lemma base_packet_rewrite {n : ℕ} (s : ℂ) (m : C n) :
    packet s⁻¹ m=Complex.exp (-(qrad m:ℂ)/s)*poly m:=by
  unfold packet W qrad
  congr 2
  push_cast
  ring

lemma base_D {n : ℕ} {s : ℂ} (S : 0<s.re) (m : C n) :
    HasDerivAt (fun u:ℂ ↦base u m)
      ((-αc n/s+(qrad m:ℂ)/s^2)*base s m) s:=by
  have H:s≠0:=JanusRadialCorrelation.b_nonzero S
  have A:=cpow_inv_D S (αc n)
  have B:=((qdiv_D H m).neg.cexp).mul_const (poly m)
  have T:=(A.mul B).const_mul (Complex.I^(n.choose 2))
  convert T using 1
  · funext u;unfold base;rw [base_packet_rewrite,neg_div];simp only [Pi.mul_apply,Pi.neg_apply];ring
  · unfold base;rw [base_packet_rewrite,neg_div]
    simp only [Pi.mul_apply,Pi.neg_apply,neg_neg,neg_div]
    ring

def momentClosed {n : ℕ} (k : ℕ) (s : ℂ) (m : C n) : ℂ :=
  ((-1:ℂ)^k/s^k)*(LP n k).eval ((qrad m:ℂ)/s)*base s m

theorem momentClosed_D {n : ℕ} (k : ℕ) {s : ℂ} (S : 0<s.re) (m : C n) :
    HasDerivAt (fun u:ℂ ↦momentClosed k u m) (-momentClosed (k+1) s m) s:=by
  have H:s≠0:=JanusRadialCorrelation.b_nonzero S
  have A:=JanusRadialCorrelation.factor_D k ((-1:ℂ)^k) H
  have B:=((LP n k).hasDerivAt ((qrad m:ℂ)/s)).comp s (qdiv_D H m)
  have C:=base_D S m
  convert (A.mul B).mul C using 1
  · rfl
  · unfold momentClosed
    rw [LP_raise,pow_succ,pow_succ s]
    simp only [Function.comp_apply,Pi.mul_apply]
    field_simp [H]
    ring

theorem all_moments {n : ℕ} (N : 0<n) (k : ℕ) {s : ℂ} (S : 0<s.re) (m : C n) :
    moment k s m=momentClosed k s m := by
  induction k generalizing s with
  | zero => rw [base_read N S];simp [momentClosed]
  | succ k ih =>
    have D:=momentClosed_D k S m
    have E:HasDerivAt (fun u:ℂ ↦moment k u m) (-momentClosed (k+1) s m) s:=by
      apply D.congr_of_eventuallyEq
      filter_upwards [JanusRadialCorrelation.real_nhds S] with u U
      exact ih U
    exact neg_injective ((moment_D k S m).unique E)

#print axioms base_read
#print axioms momentClosed_D
#print axioms all_moments
end AdS5CFT4.Localization.WallRadial
