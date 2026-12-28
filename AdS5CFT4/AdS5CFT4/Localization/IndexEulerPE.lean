import AdS5CFT4.Localization.KKSpectralTower
import Mathlib.Analysis.SpecialFunctions.Log.Summable
/-! Genuine analytic plethystic exponential in the unit disk.
The double series is absolutely summable, so the two different
expansions (KK oscillator plethystics and Euler factors) agree
without presuming a formal rearrangement or a branch of log. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.KKIndex

def cycleTerm(z:ℂ)(n:ℕ):ℂ:=z^(n+1)/((n:ℂ)+1)/(1-z^(n+1))
def doubleTerm(z:ℂ)(nk:ℕ×ℕ):ℂ:=z^((nk.1+1)*(nk.2+1))/((nk.1:ℂ)+1)

theorem power_lt_unit {z:ℂ}(H:‖z‖<1)(n:ℕ):‖z^(n+1)‖<1:=by
  rw [norm_pow,pow_succ]
  have B:‖z‖^n≤1:=pow_le_one₀ (norm_nonneg _) H.le
  calc ‖z‖^n*‖z‖≤1*‖z‖:=mul_le_mul_of_nonneg_right B (norm_nonneg _)
       _<1:=by simpa using H

theorem double_abs {z:ℂ}(H:‖z‖<1):Summable (fun nk:ℕ×ℕ↦‖doubleTerm z nk‖):=by
  have B:=summable_geometric_of_lt_one (norm_nonneg z) H
  have C:Summable (fun nk:ℕ×ℕ↦‖z‖^nk.1*‖z‖^nk.2):=by
    apply summable_mul_of_summable_norm <;> simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] using B
  apply C.of_nonneg_of_le (fun _↦norm_nonneg _)
  intro nk
  unfold doubleTerm
  rw [norm_div,norm_pow,←pow_add]
  have D:1≤‖(nk.1:ℂ)+1‖:=by rw [←Nat.cast_succ,Complex.norm_natCast];exact_mod_cast Nat.succ_pos nk.1
  apply (div_le_self (pow_nonneg (norm_nonneg _) _) D).trans
  apply pow_le_pow_of_le_one (norm_nonneg _) H.le
  nlinarith [Nat.zero_le (nk.1*nk.2)]

theorem row_sum {z:ℂ}(H:‖z‖<1)(n:ℕ):
    (∑'k:ℕ,doubleTerm z (n,k))=cycleTerm z n:=by
  have E:∀k:ℕ,doubleTerm z (n,k)=(z^(n+1))^k*(z^(n+1)/((n:ℂ)+1)):=by
    intro k;unfold doubleTerm
    rw [Nat.mul_succ,pow_add,pow_mul];ring
  simp_rw [E]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one (power_lt_unit H n)]
  unfold cycleTerm;ring

theorem col_sum {z:ℂ}(H:‖z‖<1)(k:ℕ):
    (∑'n:ℕ,doubleTerm z (n,k))= -log (1-z^(k+1)):=by
  have S:= (hasSum_taylorSeries_neg_log' (power_lt_unit H k)).tsum_eq
  simp_rw [doubleTerm,Nat.mul_comm,pow_mul]
  exact S

theorem cycle_summable{z:ℂ}(H:‖z‖<1):Summable (cycleTerm z):=by
  apply Summable.of_norm
  have B:=((summable_geometric_of_lt_one (norm_nonneg z) H).mul_right ((1-‖z‖)⁻¹))
  apply B.of_nonneg_of_le (fun _↦norm_nonneg _)
  intro n
  unfold cycleTerm
  rw [norm_div,norm_div,norm_pow]
  have D:1≤‖(n:ℂ)+1‖:=by rw [←Nat.cast_succ,Complex.norm_natCast];exact_mod_cast Nat.succ_pos n
  have P:‖z‖^n≤1:=pow_le_one₀ (norm_nonneg z) H.le
  have E:‖z‖^(n+1)≤‖z‖:=by rw [pow_succ];simpa using mul_le_mul_of_nonneg_right P (norm_nonneg z)
  have F:1-‖z‖≤‖1-z^(n+1)‖:=by
    have G:=norm_sub_norm_le (1:ℂ) (z^(n+1))
    rw [norm_one,norm_pow] at G
    linarith
  have K:0<1-‖z‖:=sub_pos.mpr H
  have U:0<‖1-z^(n+1)‖:=K.trans_le F
  calc
    _≤‖z‖^(n+1)/‖1-z^(n+1)‖:=div_le_div_of_nonneg_right (div_le_self (pow_nonneg (norm_nonneg _) _) D) U.le
    _≤‖z‖^n/(1-‖z‖):=by
      apply div_le_div₀
      · exact pow_nonneg (norm_nonneg _) _
      · rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) H.le
      · exact K
      · exact F
    _=_:=div_eq_mul_inv _ _

theorem euler_log{z:ℂ}(H:‖z‖<1):
    (∑'n:ℕ,cycleTerm z n)= -(∑'k:ℕ,log (1-z^(k+1))):=by
  have S:Summable (doubleTerm z):=(double_abs H).of_norm
  rw [←tsum_neg]
  simp_rw [←row_sum H,←col_sum H]
  exact (Summable.tsum_comm (f:=fun n k:ℕ↦doubleTerm z (n,k)) S).symm

def euler(z:ℂ):ℂ:=∏' k:ℕ,(1-z^(k+1))

theorem log_summable {z:ℂ}(H:‖z‖<1):Summable (fun k:ℕ↦log (1-z^(k+1))):=by
  have G:Summable (fun k:ℕ↦-(z^(k+1))) := ((summable_nat_add_iff 1 (f:=fun k:ℕ↦z^k)).mpr (summable_geometric_of_norm_lt_one H)).neg
  simpa [sub_eq_add_neg] using summable_log_one_add_of_summable G

theorem euler_multipliable {z:ℂ}(H:‖z‖<1):Multipliable (fun k:ℕ↦1-z^(k+1)):=by
  exact multipliable_of_summable_log (log_summable H)

theorem euler_exp {z:ℂ}(H:‖z‖<1):exp (∑'n:ℕ,cycleTerm z n)=(euler z)⁻¹:=by
  unfold euler;rw [euler_log H,exp_neg,cexp_tsum_eq_tprod (fun n↦one_ne (power_lt_unit H n)) (log_summable H)]

#print axioms double_abs
#print axioms euler_exp
end AdS5CFT4.Localization.KKIndex
