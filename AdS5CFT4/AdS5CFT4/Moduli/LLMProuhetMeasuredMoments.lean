import AdS5CFT4.Moduli.LLMProuhetLevels
import AdS5CFT4.Moduli.LLMQuantumRadialExact
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import AdS4CFT3.D4FluxHalfBPSFermiSea
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Prouhet
open Polynomial Finset QuantumMoments
open AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped BigOperators Polynomial

theorem poly_below_equal(m:ℕ){p:ℝ[X]}(hp:p.natDegree<m):
 (∑n∈even m,p.eval (n:ℝ))=∑n∈odd m,p.eval (n:ℝ):=by
 simp_rw [eval_eq_sum_range' hp]
 rw [Finset.sum_comm,Finset.sum_comm (s:=odd m)]
 apply sum_congr rfl;intro k hk
 rw [←mul_sum,←mul_sum]
 have E:=sub_eq_zero.mp (power_below_zero m k (mem_range.mp hk))
 rw [E]
def momentPolynomial(k:ℕ):ℝ[X]:=(ascPochhammer ℝ k).comp (X+C 1)
lemma moment_poly_monic(k:ℕ):IsMonicOfDegree (momentPolynomial k) k:=by
 have M:IsMonicOfDegree (ascPochhammer ℝ k) k:=⟨ascPochhammer_natDegree ℝ k,monic_ascPochhammer ℝ k⟩
 simpa [momentPolynomial] using M.comp one_ne_zero (isMonicOfDegree_X_add_one (1:ℝ))
theorem measured_moment_poly(S:Finset ℕ)(k:ℕ):moment S k=∑n∈S,(momentPolynomial k).eval (n:ℝ):=by
 rw [measured_factorial]
 apply sum_congr rfl;intro n _
 unfold momentPolynomial
 rw [eval_comp,eval_add,eval_X,eval_C,show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast;ring,
  ascPochhammer_nat_eq_natCast_ascFactorial]
theorem actual_coarse_moment_equality(m k:ℕ)(hk:k<m):moment (even m) k=moment (odd m) k:=by
 rw [measured_moment_poly,measured_moment_poly]
 apply poly_below_equal
 rwa [(moment_poly_monic k).natDegree_eq]
theorem actual_first_different_moment{m:ℕ}(mp:0<m):moment (even m) m≠moment (odd m) m:=by
 intro e
 let p:=momentPolynomial m-X^m
 have D:p.natDegree<m:=(moment_poly_monic m).natDegree_sub_X_pow mp.ne'
 have H:=poly_below_equal m D
 unfold p at H
 simp only [Polynomial.eval_sub,eval_pow,eval_X,sum_sub_distrib] at H
 rw [measured_moment_poly,measured_moment_poly] at e
 have Z:powerDiff m m=0:=by unfold powerDiff;linarith
 exact power_diag_ne m Z
theorem actual_equal_total_degree{m:ℕ}(hm:1<m):(∑n∈even m,n)=∑n∈odd m,n:=by
 have H:=sub_eq_zero.mp (power_below_zero m 1 hm)
 simp only [pow_one] at H
 rw [←Nat.cast_sum,←Nat.cast_sum] at H
 exact_mod_cast H

def trueYoung(S:Finset ℕ):GNO S.card:=unfill ⟨S.orderEmbOfFin rfl,(S.orderEmbOfFin rfl).strictMono⟩
theorem actual_Young_levels(S:Finset ℕ):Finset.univ.image (fill (trueYoung S)).val=S:=by
 rw [trueYoung,fill_unfill]
 exact S.image_orderEmbOfFin_univ rfl
theorem true_Young_coarse_pair(m:ℕ):
 (even (m+1)).card=2^m ∧ (odd (m+1)).card=2^m ∧
 (∀k<m+1,moment (Finset.univ.image (fill (trueYoung (even (m+1)))).val) k=
   moment (Finset.univ.image (fill (trueYoung (odd (m+1)))).val) k) ∧
 moment (Finset.univ.image (fill (trueYoung (even (m+1)))).val) (m+1)≠
   moment (Finset.univ.image (fill (trueYoung (odd (m+1)))).val) (m+1):=by
 obtain ⟨E,O⟩:=card_each m
 simp_rw [actual_Young_levels]
 exact ⟨E,O,fun k hk=>actual_coarse_moment_equality _ _ hk,actual_first_different_moment (by omega)⟩
#print axioms actual_coarse_moment_equality
#print axioms actual_first_different_moment
#print axioms true_Young_coarse_pair
end AdS5CFT4.Moduli.LLM.Prouhet
