import AdS5CFT4.Moduli.TenS5WarpedHarmonics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Basic
noncomputable section
namespace AdS5CFT4.Moduli.LinearKKInverse
open Finset Real MvPolynomial
open scoped BigOperators
abbrev V:=Fin 6→ℝ
def coeff(t:V)(i:Fin 6):ℝ:=t i*((∑j,t j)-t i)
def modeMass(L:ℝ)(t:V)(i:Fin 6):ℝ:=coeff t i/L^2
/-- Actual eigenvalue of the original warped volume-weighted scalar
angular operator in the selected first harmonics. -/
theorem actual_linear_mode {L:ℝ}(Ln:L≠0)(t:V)(i:Fin 6):
 WarpedHarmonics.polyDiv t (X i) = -C (L^2*modeMass L t i)*X i:=by
 have E:L^2*modeMass L t i=coeff t i:=by unfold modeMass;field_simp [Ln]
 rw [E]
 exact WarpedHarmonics.actual_linear_mass t i
def pairDiff(t u:V)(i j:Fin 6):ℝ:=if i=j then 0 else t i*t j-u i*u j
lemma diff_symm(t u:V)(i j:Fin 6):pairDiff t u i j=pairDiff t u j i:=by
 by_cases h:i=j
 · subst j;rfl
 · simp [pairDiff,h,Ne.symm h,mul_comm]
lemma row_sum(t u:V)(i:Fin 6):∑j,pairDiff t u i j=coeff t i-coeff u i:=by
 have E(j:Fin 6):pairDiff t u i j=(t i*t j-u i*u j)-(if i=j then t i*t i-u i*u i else 0):=by
   by_cases h:i=j <;>simp [pairDiff,h]
 simp_rw [E,sum_sub_distrib]
 rw [←mul_sum,←mul_sum]
 simp [coeff] <;>ring
def score(t u:V)(i j:Fin 6):ℝ:=pairDiff t u i j*(log (t i*t j)-log (u i*u j))
lemma score_expand(t u:V)(ht:∀i,0<t i)(hu:∀i,0<u i)(i j:Fin 6):
 score t u i j=pairDiff t u i j*((log (t i)-log (u i))+(log (t j)-log (u j))):=by
 unfold score
 rw [log_mul (ht i).ne' (ht j).ne',log_mul (hu i).ne' (hu j).ne'];ring
lemma score_nonneg(t u:V)(ht:∀i,0<t i)(hu:∀i,0<u i)(i j:Fin 6):0≤score t u i j:=by
 by_cases ij:i=j
 · simp [score,pairDiff,ij]
 · unfold score pairDiff
   rw [if_neg ij]
   have A:0<t i*t j:=mul_pos (ht i) (ht j)
   have B:0<u i*u j:=mul_pos (hu i) (hu j)
   rcases le_total (t i*t j) (u i*u j) with h|h
   · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr ((log_le_log_iff A B).2 h))
   · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((log_le_log_iff B A).2 h))
lemma zero_score_pair(t u:V)(ht:∀i,0<t i)(hu:∀i,0<u i)(i j:Fin 6)(ij:i≠j)(h:score t u i j=0):
 t i*t j=u i*u j:=by
 have H:(t i*t j-u i*u j)*(log (t i*t j)-log (u i*u j))=0:=by simpa [score,pairDiff,ij] using h
 rcases mul_eq_zero.mp H with A|B
 · exact sub_eq_zero.mp A
 · exact log_injOn_pos (mul_pos (ht i) (ht j)) (mul_pos (hu i) (hu j)) (sub_eq_zero.mp B)
/-- Global labelled injectivity from positive pair-product log monotonicity. -/
theorem labelled_injective(t u:V)(ht:∀i,0<t i)(hu:∀i,0<u i)(obs:∀i,coeff t i=coeff u i):t=u:=by
 let ell(i:Fin 6):ℝ:=log (t i)-log (u i)
 have A:(∑i:Fin 6,∑j:Fin 6,pairDiff t u i j*ell i)=0:=by
   simp_rw [←sum_mul,row_sum,obs,sub_self,zero_mul]
   simp
 have B:(∑i:Fin 6,∑j:Fin 6,pairDiff t u i j*ell j)=0:=by
   rw [←A,sum_comm]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _
   rw [diff_symm]
 have H:(∑i:Fin 6,∑j:Fin 6,score t u i j)=0:=by
   simp_rw [score_expand t u ht hu]
   change (∑i:Fin 6,∑j:Fin 6,pairDiff t u i j*(ell i+ell j))=0
   simp_rw [mul_add,sum_add_distrib]
   rw [A,B,add_zero]
 have R:∀i j:Fin 6,i≠j→t i*t j=u i*u j:=by
   intro i j ij
   have T:∀i:Fin 6,(∑j:Fin 6,score t u i j)=0:=fun i=>
     (sum_eq_zero_iff_of_nonneg (fun a _=>sum_nonneg (fun b _=>score_nonneg t u ht hu a b))).mp H i (mem_univ i)
   have Z:score t u i j=0:=(sum_eq_zero_iff_of_nonneg (fun b _=>score_nonneg t u ht hu i b)).mp (T i) j (mem_univ j)
   exact zero_score_pair t u ht hu i j ij Z
 funext i
 have aux:∀i:Fin 6,∃j k:Fin 6,j≠i ∧ k≠i ∧ j≠k:=by decide
 obtain ⟨j,k,hj,hk,hjk⟩:=aux i
 have E:(t i)^2*(u j*u k)=(u i)^2*(u j*u k):=by
   calc
    _=(t i)^2*(t j*t k):=by rw [R j k hjk]
    _=(t i*t j)*(t i*t k):=by ring
    _=(u i*u j)*(u i*u k):=by rw [R i j hj.symm,R i k hk.symm]
    _=_:=by ring
 have Z:(t i)^2=(u i)^2:=mul_right_cancel₀ (mul_ne_zero (hu j).ne' (hu k).ne') E
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp Z).resolve_right (fun h=>by linarith [ht i,hu i])
lemma permutation_mass (L:ℝ)(σ:Equiv.Perm (Fin 6))(t:V)(i:Fin 6):modeMass L (fun j=>t (σ j)) i=modeMass L t (σ i):=by
 unfold modeMass coeff
 rw [Equiv.sum_comp σ t]
def measuredSpectrum(L:ℝ)(t:V):Multiset ℝ:=(univ:Finset (Fin 6)).val.map (modeMass L t)
private lemma count_fiber(f:Fin 6→ℝ)(c:ℝ):
 Fintype.card {i:Fin 6 // f i=c}=((univ:Finset (Fin 6)).val.map f).count c:=by
 classical
 rw [Fintype.card_subtype,Multiset.count_map]
 change ((univ:Finset (Fin 6)).filter (fun i=>f i=c)).val.card=(Multiset.filter (fun i=>c=f i) (univ:Finset (Fin 6)).val).card
 rw [filter_val]
 congr 1
 exact Multiset.filter_congr (fun _ _=>eq_comm)
/-- All six first angular eigenvalues with multiplicity fix positive
shape eigenvalues up to permutation, with L known. -/
theorem exact_unlabelled_inverse {L:ℝ}(Ln:L≠0)(t u:V)(ht:∀i,0<t i)(hu:∀i,0<u i)
 (same:measuredSpectrum L t=measuredSpectrum L u):∃σ:Equiv.Perm (Fin 6),∀i,t (σ i)=u i:=by
 classical
 have H(c:ℝ):Fintype.card {i:Fin 6 // modeMass L u i=c}=Fintype.card {i:Fin 6 // modeMass L t i=c}:=by
   rw [count_fiber,count_fiber]
   exact congrArg (fun M:Multiset ℝ=>M.count c) same.symm
 let fibers(c:ℝ):{i:Fin 6 // modeMass L u i=c}≃{i:Fin 6 // modeMass L t i=c}:=Fintype.equivOfCardEq (H c)
 let σ:=Equiv.ofFiberEquiv fibers
 have S(i:Fin 6):modeMass L t (σ i)=modeMass L u i:=Equiv.ofFiberEquiv_map fibers i
 have O(i:Fin 6):coeff (fun j=>t (σ j)) i=coeff u i:=by
   have E:= (permutation_mass L σ t i).trans (S i)
   unfold modeMass at E
   have Q:=congrArg (fun a:ℝ=>a*L^2) E
   simpa [div_mul_cancel₀ _ (pow_ne_zero 2 Ln)] using Q
 have Q:=labelled_injective (fun j=>t (σ j)) u (fun j=>ht (σ j)) hu O
 exact ⟨σ,fun i=>congrFun Q i⟩
#print axioms actual_linear_mode
#print axioms labelled_injective
#print axioms exact_unlabelled_inverse
end AdS5CFT4.Moduli.LinearKKInverse
