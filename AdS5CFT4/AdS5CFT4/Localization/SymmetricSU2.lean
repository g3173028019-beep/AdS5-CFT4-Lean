import AdS5CFT4.Localization.SymmetricCenter
import AdS5CFT4.Localization.Planar
import Mathlib.Data.Fin.Rev
/-! # Exact SU(2) symmetric representation for every integer k
The genuine multiset character is enumerated by the number of
copies of the first colour. The two centered eigenvalues are opposite.
Pairing the original occupations j and k−j converts the complete
measured symmetric character into a finite sum of the actual wound
fundamental traces, each with weight 1/(k+1). No large-rank or
large-coupling saddle and no replacement of Symᵏ by a single winding.
-/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSU2
open SymmetricCharacter

theorem two_count {k:ℕ}(p:Sym (Fin 2) k):p.val.count 0+p.val.count 1=k:=by
  simpa only [Fin.sum_univ_two] using counts p

def occupationIndex {k:ℕ}(p:Sym (Fin 2) k):Fin (k+1):=
  ⟨p.val.count 0,by have H:=two_count p;omega⟩

def occupationOf {k:ℕ}(j:Fin (k+1)):Sym (Fin 2) k:=
  ⟨Multiset.replicate j.val 0+Multiset.replicate (k-j.val) 1,by simp;omega⟩

theorem occupation_count0 {k:ℕ}(j:Fin (k+1)):
    (occupationOf j).val.count 0=j.val:=by
  simp [occupationOf,Multiset.count_add,Multiset.count_replicate]

theorem occupation_count1 {k:ℕ}(j:Fin (k+1)):
    (occupationOf j).val.count 1=k-j.val:=by
  simp [occupationOf,Multiset.count_add,Multiset.count_replicate]

def occupationEquiv(k:ℕ):Sym (Fin 2) k ≃ Fin (k+1) where
  toFun:=occupationIndex
  invFun:=occupationOf
  left_inv p:=by
    apply Subtype.ext
    ext i
    fin_cases i
    · change (occupationOf (occupationIndex p)).val.count 0=p.val.count 0
      rw [occupation_count0];rfl
    · change (occupationOf (occupationIndex p)).val.count 1=p.val.count 1
      rw [occupation_count1]
      have H:=two_count p
      change k-p.val.count 0=p.val.count 1
      omega
  right_inv j:=by
    apply Fin.ext
    exact occupation_count0 j

theorem dimension(k:ℕ):dim 2 k=k+1:=by
  unfold dim
  rw [Fintype.card_congr (occupationEquiv k),Fintype.card_fin]

def weight(k:ℕ)(j:Fin (k+1)):ℝ:=2*(j.val:ℝ)-k

theorem weight_rev(k:ℕ)(j:Fin (k+1)):weight k j.rev= -weight k j:=by
  have J:j.val≤k:=by omega
  unfold weight
  change 2*((k+1-(j.val+1):ℕ):ℝ)-k=-(2*(j.val:ℝ)-k)
  rw [show k+1-(j.val+1)=k-j.val by omega,Nat.cast_sub J]
  ring

theorem trace_opp(x:cartan 2):traceFree x 1= -traceFree x 0:=by
  have H:=traceFree_sum (by decide : 0<2) x
  rw [Fin.sum_univ_two] at H
  linarith

def single0(t:ℝ):ℝ:=∫x:cartan 2,weylWeight x*exp (t*traceFree x 0) ∂gaussianCartan 2
def single1(t:ℝ):ℝ:=∫x:cartan 2,weylWeight x*exp (t*traceFree x 1) ∂gaussianCartan 2

theorem single_reflect(t:ℝ):single1 t=single0 (-t):=by
  unfold single1 single0
  simp_rw [trace_opp,mul_neg,neg_mul]

theorem single_trace(t:ℝ):single0 t+single1 t=2*partition 2*wilsonSU 2 t:=by
  unfold wilsonSU single0 single1
  rw [Fin.sum_univ_two]
  field_simp [(partition_pos 2).ne'] <;>norm_num

theorem measured_weight(k:ℕ)(j:Fin (k+1))(t:ℝ):
    centeredIntegral (occupationOf j) t=single0 (weight k j*t):=by
  unfold centeredIntegral single0
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  rw [Fin.sum_univ_two]
  unfold occupation
  rw [occupation_count0,occupation_count1,trace_opp,Nat.cast_sub (by omega : j.val≤k)]
  unfold weight
  ring

theorem paired_sum(k:ℕ)(t:ℝ):
    (∑j:Fin (k+1),single1 (weight k j*t))=∑j:Fin (k+1),single0 (weight k j*t):=by
  simp_rw [single_reflect,←neg_mul,←weight_rev]
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k+1))) (fun j ↦single0 (weight k j*t))

theorem exact_weight_sum(k:ℕ)(t:ℝ):
    wilsonSym 2 k t=(∑j:Fin (k+1),wilsonSU 2 (weight k j*t))/(k+1:ℕ):=by
  have S:(∑p:Sym (Fin 2) k,centeredIntegral p t)=∑j:Fin (k+1),single0 (weight k j*t):=by
    calc
      _=∑j:Fin (k+1),centeredIntegral (occupationOf j) t:=by
        exact (Equiv.sum_comp (occupationEquiv k).symm (fun p ↦centeredIntegral p t)).symm
      _=_:=sum_congr rfl (fun j _ ↦measured_weight k j t)
  have H:(∑j:Fin (k+1),single0 (weight k j*t))+∑j:Fin (k+1),single1 (weight k j*t)=
      (2*partition 2)*∑j:Fin (k+1),wilsonSU 2 (weight k j*t):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl (fun j _ ↦single_trace (weight k j*t))
  rw [paired_sum] at H
  unfold wilsonSym charSU
  rw [dimension,S]
  have P:(partition 2)≠0:=(partition_pos 2).ne'
  have Z:((k+1:ℕ):ℝ)≠0:=by positivity
  field_simp [P,Z]
  simp_rw [mul_comm t]
  linarith only [H]

theorem fundamental_closed(t:ℝ):wilsonSU 2 t=exp (t^2/4)*(1+t^2/2):=by
  rw [wilsonSU_factor 2 (by decide),wilson_associated,associatedAtNeg]
  norm_num [Finset.sum_range_succ]
  calc
    _=(exp (-t^2/4)*exp (t^2/2))*(1+t^2/2):=by ring
    _=_:=by rw [←exp_add,show -t^2/4+t^2/2=t^2/4 by ring]

theorem exact_closed(k:ℕ)(t:ℝ):
    wilsonSym 2 k t=(∑j:Fin (k+1),exp ((weight k j*t)^2/4)*(1+(weight k j*t)^2/2))/(k+1:ℕ):=by
  rw [exact_weight_sum]
  congr 1
  simp_rw [fundamental_closed]

#print axioms occupationEquiv
#print axioms exact_weight_sum
#print axioms exact_closed
end AdS5CFT4.Localization.SymmetricSU2
