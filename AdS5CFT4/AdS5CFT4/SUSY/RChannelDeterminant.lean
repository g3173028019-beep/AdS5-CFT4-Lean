import AdS5CFT4.SUSY.RChannelLegendre

/-! Physical two-root Legendre determinant is an actual symmetric
polynomial after dividing by α−β, including coincident roots
where the written rational expression would be indeterminate.
No determinant interpolation on sampled values. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.RChannel
abbrev P:=ℂ[X][Y]
def ax:P:=C X
def bx:P:=X
def diff:P:=ax-bx
def det(n m:ℕ):P:=C (leg (n+1))*(leg m).map C-C (leg m)*(leg (n+1)).map C
lemma diff_ne:diff≠0:=by
 unfold diff ax bx
 exact fun h=>X_sub_C_ne_zero (R:=ℂ[X]) X (by rw [←neg_sub,h,neg_zero])
lemma diff_degree:diff.natDegree=1:=by
 unfold diff ax bx
 rw [←neg_sub,natDegree_neg,natDegree_X_sub_C]

lemma det_diagonal(n m:ℕ):(det n m).eval (X:ℂ[X])=0:=by
 unfold det
 rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,eval_map,eval_map,eval₂_C_X,eval₂_C_X]
 ring

theorem det_divisible(n m:ℕ):∃Q:P,det n m=diff*Q:=by
 obtain ⟨T,E⟩:=dvd_iff_isRoot.mpr (show IsRoot (det n m) (X:ℂ[X]) from det_diagonal n m)
 refine ⟨-T,?_⟩
 rw [E,diff,ax,bx]
 ring

def harmonic(n m:ℕ):P:=Classical.choose (det_divisible n m)
theorem fact(n m:ℕ):det n m=diff*harmonic n m:=Classical.choose_spec (det_divisible n m)

theorem det_swap(n m:ℕ):Bivariate.swap (det n m)= -det n m:=by
 unfold det
 simp only [map_sub,map_mul,Bivariate.swap_C,Bivariate.swap_map_C]
 ring
lemma diff_swap:Bivariate.swap diff= -diff:=by
 unfold diff ax bx
 rw [map_sub,Bivariate.swap_X,Bivariate.swap_Y,neg_sub]
theorem harmonic_symmetric(n m:ℕ):Bivariate.swap (harmonic n m)=harmonic n m:=by
 have E:=det_swap n m
 rw [fact n m,map_mul,diff_swap] at E
 apply mul_left_cancel₀ diff_ne
 linear_combination -E

lemma det_degree_le(n m:ℕ)(h:m≤n):(det n m).natDegree≤n+1:=by
 unfold det
 apply (natDegree_sub_le _ _).trans
 apply max_le_iff.mpr
 constructor
 · apply natDegree_mul_le.trans
   rw [natDegree_C,zero_add,natDegree_map_eq_of_injective C_injective,leg_degree]
   omega
 · apply natDegree_mul_le.trans
   rw [natDegree_C,zero_add,natDegree_map_eq_of_injective C_injective,leg_degree]
theorem det_degree(n m:ℕ)(h:m≤n):(det n m).natDegree=n+1:=by
 apply le_antisymm (det_degree_le n m h)
 apply le_natDegree_of_ne_zero
 unfold det
 rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,leg_coeff,leg_coeff,coeff_after m (n+1) (by omega),map_zero,mul_zero,zero_sub]
 have A:leg m≠0:=fun z=>coeff_nonzero m 0 (by omega) (by have e:=congrArg (fun p:ℂ[X]=>p.coeff 0) z;simpa [leg_coeff] using e)
 exact neg_ne_zero.mpr (mul_ne_zero A (C_ne_zero.mpr (coeff_nonzero (n+1) (n+1) le_rfl)))

theorem harmonic_nonzero(n m:ℕ)(h:m≤n):harmonic n m≠0:=by
 intro z
 have H:=det_degree n m h
 rw [fact n m,z,mul_zero,natDegree_zero] at H
 omega
theorem harmonic_degree(n m:ℕ)(h:m≤n):(harmonic n m).natDegree=n:=by
 have H:=det_degree n m h
 rw [fact n m,natDegree_mul diff_ne (harmonic_nonzero n m h),diff_degree] at H
 omega

theorem harmonic_read(n m:ℕ)(a b:ℂ)(ne:a≠b):
 (harmonic n m).evalEval a b=
 ((leg (n+1)).eval a*(leg m).eval b-(leg m).eval a*(leg (n+1)).eval b)/(a-b):=by
 have E:=congrArg (fun p:P=>p.evalEval a b) (fact n m)
 simp only [det,evalEval_sub,evalEval_mul,evalEval_C,evalEval_map_C,diff,ax,bx,eval_X,evalEval_X] at E
 exact (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by rw [mul_comm,E])

#print axioms fact
#print axioms harmonic_symmetric
#print axioms harmonic_degree
#print axioms harmonic_read
end AdS5CFT4.SUSY.RChannel
