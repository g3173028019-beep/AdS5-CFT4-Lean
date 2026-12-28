import AdS5CFT4.Protected.ExtremalFermionBracket
import AdS5CFT4.Protected.ExtremalTraceMixing
import AdS5CFT4.Moduli.LLMAllYoungMetric

/-! # Exact free U(N) extremal three-point function, without a permutation sum
A vacuum matrix element of the double commutator keeps exactly the desired
three-point function: the other terms contain a positive winding against
the filled sea on the left. Use the separately proved isometry from the
original N² independent complex matrix entries. The rank sum telescopes to
four falling factorials. At N<m the falling factorial prescription, rather
than an extension of factorials to negative integers, automatically relays
all trace relations and Pauli blocking. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.Fermion
open Finset MvPolynomial TraceSplit
open AdS5CFT4.Moduli.LLM.Edge AdS5CFT4.Moduli.LLM.Radial
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open scoped BigOperators Classical ComplexConjugate
lemma only_original {N q r:ℕ}(hq:0<q)(hr:0<r):
 Gaussian.inner (sea N) (nested N q r (sea N))=
 Gaussian.inner (monomialTrace N (q+r)*sea N) (monomialTrace N q*(monomialTrace N r*sea N)):=by
 let v:=sea N
 let a:=annihilator N (q+r)
 let x:=monomialTrace N q;let y:=monomialTrace N r
 have x0 (F:_):Gaussian.inner v (x*F)=0:=by
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne';exact vacuum_winding F k
 have y0 (F:_):Gaussian.inner v (y*F)=0:=by
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr.ne';exact vacuum_winding F k
 change Gaussian.inner v ((a (x*(y*v))-x*a (y*v))-y*(a (x*v)-x*a v))=_
 rw [Perturbative.BargmannTransport.inner_sub_right,Perturbative.BargmannTransport.inner_sub_right,x0,y0,
   sub_zero,sub_zero,measured_lower]
 exact congrArg (Gaussian.inner v) (lower_fun ..)
lemma sea_value {N q r:ℕ}(hq:0<q)(hr:0<r):
 Gaussian.inner (monomialTrace N (q+r)*sea N) (monomialTrace N q*(monomialTrace N r*sea N))=
 (∑j:Fin N,diff q r j.val)*Gaussian.inner (sea N) (sea N):=by
 rw [←only_original hq hr,show nested N q r (sea N)=C (∑j:Fin N,diff q r j.val)*sea N from on_slater (fun j:Fin N=>j.val) q r,coef_right]
theorem rank_sum (N q r:ℕ)(hq:0<q)(hr:0<r):three N q r=∑j:Fin N,diff q r j.val:=by
 have T1 (k:ℕ):T N (X k)=monomialTrace N k*sea N:=by rw [T,cartan_letter];ring
 have A:=measured_isometry N (X (q+r)) (X q*X r)
 rw [matrix_letter,map_mul,matrix_letter,matrix_letter,T1,tletter,T1] at A
 rw [mul_left_comm (monomialTrace N r),sea_value hq hr] at A
 have H:=mul_right_cancel₀ (show Gaussian.inner (sea N) (sea N)≠0 by rw [vac_metric];exact vac_nz N) A
 have v:Gaussian.inner (tr N (q+r)) (tr N q*tr N r)=three N q r:=by
   change Gaussian.inner _ (group N q r)=_
   rw [←Perturbative.BargmannTransport.inner_conj]
   obtain ⟨a,e⟩:=color_integer N q r hq hr
   change conj (three N q r)=three N q r;rw [e];simp
 rw [v] at H;exact H
def fall (n m:ℕ):ℂ:=(n.descFactorial m:ℂ)
lemma primitive (n m:ℕ):fall (n+1) (m+1)-fall n (m+1)=((m+1:ℕ):ℂ)*fall n m:=by
 have a:=Nat.descFactorial_mul_self n m
 have b:=Nat.succ_descFactorial_succ n m
 have c:(n+1).descFactorial (m+1)=n.descFactorial (m+1)+(m+1)*n.descFactorial m:=by
   rw [b];nlinarith only [a]
 unfold fall;rw [c];push_cast;ring
lemma telescope(N m b:ℕ):((m+1:ℕ):ℂ)*(∑n∈range N,fall (b+n) m)=fall (b+N) (m+1)-fall b (m+1):=by
 induction N with
 | zero=>simp
 | succ N ih=>
   rw [sum_range_succ,mul_add,ih,←primitive];rw [Nat.add_succ];ring
def exactColor (N q r:ℕ):ℂ:=
 let m:=q+r
 (fall (m+N) (m+1)-fall (r+N) (m+1)-fall (q+N) (m+1)+fall N (m+1))/((m+1:ℕ):ℂ)
theorem finite_all(N q r:ℕ)(hq:0<q)(hr:0<r):three N q r=exactColor N q r:=by
 rw [rank_sum N q r hq hr,Fin.sum_univ_eq_sum_range]
 let m:=q+r
 have nz:((m+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero m
 have z (j:ℕ)(hj:j≤m):fall j (m+1)=0:=by rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (show j<m+1 by omega),Nat.cast_zero]
 have e (j:ℕ):diff q r j=fall (m+j) m-fall (r+j) m-fall (q+j) m+fall (0+j) m:=by
   simp only [fall,diff,m,add_comm m j,add_comm r j,add_comm q j,zero_add] <;> rw [add_comm (q+r) j]
 unfold exactColor;change _=(fall (m+N) (m+1)-fall (r+N) (m+1)-fall (q+N) (m+1)+fall N (m+1))/((m+1:ℕ):ℂ)
 apply (eq_div_iff nz).mpr
 rw [mul_comm];simp_rw [e]
 rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,mul_add,mul_sub,mul_sub,
   telescope,telescope,telescope,telescope]
 rw [z m le_rfl,z r (by dsimp [m];omega),z q (by dsimp [m];omega),z 0 (Nat.zero_le _),zero_add];ring
end AdS5CFT4.Protected.ExtremeTrace.Fermion
#print axioms AdS5CFT4.Protected.ExtremeTrace.Fermion.finite_all
