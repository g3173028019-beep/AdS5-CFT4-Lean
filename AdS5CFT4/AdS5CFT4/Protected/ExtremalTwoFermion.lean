import AdS5CFT4.Protected.ExtremalFermionAnswer

/-! # Exact finite-N measured norm used on all three external legs
The one-commutator is read on the original free complex matrix model,
using the independently proved full trace-to-Slater isometry. Its closed
answer contains two falling factorials and is valid below the charge.
This is the measured norm, not its leading genus-zero approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.Fermion
open Finset MvPolynomial TraceSplit
open AdS5CFT4.Moduli.LLM.Edge AdS5CFT4.Moduli.LLM.Radial
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open scoped Classical
def exactNorm (N J:ℕ):ℂ:=(fall (J+N) (J+1)-fall N (J+1))/((J+1:ℕ):ℂ)
theorem exact_two (N J:ℕ) (hJ:0<J):Gaussian.inner (tr N J) (tr N J)=exactNorm N J:=by
 let v:=sea N
 let p:=monomialTrace N J
 have vac (F:_):Gaussian.inner v (p*F)=0:=by
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hJ.ne';exact vacuum_winding F k
 have A:=measured_isometry N (X J) (X J)
 have t:T N (X J)=p*v:=by rw [T,cartan_letter];ring
 rw [matrix_letter,t] at A
 have L:Gaussian.inner (p*v) (p*v)=Gaussian.inner v (commutator N J v):=by
   rw [comm_apply,Perturbative.BargmannTransport.inner_sub_right,vac,sub_zero]
   rw [show p=monomialTrace N J by rfl,measured_lower,lower_fun]
 have eig:commutator N J v=C (∑i:Fin N,drift i.val J)*v:=slater_comm (fun i:Fin N=>i.val) J
 rw [L,eig,coef_right] at A
 have H:=mul_right_cancel₀ (show Gaussian.inner v v≠0 by rw [show v=sea N by rfl,vac_metric];exact vac_nz N) A
 rw [H,Fin.sum_univ_eq_sum_range (fun n:ℕ=>drift n J) N]
 have e (n:ℕ):drift n J=fall (J+n) J-fall (0+n) J:=by simp [fall,drift,add_comm n J]
 unfold exactNorm;apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero J:((J+1:ℕ):ℂ)≠0)).mpr
 rw [mul_comm];simp_rw [e];rw [sum_sub_distrib,mul_sub,telescope,telescope]
 have z (a:ℕ)(h:a≤J):fall a (J+1)=0:=by rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (show a<J+1 by omega),Nat.cast_zero]
 simp [z J le_rfl,z 0 (Nat.zero_le _)]
end AdS5CFT4.Protected.ExtremeTrace.Fermion
#print axioms AdS5CFT4.Protected.ExtremeTrace.Fermion.exact_two
