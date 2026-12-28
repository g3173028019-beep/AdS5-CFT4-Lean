import AdS5CFT4.Protected.SPOExactHookNorm
import AdS5CFT4.Protected.SingleParticleCenterShift
/-! Closed exact finite-color monic half-BPS single-particle norm.
The finite Young spectral inverse now telescopes to the familiar
opposite factorial ratios. This also binds to the independently
proved true traceless projection at every 2≤J≤N. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Finset
open AdS5CFT4.Protected.SingleParticle
open scoped Classical

def holeEquiv{N J:ℕ}(hN:J≤N):Fin J≃Holes N J where
 toFun i:=⟨⟨N-J+i.val,by have H:=i.isLt;omega⟩,by change N≤(N-J+i.val)+J;omega⟩
 invFun a:=⟨a.val.val-(N-J),by have h:=a.val.isLt;have H:=a.property;omega⟩
 left_inv i:=by apply Fin.ext;change N-J+i.val-(N-J)=i.val;omega
 right_inv a:=by
   apply Subtype.ext
   apply Fin.ext
   change N-J+(a.val.val-(N-J))=a.val.val
   have H:=a.property
   omega

lemma hole_inverse_range{N J:ℕ}(hN:J≤N):
 holeInverseNorm N J=∑i∈range J,((N-J+i).factorial:ℂ)/(N-J+i+J).factorial:=by
 unfold holeInverseNorm
 rw [←Equiv.sum_comp (holeEquiv hN) (fun a:Holes N J=>(a.val.val.factorial:ℂ)/(a.val.val+J).factorial)]
 change (∑i:Fin J,((N-J+i.val).factorial:ℂ)/(N-J+i.val+J).factorial)=_
 exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>((N-J+i).factorial:ℂ)/(N-J+i+J).factorial) J

lemma factorial_step(a d:ℕ):
 (d:ℂ)*((a.factorial:ℂ)/(a+d+1).factorial)=
 (a.factorial:ℂ)/(a+d).factorial-((a+1).factorial:ℂ)/(a+d+1).factorial:=by
 rw [Nat.factorial_succ (a+d),Nat.factorial_succ a]
 push_cast
 have H:((a+d).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
 have A:(a+1+d:ℂ)≠0:=by
   exact_mod_cast (show a+1+d≠0 by omega)
 have B:(a+d+1:ℂ)≠0:=by
   exact_mod_cast (show a+d+1≠0 by omega)
 field_simp
 ring

theorem factorial_telescopes(a d k:ℕ):
 (d:ℂ)*(∑i∈range k,((a+i).factorial:ℂ)/(a+i+d+1).factorial)=
 (a.factorial:ℂ)/(a+d).factorial-((a+k).factorial:ℂ)/(a+k+d).factorial:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw [sum_range_succ,mul_add,ih,factorial_step (a+k) d]
   rw [show a+(k+1)=a+k+1 by omega,show a+k+1+d=a+k+d+1 by omega]
   ring

def oppositeFactorials(N J:ℕ):ℂ:=
 ((N-J).factorial:ℂ)/(N-1).factorial-(N.factorial:ℂ)/(N+J-1).factorial

theorem inverse_hook_closed{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 holeInverseNorm N J=oppositeFactorials N J/((J-1:ℕ):ℂ):=by
 rw [hole_inverse_range hN]
 have E:=factorial_telescopes (N-J) (J-1) J
 simp only [show ∀i:ℕ,N-J+i+(J-1)+1=N-J+i+J by intro i;omega,
   show N-J+(J-1)=N-1 by omega,show N-J+J=N by omega,
   show N+(J-1)=N+J-1 by omega] at E
 unfold oppositeFactorials
 apply (eq_div_iff (show ((J-1:ℕ):ℂ)≠0 by exact_mod_cast (show J-1≠0 by omega))).mpr
 rw [mul_comm]
 exact E

theorem monic_exact_closed{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 Gaussian.inner (projectedSingle N J) (projectedSingle N J)=
 (J:ℂ)^2*((J-1:ℕ):ℂ)/oppositeFactorials N J:=by
 rw [monic_exact_hook_norm hN (by omega),inverse_hook_closed hN hJ,div_div_eq_mul_div]

/-- Same exact finite-color norm for the traceless adjoint SPO;
the center is not counted as another physical oscillator. -/
theorem monic_exact_SU_closed{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 Gaussian.inner (Traceless.project N (projectedSingle N J)) (Traceless.project N (projectedSingle N J))=
 (J:ℂ)^2*((J-1:ℕ):ℂ)/oppositeFactorials N J:=by
 rw [projected_true_traceless hN hJ,monic_exact_closed hN hJ]

#print axioms inverse_hook_closed
#print axioms monic_exact_closed
#print axioms monic_exact_SU_closed
end AdS5CFT4.Protected.SPOExact
