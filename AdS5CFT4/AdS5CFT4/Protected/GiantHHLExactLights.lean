import AdS5CFT4.Protected.GiantHHLColorNormalized
import AdS5CFT4.Protected.ExtremalTwoFermion
/-! Use the preexisting all-winding exact matrix trace measure, rather
than presume its planar norm at finite rank. This is a distinct
normalization of the tensor-stripped HHL color component. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Real
open AdS5CFT4.Protected.ExtremeTrace.Fermion (exact_two exactNorm fall)
lemma light_three(N:ℕ):lightNorm N 3=3*(N:ℝ)^3+3*N:=by
 unfold lightNorm
 rw [exact_two N 3 (by omega)]
 by_cases h:4≤N
 swap
 · interval_cases N <;>norm_num [exactNorm,fall,Nat.descFactorial,Complex.div_re,Complex.normSq_apply]
 have H0: N.descFactorial 4=N*(N-1)*(N-2)*(N-3):=by simp [Nat.descFactorial];ring
 have H1: (3+N).descFactorial 4=(N+3)*(N+2)*(N+1)*N:=by
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  rw [show 3+N-3=N by omega,show 3+N-2=N+1 by omega,show 3+N-1=N+2 by omega]
  ring
 unfold exactNorm fall;rw [H0,H1];push_cast
 simp only [Complex.ofNat_re,Complex.ofNat_im]
 have p1:((N-1:ℕ):ℝ)=(N:ℝ)-1:=Nat.cast_sub (by omega)
 have p2:((N-2:ℕ):ℝ)=(N:ℝ)-2:=Nat.cast_sub (by omega)
 have p3:((N-3:ℕ):ℝ)=(N:ℝ)-3:=Nat.cast_sub (by omega)
 norm_num [Complex.div_re,Complex.normSq_apply,Complex.mul_re,p1,p2,p3] <;>ring
lemma light_four(N:ℕ):lightNorm N 4=4*(N:ℝ)^4+20*(N:ℝ)^2:=by
 unfold lightNorm
 rw [exact_two N 4 (by omega)]
 by_cases h:5≤N
 swap
 · interval_cases N <;>norm_num [exactNorm,fall,Nat.descFactorial,Complex.div_re,Complex.normSq_apply]
 have H0:N.descFactorial 5=N*(N-1)*(N-2)*(N-3)*(N-4):=by simp [Nat.descFactorial];ring
 have H1:(4+N).descFactorial 5=(N+4)*(N+3)*(N+2)*(N+1)*N:=by
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  rw [show 4+N-4=N by omega,show 4+N-3=N+1 by omega,show 4+N-2=N+2 by omega,show 4+N-1=N+3 by omega]
  ring
 unfold exactNorm fall;rw [H0,H1];push_cast
 have p1:((N-1:ℕ):ℝ)=(N:ℝ)-1:=Nat.cast_sub (by omega)
 have p2:((N-2:ℕ):ℝ)=(N:ℝ)-2:=Nat.cast_sub (by omega)
 have p3:((N-3:ℕ):ℝ)=(N:ℝ)-3:=Nat.cast_sub (by omega)
 have p4:((N-4:ℕ):ℝ)=(N:ℝ)-4:=Nat.cast_sub (by omega)
 norm_num [Complex.div_re,Complex.normSq_apply,Complex.mul_re,p1,p2,p3,p4] <;>ring
theorem selected3 {N J:ℕ}(hn:4≤N)(hj:J<N):
 measured3 N J=3*(J:ℝ)*sqrt ((N-J:ℕ):ℝ)/sqrt (3*(N:ℝ)^3+3*N):=by
 rw [normalized3 hj (by rw [light_three N];positivity),light_three N]
theorem selected4 {N J:ℕ}(hn:5≤N)(hj:J+1≤N):
 measured4 N J=(4*(J:ℝ)*((N-J:ℕ):ℝ)-2*((J:ℝ)+1)*J)/sqrt (4*(N:ℝ)^4+20*(N:ℝ)^2):=by
 rw [normalized4 hj (by rw [light_four N];positivity),light_four N]
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.selected3
#print axioms AdS5CFT4.Protected.GiantHHL.Color.selected4
