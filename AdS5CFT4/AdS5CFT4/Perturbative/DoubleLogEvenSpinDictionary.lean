import AdS5CFT4.Perturbative.DoubleLogEvenSpinContinuation

/-! The independently continued negative-even-spin functions used
in the leading-pole check exactly reproduce the original measured
one- and two-loop finite harmonic rows at every even local spin.
The shifts are thus not unrelated functions with matched poles. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Filter Finset TwistTwo
open scoped Topology BigOperators

theorem h2_integer (n:ℕ) : h2 ((2*n+2:ℕ):ℝ)=H (2*n):=by
  have A:((2*n+2:ℕ):ℝ)=pos (2*n+1):=by unfold pos;push_cast;ring
  have B:((2*n+2:ℕ):ℝ)-1=pos (2*n):=by unfold pos;push_cast;ring
  unfold h2
  rw [HC_nat,B,A,show H (2*n+2)=H (2*n)+1/pos (2*n)+1/pos (2*n+1) by rw [show 2*n+2=2*n+1+1 by omega,H_succ,H_succ]]
  ring

theorem comb_shift_integer {p:ℕ} (P:1<p) (n:ℕ) :
    combShift p ((2*n+2:ℕ):ℝ)=hsum p (2*n)+alt p (2*n):=by
  have E (k:ℕ): 1/(pos k+((2*n+2:ℕ):ℝ)/2)^p=
      halfTerm p ((2*(n+1)+1:ℕ):ℝ) k:=by
    unfold halfTerm half pos
    push_cast
    congr 2 <;>ring
  unfold combShift combReg
  simp_rw [E]
  rw [half_integer_tail P,even_projection_all,show n+1=n+1 from rfl]
  simp only [hsum,sum_range_succ]
  unfold pos
  push_cast
  have F:(((2:ℝ)*n+2)^p)=2^p*((n:ℝ)+1)^p:=by
    rw [←mul_pow];congr 1;ring
  rw [F]
  ring

theorem even_tail_integer (n:ℕ) :
    (∑'k:ℕ,chi k*R k)-tail ((2*n+2:ℕ):ℝ)=nested (2*n+2):=by
  have E(k:ℕ):tailMode ((2*n+2:ℕ):ℝ) k=chi k*R (2*n+2+k):=by
    unfold tailMode R pos
    rw [show (k:ℝ)+1+((2*n+2:ℕ):ℝ)=((2*n+2+k+1:ℕ):ℝ) by push_cast;ring,HC_nat]
    push_cast
    ring
  unfold tail
  simp_rw [E]
  have F(k:ℕ):chi (2*n+2+k)*R (2*n+2+k)=chi k*R (2*n+2+k):=by
    rw [show 2*n+2+k=2*(n+1)+k by omega,chi_shift_even]
  have T:=chi_R_summable.sum_add_tsum_nat_add (2*n+2)
  have T':nested (2*n+2)+(∑'k,chi (2*n+2+k)*R (2*n+2+k))=(∑'k,chi k*R k):=by
    simpa [nested,R,mul_div_assoc,Nat.add_comm] using T
  simp_rw [F] at T'
  linarith

theorem nested_shift_integer (n:ℕ) :
    nestedShift ((2*n+2:ℕ):ℝ)=nested (2*n):=by
  have U:HC ((2*n+2:ℕ):ℝ)=H (2*n+2):=HC_nat _
  have V:HC ((2*n+2:ℕ):ℝ)-1/((2*n+2:ℕ):ℝ)=H (2*n+1):=by
    rw [U,show 2*n+2=2*n+1+1 by omega,H_succ]
    unfold pos;push_cast;ring
  unfold nestedShift
  rw [even_tail_integer,V,U]
  simp only [nested,show 2*n+2=2*n+1+1 by omega,sum_range_succ,chi_even,chi_odd]
  unfold pos
  push_cast
  ring

theorem actual_shifted_integer (n:ℕ) :
    oneShift ((2*n+2:ℕ):ℝ)=8*H (2*n)∧twoShift ((2*n+2:ℕ):ℝ)=gammaTwo (2*n):=by
  unfold oneShift twoShift gammaTwo
  rw [h2_integer,comb_shift_integer (by decide),comb_shift_integer (by decide),nested_shift_integer]
  trivial

#print axioms actual_shifted_integer
end AdS5CFT4.Perturbative.DoubleLog
