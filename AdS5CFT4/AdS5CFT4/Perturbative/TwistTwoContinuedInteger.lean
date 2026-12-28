import AdS5CFT4.Perturbative.TwistTwoContinuedReadout
/-! # The selected continuation really recovers every even local spin
This is an equality on the original finite harmonic sums, not a
matching asymptotic at one or two values. Infinite tails are actual sums
of summable translated sequences and the sign of the even branch is
kept fixed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Set Finset
open scoped BigOperators Topology

theorem even_projection_all(p n:ℕ):
    hsum p (2*n)+alt p (2*n)=(2/(2:ℝ)^p)*hsum p n:=by
  induction n with
  | zero=>simp [hsum,alt]
  | succ n IH =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [hsum,alt,sum_range_succ] at IH ⊢
    rw [chi_even,chi_odd,show pos (2*n+1)=2*pos n by unfold pos;push_cast;ring,mul_pow]
    linear_combination (norm := skip) IH
    field_simp (disch:=positivity) <;>ring

theorem half_integer_tail {p:ℕ}(P:1<p)(n:ℕ):
    Z p-(∑'k,halfTerm p ((2*n+1:ℕ):ℝ) k)=hsum p n:=by
  have E(k:ℕ):halfTerm p ((2*n+1:ℕ):ℝ) k=1/(pos (n+k))^p:=by
    unfold halfTerm
    rw [show half k+((2*n+1:ℕ):ℝ)/2=pos (n+k) by unfold half pos;push_cast;ring]
  simp_rw [E]
  have S:=powers_summable P
  have T:hsum p n+(∑'k,1/pos (n+k)^p)=Z p:=by
    simpa [hsum,Z,Nat.add_comm] using S.sum_add_tsum_nat_add n
  linarith

theorem comb2_integer(n:ℕ):
    comb2 ((2*n+1:ℕ):ℝ)=hsum 2 (2*n)+alt 2 (2*n):=by
  unfold comb2
  rw [half_integer_tail (by decide),even_projection_all]
  ring
theorem comb3_integer(n:ℕ):
    comb3 ((2*n+1:ℕ):ℝ)=hsum 3 (2*n)+alt 3 (2*n):=by
  unfold comb3
  rw [half_integer_tail (by decide),even_projection_all]
  ring

theorem chi_shift_even(a k:ℕ):chi (2*a+k)=chi k:=by
  unfold chi
  rw [show 2*a+k+1=2*a+(k+1) by omega,pow_add,pow_mul]
  norm_num
theorem chi_shift_odd(a k:ℕ):chi (2*a+1+k)= -chi k:=by
  rw [show 2*a+1+k=2*a+(k+1) by omega,chi_shift_even]
  unfold chi
  rw [pow_succ]
  ring
theorem nested_integer(n:ℕ):
    nestedCont ((2*n+1:ℕ):ℝ)=nested (2*n):=by
  have E(k:ℕ):tailMode ((2*n+1:ℕ):ℝ) k=chi k*R (2*n+1+k):=by
    unfold tailMode R pos
    rw [show (k:ℝ)+1+((2*n+1:ℕ):ℝ)=((2*n+1+k+1:ℕ):ℝ) by push_cast;ring,
      HC_nat]
    push_cast
    ring
  have H0:HC ((2*n+1:ℕ):ℝ)/((2*n+1:ℕ):ℝ)^2=R (2*n):=by
    rw [HC_nat]
    unfold R pos
    push_cast
    ring
  unfold nestedCont tail
  rw [H0]
  simp_rw [E]
  have F(k:ℕ):chi (2*n+k)*R (2*n+k)=chi k*R (2*n+k):=by rw [chi_shift_even]
  have K:Summable (fun k:ℕ=>chi (2*n+k)*R (2*n+k)):=
    chi_R_summable.comp_injective (i:=fun k:ℕ=>2*n+k) (fun a b h=>by dsimp at h;omega)
  have T:=chi_R_summable.sum_add_tsum_nat_add (2*n)
  have T':nested (2*n)+(∑'k,chi (2*n+k)*R (2*n+k))=(∑'k,chi k*R k):=by
    simpa [nested,R,mul_div_assoc,Nat.add_comm] using T
  have W:=K.tsum_eq_zero_add
  change (∑'k,chi (2*n+k)*R (2*n+k))=chi (2*n)*R (2*n)+(∑'k,chi (2*n+(k+1))*R (2*n+(k+1))) at W
  rw [chi_even] at W
  have Q(k:ℕ):chi (2*n+(k+1))*R (2*n+(k+1))= -(chi k*R (2*n+1+k)):=by
    rw [show 2*n+(k+1)=2*n+1+k by omega,chi_shift_odd]
    ring
  simp_rw [Q,tsum_neg] at W
  linarith [T',W]

theorem continued_integer(n:ℕ):
    continuedOne ((2*n+1:ℕ):ℝ)=8*H (2*n)∧continuedTwo ((2*n+1:ℕ):ℝ)=gammaTwo (2*n):=by
  have E:HC ((2*n+1:ℕ):ℝ)-1/((2*n+1:ℕ):ℝ)=H (2*n):=by
    rw [HC_nat,H_succ]
    unfold pos
    push_cast
    ring
  constructor
  · unfold continuedOne;rw [E]
  · unfold continuedTwo gammaTwo
    rw [comb3_integer,comb2_integer,nested_integer,E]

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.continued_integer
