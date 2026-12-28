import AdS5CFT4.Localization.RankJumpMPWeyl
/-! All-rank factorial evaluation of the independently measured
Gram norms and original normalized undamped Cartan partition. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.RankJumpMP

theorem norm_closed(odd:Bool)(m n:ℕ):
    norm odd m n=(n.factorial:ℝ)*((exponent odd m+n-1).factorial:ℝ)/(2:ℝ)^(exponent odd m+2*n):=by
  have D:0<exponent odd m:=by cases odd <;>simp [exponent] <;>omega
  induction n with
  | zero=>
    simp only [norm,range_zero,prod_empty,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.add_zero,mul_zero,one_mul,mass]
    have G:Real.Gamma (exponent odd m:ℝ)=((exponent odd m-1).factorial:ℝ):=by
      have E:(exponent odd m:ℝ)=((exponent odd m-1:ℕ):ℝ)+1:=by exact_mod_cast (show exponent odd m=exponent odd m-1+1 by omega)
      rw [E,Real.Gamma_nat_eq_factorial]
    rw [G]
  | succ n IH=>
    rw [norm_step,IH,beta,show exponent odd m+(n+1)-1=(exponent odd m+n-1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      show exponent odd m+2*(n+1)=exponent odd m+2*n+2 by omega,pow_add]
    have H:((exponent odd m+n-1:ℕ):ℝ)+1=(exponent odd m:ℝ)+n:=by
      exact_mod_cast (show exponent odd m+n-1+1=exponent odd m+n by omega)
    push_cast
    rw [H]
    norm_num [pow_succ]
    field_simp
    ring

theorem original_partition_closed(N:ℕ)(odd:Bool)(m:ℕ):
    RankJumpShifted.regulated (N:=N) odd m 1 0=
      (N.factorial:ℝ)*∏i:Fin N, (i.val.factorial:ℝ)*((exponent odd m+i.val-1).factorial:ℝ)/(2:ℝ)^(exponent odd m+2*i.val):=by
  rw [actual_partition,normProduct]
  simp_rw [norm_closed]

#print axioms norm_closed
#print axioms original_partition_closed
end AdS5CFT4.Localization.RankJumpMP
