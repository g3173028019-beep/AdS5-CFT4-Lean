import AdS5CFT4.Localization.AnnularHermiteCrossing
/-! # Exact finite-rank cubic crossing, including first genus
The three allowed d=3 Fermi crossings and the single d=1 crossing
are evaluated from the actual measured normalized Hermite ladder.
This is not a fit to the leading cylinder or low-rank correlators. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.Annular
open JointHermite

theorem entry_one_step(N i:ℕ):entry N 1 i (i+1)=up N i:=by
  rw [show 1=0+1 by rfl,recurrence,entry_zero,entry_zero,if_pos rfl,if_neg (by omega)]
  ring
theorem entry_one_diag(N i:ℕ):entry N 1 i i=0:=by
  rw [show 1=0+1 by rfl,recurrence,entry_zero,if_neg (by omega),mul_zero,zero_add]
  by_cases H:i=0
  · subst i;simp [down]
  · rw [entry_zero,if_neg (by omega),mul_zero]
theorem entry_two_step(N i:ℕ):entry N 2 i (i+2)=up N i*up N (i+1):=by
  rw [show 2=1+1 by rfl,recurrence,show i+2=i+1+1 by omega,entry_one_step,
    entry_band N 1 (i-1) (i+1+1) (Or.inl (by omega)),mul_zero,add_zero]
theorem entry_two_one(N i:ℕ):entry N 2 i (i+1)=0:=by
  rw [show 2=1+1 by rfl,recurrence,entry_one_diag,mul_zero,zero_add]
  by_cases H:i=0
  · subst i;simp [down]
  · rw [entry_band N 1 (i-1) (i+1) (Or.inl (by omega)),mul_zero]
theorem entry_two_diag(N i:ℕ):entry N 2 i i=up N i^2+down N i^2:=by
  rw [show 2=1+1 by rfl,recurrence,entry_symm N 1 (i+1) i,entry_one_step]
  by_cases H:i=0
  · subst i;simp [down,pow_two]
  · have E:entry N 1 (i-1) i=up N (i-1):=by
      conv_lhs => rw [show i=i-1+1 by omega]
      rw [show i-1+1-1=i-1 by omega,entry_one_step]
    rw [E]
    have F:up N (i-1)=down N i:=by unfold up down;congr 2;exact_mod_cast (show i-1+1=i by omega)
    rw [F];ring
theorem entry_three_step(N i:ℕ):entry N 3 i (i+3)=up N i*up N (i+1)*up N (i+2):=by
  rw [show 3=2+1 by rfl,recurrence,show i+3=i+1+2 by omega,entry_two_step,
    entry_band N 2 (i-1) (i+1+2) (Or.inl (by omega)),mul_zero,add_zero]
  ring
theorem entry_three_two(N i:ℕ):entry N 3 i (i+2)=0:=by
  rw [show 3=2+1 by rfl,recurrence,show i+2=i+1+1 by omega,entry_two_one,mul_zero,zero_add]
  by_cases H:i=0
  · subst i;simp [down]
  · rw [entry_band N 2 (i-1) (i+1+1) (Or.inl (by omega)),mul_zero]
theorem entry_three_one (N i : ℕ) (H : 0 < i) :
    entry N 3 i (i+1)=up N i*(up N (i+1)^2+down N (i+1)^2+down N i^2):=by
  rw [show 3=2+1 by rfl,recurrence,entry_two_diag]
  have E:entry N 2 (i-1) (i+1)=up N (i-1)*up N i:=by
    have F:=entry_two_step N (i-1)
    rwa [show i-1+2=i+1 by omega,show i-1+1=i by omega] at F
  rw [E]
  have F:up N (i-1)=down N i:=by unfold up down;congr 2;exact_mod_cast (show i-1+1=i by omega)
  rw [F];ring

theorem up_sq(N i:ℕ):(up N i)^2=((i:ℝ)+1)/N:=by
  unfold up scale
  rw [mul_pow,sq_sqrt (by positivity),inv_pow,sq_sqrt (by positivity)]
  ring
theorem down_sq(N i:ℕ):(down N i)^2=(i:ℝ)/N:=by
  unfold down scale
  rw [mul_pow,sq_sqrt (by positivity),inv_pow,sq_sqrt (by positivity)]
  ring
theorem three_cross_three(N i:ℕ):crossing N 3 3 i (i+3)=
    ((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)/(N:ℝ)^3:=by
  unfold crossing
  rw [entry_symm N 3 (i+3) i,entry_three_step,←sq,mul_pow,mul_pow,up_sq,up_sq,up_sq]
  push_cast;ring
theorem three_cross_edge(N:ℕ)(H:1<N):crossing N 3 3 (N-1) N=9:=by
  have P:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have E:entry N 3 (N-1) N=up N (N-1)*(up N N^2+down N N^2+down N (N-1)^2):=by
    have J:=entry_three_one N (N-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega:1≤N)] at J
  unfold crossing
  rw [entry_symm N 3 N (N-1),E,←sq,mul_pow,up_sq,up_sq,down_sq,down_sq]
  push_cast [Nat.cast_sub (by omega:1≤N)]
  field_simp <;> ring
theorem three_cross_two(N i:ℕ):crossing N 3 3 i (i+2)=0:=by
  unfold crossing;rw [entry_three_two,zero_mul]
theorem three_cross_band(N i j:ℕ)(H:i+3<j):crossing N 3 3 i j=0:=by
  unfold crossing;rw [entry_band _ _ _ _ (Or.inl H),zero_mul]

theorem cubic_U_exact(n:ℕ):connected (n+1) 3 3=12+3/(n+3:ℝ)^2:=by
  rw [edge_crossing (n+1) 3 3 (by omega)]
  have E:(n+1+2)-3=n:=by omega
  rw [E,show n+1+2=n+3 by omega]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [three_cross_three (n+3) n,three_cross_band (n+3) n (n+3+1) (by omega),
    three_cross_band (n+3) n (n+3+2) (by omega),
    show n+3=(n+1)+2 by omega,three_cross_two (n+3) (n+1)]
  have A:n+1+3=n+3+1:=by omega
  have B:n+2+3=n+3+2:=by omega
  -- Keep the actual common rank; identify each crossing separately.
  have K (i j:ℕ) (H:i+3=j):crossing (n+3) 3 3 i j=
      ((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)/((n+3:ℕ):ℝ)^3:=by rw [←H,three_cross_three]
  have J:crossing (n+3) 3 3 (n+2) (n+3)=9:=by
    rw [←show n+3-1=n+2 by omega,three_cross_edge _ (by omega)]
  rw [K _ _ (by omega : n+1+3=n+3+1),
    three_cross_band (n+3) (n+1) (n+3+2) (by omega),J,
    ←show n+2+2=n+3+1 by omega,three_cross_two,
    K _ _ (by omega : n+2+3=n+3+2)]
  push_cast
  have P:(0:ℝ)<(n:ℝ)+3:=by positivity
  field_simp <;> ring

#print axioms entry_three_step
#print axioms cubic_U_exact
end AdS5CFT4.Localization.Annular
