import AdS5CFT4.SUSY.AllChargeStringFrame

/-! # All intermediate R⁴ charges from one genuine tree and the GFF Gram
The independent disconnected GFF norms supply relative squared OPE
normalizations from arXiv:1812.11783 (15), specialized to ℓ=0. The
entirely independent mixed one-loop charge formula (48) is now a theorem
of that physical 22pp tree and the actual Barnes projection, not an
extra interacting hypothesis. No diagonalization of higher-twist matrices. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open TwistFour

/-- The p-independent positive factor in (15) cancels in all ratios. -/
def freeGram (n r:ℕ):ℝ:=fac (n+r+4)*fac (n+r+5)/
    ((r+2:ℝ)^2*(r+3)*fac r*fac (r+1)^3*fac (n-r)*fac (n-r+1))
def observed (n r:ℕ):ℝ:=4*freeGram n 0/freeGram n r*(chargedTree n r)^2

theorem gram_pos (n r:ℕ):0<freeGram n r:=by unfold freeGram fac; positivity
theorem free_seed (n:ℕ):freeGram n 0=k5 n^2/(12*(n+1:ℝ)*(n+5)):=by
  unfold freeGram
  simp only [Nat.add_zero,Nat.sub_zero,Nat.cast_zero,zero_add];norm_num [show fac 0=1 by rfl,show fac 1=1 by rfl]
  have H:=product5 n;rw [fs (n+4)] at H
  have D:fac (n+4)=k5 n*fac n/(n+5:ℝ):=by apply (eq_div_iff (by positivity)).mpr;push_cast at H;linear_combination H
  rw [fs n,D,product5];field_simp [(fp n).ne'] <;>ring

theorem projection_fact {n r:ℕ}(h:r≤n):
    rho n r=pref n*fac (n+r+5)*k5 n/(fac (r+5)*fac (n-r)):=by
  have E:pref n*comb n r=rho n r:=by
    rw [←packet_value,←derivation];unfold inverse packet M
    simp_rw [show ∀j:ℕ,(4+2*(j:ℝ))/2-2=j by intro j;ring,
      show ∀a b:ℝ,a*(-4*b)= -4*(a*b) by intros;ring,←mul_sum];ring
  rw [←E,comb,bin_factor (show r+5≤n+5 by omega),show n+5-(r+5)=n-r by omega,
    show n+5+r=n+r+5 by omega,product5 (n+r),product5 n]
  field_simp [(fp _).ne'] <;>ring

/-- All the factorials of the inverse tree and of the GFF norm cancel.
They are genuine positive ranks/shapes on the nonempty channel. -/
theorem gram_cancellation {n r:ℕ}(h:r≤n):
    (rho n r)^2/(freeGram n r*fac r^2)=
      (pref n)^2*(k5 n)^2*((n:ℝ)+r+5)*(((n-r:ℕ):ℝ)+1)*(r+1)/
        ((r+3:ℝ)*(r+4)^2*(r+5)^2):=by
  rw [projection_fact h];unfold freeGram
  rw [fs (n+r+4),fs (n-r),fs r,product5 r]
  unfold k5;push_cast
  field_simp [(fp _).ne'] <;>ring

theorem taken_square {n r:ℕ}(h:r≤n):observed n r=square n (r+2):=by
  have E:((-1:ℝ)^r)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have H:observed n r=(freeGram n 0*κ (r+2)^2*(r+2:ℝ)^2/4)*((rho n r)^2/(freeGram n r*fac r^2)):=by
    unfold observed;rw [charge_projection];unfold coeffFrame vertex
    simp only [mul_pow,div_pow,even_two.neg_pow,E];ring
  rw [H,free_seed,gram_cancellation h,Nat.cast_sub h];unfold square pref k5 k3
  field_simp;ring

theorem full_bubble (n:ℕ):∑r∈range (n+1),observed n r=s₂ n:=by
  have H:∑r∈range (n+1),observed n r=∑r∈range (n+1),square n ((r+2:ℕ):ℝ):=by
    apply sum_congr rfl;intro r hr;push_cast;exact taken_square (Nat.lt_succ_iff.mp (mem_range.mp hr))
  rw [H,←(all_charges n).2,show n+3=2+(n+1) by omega,
    sum_range_add (fun p:ℕ↦square n p) 2 (n+1)]
  have Z:∑x∈range 2,square n x=0:=by norm_num [sum_range_succ,square]
  rw [Z,zero_add];apply sum_congr rfl;intro i hi;rw [Nat.add_comm]

#print axioms taken_square
#print axioms full_bubble
end AdS5CFT4.SUSY.StringTowers
