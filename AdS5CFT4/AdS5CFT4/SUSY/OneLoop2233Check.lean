import AdS5CFT4.SUSY.OneLoopClosedDiscontinuity

/-! Mixed-charge unitarity in Mellin and block variables. See arXiv:1912.02663. -/
open Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open TwistFour Hahn

def az2233 (V:ℝ):=1440*(V+1)*log V/(V-1)^5-480*(V^2+4*V+1)*(log V)^2/(V-1)^6
def mixedTree (l:ℕ):ℝ:=5*sqrt π*((-1:ℝ)^l+1)*Gamma (l+4)/
    (2^(2*l+4)*Gamma ((l:ℝ)+7/2))
def mixedLog (l:ℕ):ℝ:= -15*sqrt π*((-1:ℝ)^l+1)*Gamma (l+4)/
    (2^(2*l)*(l+1:ℝ)*(l+6)*Gamma ((l:ℝ)+7/2))

theorem halfGamma (n:ℕ):Gamma ((n:ℝ)+1/2)=sqrt π*fac (2*n)/(4^n*fac n):=by
  induction n with
  | zero=>simpa only [Nat.cast_zero,zero_add,Nat.mul_zero,pow_zero,one_mul,fac,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] using Gamma_one_half_eq
  | succ n ih=>
    rw [show ((n+1:ℕ):ℝ)+1/2=((n:ℝ)+1/2)+1 by push_cast;ring,Gamma_add_one (by positivity),ih,
      show 2*(n+1)=2*n+1+1 by omega,fs (2*n+1),fs (2*n),fs n,pow_succ]
    push_cast;field_simp [(fp _).ne'];ring

theorem mixed_weights (l:ℕ):mixedTree l=(((-1:ℝ)^l+1))*head l ∧
    mixedLog l=(-48/eigen l)*mixedTree l:=by
  have F:Gamma (l+4:ℝ)=fac (l+3):=by rw [show (l:ℝ)+4=((l+3:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial];rfl
  have H:Gamma ((l:ℝ)+7/2)=sqrt π*fac (2*l+6)/(4^(l+3)*fac (l+3)):=by
    rw [show (l:ℝ)+7/2=((l+3:ℕ):ℝ)+1/2 by push_cast;ring,halfGamma,show 2*(l+3)=2*l+6 by omega]
  have p:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have Q:(2:ℝ)^(2*l+4)=4^l*16:=by rw [pow_add,pow_mul];norm_num
  have J:(2:ℝ)^(2*l)=4^l:=by rw [pow_mul];norm_num
  unfold mixedTree head mixedLog eigen;rw [F,H,Q,J,pow_add]
  constructor <;> field_simp [p,(fp _).ne'] <;>ring

theorem mixed_even (i:ℕ):mixedLog (2*i)= -80*(charge (2*i)*head (2*i)):=by
  rw [(mixed_weights _).2,(mixed_weights _).1,pow_mul];norm_num [charge];ring
theorem mixed_odd (i:ℕ):mixedTree (2*i+1)=0 ∧ mixedLog (2*i+1)=0:=by
  rw [(mixed_weights _).2,(mixed_weights _).1,pow_succ,pow_mul];norm_num

theorem other_channel {V:ℝ}(v:0<V)(h:V<1):az2233 V= -80*cut V ∧
    HasSum (fun i:ℕ↦mixedLog (2*i)*spin (2*i) (1-V)) (az2233 V):=by
  have E:az2233 V= -80*cut V:=by
    rw [summed v h];unfold az2233 obs
    rw [show V-1= -(1-V) by ring];field_simp [(sub_pos.mpr h).ne'] <;>ring
  refine ⟨E,?_⟩;rw [E]
  apply ((all_spins v h.le).1.hasSum.mul_left (-80)).congr_fun
  intro i;unfold mode;rw [mixed_even,←square_weight];ring

#print axioms other_channel
end AdS5CFT4.SUSY.OneLoopLC
