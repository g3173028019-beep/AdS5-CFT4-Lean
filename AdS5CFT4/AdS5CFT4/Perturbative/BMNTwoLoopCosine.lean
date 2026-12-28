import AdS5CFT4.Perturbative.BMNTwoLoopEnergy
import Mathlib.Algebra.Ring.GeomSum

/-! # Exact finite chain Fourier normalization of the interacting contact shift -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Real Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false

theorem reflected {J : ℕ} {z : ℂ} (Z : z≠0) (per : z^(J+1)=1) {r : ℕ} (hr : r≤J) :
    modeF z (J-r)=modeF z r :=by
  have e : ((J-r:ℕ):ℤ)= (-(r:ℤ)-1)+(J+1:ℕ):=by omega
  unfold modeF;rw [e,wave_period (J+1) z Z per]
  unfold phase;rw [show -(-(r:ℤ)-1)-1=r by omega,add_comm]

theorem phase_pow {z : ℂ} (Z : z≠0) (r : ℕ) :
    modeF z r=z^r+(z⁻¹)^r*z⁻¹ :=by
  simp [modeF,phase,sub_eq_add_neg,zpow_add₀ Z,zpow_neg,inv_pow]

theorem geom_vanish {L : ℕ} {x : ℂ} (P : x^L=1) (X : x≠1) :
    ∑ r ∈ range L,x^r=0 :=by
  have e:=geom_sum_mul x L;rw [P,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr X)

theorem cosine_norm {J : ℕ} {z : ℂ} (Z : z≠0) (per : z^(J+1)=1) (nz : z^2≠1) :
    pair J (modeF z) (modeF z)=2*(J+1:ℕ)*z⁻¹ :=by
  have P : (z^2)^(J+1)=1:=by rw [←pow_mul,Nat.mul_comm 2,pow_mul,per,one_pow]
  have e:=geom_vanish P nz
  have e' :=geom_vanish (x:=(z^2)⁻¹) (L:=J+1) (by simp [inv_pow,P]) (by simpa using nz)
  have row (r : ℕ) : modeF z r*modeF z r=(z^2)^r+(z^2)⁻¹*((z^2)⁻¹)^r+2*z⁻¹ :=by
    rw [phase_pow Z];simp only [inv_pow,←pow_mul,Nat.mul_comm 2 r,pow_mul]
    field_simp [Z];ring
  simp only [pair,row,Finset.sum_add_distrib,←Finset.mul_sum,e,e',mul_zero,zero_add,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem nondegenerate {J m : ℕ} (M : 0<m) (half : 2*m<J+1) : (momentum J m)^2≠1 :=by
  have den : 0<(J:ℝ)+1:=by positivity
  have p : 0<2*angle J m:=by unfold angle;positivity
  have q : 2*angle J m<π:=by
    unfold angle;rw [←mul_div_assoc,div_lt_iff₀ den]
    have c : 2*(m:ℝ)<(J:ℝ)+1:=by exact_mod_cast half
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr c)]
  have s:=Real.sin_pos_of_pos_of_lt_pi p q
  have im : 0<(momentum J m).im :=by simpa only [momentum,Complex.exp_ofReal_mul_I_im] using s
  intro e
  have fac : (momentum J m-1)*(momentum J m+1)=0:=by linear_combination e
  rcases mul_eq_zero.mp fac with h|h
  · have h' :=sub_eq_zero.mp h;rw [h'] at im;simpa using im
  · have h' : momentum J m= -1:=by linear_combination h
    rw [h'] at im;simpa using im

def shift (J m : ℕ) : ℝ :=
  -64*sin (angle J m)^4*(1+4*cos (angle J m)^2/((J:ℝ)+1))

theorem contact_angle (J m : ℕ) :
    momentum J m+2+(momentum J m)⁻¹=(4*(cos (angle J m))^2:ℝ) :=by
  have E:=energy_momentum J m
  unfold energy at E
  have trig :=Real.sin_sq_add_cos_sq (angle J m)
  have C : (↑(sin (angle J m)):ℂ)^2+(↑(cos (angle J m)):ℂ)^2=1 :=by exact_mod_cast trig
  push_cast at E C ⊢
  linear_combination (norm:=ring) -E/2-4*C

theorem normalized_shift {J m : ℕ} (long : 3≤J) (M : 0<m) (half : 2*m<J+1) :
    pair J (modeF (momentum J m)) (twoRow J (modeF (momentum J m))) /
      pair J (modeF (momentum J m)) (modeF (momentum J m))=(shift J m:ℂ) :=by
  let z:=momentum J m
  have Z : z≠0:=Complex.exp_ne_zero _
  have per :=momentum_period J m
  have norm:=cosine_norm Z per (nondegenerate M half)
  change pair J (modeF z) (twoRow J (modeF z))/pair J (modeF z) (modeF z)=_
  rw [weighted_row long Z per,norm,show modeF z J=modeF z 0 by simpa using reflected Z per (r:=0) (by omega)]
  rw [phase_pow Z];simp only [pow_zero,one_mul]
  have E : energy z=((8*sin (angle J m)^2:ℝ):ℂ):=energy_momentum J m
  have g :=contact_angle J m
  change z+2+z⁻¹=_ at g
  unfold shift;rw [E];push_cast at g ⊢
  have j : (J:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero J)
  field_simp [j,Z] at g ⊢
  linear_combination (norm:=ring) -128*(Complex.sin (angle J m))^4*g

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.normalized_shift
