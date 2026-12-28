import AdS5CFT4.Perturbative.BESAllPhase

/-! Actual parity of the complete physical all-charge BES phase,
not just a low-order charge example. The parity of the literal
cosine coefficient projects onto opposite charge parity, and the
true charge expression transforms accordingly. This allows paired
Gaudin block reduction at arbitrary finite real coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep MeasureTheory

theorem amplitude_flip(g p:ℝ):amplitude g (-p)= -amplitude g p:=by
  have E:energy g (-p)=energy g p:=by
    unfold energy
    rw [show -p/2= -(p/2) by ring,sin_neg,neg_sq]
  unfold amplitude ρ
  rw [E,show -p/2= -(p/2) by ring,sin_neg]
  ring

theorem charge_flip(g p:ℝ)(n:ℕ):chargeReal g (-p) n=(-1:ℝ)^n*chargeReal g p n:=by
  unfold chargeReal
  rw [amplitude_flip,show ((n:ℝ)+1)*(-p/2)= -(((n:ℝ)+1)*(p/2)) by ring,sin_neg]
  rw [show -amplitude g p=(-1:ℝ)*amplitude g p by ring,mul_pow,pow_succ (-1:ℝ) n]
  ring

private theorem diff_cos(n m:ℕ):
    cos (π*((m:ℝ)-n))=(-1:ℝ)^(n+m):=by
  rw [show π*((m:ℝ)-n)=(m:ℝ)*π-(n:ℝ)*π by ring,
    cos_sub,cos_nat_mul_pi,cos_nat_mul_pi,sin_nat_mul_pi,sin_nat_mul_pi,pow_add]
  ring

private theorem diff_sin(n m:ℕ):sin (π*((m:ℝ)-n))=0:=by
  rw [show π*((m:ℝ)-n)=(m:ℝ)*π-(n:ℝ)*π by ring,sin_sub,
    sin_nat_mul_pi,sin_nat_mul_pi]
  ring

theorem parity_coefficient_factor(n m:ℕ):
    (-1:ℝ)^(n+m)*cos (π*((m:ℝ)-n-1)/2)= -cos (π*((m:ℝ)-n-1)/2):=by
  let a:=π*((m:ℝ)-n)/2
  have C:cos (π*((m:ℝ)-n-1)/2)=sin a:=by
    rw [show π*((m:ℝ)-n-1)/2=a-π/2 by unfold a;ring,cos_sub,
      cos_pi_div_two,sin_pi_div_two]
    ring
  rw [C,←diff_cos n m,show π*((m:ℝ)-n)=2*a by unfold a;ring]
  by_cases S:sin a=0
  · simp [S]
  have E:sin (2*a)=0:=by rw [show 2*a=π*((m:ℝ)-n) by unfold a;ring,diff_sin]
  rw [sin_two_mul] at E
  have V:cos a=0:=by
    by_contra N
    exact (mul_ne_zero (mul_ne_zero (by norm_num) S) N) E
  rw [cos_two_mul,V]
  ring

theorem actual_coefficient_parity(g:ℝ)(n m:ℕ):
    (-1:ℝ)^(n+m)*allCoefficient g n m= -allCoefficient g n m:=by
  unfold allCoefficient
  calc
    _= (2*(n+1)*(m+1))*((-1:ℝ)^(n+m)*cos (π*((m:ℝ)-n-1)/2))*
        (∫t in Set.Ioi (0:ℝ),allKernel g n m t):=by ring
    _=_:=by rw [parity_coefficient_factor];ring

theorem chargeWedge_flip(g p q:ℝ)(n m:ℕ):
    chargeWedge g (-p) (-q) n m=(-1:ℝ)^(n+m)*chargeWedge g p q n m:=by
  unfold chargeWedge
  simp_rw [charge_flip]
  rw [pow_add]
  ring

theorem actual_term_parity(g p q:ℝ)(k:ℕ×ℕ):
    allTerm g (-p) (-q) k= -allTerm g p q k:=by
  unfold allTerm
  split
  · rw [chargeWedge_flip]
    rw [←mul_assoc,mul_comm (allCoefficient g k.1 k.2),actual_coefficient_parity]
    ring
  · simp

theorem theta_flip(g p q:ℝ):theta g (-p) (-q)= -theta g p q:=by
  unfold theta
  rw [←tsum_neg]
  exact tsum_congr (actual_term_parity g p q)

theorem actual_pair_reflection(g p q:ℝ):theta g (-q) (-p)=theta g p q:=by
  rw [theta_flip,theta_exchange,neg_neg]

#print axioms actual_coefficient_parity
#print axioms theta_flip
#print axioms actual_pair_reflection
end AdS5CFT4.Perturbative.BES
