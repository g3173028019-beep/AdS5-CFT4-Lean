import AdS5CFT4.SUSY.TwistFourEulerSeries
import AdS5CFT4.SUSY.HahnLongShifts

/-! # All even spins of the actual tree supergravity leading-twist residue
Equality holds as a convergent function on the full real lightcone disk
0≤1−V<1. The finite triangular decomposition is promoted to a true
infinite OPE by positive Fubini. The free double-trace normalization is
kept separate; using it gives the familiar rational all-spin γ. -/
open Real Filter Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.TwistFour
open PositiveBlock Hahn

def term (z:ℝ)(n i:ℕ):=z^n*row n i
def spin (l:ℕ)(z:ℝ):=z^l*series (l+4:ℝ) z
def gammaSG (l:ℕ):ℝ:= -24/((l+1:ℝ)*(l+6))

theorem finite_row (z:ℝ)(n:ℕ):HasSum (term z n) (z^n*carry 0 n):=by
  unfold term;rw [←total,mul_sum];apply hasSum_sum_of_ne_finset_zero
  intro i h;rw [mem_range] at h;have bad:¬2*i≤n:=by omega
  simp [row,bad]
theorem spin_column {z:ℝ}(Z:0≤z)(D:z<1)(i:ℕ):HasSum (fun n↦term z n i) (head (2*i)*spin (2*i) z):=by
  have H:=(real_sum (h:=(2*i:ℕ)+4) (by positivity) Z D).mul_left (head (2*i)*z^(2*i))
  have E:∑j∈range (2*i),term z j i=0:=by
    apply sum_eq_zero;intro j hj;rw [mem_range] at hj;simp [term,row,not_le_of_gt hj]
  rw [←hasSum_nat_add_iff' (2*i),E,sub_zero]
  unfold spin;rw [←mul_assoc]
  apply H.congr_fun;intro j;unfold term row
  rw [if_pos (by omega),Nat.add_sub_cancel_right,←col_entry,pow_add];ring

theorem positive {z:ℝ}(Z:0≤z)(n i:ℕ):0≤term z n i:=by
  unfold term row;split_ifs
  · unfold entry fac;positivity
  · simp

theorem tower {V:ℝ}(P:0<V)(L:V≤1):
    HasSum (fun i:ℕ↦ -(1/5:ℝ)*(head (2*i)*spin (2*i) (1-V))) (sgWave V).re := by
  let z:=1-V
  have Z:0≤z:=sub_nonneg.mpr L
  have D:z<1:=by unfold z;linarith
  have C:=eIntegral Z D
  have R:HasSum (fun n↦z^n*carry 0 n) (30*(∫x,sgEuler z x)):=by
    apply (C.mul_left 30).congr_fun;intro n;rw [←e_read];ring
  have J:Summable (Function.uncurry (term z)):=by
    apply (summable_prod_of_nonneg (fun v↦positive Z v.1 v.2)).mpr
    constructor
    · exact fun n↦(finite_row z n).summable
    · simp only [(finite_row z _).tsum_eq];exact R.summable
  have E:=J.tsum_comm
  simp only [(finite_row z _).tsum_eq,(spin_column Z D _).tsum_eq,R.tsum_eq] at E
  have G:Summable (fun i↦head (2*i)*spin (2*i) z):=by
    have H:=J.prod_symm
    have K:=(summable_prod_of_nonneg (f:=fun p:ℕ×ℕ↦term z p.2 p.1) (fun v↦positive Z v.2 v.1)).mp H
    exact K.2.congr (fun i↦(spin_column Z D i).tsum_eq)
  have A:=G.hasSum.mul_left (-(1/5:ℝ))
  rw [E] at A;rw [sg_integral P,Complex.ofReal_re]
  change HasSum _ (-(6:ℝ)*(∫x,sgEuler z x))
  convert A using 1;ring

theorem natural_weight (l:ℕ):
    disconnected l*gammaSG l/2= -(1/5:ℝ)*head l:=by
  unfold disconnected head gammaSG fac
  field_simp [(by positivity:(l+1:ℝ)≠0),(by positivity:(l+6:ℝ)≠0)];ring

theorem all_spin {V:ℝ}(P:0<V)(L:V≤1):
    HasSum (fun i:ℕ↦disconnected (2*i)*gammaSG (2*i)/2*spin (2*i) (1-V)) (sgWave V).re:=by
  apply (tower P L).congr_fun;intro i;rw [natural_weight];ring

#print axioms all_spin
end AdS5CFT4.SUSY.TwistFour
