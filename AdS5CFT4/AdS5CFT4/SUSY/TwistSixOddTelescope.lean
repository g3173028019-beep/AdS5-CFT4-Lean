import AdS5CFT4.SUSY.TwistFourSpinTower

/-! # Index-shifted spin telescope for the first mixed-charge channel
The 2233 twist-six singlet uses h=5+ℓ, one beyond the h=4+ℓ twist-four
index. Reuse the *same* dimensionless factorial, two-step identity and
Gauss coefficient. The starting endpoint may now be any natural index;
all even physical spins are retained in each shifted tower. -/
open Finset Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.MixedRow
open PositiveBlock TwistFour

def band (k n i:ℕ):ℝ:=if 2*i≤n then entry (k+2*i) (n-2*i) else 0
def endpoint (k n i:ℕ):ℝ:=if 2*i≤n then carry (k+2*i) (n-2*i) else 0
def terms (k:ℕ)(z:ℝ)(n i:ℕ):=z^n*band k n i
def collinear (k l:ℕ)(z:ℝ):=z^l*series ((k:ℝ)+l+4) z

theorem adjacent (k n i:ℕ):band k n i=endpoint k n i-endpoint k n (i+1):=by
  by_cases L:2*i≤n
  · by_cases H:2*(i+1)≤n
    · simp only [band,endpoint,if_pos L,if_pos H]
      rw [show n-2*i=(n-2*(i+1))+2 by omega,step_two,show k+2*i+2=k+2*(i+1) by omega]
    · simp only [band,endpoint,if_pos L,if_neg H,sub_zero]
      rcases (show n-2*i=0 ∨ n-2*i=1 by omega) with e|e
      · rw [e,end_zero]
      · rw [e,end_one]
  · simp [band,endpoint,L,show ¬2*(i+1)≤n by omega]

theorem sum_band (k n:ℕ):∑i∈range (n+1),band k n i=carry k n:=by
  have T (j:ℕ):∑i∈range j,band k n i=endpoint k n 0-endpoint k n j:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [sum_range_succ,ih,adjacent];ring
  rw [T];simp [endpoint,show ¬2*(n+1)≤n by omega]

theorem finite_sum (k:ℕ)(z:ℝ)(n:ℕ):HasSum (terms k z n) (z^n*carry k n):=by
  rw [←sum_band,mul_sum];apply hasSum_sum_of_ne_finset_zero
  intro i h;rw [mem_range] at h;simp [terms,band,show ¬2*i≤n by omega]

theorem positive_terms (k n i:ℕ){z:ℝ}(h:0≤z):0≤terms k z n i:=by
  unfold terms band;split_ifs
  · unfold entry fac;positivity
  · simp

theorem col_sum (k i:ℕ){z:ℝ}(p:0≤z)(d:z<1):
    HasSum (fun n↦terms k z n i) (head (k+2*i)*collinear k (2*i) z):=by
  have H:=(real_sum (h:=((k+2*i:ℕ):ℝ)+4) (by positivity) p d).mul_left (head (k+2*i)*z^(2*i))
  have E:∑j∈range (2*i),terms k z j i=0:=by
    apply sum_eq_zero;intro j hj;rw [mem_range] at hj;simp [terms,band,not_le_of_gt hj]
  rw [←hasSum_nat_add_iff' (2*i),E,sub_zero];unfold collinear
  simp only [←Nat.cast_add];rw [←mul_assoc];apply H.congr_fun
  intro j;unfold terms band;rw [if_pos (by omega),Nat.add_sub_cancel_right,←col_entry,pow_add];ring

theorem full_tower (k:ℕ){z v:ℝ}(h:0≤z)(p:z<1)(r:HasSum (fun n↦z^n*carry k n) v):
    HasSum (fun i:ℕ↦head (k+2*i)*collinear k (2*i) z) v:=by
  have J:Summable (Function.uncurry (terms k z)):=by
    apply (summable_prod_of_nonneg (fun t↦positive_terms k t.1 t.2 h)).mpr
    constructor
    · exact fun n↦(finite_sum k z n).summable
    · simp only [(finite_sum k z _).tsum_eq];exact r.summable
  have E:=J.tsum_comm
  simp only [(finite_sum k z _).tsum_eq,(col_sum k _ h p).tsum_eq,r.tsum_eq] at E
  have K:=(summable_prod_of_nonneg (f:=fun t:ℕ×ℕ↦terms k z t.2 t.1)
    (fun t↦positive_terms k t.2 t.1 h)).mp J.prod_symm
  exact E ▸ (K.2.congr (fun i↦(col_sum k i h p).tsum_eq)).hasSum

#print axioms full_tower
end AdS5CFT4.SUSY.MixedRow
