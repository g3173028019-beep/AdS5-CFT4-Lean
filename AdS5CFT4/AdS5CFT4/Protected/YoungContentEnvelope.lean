import AdS5CFT4.Protected.YoungContentRemoval
/-! Exact finite-rank hook-content envelopes for *every* Young
shape at fixed total charge J≤N, via actual corner removal.
No limit, character orthogonality, or planar Wick assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea

def lower(N J:ℕ):ℝ:=∏j∈range J,((N:ℝ)-j)
def upper(N J:ℕ):ℝ:=∏j∈range J,((N:ℝ)+j)
lemma lower_nonneg{N J:ℕ}(h:J≤N):0≤lower N J:=by
 unfold lower
 exact prod_nonneg (fun i hi=>sub_nonneg.mpr (by exact_mod_cast Nat.le_trans (Nat.le_of_lt (mem_range.mp hi)) h))
lemma upper_nonneg(N J:ℕ):0≤upper N J:=by
 unfold upper;exact prod_nonneg (fun _ _=>by positivity)

lemma vacuum_weight{N:ℕ}(m:GNO N)(h:boxes m=0):realWeight m=1:=by
 have E(i:Fin N):m.val i=0:=by
  have A:m.val i≤boxes m:=single_le_sum (fun j _=>Nat.zero_le (m.val j)) (mem_univ i)
  omega
 unfold realWeight
 simp [E,show ∀i:Fin N,((i.val.factorial:ℕ):ℝ)≠0 from fun i=>by exact_mod_cast Nat.factorial_ne_zero _]

theorem all_weight_bounds{N J:ℕ}(h:J≤N)(m:GNO N)(H:boxes m=J):
 lower N J≤realWeight m ∧ realWeight m≤upper N J:=by
 induction J generalizing m with
 | zero=>rw [vacuum_weight m H];simp [lower,upper]
 | succ J ih=>
   obtain ⟨i,hi,z⟩:=first_positive m (by omega)
   have D:boxes (remove m i z)=J:=by have e:=actual_charge_remove m i z hi;omega
   obtain ⟨A,B⟩:=ih (by omega) (remove m i z) D
   obtain ⟨C,E⟩:=corner_factor_bounds m i hi
   have X: (N:ℝ)-(J:ℝ)≤(i.val+m.val i:ℕ):=by
      have T:(N:ℝ)+1≤((boxes m:ℕ):ℝ)+((i.val+m.val i:ℕ):ℝ):=by exact_mod_cast C
      rw [H,Nat.cast_succ] at T
      linarith
   have Y: ((i.val+m.val i:ℕ):ℝ)≤(N:ℝ)+J:=by
      have T:i.val+m.val i≤N+J:=by omega
      exact_mod_cast T
   rw [lower,prod_range_succ,upper,prod_range_succ,actual_corner_factor m i z hi]
   constructor
   · rw [←lower,mul_comm (lower N J)]
     exact mul_le_mul X A (lower_nonneg (by omega)) (by positivity)
   · rw [←upper,mul_comm (upper N J)]
     exact mul_le_mul Y B (positive_weight _).le (by positivity)

def normalizedLower(N J:ℕ):ℝ:=∏j∈range J,(1-(j:ℝ)/N)
def normalizedUpper(N J:ℕ):ℝ:=∏j∈range J,(1+(j:ℝ)/N)

lemma normalized_lower{N:ℕ}(hN:0<N)(J:ℕ):lower N J/(N:ℝ)^J=normalizedLower N J:=by
 unfold lower normalizedLower
 rw [show (N:ℝ)^J=∏ j∈range J,(N:ℝ) by simp,←Finset.prod_div_distrib]
 apply prod_congr rfl;intro j _
 field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
lemma normalized_upper{N:ℕ}(hN:0<N)(J:ℕ):upper N J/(N:ℝ)^J=normalizedUpper N J:=by
 unfold upper normalizedUpper
 rw [show (N:ℝ)^J=∏ j∈range J,(N:ℝ) by simp,←Finset.prod_div_distrib]
 apply prod_congr rfl;intro j _
 field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']

theorem normalized_weights{N J:ℕ}(hN:0<N)(h:J≤N)(m:GNO N)(H:boxes m=J):
 normalizedLower N J≤realWeight m/(N:ℝ)^J ∧ realWeight m/(N:ℝ)^J≤normalizedUpper N J:=by
 obtain ⟨A,B⟩:=all_weight_bounds h m H
 have P:0<(N:ℝ)^J:=by positivity
 rw [←normalized_lower hN,←normalized_upper hN]
 exact ⟨div_le_div_of_nonneg_right A P.le,div_le_div_of_nonneg_right B P.le⟩

#print axioms all_weight_bounds
#print axioms normalized_weights
end AdS5CFT4.Protected.YoungUniform
