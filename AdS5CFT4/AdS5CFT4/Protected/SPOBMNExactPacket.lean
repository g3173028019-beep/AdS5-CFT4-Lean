import AdS5CFT4.Protected.SPOExactHookClosed
/-! BMN growing-charge regime uses the real normalized measured
inverse norm, not a truncation of the fixed-charge genus expansion.
Each actual hook contributes a product of J adjacent factorial
factors and the normalized norm is the reciprocal of their mean. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Finset
open AdS5CFT4.Protected.SingleParticle
open scoped Classical

def offset(N J r k:ℕ):ℝ:=((r:ℝ)+k+1-J)/N
def packet(N J r:ℕ):ℝ:=∏k∈range J,(1+offset N J r k)
def inverseMean(N J:ℕ):ℝ:=(∑r∈range J,(packet N J r)⁻¹)/J
def relativeNorm(N J:ℕ):ℝ:=(Gaussian.inner (projectedSingle N J) (projectedSingle N J)).re/
 ((J:ℝ)*(N:ℝ)^J)

lemma rising_product(a j:ℕ):
 (∏k∈range j,((a:ℝ)+k+1))=((a+j).factorial:ℝ)/a.factorial:=by
 have H:(a.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero a
 induction j with
 | zero=>simp [H]
 | succ j ih=>
   rw [prod_range_succ,ih,show a+(j+1)=a+j+1 by omega,Nat.factorial_succ]
   push_cast
   field_simp

lemma actual_packet{N J:ℕ}(hN:J≤N)(hJ:0<J)(r:ℕ):
 packet N J r=(((N-J+r+J).factorial:ℝ)/(N-J+r).factorial)/(N:ℝ)^J:=by
 have H:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 unfold packet
 have E(k:ℕ):1+offset N J r k=(((N-J+r:ℕ):ℝ)+k+1) / N :=by
  unfold offset
  rw [Nat.cast_add,Nat.cast_sub hN]
  field_simp
  ring
 simp_rw [E,Finset.prod_div_distrib,Finset.prod_const,card_range,rising_product]

lemma packet_pos{N J:ℕ}(hN:J≤N)(hJ:0<J)(r:ℕ):0<packet N J r:=by
 rw [actual_packet hN hJ]
 have H:0<N:=lt_of_lt_of_le hJ hN
 positivity

lemma inverseMean_pos{N J:ℕ}(hN:J≤N)(hJ:0<J):0 < inverseMean N J:=by
 unfold inverseMean
 apply div_pos _ (by exact_mod_cast hJ)
 apply Finset.sum_pos (fun i _=>inv_pos.mpr (packet_pos hN hJ i))
 exact ⟨0,mem_range.mpr hJ⟩

theorem actual_relativeNorm{N J:ℕ}(hN:J≤N)(hJ:0<J):
 relativeNorm N J=(inverseMean N J)⁻¹:=by
 let H:ℝ:=∑r∈range J,((N-J+r).factorial:ℝ)/(N-J+r+J).factorial
 have Hpos:0<H:=Finset.sum_pos (fun r _=>by positivity) ⟨0,mem_range.mpr hJ⟩
 have Hcomplex:holeInverseNorm N J=(H:ℂ):=by
  rw [hole_inverse_range hN]
  simp [H]
 have Npos:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have Jpos:0<(J:ℝ):=by exact_mod_cast hJ
 have E:inverseMean N J=(N:ℝ)^J*H/J:=by
  unfold inverseMean H
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [actual_packet hN hJ,inv_div,div_div_eq_mul_div]
  ring
 unfold relativeNorm
 rw [monic_exact_hook_norm hN hJ,Hcomplex,E]
 rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]
 field_simp

#print axioms actual_packet
#print axioms actual_relativeNorm
end AdS5CFT4.Protected.SPOExact.BMN
