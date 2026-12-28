import AdS5CFT4.Protected.SPOBMNExactPacket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! A uniform all-hook bound, including the double scaling region
J~sqrt(N). The exact product is compared to its log-linear
approximation with a finite Taylor remainder of order J³/N². -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Finset Real
open scoped Classical

def error(N J:ℕ):ℝ:=2*(J:ℝ)*((J:ℝ)/N)^2
def meanExponent(N J r:ℕ):ℝ:=(J:ℝ)*((J:ℝ)-1-2*r)/(2*N)
def expMean(N J:ℕ):ℝ:=(∑r∈range J,exp (meanExponent N J r))/J

lemma abs_log_one_error(x:ℝ)(h:|x|≤1/2):|log (1+x)-x|≤2*|x|^2:=by
 have H:=abs_log_sub_add_sum_range_le (x:= -x) (by rw [abs_neg];linarith) 1
 simp only [sum_range_one,Nat.zero_add,pow_one,Nat.cast_one,div_one,abs_neg,sub_neg_eq_add] at H
 norm_num at H
 have E:(-x+log (1+x))=log (1+x)-x:=by ring
 rw [E] at H
 apply H.trans
 apply (div_le_iff₀ (show 0<1-|x| by linarith)).mpr
 rw [←sq_abs x]
 nlinarith [sq_nonneg |x|,mul_nonneg (show 0≤1/2-|x| by linarith) (sq_nonneg |x|)]

lemma offset_bound{N J r k:ℕ}(hN:0<N)(hr:r<J)(hk:k<J):
 |offset N J r k|≤(J:ℝ)/N:=by
 have Npos:0<(N:ℝ):=by exact_mod_cast hN
 have hr':(r:ℝ)<J:=by exact_mod_cast hr
 have hk':(k:ℝ)<J:=by exact_mod_cast hk
 have R:(r:ℝ)+1≤J:=by exact_mod_cast (show r+1≤J by omega)
 have K:(k:ℝ)+1≤J:=by exact_mod_cast (show k+1≤J by omega)
 unfold offset
 rw [abs_div,abs_of_nonneg Npos.le,div_le_div_iff_of_pos_right Npos,abs_le]
 constructor <;> linarith [show 0≤(r:ℝ) by positivity,show 0≤(k:ℝ) by positivity]

lemma sum_offset{N J:ℕ}(hN:0<N)(r:ℕ):
 ∑k∈range J,offset N J r k= -meanExponent N J r:=by
 have NJ:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have S:((∑k∈range J,k:ℕ):ℝ)*2=(J:ℝ)*((J:ℝ)-1):=by
  by_cases H:J=0
  · simp [H]
  · have F:=congrArg (fun n:ℕ=>(n:ℝ)) (Finset.sum_range_id_mul_two J)
    push_cast [Nat.cast_sub (show 1≤J by omega)] at F
    push_cast
    exact F
 have E(k:ℕ):offset N J r k=((r:ℝ)+1-J)/N+(k:ℝ)/N:=by unfold offset;ring
 simp_rw [E,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.sum_div]
 have S':∑k∈range J,(k:ℝ)=(J:ℝ)*((J:ℝ)-1)/2:=by
  push_cast at S
  linarith
 rw [S']
 unfold meanExponent
 ring

theorem uniform_packet_log{N J r:ℕ}(hN:0<N)(hJ:0<J)(hsmall:2*J≤N)(hr:r<J):
 |log (packet N J r)+meanExponent N J r|≤error N J:=by
 have Npos:0<(N:ℝ):=by exact_mod_cast hN
 have Jpos:0<(J:ℝ):=by exact_mod_cast hJ
 have Hs:(J:ℝ)/N≤1/2:=by
   apply (div_le_iff₀ Npos).mpr
   have E:(2:ℝ)*(J:ℝ)≤N:=by exact_mod_cast hsmall
   linarith
 have H(k:ℕ)(hk:k∈range J):|offset N J r k|≤1/2:=(offset_bound hN hr (mem_range.mp hk)).trans Hs
 have P(k:ℕ)(hk:k∈range J):0<1+offset N J r k:=by
   have B:=abs_le.mp (H k hk)
   linarith
 have E:meanExponent N J r= -(∑k∈range J,offset N J r k):=by linarith [sum_offset (J:=J) hN r]
 unfold packet
 rw [Real.log_prod (fun k hk=>(P k hk).ne'),E,←sub_eq_add_neg,←Finset.sum_sub_distrib]
 calc |∑k∈range J,(log (1+offset N J r k)-offset N J r k)|
     ≤∑k∈range J,|log (1+offset N J r k)-offset N J r k|:=Finset.abs_sum_le_sum_abs _ _
   _≤∑k∈range J,2*((J:ℝ)/N)^2:=by
       apply sum_le_sum
       intro k hk
       apply (abs_log_one_error _ (H k hk)).trans
       have L:=offset_bound hN hr (mem_range.mp hk)
       nlinarith [sq_nonneg (|(offset N J r k)|-(J:ℝ)/N),mul_nonneg (sub_nonneg.mpr L)
         (add_nonneg (abs_nonneg (offset N J r k)) (div_nonneg Jpos.le Npos.le))]
   _=error N J:=by simp [error];ring

#print axioms abs_log_one_error
#print axioms uniform_packet_log
end AdS5CFT4.Protected.SPOExact.BMN
