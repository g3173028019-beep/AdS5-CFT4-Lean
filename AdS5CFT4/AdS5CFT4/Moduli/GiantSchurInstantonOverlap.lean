import AdS5CFT4.Moduli.GiantSchurInstantonGram
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Real Set MeasureTheory Finset
namespace AdS5CFT4.Moduli.GiantSchurInstantonOverlap
noncomputable section
def h(u:ℝ):ℝ:=log (1+u)-log (1-u)
def Phi(u:ℝ):ℝ:=(1+u)*log (1+u)+(1-u)*log (1-u)
@[simp] lemma hzero:h 0=0:=by simp [h]
lemma hmono {j:ℝ}(hj:j<1):MonotoneOn h (Icc 0 j):=by
 intro a ha b hb hab
 have A:=log_le_log (by linarith [ha.1]:0<1+a) (show 1+a≤1+b by linarith)
 have B:=log_le_log (by linarith [hb.2]:0<1-b) (show 1-b≤1-a by linarith)
 unfold h;linarith
lemma Phi_jet{u:ℝ}(hu:0≤u)(hlt:u<1):HasDerivAt Phi (h u) u:=by
 have A:HasDerivAt (fun u:ℝ=>1+u) 1 u:=by simpa [add_comm] using (hasDerivAt_id u).const_add (1:ℝ)
 have B:HasDerivAt (fun u:ℝ=>1-u) (-1) u:=by simpa using (hasDerivAt_id u).const_sub 1
 have C:=A.log (by linarith:1+u≠0)
 have D:=B.log (by linarith:1-u≠0)
 unfold Phi h
 convert (A.mul C).add (B.mul D) using 1 <;> try simp <;> try ring
 field_simp [show 1+u≠0 by linarith,show 1-u≠0 by linarith] <;>ring
lemma actual_integral{j:ℝ}(hj:0≤j)(h1:j<1):(∫ u in 0..j,h u)=Phi j:=by
 have M:MonotoneOn h (uIcc 0 j):=by simpa [uIcc_of_le hj] using hmono h1
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>by
      rw [uIcc_of_le hj] at hu;exact Phi_jet hu.1 (hu.2.trans_lt h1)) M.intervalIntegrable]
 simp [Phi]

theorem actual_product_log{N J:ℕ}(hJ:0<J)(hJN:J<N):
 log (w N J 0/w N J (J-1))=∑ k ∈ range J,h ((k:ℝ)/N):=by
 have np:0<(N:ℝ):=by exact_mod_cast hJ.trans hJN
 have K(k:ℕ)(hk:k∈range J):(k:ℝ)<N:=by exact_mod_cast (mem_range.mp hk).trans hJN
 rw [column_product, show w N J 0=∏ k ∈ range J,((N:ℝ)+k) by simp [w],←prod_div_distrib,Real.log_prod (fun k hk=>(div_pos (by positivity) (sub_pos.mpr (K k hk))).ne')]
 apply sum_congr rfl;intro k hk
 have A:0<(N:ℝ)+k:=by positivity
 have B:0<(N:ℝ)-k:=sub_pos.mpr (K k hk)
 unfold h
 rw [show 1+(k:ℝ)/N=((N:ℝ)+k)/N by field_simp [np.ne'] <;> ring,
     show 1-(k:ℝ)/N=((N:ℝ)-k)/N by field_simp [np.ne'] <;> ring,
     Real.log_div A.ne' B.ne',Real.log_div A.ne' np.ne',Real.log_div B.ne' np.ne']
 ring
lemma shifted_sum (f:ℕ→ℝ)(J:ℕ):
 (∑ k ∈ range J,f (k+1))=(∑ k ∈ range J,f k)+f J-f 0:=by
 induction J with
 |zero=>simp
 |succ J ih=>rw [sum_range_succ,sum_range_succ,ih];ring

theorem actual_riemann{N J:ℕ}(hJ:0<J)(hJN:J<N):
 let j:ℝ:=(J:ℝ)/N
 let s:=∑ k ∈ range J,h ((k:ℝ)/N)
 (N:ℝ)*Phi j-h j≤s ∧ s≤(N:ℝ)*Phi j:=by
 dsimp only
 have np:0<(N:ℝ):=by exact_mod_cast hJ.trans hJN
 have jp:0≤(J:ℝ)/N:=by positivity
 have j1:(J:ℝ)/N<1:=(div_lt_iff₀ np).mpr (by simpa only [one_mul] using (show (J:ℝ)<N by exact_mod_cast hJN))
 let f:ℝ→ℝ:=fun x=>h (x/N)
 have M:MonotoneOn f (Icc 0 (0+(J:ℝ))):=by
   intro a ha b hb ab
   apply hmono j1
   · constructor
     · exact div_nonneg ha.1 np.le
     · apply div_le_div_of_nonneg_right (by simpa using ha.2) np.le
   · constructor
     · exact div_nonneg hb.1 np.le
     · apply div_le_div_of_nonneg_right (by simpa using hb.2) np.le
   · exact div_le_div_of_nonneg_right ab np.le
 have A:=M.sum_le_integral (a:=J)
 have B:=M.integral_le_sum (a:=J)
 simp only [zero_add,f, Nat.cast_add,Nat.cast_one] at A B
 have E:(∫ x:ℝ in 0..(J:ℝ),h (x/N))=(N:ℝ)*Phi ((J:ℝ)/N):=by
   rw [intervalIntegral.integral_comp_div _ np.ne',zero_div,smul_eq_mul,actual_integral jp j1]
 rw [E] at A B
 have R:=shifted_sum (fun k=>h ((k:ℝ)/N)) J
 simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_div,hzero,sub_zero] at R
 rw [R] at B
 exact ⟨by linarith,A⟩

/-- Exact finite-N logarithmic error bracket. Two D3 segment actions sum
to S; no direct sphere-to-dual trajectory or quantum mixing implied. -/
def S(N J:ℕ):ℝ:=(N:ℝ)/2*Phi ((J:ℝ)/N)
theorem actual_exponent_bracket{N J:ℕ}(hJ:0<J)(hJN:J<N):
 S N J-h ((J:ℝ)/N)/2≤ -log (overlap N J) ∧
 -log (overlap N J)≤S N J+log (J:ℝ)/2:=by
 have jp:0<(J:ℝ):=by exact_mod_cast hJ
 have rowp:=wpos hJN hJ
 have colp:=wpos hJN (show J-1<J by omega)
 have Wp:=Wpos hJ hJN
 have A:=log_le_log rowp (Wbound hJ hJN).1
 have B:=log_le_log Wp (Wbound hJ hJN).2
 rw [Real.log_mul jp.ne' rowp.ne'] at B
 have C:=actual_riemann hJ hJN
 dsimp only at C
 rw [←actual_product_log hJ hJN,Real.log_div rowp.ne' colp.ne'] at C
 unfold S overlap
 rw [Real.log_sqrt (by positivity),Real.log_div colp.ne' Wp.ne']
 constructor <;>linarith [C.1,C.2]

/-- Both original D3 fixed-charge radial Euclidean action formulae have
been calibrated independently, use those literal classical inputs. -/
theorem physical_bridge{N J:ℕ}(hJ:0<J)(hJN:J<N)(Ss Sd:ℝ)
 (Hs:Ss=(N:ℝ)/2*((J:ℝ)/N+(1-(J:ℝ)/N)*log (1-(J:ℝ)/N)))
 (Hd:Sd=(N:ℝ)/2*((1+(J:ℝ)/N)*log (1+(J:ℝ)/N)-(J:ℝ)/N)):
 Ss+Sd-h ((J:ℝ)/N)/2≤ -log (overlap N J) ∧
 -log (overlap N J)≤Ss+Sd+log (J:ℝ)/2:=by
 have E:Ss+Sd=S N J:=by rw [Hs,Hd];unfold S Phi;ring
 rw [E];exact actual_exponent_bracket hJ hJN
#print axioms actual_product_log
#print axioms actual_riemann
#print axioms actual_exponent_bracket
#print axioms physical_bridge
end
end AdS5CFT4.Moduli.GiantSchurInstantonOverlap
