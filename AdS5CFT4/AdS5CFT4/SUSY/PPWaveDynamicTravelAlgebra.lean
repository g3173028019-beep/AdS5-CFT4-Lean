import AdS5CFT4.SUSY.PPWaveDynamicOscillatorAlgebra
import AdS5CFT4.SUSY.PPWaveDynamicTravelAmplitude
/-! For disjoint physical traveling oscillator sets, the
actual charge on a nonzero-mode pair has coefficients A,B
from the checked source formula. The diagonal real Q1²
is H+P (choice of orientation of traveling label); level
matching removes P exactly. The complete off-diagonal
spin/rotation algebra does not follow from this identity. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
set_option backward.isDefEq.respectTransparency false
lemma anti_sym{N:ℕ}(A B:Op N):anti A B=anti B A:=by unfold anti;abel
lemma sel_SS_cross{N:ℕ}(s t:Finset (Color N)):anti (Ssel s) (Ssel t)=0:=by
 unfold Ssel
 simp_rw [anti_sumL,anti_sumR,ss_anti,Finset.sum_const_zero]
lemma sel_TT_cross{N:ℕ}(s t:Finset (Color N)):anti (Tsel s) (Tsel t)=0:=by
 unfold Tsel
 simp_rw [anti_sumL,anti_sumR,tt_anti,Finset.sum_const_zero]
lemma sel_ST_disjoint{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t):
 anti (Ssel s) (Tsel t)=0:=by
 unfold Ssel Tsel
 simp_rw [anti_sumL,anti_sumR,st_anti]
 apply Finset.sum_eq_zero
 intro i hi
 apply Finset.sum_eq_zero
 intro j hj
 have E:i≠j:=by intro E;subst j;exact Finset.disjoint_left.mp h hi hj
 rw [if_neg E]
lemma sel_TS_disjoint{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t):
 anti (Tsel s) (Ssel t)=0:=by
 rw [anti_sym,sel_ST_disjoint t s h.symm]
lemma anti_addL{N:ℕ}(A B C:Op N):anti (A+B) C=anti A C+anti B C:=by
 apply LinearMap.ext;intro v
 simp only [anti,LinearMap.add_apply,Module.End.mul_apply,map_add];abel
lemma anti_addR{N:ℕ}(A B C:Op N):anti A (B+C)=anti A B+anti A C:=by
 rw [anti_sym,anti_addL,anti_sym B A,anti_sym C A]
lemma anti_scale{N:ℕ}(r t:ℂ)(A B:Op N):
 anti (r • A) (t • B)=(r*t) • anti A B:=by
 apply LinearMap.ext;intro v
 simp only [anti,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_smul,
   smul_smul,smul_add,mul_comm]
def plusCharge{N:ℕ}(s:Finset (Color N))(t:ℝ):Op N:=
 (t:ℂ) • (Ssel s+Tsel s)
theorem plus_square{N:ℕ}(s:Finset (Color N))(t:ℝ):
 plusCharge s t*plusCharge s t=wsH s t:=by
 unfold plusCharge wsH
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
 congr 1
 apply LinearMap.ext;intro v
 have S:=LinearMap.congr_fun (sSel_sq s) v
 have T:=LinearMap.congr_fun (tSel_sq s) v
 have R:=LinearMap.congr_fun (selST s) v
 change Ssel s (Ssel s v)=0 at S
 change Tsel s (Tsel s v)=0 at T
 change Ssel s (Tsel s v)+Tsel s (Ssel s v)=occSel s v at R
 change (Ssel s+Tsel s) ((Ssel s+Tsel s) v)=occSel s v
 simp only [LinearMap.add_apply,map_add,S,T,zero_add,add_zero]
 simpa [add_comm] using R
lemma travel_cross{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t)(a b:ℝ):
 anti (plusCharge s a) (realCharge t b)=0:=by
 unfold plusCharge realCharge
 rw [anti_scale,anti_addL,anti_subR,anti_subR,sel_SS_cross,
    sel_ST_disjoint s t h,sel_TS_disjoint s t h,sel_TT_cross]
 apply LinearMap.ext;intro v
 simp
def travelQ{N:ℕ}(s t:Finset (Color N))(m k:ℝ):Op N:=
 plusCharge s (leftAmp m k)+realCharge t (rightAmp m k)
def travelH{N:ℕ}(s t:Finset (Color N))(m k:ℝ):Op N:=
 (wFreq m k:ℂ) • (occSel s+occSel t)
def travelP{N:ℕ}(s t:Finset (Color N))(k:ℝ):Op N:=(k:ℂ) • (occSel s-occSel t)
theorem travel_actual_square{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t){m:ℝ}(hm:0<m)(k:ℝ):
 travelQ s t m k*travelQ s t m k=travelH s t m k+travelP s t k:=by
 let A:=plusCharge s (leftAmp m k)
 let B:=realCharge t (rightAmp m k)
 have E:(A+B)*(A+B)=A*A+B*B:=by
   apply LinearMap.ext;intro v
   have T:=LinearMap.congr_fun (travel_cross s t h (leftAmp m k) (rightAmp m k)) v
   change A (B v)+B (A v)=0 at T
   change (A+B) ((A+B) v)=A (A v)+B (B v)
   simp only [LinearMap.add_apply,map_add]
   rw [show A (A v)+B (A v)+(A (B v)+B (B v))=
       A (A v)+B (B v)+(A (B v)+B (A v)) by abel,T,add_zero]
 change (A+B)*(A+B)=_
 rw [E]
 change plusCharge s _*plusCharge s _+realCharge t _*realCharge t _=_
 rw [plus_square,charge_square]
 unfold wsH travelH travelP
 have L:((leftAmp m k:ℝ):ℂ)^2=((wFreq m k+k:ℝ):ℂ):=by exact_mod_cast leftAmp_sq hm k
 have R:((rightAmp m k:ℝ):ℂ)^2=((wFreq m k-k:ℝ):ℂ):=by exact_mod_cast rightAmp_sq hm k
 rw [L,R]
 push_cast
 module
theorem physical_level_match{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t){m:ℝ}(hm:0<m)(k:ℝ)
 (v:Mix N)(hv:travelP s t k v=0):
 travelQ s t m k (travelQ s t m k v)=travelH s t m k v:=by
 have E:=LinearMap.congr_fun (travel_actual_square s t h hm k) v
 change _=_ at E
 simp only [Module.End.mul_apply,LinearMap.add_apply,hv,add_zero] at E
 exact E
#print axioms plus_square
#print axioms travel_cross
#print axioms travel_actual_square
#print axioms physical_level_match
end AdS5CFT4.SUSY.PPWaveDynamical
