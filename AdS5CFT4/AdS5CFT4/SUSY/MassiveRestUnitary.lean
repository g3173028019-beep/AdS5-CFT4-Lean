import AdS5CFT4.SUSY.MassiveRestRealGram
import Mathlib.Analysis.InnerProductSpace.Basic
/-! Positive pre-Hilbert representation of the actual rest-frame
central algebra, without a global quantum Hilbert construction.
The only representation input is the physical Q† pairing and
the preceding canonical rest brackets. Null modes vanish as
operators on the common domain, not just on a selected vacuum. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Complex
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
abbrev EOp(V:Type*) [AddCommGroup V] [Module ℂ V]:=Module.End ℂ V
def adjointInput{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z):Prop:=
 ∀i v w,inner ℂ v (D.qb i w)=inner ℂ (D.q i v) w
lemma reverse_input{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (i:Charge)(v w:V):inner ℂ v (D.q i w)=inner ℂ (D.qb i v) w:=by
 have H:=congrArg (starRingEnd ℂ) (h i w v)
 simpa only [inner_conj_symm] using H.symm
theorem mode_adj{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(v w:V):inner ℂ v (Aplus D r w)=inner ℂ (Aminus D r v) w:=by
 unfold Aminus Aplus lowering raising
 simp only [LinearMap.smul_apply,LinearMap.add_apply,inner_smul_right,inner_smul_left,
   inner_add_right,inner_add_left,map_div,map_one,map_ofNat,map_mul,
   show ∀p:Pair,(starRingEnd ℂ) (pairSign p)=pairSign p from pairSign_conj,
   show ∀s:Bool,(starRingEnd ℂ) (modeSign s)=modeSign s from modeSign_conj]
 rw [h,reverse_input D h]
 have H:(starRingEnd ℂ) (1/2:ℂ)=1/2:=by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.conj_ofReal (1/2:ℝ)
 rw [H]
theorem mode_rev{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(v w:V):inner ℂ v (Aminus D r w)=inner ℂ (Aplus D r v) w:=by
 have H:=congrArg (starRingEnd ℂ) (mode_adj D h r w v)
 simpa only [inner_conj_symm] using H.symm
theorem hermitianX{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(v w:V):inner ℂ v (realX D r w)=inner ℂ (realX D r v) w:=by
 unfold realX
 rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_right,inner_add_left,
   mode_adj D h,mode_rev D h,add_comm]
theorem hermitianY{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(v w:V):inner ℂ v (realY D r w)=inner ℂ (realY D r v) w:=by
 unfold realY
 rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.sub_apply,
   inner_smul_right,inner_smul_left,inner_sub_right,inner_sub_left,mode_adj D h,mode_rev D h]
 simp [Complex.conj_I]
 ring
theorem mode_norm{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(v:V):
 gap M z r*‖v‖^2=‖Aminus D r v‖^2+‖Aplus D r v‖^2:=by
 have H:=congrArg (fun O:EOp V=>inner ℂ v (O v)) (car_minus_plus D r r)
 simp only [anti,if_true,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
   Module.End.one_apply,inner_add_right,inner_smul_right] at H
 rw [mode_rev D h r v (Aplus D r v),mode_adj D h r v (Aminus D r v),
   inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,add_comm] at H
 have E:=congrArg Complex.re H.symm
 simpa [pow_two,Complex.mul_re,Complex.add_re] using E
theorem gap_nonneg{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode){v:V}(hv:v≠0):0≤gap M z r:=by
 have H:=mode_norm D h r v
 exact nonneg_of_mul_nonneg_left (H.trans_ge (by positivity)) (sq_pos_of_pos (norm_pos_iff.mpr hv))
theorem mass_bound{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 {v:V}(hv:v≠0)(i:Two):z i≤M:=by
 have E:=gap_nonneg D h ((i,0),false) hv
 simpa [gap,sub_nonneg] using E
theorem null_mode{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode)(hr:gap M z r=0):Aminus D r=0∧Aplus D r=0:=by
 constructor
 · ext v
   have H:=mode_norm D h r v
   rw [hr,zero_mul] at H
   exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Aplus D r v‖])
 · ext v
   have H:=mode_norm D h r v
   rw [hr,zero_mul] at H
   exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Aminus D r v‖])
theorem kernel_mode_iff{M:ℝ}{z:Two→ℝ}(D:RestData (A:=EOp V) M z)(h:adjointInput D)
 (r:Mode){v:V}(hv:v≠0):gap M z r=0↔Aminus D r v=0∧Aplus D r v=0:=by
 constructor
 · intro H;obtain ⟨A,B⟩:=null_mode D h r H;rw [A,B];simp
 · rintro ⟨A,B⟩
   have E:=mode_norm D h r v
   rw [A,B,norm_zero] at E
   simp only [zero_pow (by decide:(2:ℕ)≠0),add_zero] at E
   exact (mul_eq_zero.mp E).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
#print axioms mode_adj
#print axioms hermitianX
#print axioms hermitianY
#print axioms mode_norm
#print axioms mass_bound
#print axioms null_mode
#print axioms kernel_mode_iff
end AdS5CFT4.SUSY.MassiveRest
