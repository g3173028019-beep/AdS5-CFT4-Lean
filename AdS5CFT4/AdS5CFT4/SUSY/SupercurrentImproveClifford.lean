import AdS5CFT4.SUSY.ConformalSYMMixedGeometry
/-! Genuine four-dimensional gamma trace of the dimensionally
reduced ten-dimensional canonical supercurrent. Only four
gamma slots are summed in the trace. The other six are
the scalar Clifford labels. The exact 0/2/4 coefficients
produce the conformal improvement in the interacting theory. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge

def extFlag(i:I10):ℂ:=Sum.elim (fun _:Space=>1) (fun _:ScalarLabel=>0) (labelEquiv i)
def twoGamma(i j:I10):M32:=(1/2:ℂ) • (g10 i*g10 j-g10 j*g10 i)
lemma mixed_cliff(μ:Space)(i:I10):
 lowerGamma (extIndex μ)*g10 i+g10 i*lowerGamma (extIndex μ)=
 (if extIndex μ=i then (2:ℂ) • (1:M32) else 0):=by
 rw [lowerGamma,smul_mul_assoc,mul_smul_comm,←smul_add,metric_cliff,smul_smul]
 by_cases h:extIndex μ=i
 · rw [←h,metric]
   simp only [ite_true]
   rw [show sig10 (extIndex μ)*(2*sig10 (extIndex μ))=2 by
     calc _=2*(sig10 (extIndex μ)*sig10 (extIndex μ)):=by ring
          _=_:=by rw [sig_sq,mul_one]]
 · simp [metric,h]

lemma lower_upper(μ:Space):lowerGamma (extIndex μ)*g10 (extIndex μ)=1:=by
 unfold lowerGamma
 rw [smul_mul_assoc,g10_sq,smul_smul,sig_sq,one_smul]

lemma trace_step(μ:Space)(i j:I10):
 lowerGamma (extIndex μ)*g10 i*g10 j*g10 (extIndex μ)=
 g10 i*g10 j-(if extIndex μ=j then (2:ℂ) • (g10 i*g10 j) else 0)+
 (if extIndex μ=i then (2:ℂ) • (g10 j*g10 i) else 0):=by
 have A:=eq_sub_of_add_eq (mixed_cliff μ i)
 have B:=eq_sub_of_add_eq (mixed_cliff μ j)
 let X: M32:=if extIndex μ=i then (2:ℂ) • (1:M32) else 0
 let Y: M32:=if extIndex μ=j then (2:ℂ) • (1:M32) else 0
 change lowerGamma (extIndex μ)*g10 i=X-g10 i*lowerGamma (extIndex μ) at A
 change lowerGamma (extIndex μ)*g10 j=Y-g10 j*lowerGamma (extIndex μ) at B
 calc
  _=(X-g10 i*lowerGamma (extIndex μ))*g10 j*g10 (extIndex μ):=by rw [A]
  _=X*g10 j*g10 (extIndex μ)-g10 i*(lowerGamma (extIndex μ)*g10 j)*g10 (extIndex μ):=by noncomm_ring
  _=X*g10 j*g10 (extIndex μ)-g10 i*Y*g10 (extIndex μ)+g10 i*g10 j*(lowerGamma (extIndex μ)*g10 (extIndex μ)):=by rw [B];noncomm_ring
  _=_:=by
    have XR:X*g10 j*g10 (extIndex μ)=
      (if extIndex μ=i then (2:ℂ) • (g10 j*g10 i) else 0):=by
     unfold X
     by_cases h:extIndex μ=i
     · rw [if_pos h,if_pos h,h,smul_mul_assoc,one_mul,smul_mul_assoc]
     · simp [h]
    have YR:g10 i*Y*g10 (extIndex μ)=
      (if extIndex μ=j then (2:ℂ) • (g10 i*g10 j) else 0):=by
     unfold Y
     by_cases h:extIndex μ=j
     · rw [if_pos h,if_pos h,h,mul_smul_comm,mul_one,smul_mul_assoc]
     · simp [h]
    rw [lower_upper,mul_one,XR,YR]
    abel

lemma ext_delta_sum(i:I10)(A:M32):
 (∑μ:Space,if extIndex μ=i then A else 0)=extFlag i • A:=by
 cases h:labelEquiv i with
 | inl ν =>
   have E:i=extIndex ν:=by apply labelEquiv.injective;simpa [extIndex] using h
   rw [E]
   unfold extFlag
   simp [extIndex]
 | inr a =>
   have E:i=intIndex a:=by apply labelEquiv.injective;simpa [intIndex] using h
   rw [E]
   simp [extFlag,intIndex,ext_ne_int]

theorem actual_gamma_trace_pair(i j:I10):
 (∑μ:Space,lowerGamma (extIndex μ)*g10 i*g10 j*g10 (extIndex μ))=
 (4:ℂ) • (g10 i*g10 j)-(2*extFlag j) • (g10 i*g10 j)+(2*extFlag i) • (g10 j*g10 i):=by
 simp only [trace_step,Finset.sum_add_distrib,Finset.sum_sub_distrib,ext_delta_sum]
 -- nsmul is the same as the complex scalar weight four.
 rw [show ∑μ:Space,g10 i*g10 j=(4:ℂ) • (g10 i*g10 j) by simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]]
 simp [smul_smul,mul_comm]

lemma extFlag_external(μ:Space):extFlag (extIndex μ)=1:=by simp [extFlag,extIndex]
lemma extFlag_internal(a:ScalarLabel):extFlag (intIndex a)=0:=by simp [extFlag,intIndex]
lemma ext_anti_int(μ:Space)(a:ScalarLabel):
 g10 (intIndex a)*g10 (extIndex μ)= -(g10 (extIndex μ)*g10 (intIndex a)):=by
 exact eq_neg_of_add_eq_zero_left (by
   rw [metric_cliff];simp [metric,ext_ne_int,Ne.symm (ext_ne_int μ a)])
lemma gamma_trace_mixed(μ:Space)(a:ScalarLabel):
 (∑ν:Space,lowerGamma (extIndex ν)*g10 (extIndex μ)*g10 (intIndex a)*g10 (extIndex ν))=
 (2:ℂ) • (g10 (extIndex μ)*g10 (intIndex a)):=by
 rw [actual_gamma_trace_pair,extFlag_external,extFlag_internal,ext_anti_int]
 module
lemma gamma_trace_internal(a b:ScalarLabel):
 (∑ν:Space,lowerGamma (extIndex ν)*g10 (intIndex a)*g10 (intIndex b)*g10 (extIndex ν))=
 (4:ℂ) • (g10 (intIndex a)*g10 (intIndex b)):=by
 rw [actual_gamma_trace_pair,extFlag_internal,extFlag_internal];module
lemma gamma_trace_external(μ ν:Space)(h:μ≠ν):
 (∑α:Space,lowerGamma (extIndex α)*g10 (extIndex μ)*g10 (extIndex ν)*g10 (extIndex α))=0:=by
 have ne:extIndex μ≠extIndex ν:=by simpa [extIndex] using h
 have A:g10 (extIndex ν)*g10 (extIndex μ)= -(g10 (extIndex μ)*g10 (extIndex ν)):=by
  exact eq_neg_of_add_eq_zero_left (by rw [metric_cliff];simp [metric,ne,Ne.symm ne])
 rw [actual_gamma_trace_pair,extFlag_external,extFlag_external,A];module

lemma ext_trace_one(ν:Space):
 (∑μ:Space,lowerGamma (extIndex μ)*g10 (extIndex ν)*g10 (extIndex μ))=
 (-2:ℂ) • g10 (extIndex ν):=by
 have H(μ:Space):lowerGamma (extIndex μ)*g10 (extIndex ν)*g10 (extIndex μ)=
   (if μ=ν then (2:ℂ) • g10 (extIndex ν) else 0)-g10 (extIndex ν):=by
  rw [eq_sub_of_add_eq (mixed_cliff μ (extIndex ν)),sub_mul,mul_assoc,lower_upper,mul_one]
  by_cases h:μ=ν
  · subst μ;simp [smul_mul_assoc]
  · have ne:extIndex μ≠extIndex ν:=by simpa [extIndex] using h
    simp [h,ne]
 simp_rw [H,Finset.sum_sub_distrib]
 simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
 module
theorem trace_twoGamma(ν:Space):
 (∑μ:Space,lowerGamma (extIndex μ)*twoGamma (extIndex μ) (extIndex ν))=
 (3:ℂ) • g10 (extIndex ν):=by
 unfold twoGamma
 simp only [mul_smul_comm,mul_sub,←mul_assoc,lower_upper,one_mul,←Finset.smul_sum,Finset.sum_sub_distrib]
 rw [ext_trace_one]
 have H:(∑μ:Space,g10 (extIndex ν))=(4:ℂ) • g10 (extIndex ν):=by
  simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
 rw [H];module

theorem actual_improvement_trace(a:ScalarLabel)(ν:Space):
 (∑μ:Space,lowerGamma (extIndex μ)*g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν))=
 (3:ℂ) • (g10 (extIndex ν)*g10 (intIndex a)):=by
 have H(μ:Space):lowerGamma (extIndex μ)*g10 (intIndex a)=
   -(g10 (intIndex a)*lowerGamma (extIndex μ)):=by
  have E:=mixed_cliff μ (intIndex a)
  rw [if_neg (ext_ne_int μ a)] at E
  exact eq_neg_of_add_eq_zero_left E
 simp_rw [H,neg_mul,mul_assoc,Finset.sum_neg_distrib,←Finset.mul_sum]
 rw [trace_twoGamma,mul_smul_comm,ext_anti_int,smul_neg,neg_neg]
#print axioms actual_gamma_trace_pair
#print axioms gamma_trace_mixed
#print axioms gamma_trace_internal
#print axioms gamma_trace_external
#print axioms actual_improvement_trace
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
