import AdS5CFT4.Perturbative.IIBCutShellMeasure
import AdS5CFT4.Perturbative.IIBCutAngularPoles

/-! Physical tree input for the maximal-supergravity discontinuity
(arXiv:1906.01652 App C.2, C.3, C.8):
the stripped four-particle tree factor is 1/(stu) and the summed
R⁴ tensor factors give s⁴. Their state sum is an external physical
input. Here derive the actual Lorentz invariants from the massless
COM momenta, not a hypothetical angular kernel. We use s=Q²
and dimensionless units α'/4=1, retaining no (2π)^-10 etc.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Metric Real Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal RealInnerProductSpace

def beamOpp (Q:ℝ)(u:Sphere8):P10 := (Q/2,(-Q/2) • u.val)
def mandS (Q:ℝ):ℝ:=massSq (total Q)
def mandT (Q:ℝ)(u:Sphere8)(p:P10):ℝ:=massSq (momentum Q u-p)
def mandU (Q:ℝ)(u:Sphere8)(p:P10):ℝ:=massSq (beamOpp Q u-p)

theorem beam_total (Q:ℝ)(u:Sphere8):momentum Q u+beamOpp Q u=total Q:=by
  unfold momentum beamOpp total
  apply Prod.ext
  · simp <;>ring
  · change (Q/2) • u.val+(-Q/2) • u.val=0
    rw [←add_smul,show Q/2+-Q/2=0 by ring,zero_smul]

theorem mandS_exact (Q:ℝ):mandS Q=Q^2:=by simp [mandS,massSq,total]

theorem mandT_exact {Q:ℝ}(hq:0<Q)(u ω:Sphere8):
    mandT Q u (momentum Q ω)=-(Q^2/2)*(1-inner ℝ u.val ω.val):=by
  unfold mandT massSq momentum
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_sub]
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<Q/2),mul_pow,norm_sub_pow_two_real,
    mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp ω.property]
  ring

theorem mandU_exact {Q:ℝ}(hq:0<Q)(u ω:Sphere8):
    mandU Q u (momentum Q ω)=-(Q^2/2)*(1+inner ℝ u.val ω.val):=by
  unfold mandU massSq beamOpp momentum
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_sub]
  rw [show (-Q/2) • u.val-(Q/2) • ω.val= -((Q/2) • (u.val+ω.val)) by
    rw [smul_add,neg_div,neg_smul];abel,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<Q/2),mul_pow,norm_add_pow_two_real,
    mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp ω.property]
  ring

theorem mandSum {Q:ℝ}(hq:0<Q)(u ω:Sphere8):mandS Q+mandT Q u (momentum Q ω)+mandU Q u (momentum Q ω)=0:=by
  rw [mandS_exact,mandT_exact hq,mandU_exact hq]
  ring

def tree (Q:ℝ)(u:Sphere8)(p:P10):ℝ:=1/(mandS Q*mandT Q u p*mandU Q u p)
theorem tree_meas (Q:ℝ)(u:Sphere8):Measurable (tree Q u):=by
  have M:Continuous (massSq:P10→ℝ):=by unfold massSq;fun_prop
  unfold tree mandT mandU
  exact measurable_const.div ((measurable_const.mul (M.comp (continuous_const.sub continuous_id)).measurable).mul
    (M.comp (continuous_const.sub continuous_id)).measurable)

theorem tree_on_shell {Q:ℝ}(hq:0<Q)(u ω:Sphere8):
    tree Q u (momentum Q ω)=(4/Q^6)*(1-(inner ℝ u.val ω.val)^2)⁻¹:=by
  rw [tree,mandS_exact,mandT_exact hq,mandU_exact hq]
  rw [show Q^2*(-(Q^2/2)*(1-inner ℝ u.val ω.val))*(-(Q^2/2)*(1+inner ℝ u.val ω.val))=
    (Q^6/4)*(1-(inner ℝ u.val ω.val)^2) by ring]
  rw [one_div,mul_inv_rev]
  simp [div_eq_mul_inv,mul_inv_rev]
  <;>ring

#print axioms beam_total
#print axioms mandT_exact
#print axioms mandU_exact
#print axioms tree_on_shell
end AdS5CFT4.Perturbative.IIBCut
