import AdS5CFT4.Gauge.VectorShearOperators
import AdS5CFT4.Gauge.BulkSoundMaster
import Mathlib.Analysis.Normed.Operator.Mul

/-! # Two-endpoint regular inverse for the D3 sound-channel divergence

For h continuous define M=∫t²h. Subtract 3M times the same weight. The
primitive from 0 then also vanishes at 1. Its division by u³(1−u²) is
actually bounded on the *whole closed interval*: two ordinary radial
averages suffice, with no singular quotient. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Real Complex Set Filter MeasureTheory
open ShearVolterra (Seg clip clipC)
open VectorShear (right left)
open scoped Topology Interval
abbrev S := C(Seg,ℂ)
abbrev CS := C(Seg×Seg,ℂ)
abbrev EndS := S→L[ℂ] S

def xM : S := ⟨fun x=>(x:ℝ),Complex.continuous_ofReal.comp continuous_subtypeVal⟩
def Lpath : C(Seg×Seg,Seg) := ⟨fun p=>left p.1 p.2,by apply Continuous.subtype_mk;fun_prop⟩
def Rpath : C(Seg×Seg,Seg) := ⟨fun p=>right p.1 p.2,by apply Continuous.subtype_mk;fun_prop⟩
def tM : CS := xM.comp ⟨Prod.snd,continuous_snd⟩

def avgC (K : CS) : S where
  toFun x:=∫ t in (0:ℝ)..1,K (x,clip t)
  continuous_toFun:=by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖K‖)
      (fun x=>(K.continuous.comp (continuous_const.prodMk clipC)).aestronglyMeasurable)
      (fun x=>.of_forall fun t _=>K.norm_coe_le_norm _) intervalIntegrable_const
    exact .of_forall fun t _=>K.continuous.comp (continuous_id.prodMk continuous_const)
def avgL : CS→L[ℂ] S :=
  LinearMap.mkContinuous (⟨⟨avgC,fun X Y=>by
    ext x;exact intervalIntegral.integral_add
      ((X.continuous.comp (continuous_const.prodMk clipC)).intervalIntegrable 0 1)
      ((Y.continuous.comp (continuous_const.prodMk clipC)).intervalIntegrable 0 1)⟩,
    fun a X=>by ext x;exact intervalIntegral.integral_const_mul _ _⟩ : CS→ₗ[ℂ] S) 1 (fun K=>by
    rw [one_mul];apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr;intro x
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun t=>K (x,clip t)) (fun t _=>K.norm_coe_le_norm _)
    simpa [avgC] using h)

def rightOp (n : ℕ) : EndS := avgL.comp (((ContinuousLinearMap.mul ℂ CS) ((xM.comp Rpath)^n)).comp
  (ContinuousMap.compCLM ℂ ℂ Rpath))
def leftOp : EndS := avgL.comp (((ContinuousLinearMap.mul ℂ CS) (tM^2)).comp (ContinuousMap.compCLM ℂ ℂ Lpath))
def moment : S→L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ VectorShear.zero).comp (rightOp 2)
def invPlus : S := ⟨fun x=>(1+(x:ℝ):ℂ)⁻¹,by apply Continuous.inv₀;fun_prop
                                                          ; intro x;exact_mod_cast (show (1:ℝ)+(x:ℝ)≠0 by linarith [x.property.1])⟩

def leftFactor : S := invPlus*(1+xM+xM^2)
def green : EndS := (ContinuousLinearMap.mul ℂ S leftFactor).comp leftOp-
  (ContinuousLinearMap.mul ℂ S invPlus).comp (rightOp 2)
def primitive : EndS := (ContinuousLinearMap.mul ℂ S (xM-1)).comp (rightOp 0)
def extn (W : S) (t : ℝ) := W (clip t)
theorem ext_cont (W : S) : Continuous (extn W) := W.continuous.comp clipC
theorem ext_val (W : S) (x : Seg) : extn W x=W x := congrArg W (projIcc_of_mem zero_le_one x.property)

theorem right_integral (n : ℕ) (W : S) (x : Seg) :
    (1-(x:ℝ):ℂ)*rightOp n W x=∫t in (x:ℝ)..1, (t:ℂ)^n*extn W t := by
  let F:=fun t : ℝ=>(t:ℂ)^n*extn W t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      ((right x (clip t):ℝ):ℂ)^n*W (right x (clip t))=F ((x:ℝ)+(1-x)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have e : (right x (clip t):ℝ)=(x:ℝ)+(1-x)*t := by simp [right,clip,projIcc_of_mem zero_le_one ht]
    unfold F;rw [←e,ext_val]
  have cd:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) F (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at cd
  change (1-(x:ℝ):ℂ)*(∫t in (0:ℝ)..1, ((right x (clip t):ℝ):ℂ)^n*W (right x (clip t)))=_
  rw [intervalIntegral.integral_congr eq];exact cd

set_option maxHeartbeats 800000 in
theorem left_integral (W : S) (x : Seg) :
    ((x:ℝ):ℂ)^3*leftOp W x=∫t in (0:ℝ)..(x:ℝ),(t:ℂ)^2*extn W t := by
  let F:=fun t : ℝ=>(t:ℂ)^2*extn W t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      ((x:ℝ):ℂ)^2*(((clip t:ℝ):ℂ)^2*W (left x (clip t)))=F ((x:ℝ)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have e : (left x (clip t):ℝ)=(x:ℝ)*t := by simp [left,clip,projIcc_of_mem zero_le_one ht]
    unfold F;rw [←e,ext_val,e];simp [clip,projIcc_of_mem zero_le_one ht,mul_pow];ring
  have cd:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) F (x:ℝ) 0
  simp only [mul_zero,add_zero,mul_one,zero_add,Complex.real_smul] at cd
  change ((x:ℝ):ℂ)^3*(∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^2*W (left x (clip t)))=_
  rw [show ((x:ℝ):ℂ)^3=((x:ℝ):ℂ)*((x:ℝ):ℂ)^2 by ring,mul_assoc,←intervalIntegral.integral_const_mul,intervalIntegral.integral_congr eq];exact cd

theorem moment_integral (W : S) : moment W=∫t in (0:ℝ)..1,(t:ℂ)^2*extn W t := by
  simpa [moment,VectorShear.zero] using right_integral 2 W VectorShear.zero

theorem green_exact (W : S) (x : Seg) :
    ((x:ℝ):ℂ)^3*f x*green W x = (∫t in (0:ℝ)..(x:ℝ),(t:ℂ)^2*extn W t)-((x:ℝ):ℂ)^3*moment W := by
  have h : Continuous (fun t : ℝ=>(t:ℂ)^2*extn W t) := (Complex.continuous_ofReal.pow 2).mul (ext_cont W)
  have cut := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (h.intervalIntegrable 0 (x:ℝ)) (h.intervalIntegrable (x:ℝ) 1)
  rw [←left_integral,←right_integral,←moment_integral] at cut
  rw [←left_integral,←cut]
  change ((x:ℝ):ℂ)^3*f x*((1+(x:ℝ):ℂ)⁻¹*(1+(x:ℝ)+(x:ℝ)^2)*leftOp W x-
    (1+(x:ℝ):ℂ)⁻¹*rightOp 2 W x)=_
  have hp : (1+(x:ℝ):ℂ)≠0 := by exact_mod_cast (show 1+(x:ℝ)≠0 by linarith [x.property.1])
  unfold f;field_simp [hp];ring

theorem primitive_exact (W : S) (x : Seg) : primitive W x=-(∫t in (x:ℝ)..1, extn W t) := by
  have e:=right_integral 0 W x;simp only [pow_zero,one_mul] at e;rw [←e]
  change ((x:ℝ)-1:ℂ)*rightOp 0 W x=_;ring

#print axioms green_exact
end AdS5CFT4.Gauge.BulkSound
