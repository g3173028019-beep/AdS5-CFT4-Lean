import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Actual global radial moments ∫sechρ=π and ∫sech³ρ=π/2.
Both follow from measured whole-line FTC and integrability, not the
formal beta-function coefficients of a small-angle expansion. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.InternalCusp

def sechR(x:ℝ):ℝ:=1/cosh x
lemma sech_pos(x:ℝ):0 < sechR x:=div_pos one_pos (cosh_pos x)
lemma sech_le_one(x:ℝ):sechR x ≤ 1:=by
  unfold sechR
  exact (div_le_one (cosh_pos x)).2 (one_le_cosh x)
lemma sech_cont:Continuous sechR:=continuous_const.div continuous_cosh (fun x=>(cosh_pos x).ne')

lemma sech_pos_tail(x:ℝ):sechR x ≤ 2*exp (-x):=by
  unfold sechR
  rw [exp_neg]
  have H:exp x ≤ 2*cosh x:=by rw [cosh_eq];linarith [exp_pos (-x)]
  apply (div_le_iff₀ (cosh_pos x)).2
  have J:1≤(2*cosh x)/(exp x):=(one_le_div (exp_pos x)).2 H
  convert J using 1 <;>ring

lemma sech_neg_tail(x:ℝ):sechR x ≤ 2*exp x:=by
  simpa [sechR,cosh_neg] using sech_pos_tail (-x)

theorem sech_L1:Integrable sechR:=by
  have A:IntegrableOn sechR (Ioi 0):=by
    have E:=((integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) 0).const_mul 2)
    apply E.mono' sech_cont.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (sech_pos x).le,neg_one_mul]
    exact sech_pos_tail x
  have B:IntegrableOn sechR (Iic 0):=by
    have E:=((integrableOn_exp_mul_Iic (a:=(1:ℝ)) (by norm_num) 0).const_mul 2)
    apply E.mono' sech_cont.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (sech_pos x).le,one_mul]
    exact sech_neg_tail x
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨B,A⟩

def primitive(x:ℝ):ℝ:=2*arctan (exp x)

lemma primitive_jet(x:ℝ):HasDerivAt primitive (sechR x) x:=by
  have H:=(hasDerivAt_arctan (exp x)).comp x (hasDerivAt_exp x)
  unfold primitive sechR
  apply (H.const_mul 2).congr_deriv
  rw [cosh_eq,exp_neg]
  field_simp [(exp_pos x).ne',(show 0 < (exp x)^2+1 by positivity).ne']
  <;>ring

lemma primitive_bot:Tendsto primitive atBot (𝓝 0):=by
  have H:=(continuous_arctan.continuousAt (x:=(0:ℝ))).tendsto.comp tendsto_exp_atBot
  change Tendsto (fun x=>2*arctan (exp x)) atBot (𝓝 0)
  simpa only [Function.comp_apply,arctan_zero,mul_zero] using H.const_mul (2:ℝ)
lemma primitive_top:Tendsto primitive atTop (𝓝 π):=by
  have H:=(tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp tendsto_exp_atTop
  have J:=H.const_mul (2:ℝ)
  change Tendsto (fun x=>2*arctan (exp x)) atTop (𝓝 (2*(π/2))) at J
  rw [show 2*(π/2)=π by ring] at J
  exact J

theorem exact_sech_mass:(∫x,sechR x)=π:=by
  have A:(∫x in Iic 0,sechR x)=primitive 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>primitive_jet x) sech_L1.integrableOn primitive_bot,sub_zero]
  have B:(∫x in Ioi 0,sechR x)=π-primitive 0:=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>primitive_jet x) sech_L1.integrableOn primitive_top
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi sech_L1.integrableOn sech_L1.integrableOn,
    A,B]
  ring

lemma sech_power_le(x:ℝ)(n:ℕ)(N:0 < n):sechR x^n ≤ sechR x:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero N.ne'
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (sech_pos x).le (sech_le_one x)) (sech_pos x).le).trans_eq (one_mul _)
lemma sech_power_L1(n:ℕ)(N:0 < n):Integrable (fun x=>sechR x^n):=by
  apply sech_L1.mono' (sech_cont.pow n).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖sechR x^n‖ ≤ sechR x
  rw [Real.norm_of_nonneg (pow_nonneg (sech_pos x).le _)]
  exact sech_power_le x n N

def oddPrimitive(x:ℝ):ℝ:=sinh x/(cosh x)^2
lemma odd_jet(x:ℝ):HasDerivAt oddPrimitive (2*sechR x^3-sechR x) x:=by
  have H:=(hasDerivAt_sinh x).div ((hasDerivAt_cosh x).pow 2) (pow_ne_zero _ (cosh_pos x).ne')
  unfold oddPrimitive sechR
  apply H.congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(cosh_pos x).ne']
  linear_combination 2*cosh x*(cosh_sq_sub_sinh_sq x)

lemma odd_L1:Integrable oddPrimitive:=by
  have C:Continuous oddPrimitive:=continuous_sinh.div (continuous_cosh.pow 2) (fun x=>pow_ne_zero _ (cosh_pos x).ne')
  apply sech_L1.mono' C.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  unfold oddPrimitive sechR
  rw [abs_div,abs_of_nonneg (sq_nonneg (cosh x))]
  have A:|sinh x| ≤ cosh x:=by
    apply abs_le.mpr
    rw [cosh_eq,sinh_eq]
    constructor <;>linarith [exp_pos x,exp_pos (-x)]
  have B:0 < cosh x:=cosh_pos x
  have G:=div_le_div_of_nonneg_right A (sq_nonneg (cosh x))
  convert G using 1
  field_simp [B.ne']

theorem exact_sech_cubic:(∫x,sechR x^3)=π/2:=by
  let j:=fun x=>2*sechR x^3-sechR x
  have I:Integrable j:=((sech_power_L1 3 (by norm_num)).const_mul 2).sub sech_L1
  have A:Tendsto oddPrimitive atBot (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0) (fun x _=>odd_jet x) I.integrableOn odd_L1.integrableOn
  have B:Tendsto oddPrimitive atTop (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (fun x _=>odd_jet x) I.integrableOn odd_L1.integrableOn
  have L:(∫x in Iic 0,j x)=oddPrimitive 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>odd_jet x) I.integrableOn A,sub_zero]
  have R:(∫x in Ioi 0,j x)= -oddPrimitive 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>odd_jet x) I.integrableOn B,zero_sub]
  have Z:(∫x,j x)=0:=by
    rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi I.integrableOn I.integrableOn,L,R,add_neg_cancel]
  dsimp only [j] at Z
  rw [integral_sub ((sech_power_L1 3 (by norm_num)).const_mul 2) sech_L1,integral_const_mul,exact_sech_mass] at Z
  linarith only [Z]

#print axioms exact_sech_mass
#print axioms exact_sech_cubic
end AdS5CFT4.Localization.InternalCusp
