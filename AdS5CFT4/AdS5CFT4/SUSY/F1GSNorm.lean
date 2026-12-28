import AdS5CFT4.SUSY.F1GSRadial
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-! UV radial norm for the selected Lorentzian worldsheet spinor.
The physical constant-time AdS₂ slice measure L dz/z and positive
finite spinor amplitude give the integrability condition exactly;
this is not an infrared or global spectral boundary problem. -/
noncomputable section
open Matrix BigOperators Real MeasureTheory Set
namespace AdS5CFT4.SUSY.IIBSpin.F1GS

def ampSq(v:V16):ℝ:=∑i:S16,‖v i‖^2
lemma amp_pos(v:V16)(hv:v≠0):0<ampSq v:=by
 have H:∃i:S16,v i≠0:=by
  by_contra! h
  apply hv
  funext i
  exact h i
 obtain ⟨i,hi⟩:=H
 exact (pow_pos (norm_pos_iff.mpr hi) 2).trans_le
  (Finset.single_le_sum (fun i _=>sq_nonneg ‖v i‖) (Finset.mem_univ i))

def uvDensity(L d:ℝ)(v:V16)(z:ℝ):ℝ:=(L/z)*ampSq (radialWave d v z)
theorem uv_density_exact(L d:ℝ)(v:V16){z:ℝ}(hz:0<z):
 uvDensity L d v z=L*ampSq v*z^(2*d-1):=by
 have H:(z^d)^2=z^(d+d):=by rw [pow_two,←Real.rpow_add hz]
 unfold uvDensity ampSq radialWave
 simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hz d),mul_pow,H]
 rw [←Finset.mul_sum]
 have E:z^(d+d)/z=z^(2*d-1):=by
  rw [show 2*d-1=d+d-1 by ring,Real.rpow_sub hz,Real.rpow_one]
 calc
  _=L*(∑i:S16,‖v i‖^2)*(z^(d+d)/z):=by ring
  _=_:=by rw [E]

theorem normalizable_iff{L b:ℝ}(hL:0<L)(hb:0<b)(d:ℝ)(v:V16)(hv:v≠0):
 IntegrableOn (uvDensity L d v) (Ioo 0 b)↔0<d:=by
 have Epoint:EqOn (uvDensity L d v) (fun z:ℝ=>L*ampSq v*z^(2*d-1)) (Ioo 0 b):=
  fun z hz=>uv_density_exact L d v hz.1
 rw [integrableOn_congr_fun Epoint measurableSet_Ioo]
 let c:=L*ampSq v
 have hc:0<c:=mul_pos hL (amp_pos v hv)
 change IntegrableOn (fun z:ℝ=>c*z^(2*d-1)) (Ioo 0 b)↔_
 have E:IntegrableOn (fun z:ℝ=>c*z^(2*d-1)) (Ioo 0 b)↔
  IntegrableOn (fun z:ℝ=>z^(2*d-1)) (Ioo 0 b):=by
  constructor
  · intro h
    have K:=h.const_mul c⁻¹
    refine K.congr ?_
    exact ae_of_all _ fun z=>by change c⁻¹*(c*z^(2*d-1))=z^(2*d-1);rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  · intro h
    exact h.const_mul c
 rw [E,intervalIntegral.integrableOn_Ioo_rpow_iff hb]
 constructor <;> intro H <;> linarith
theorem source_nonintegrable{L b:ℝ}(hL:0<L)(hb:0<b)(v:SourceMode)(hv:v.val.val≠0):
 ¬IntegrableOn (uvDensity L (-1/2) v.val.val) (Ioo 0 b):=by
 rw [normalizable_iff hL hb _ _ hv]
 norm_num
theorem response_integrable{L b:ℝ}(hL:0<L)(hb:0<b)(v:ResponseMode):
 IntegrableOn (uvDensity L (3/2) v.val.val) (Ioo 0 b):=by
 by_cases h:v.val.val=0
 · rw [h]
   have E:uvDensity L (3/2) (0:V16)=fun _=>0:=by funext z;simp [uvDensity,ampSq,radialWave]
   rw [E]
   exact integrable_zero _ _ _
 · exact (normalizable_iff hL hb _ _ h).mpr (by norm_num)

#print axioms uv_density_exact
#print axioms normalizable_iff
#print axioms source_nonintegrable
#print axioms response_integrable
end AdS5CFT4.SUSY.IIBSpin.F1GS
