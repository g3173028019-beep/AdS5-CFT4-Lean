import AdS5CFT4.Protected.MaxwellSourceMass
import AdS5CFT4.Protected.MaxwellSourceField
import AdS5CFT4.Protected.VectorExchangeBoundary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Delta source normalization and current two-point response of the Maxwell kernel
Convolve one actual bulk boundary leg with bounded continuous boundary
test sources. All polarizations are reconstructed. The separated-point
canonical radial electric flux then gives C_J=6/π² for unit kinetic
coefficient, in precisely the same frame convention as the linking Ward test. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MaxwellSource
open Real MeasureTheory Filter Set VectorExchange
open scoped Topology
def lens (z:ℝ) (u a:E4) (i j:Idx):=source normC (coord 0 a) i.succ (coord z u) j.succ
def I2 (u a:E4) (i j:Idx):=eta i j-2*(u i-a i)*(u j-a j)/dist u a^2
def twoPoint (u a:E4) (i j:Idx):=I2 u a i j/(dist u a)^6

lemma dilation {z:ℝ} (hz:0<z) (u a:E4) (i j:Idx):
    lens z u a i j=z⁻¹^4*profile i j (z⁻¹ • (u-a)):=by
  have D:0<z^2+‖u-a‖^2:=by positivity
  have H:0<1+z⁻¹^2*‖u-a‖^2:=by positivity
  have e:1+(z⁻¹*‖u-a‖)^2=(z^2+‖u-a‖^2)/z^2:=by field_simp [hz.ne'] <;> ring
  unfold lens source num profile moment scalar eta
  simp only [coord0,coordS,qcoord,sub_zero,del,Fin.succ_inj,dist_eq_norm,PiLp.smul_apply,PiLp.sub_apply,
    smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le]
  rw [e];by_cases H:i=j
  · subst j;simp;field_simp [hz.ne',D.ne'] <;> ring
  · simp [H,Ne.symm H];field_simp [hz.ne',D.ne'] <;> ring

private lemma profileL1 (i j:Idx):Integrable (profile i j):=
  ((((scalarL1 3 (by norm_num)).const_mul (eta i j)).sub ((momentL1 i j).const_mul 2)).const_mul normC)

lemma convolve {z:ℝ} (hz:0<z) (x:E4) (i j:Idx) (f:E4→ℝ):
    (∫ a:E4,lens z x a i j*f a)=(∫ v:E4,profile i j v*f (x-z • v)):=by
  let F:=fun v:E4=>profile i j v*f (x-z • v)
  have e (a:E4):lens z x a i j*f a=z⁻¹^4*F (z⁻¹ • (x-a)):=by
    rw [dilation hz];unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
  simp_rw [e];rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,E],smul_eq_mul]
  field_simp [hz.ne'] <;> rfl

theorem identified_source (x:E4) (i j:Idx) {f:E4→ℝ} (h:Continuous f) {M:ℝ} (bd:∀ u,‖f u‖≤M):
    Tendsto (fun z=>∫ a:E4,lens z x a i j*f a) (𝓝[>] (0:ℝ)) (𝓝 (eta i j*f x)):=by
  have C:Continuous (fun z:ℝ=>∫ v:E4,profile i j v*f (x-z • v)):=by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply continuousAt_of_dominated (bound:=fun v=>‖profile i j v‖*M)
    · exact Eventually.of_forall fun t=>(profileL1 i j).aestronglyMeasurable.mul (h.comp (by fun_prop:Continuous (fun v:E4=>x-t • v))).aestronglyMeasurable
    · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
    · exact (profileL1 i j).norm.mul_const M
    · exact Eventually.of_forall fun v=>by fun_prop
  have V:(∫ v:E4,profile i j v*f (x-(0:ℝ) • v))=eta i j*f x:=by simp only [zero_smul,sub_zero,integral_mul_const,tensor_source_mass]
  rw [←V];apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz;exact (convolve hz x i j f).symm

theorem canonical_two_point {u a:E4} (d:u≠a) (i j:Idx):
    Tendsto (fun z=>curl normC (coord 0 a) i.succ (coord z u) 0 j.succ/z) (𝓝[>] (0:ℝ))
      (𝓝 ((6/π^2)*twoPoint u a i j)):=by
  let S:=fun z:ℝ=>fluxDensity normC (coord 0 a) i.succ (coord z u) 0 j.succ
  have D:0<dist u a^2:=sq_pos_of_pos (dist_pos.mpr d)
  have C:ContinuousAt S 0:=by
    unfold S fluxDensity numerF det2 mix y0
    simp only [Pi.sub_apply,coord0,coordS,qcoord,sub_zero]
    fun_prop (disch:=first | simpa using pow_ne_zero 4 D.ne' | positivity)
  have val:S 0=(6/π^2)*twoPoint u a i j:=by
    unfold S fluxDensity numerF det2 y0 mix twoPoint I2 normC eta
    by_cases H:i=j
    · subst j;simp [Pi.sub_apply,coord0,coordS,qcoord,del];field_simp [(dist_pos.mpr d).ne',pi_ne_zero] <;> ring
    · simp [Pi.sub_apply,coord0,coordS,qcoord,del,H,Ne.symm H];field_simp [(dist_pos.mpr d).ne',pi_ne_zero] <;> ring
  rw [←val];apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z h;exact (measured_curl (p:=coord z u) (show 0<z from h) (coord0 0 a) _ _ _ _).symm
end AdS5CFT4.Protected.Witten.MaxwellSource
#print axioms AdS5CFT4.Protected.Witten.MaxwellSource.identified_source
#print axioms AdS5CFT4.Protected.Witten.MaxwellSource.canonical_two_point
