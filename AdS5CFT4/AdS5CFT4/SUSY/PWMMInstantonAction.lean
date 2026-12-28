import AdS5CFT4.SUSY.PWMMInstantonPhysical
import AdS5CFT4.SUSY.PWMMInstantonLimits
import AdS5CFT4.SUSY.PWMMAction
/-! Absolute action with the original measured S³ normalization
2/gQM², using the true magnetic and time-derivative matrices.
The independently checked potential tends from 1/4 to 1.
No additional semiclassical quantum weight or determinant inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Filter MeasureTheory Matrix Finset
open scoped BigOperators Matrix Topology

def density (R g t:ℝ):ℝ:=
  (2/quantumMechCouplingSq R g)*
    ((∑i:Fin 3,trSq (V R t i))/2+(∑i:Fin 3,trSq (magnetic R (X R t) i))/2).re

theorem density_read (R g t:ℝ):density R g t=
    (2/quantumMechCouplingSq R g)*(2/R)^4*velSq (rad R t) := by
  unfold density
  simp_rw [←actual_selfdual R t]
  unfold V
  simp_rw [trSq_smul]
  rw [←mul_sum]
  unfold Yd flow
  rw [trace_metric]
  unfold velSq va vb v₁ v₂ v₃ α
  norm_cast
  ring

theorem physical_action_primitive (R g t:ℝ) :
    HasDerivAt (fun t=>(2/quantumMechCouplingSq R g)*(2/R)^3*potential (rad R t))
      (density R g t) t := by
  have H:0<rad R t:=Real.exp_pos _
  have E:(2/quantumMechCouplingSq R g)*(2/R)^3*((2/R)*velSq (rad R t))=density R g t := by
    rw [density_read];ring
  rw [←E]
  exact (compose_jet R t potential velSq (potential_deriv H)).const_mul _


lemma continuous_density (R g:ℝ):Continuous (density R g) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have H:0<rad R t:=Real.exp_pos _
  have C:ContinuousAt (rad R) t:=(rad_jet R t).continuousAt
  have A:ContinuousAt (fun t=>a (rad R t)) t:=(ladder_a H).continuousAt.comp C
  have B:ContinuousAt (fun t=>b (rad R t)) t:=(ladder_b H).continuousAt.comp C
  have D:ContinuousAt (fun t=>d₁ (rad R t)) t:=(cartan₁ H).continuousAt.comp C
  have E:ContinuousAt (fun t=>d₂ (rad R t)) t:=(cartan₂ H).continuousAt.comp C
  have F:ContinuousAt (fun t=>d₃ (rad R t)) t:=(cartan₃ H).continuousAt.comp C
  have VA:ContinuousAt (fun x=>va (rad R x)) t:=A.mul ((continuousAt_const.sub D).add E)
  have VB:ContinuousAt (fun x=>vb (rad R x)) t:=B.mul ((continuousAt_const.sub E).add F)
  have V1:ContinuousAt (fun x=>v₁ (rad R x)) t:=D.sub ((A.pow 2).div_const 2)
  have V2:ContinuousAt (fun x=>v₂ (rad R x)) t:=E.add (((A.pow 2).sub (B.pow 2)).div_const 2)
  have V3:ContinuousAt (fun x=>v₃ (rad R x)) t:=F.add ((B.pow 2).div_const 2)
  have U:ContinuousAt (fun x=>velSq (rad R x)) t:=((((VA.pow 2).add (VB.pow 2)).add (V1.pow 2)).add (V2.pow 2)).add (V3.pow 2)
  change ContinuousAt (fun x=>density R g x) t
  simp_rw [density_read]
  exact U.const_mul _


theorem actual_finite_action (R g l h:ℝ) :
    (∫t in l..h,density R g t)=
      (2/quantumMechCouplingSq R g)*(2/R)^3*(potential (rad R h)-potential (rad R l)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>physical_action_primitive R g t)
    ((continuous_density R g).intervalIntegrable l h)]
  ring

lemma rad_high {R:ℝ}(H:0<R):Tendsto (rad R) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by positivity : 0<2/R)).mpr tendsto_id)

lemma rad_low {R:ℝ}(H:0<R):Tendsto (rad R) atBot (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by positivity:0<2/R)).mpr tendsto_id),
    Filter.Eventually.of_forall (fun t=>Real.exp_pos _)⟩

theorem actual_total_action {R g:ℝ}(HR:0<R)(HG:g≠0):
    Tendsto (fun T=>∫t in (-T)..T,density R g t) atTop (𝓝 (24*Real.pi^2/g^2)) := by
  have A:=potential_high.comp (rad_high HR)
  have B:=(potential_low.comp (rad_low HR)).comp tendsto_neg_atTop_atBot
  have C:=(A.sub B).const_mul ((2/quantumMechCouplingSq R g)*(2/R)^3)
  have E:(2/quantumMechCouplingSq R g)*(2/R)^3*(1-1/4)=24*Real.pi^2/g^2 := by
    unfold quantumMechCouplingSq
    field_simp [HR.ne',HG,Real.pi_ne_zero]
    ring
  rw [E] at C
  exact C.congr (fun T=>(actual_finite_action R g (-T) T).symm)

#print axioms density_read
#print axioms actual_finite_action
#print axioms actual_total_action
end AdS5CFT4.SUSY.PWMM.Instanton
