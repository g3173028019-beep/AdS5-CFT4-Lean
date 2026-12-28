import AdS5CFT4.Localization.CuspLadderDarbouxNorm
import AdS5CFT4.Localization.CuspLadderMeasuredObservable
/-! The true energy identity of an arbitrary differentiable square
integrable eigenwave, with its whole-line boundary product proved to
vanish. In the repulsive parameter range −1≤v≤0 there is no negative
normalizable point eigenvalue. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

lemma well_mul_L1{v E:ℝ}(F:Wave v E):
    Integrable (fun x=>well v x*F.f x^2):=
  bounded_sq_int (well v) F.f (|v*(v+1)|/4) (well_cont v).measurable
    (wave_cont F).measurable (abs_well_bound v) F.mass_L1

lemma product_wave_jet{v E:ℝ}(F:Wave v E)(x:ℝ):
    HasDerivAt (fun y=>F.f y*F.f1 y)
      (F.f1 x^2-E*F.f x^2-well v x*F.f x^2) x:=by
  have H:=(F.jet x).mul (F.eqJet x)
  apply H.congr_deriv
  ring

theorem actual_wave_energy{v E:ℝ}(F:Wave v E):
    (∫x,F.f1 x^2)-(∫x,well v x*F.f x^2)=E*(∫x,F.f x^2):=by
  let w:=fun x=>F.f x*F.f1 x
  let j:=fun x=>F.f1 x^2-E*F.f x^2-well v x*F.f x^2
  have W:Integrable w:=continuous_cross_int F.f F.f1 (wave_cont F) (wave_grad_cont F) F.mass_L1 F.grad_L1
  have I:Integrable j:=(F.grad_L1.sub (F.mass_L1.const_mul E)).sub (well_mul_L1 F)
  have D:∀ x,HasDerivAt w (j x) x:=product_wave_jet F
  have L:Tendsto w atBot (𝓝 0):=tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0)
    (fun x _=>D x) I.integrableOn W.integrableOn
  have R:Tendsto w atTop (𝓝 0):=tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0)
    (fun x _=>D x) I.integrableOn W.integrableOn
  have A:(∫x in Iic 0,j x)=w 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>D x) I.integrableOn L,sub_zero]
  have B:(∫x in Ioi 0,j x)= -w 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>D x) I.integrableOn R,zero_sub]
  have H:(∫x,j x)=0:=by
    rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi I.integrableOn I.integrableOn,
      A,B,add_neg_cancel]
  dsimp only [j] at H
  have E1:=integral_sub (F.grad_L1.sub (F.mass_L1.const_mul E)) (well_mul_L1 F)
  have E2:=integral_sub F.grad_L1 (F.mass_L1.const_mul E)
  simp only [Pi.sub_apply] at E1 E2
  rw [E1,E2,integral_const_mul] at H
  linarith only [H]

theorem repulsive_no_negative{v E:ℝ}(L:-1 ≤ v)(R:v ≤ 0)(N:E < 0)
    (F:Wave v E):¬F.Nonzero:=by
  intro X
  have J:0 < (∫x,F.f x^2):=wave_mass_pos F X
  have T:=actual_wave_energy F
  have A:0 ≤ (∫x,F.f1 x^2):=integral_nonneg (fun x=>sq_nonneg _)
  have B:(∫x,well v x*F.f x^2) ≤ 0:=by
    apply integral_nonpos
    intro x
    unfold well
    have H:v*(v+1) ≤ 0:=mul_nonpos_of_nonpos_of_nonneg R (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg H (by positivity)) (sq_nonneg _)
  have C:=mul_neg_of_neg_of_pos N J
  linarith only [A,B,C,T]

#print axioms actual_wave_energy
#print axioms repulsive_no_negative
end AdS5CFT4.Localization.LadderSpectrum
