import AdS5CFT4.Localization.CuspLadderDarbouxEnergy
/-! Actual whole-line L² orthogonality of distinct eigenenergies.
The Wronskian boundary contribution is controlled by integrability,
not simply declared to vanish for formal bound-state profiles. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderSpectrum

theorem actual_eigen_orthogonality{v E E':ℝ}(F:Wave v E)(G:Wave v E')(H:E≠E'):
    (∫x,F.f x*G.f x)=0:=by
  let w:=fun x=>F.f x*G.f1 x-F.f1 x*G.f x
  let j:=fun x=>(E-E')*(F.f x*G.f x)
  have I:Integrable w:=(continuous_cross_int F.f G.f1 (wave_cont F) (wave_grad_cont G) F.mass_L1 G.grad_L1).sub
    (continuous_cross_int F.f1 G.f (wave_grad_cont F) (wave_cont G) F.grad_L1 G.mass_L1)
  have J:Integrable j:=(continuous_cross_int F.f G.f (wave_cont F) (wave_cont G) F.mass_L1 G.mass_L1).const_mul _
  have D:∀ x,HasDerivAt w (j x) x:=by
    intro x
    apply (((F.jet x).mul (G.eqJet x)).sub ((F.eqJet x).mul (G.jet x))).congr_deriv
    unfold j
    ring
  have L:Tendsto w atBot (𝓝 0):=tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0)
    (fun x _=>D x) J.integrableOn I.integrableOn
  have R:Tendsto w atTop (𝓝 0):=tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0)
    (fun x _=>D x) J.integrableOn I.integrableOn
  have A:(∫x in Iic 0,j x)=w 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>D x) J.integrableOn L,sub_zero]
  have B:(∫x in Ioi 0,j x)= -w 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>D x) J.integrableOn R,zero_sub]
  have Z:(∫x,j x)=0:=by
    rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi J.integrableOn J.integrableOn,
      A,B,add_neg_cancel]
  dsimp only [j] at Z
  rw [integral_const_mul] at Z
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr H)

#print axioms actual_eigen_orthogonality
end AdS5CFT4.Localization.LadderSpectrum
