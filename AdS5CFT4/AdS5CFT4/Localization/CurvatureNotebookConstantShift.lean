import AdS5CFT4.Localization.CurvatureNotebookAllgConstants
/-! Actual all-g invariance under independent constant shifts
of the three unabsorbed kernels, on the original product
circle. The remaining kernel functions need only be continuous. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour (circle2)

lemma plus_cont {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (plusSeparated g φ):=by
  unfold plusSeparated
  have A1:Continuous (fun p:ℝ×ℝ=>srcA g φ p.1):=(cont_A _ _).comp continuous_fst
  have B1:Continuous (fun p:ℝ×ℝ=>srcB g φ p.1):=(cont_B _ _).comp continuous_fst
  have C1:Continuous (fun p:ℝ×ℝ=>srcC g φ p.1):=(cont_C G H).comp continuous_fst
  have C2:Continuous (fun p:ℝ×ℝ=>srcC g φ p.2):=(cont_C G H).comp continuous_snd
  have D2:Continuous (fun p:ℝ×ℝ=>srcD g φ p.2):=(cont_D G H).comp continuous_snd
  have E2:Continuous (fun p:ℝ×ℝ=>srcE g φ p.2):=(cont_E G H).comp continuous_snd
  exact (((((A1.mul E2).const_mul (-2)).add ((C1.mul C2).const_mul (-2))).add
    ((A1.mul D2).const_mul 2)).add ((B1.mul C2).const_mul 2)).add
    ((B1.mul E2).const_mul _)

lemma minus_cont {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (minusSeparated g φ):=
  (((cont_F G H).comp continuous_fst).mul ((cont_A _ _).comp continuous_snd)).const_mul _

lemma zero_cont {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (zeroSeparated g φ):=by
  unfold zeroSeparated
  have A:Continuous (fun p:ℝ×ℝ=>srcX g φ p.1):=(cont_X G H).comp continuous_fst
  have B:Continuous (fun p:ℝ×ℝ=>srcX g φ p.2):=(cont_X G H).comp continuous_snd
  have C:Continuous (fun p:ℝ×ℝ=>srcY g φ p.1):=(cont_Y G H).comp continuous_fst
  have D:Continuous (fun p:ℝ×ℝ=>AdS5CFT4.Localization.CurvatureContour.z p.1):=
    AdS5CFT4.Localization.CurvatureContour.z_cont.comp continuous_fst
  exact (((A.mul B).const_mul 2).sub ((D.mul B).const_mul 4)).sub ((C.mul B).const_mul _)

def coupledMeasure(g φ:ℝ)(kp km k0:ℝ×ℝ→ℂ)(p:ℝ×ℝ):ℂ:=
    plusSeparated g φ p*kp p+minusSeparated g φ p*km p+zeroSeparated g φ p*k0 p

lemma coupled_cont {g φ:ℝ}{kp km k0:ℝ×ℝ→ℂ}(G:0<g)(H:|φ|<π)
    (P:Continuous kp)(M:Continuous km)(Z:Continuous k0):
    Continuous (coupledMeasure g φ kp km k0):=
  (((plus_cont G H).mul P).add ((minus_cont G H).mul M)).add ((zero_cont G H).mul Z)

/- Continuous functions on the actual compact product circle
are measured integrable (localization, not a formal residue). -/
lemma compact_integrable {f:ℝ×ℝ→ℂ}(C:Continuous f):Integrable f circle2:=by
  unfold circle2 AdS5CFT4.Localization.SchurGas.circle
  rw [Measure.prod_restrict]
  exact IntegrableOn.mono_set (C.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem actual_constant_shift(g φ:ℝ)(G:0<g)(H:|φ|<π)(kp km k0:ℝ×ℝ→ℂ)
    (P:Continuous kp)(M:Continuous km)(Z:Continuous k0)(ap am a0:ℂ):
    (∫p,coupledMeasure g φ (fun p=>kp p+ap) (fun p=>km p+am) (fun p=>k0 p+a0) p ∂circle2)=
      ∫p,coupledMeasure g φ kp km k0 p ∂circle2:=by
  have A:Integrable (coupledMeasure g φ kp km k0) circle2:=compact_integrable (coupled_cont G H P M Z)
  have B:Integrable (fun p=>plusSeparated g φ p*ap) circle2:=
    compact_integrable ((plus_cont G H).mul continuous_const)
  have C:Integrable (fun p=>minusSeparated g φ p*am) circle2:=
    compact_integrable ((minus_cont G H).mul continuous_const)
  have D:Integrable (fun p=>zeroSeparated g φ p*a0) circle2:=
    compact_integrable ((zero_cont G H).mul continuous_const)
  have E(p:ℝ×ℝ):coupledMeasure g φ (fun p=>kp p+ap) (fun p=>km p+am) (fun p=>k0 p+a0) p=
    coupledMeasure g φ kp km k0 p+plusSeparated g φ p*ap+minusSeparated g φ p*am+
    zeroSeparated g φ p*a0:=by unfold coupledMeasure;ring
  simp_rw [E]
  have AB:Integrable (fun p=>coupledMeasure g φ kp km k0 p+plusSeparated g φ p*ap) circle2:=A.add B
  have ABC:Integrable (fun p=>coupledMeasure g φ kp km k0 p+plusSeparated g φ p*ap+minusSeparated g φ p*am) circle2:=AB.add C
  rw [integral_add ABC D,integral_add AB C,integral_add A B,
    integral_mul_const,integral_mul_const,integral_mul_const,
    actual_plus_mass_zero g φ G H,actual_minus_mass_zero g φ,actual_zero_mass_zero g φ G H]
  ring

#print axioms actual_constant_shift
end AdS5CFT4.Localization.CurvatureNotebookBessel
