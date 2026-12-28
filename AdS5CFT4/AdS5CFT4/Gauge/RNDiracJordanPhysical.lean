import AdS5CFT4.Gauge.RNDiracJordanField
/-! At the actual selected DGR oscillatory threshold, the massive
block has a nontrivial Jordan chain. The logarithmic mode is
nonzero at every positive depth; its companion is the true
nonzero pure power eigenmode. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex AdS5CFT4.Moduli.Charge
theorem actual_dgr_Jordan {L H a k:ℝ}(lp:0<L)(hp:0<H)(s:Fin 2)
    (E:dgrNuSq L H a k s=0):
    let M:=physicalM (radiusIR L) (dgrMass L)
    let Q:=dgrCharge*eIR L H a
    let K:=physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s
    let U:=jordanVec M Q K
    U≠0 ∧ ∀Y:Ix→ℝ,0<Y 0→
      jField k (embed s jordanSeed) (embed s U) Y≠0 ∧
      jAction (radiusIR L) (H/L) (eIR L H a) (dgrMass L) dgrCharge (dgrPauli L)
        k (embed s jordanSeed) (embed s U) Y=0 ∧
      fullAction (radiusIR L) (H/L) (eIR L H a) (dgrMass L) dgrCharge (dgrPauli L)
        (1/2) 0 k (embed s U) Y=0:=by
  dsimp
  have ep:0<radiusIR L:=(throat_scale lp).1
  have bp:0<H/L:=div_pos hp lp
  have mn:physicalM (radiusIR L) (dgrMass L)≠0:=by
    unfold physicalM dgrMass
    exact mul_ne_zero (div_ne_zero (by norm_num) (by positivity)) ep.ne'
  have N:=jordan_nonzero mn (dgrCharge*eIR L H a) (physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s)
  have D:=jordan_chain E
  refine ⟨N,?_⟩
  intro Y yp
  refine ⟨?_,?_,?_⟩
  · have Q:=jordan_profile_nonzero mn E (Real.log (Y 0):ℂ)
    have H:jField k (embed s jordanSeed) (embed s (jordanVec (physicalM (radiusIR L) (dgrMass L)) (dgrCharge*eIR L H a)
        (physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s))) Y=
      spinField (1/2) 0 k (embed s (jordanSeed+(Real.log (Y 0):ℂ) • jordanVec
        (physicalM (radiusIR L) (dgrMass L)) (dgrCharge*eIR L H a)
        (physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s))) Y:=by
      unfold jField spinField
      rw [embed_add,embed_smul,smul_add,smul_smul,smul_smul,mul_comm]
    rw [H]
    exact mode_nonzero _ _ _ _ (fun h=>Q ((embed_zero s _).1 h)) _
  · exact physical_jordan_solution ep bp _ _ _ _ _ s jordanSeed _ rfl D Y yp
  · have H:=physical_indicial_field ep bp (eIR L H a) (dgrMass L) dgrCharge (dgrPauli L) k 0 s _ N (by simpa using D) Y yp
    simpa using H.2
#print axioms actual_dgr_Jordan
end AdS5CFT4.Gauge.RNDirac
