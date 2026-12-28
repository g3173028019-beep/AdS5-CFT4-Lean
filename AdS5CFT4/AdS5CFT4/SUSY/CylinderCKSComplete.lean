import AdS5CFT4.SUSY.CylinderCKSCount
/-! True sum of both independent physical real cylinder CKS
families, with opposite-chiral auxiliary η, not a pure
complex count or two copies in different coframes. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
lemma vol_odd:chirality*vol= -(vol*chirality):=by
 unfold vol sp
 calc
  _=(chirality*g10 (idx 0))*g10 (idx 1)*g10 (idx 2):=by noncomm_ring
  _= -(g10 (idx 0)*(chirality*g10 (idx 1))*g10 (idx 2)):=by rw [chirality_anti10];noncomm_ring
  _=g10 (idx 0)*g10 (idx 1)*(chirality*g10 (idx 2)):=by rw [chirality_anti10];noncomm_ring
  _=_:=by rw [chirality_anti10];noncomm_ring
lemma vol_real:realOperator vol:=by
 unfold vol sp
 exact realOp_mul (realOp_mul (Majorana_Clifford _) (Majorana_Clifford _)) (Majorana_Clifford _)
lemma vol_opposite(v:V32)(C:chirality*ᵥ v=v):chirality*ᵥ (vol*ᵥ v)= -(vol*ᵥ v):=by
 rw [Matrix.mulVec_mulVec,vol_odd,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,C]
lemma realSeed_chiral(u:MWfixed):chirality*ᵥ realSeed u=realSeed u:=by
 change chirality*ᵥ left u.val=left u.val
 ext p
 cases p <;>simp [chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,left]
lemma realSeed_real(u:MWfixed):majoranaC (realSeed u)=realSeed u:=by
 change majoranaC (left u.val)=left u.val
 rw [majorana_left,MWfixed_condition]
theorem full_real_positive(R t:ℝ)(p:Seeds)(q:H):
 majoranaC (totalEps R t p q)=totalEps R t p q∧chirality*ᵥ totalEps R t p q=totalEps R t p q:=by
 have L:=both_real_chiral R t _ (realSeed_real p.1) (realSeed_chiral p.1) q
 have Q:=both_real_chiral R t _ (realSeed_real p.2) (realSeed_chiral p.2) q
 unfold totalEps
 exact ⟨by rw [majoranaC_add,L.1,Q.2.2.1],by rw [Matrix.mulVec_add,L.2.1,Q.2.2.2]⟩
theorem full_opposite_eta(R t:ℝ)(p:Seeds)(q:H):
 chirality*ᵥ totalEta R t p q= -(totalEta R t p q):=by
 have L:=both_real_chiral R t _ (realSeed_real p.1) (realSeed_chiral p.1) q
 have Q:=both_real_chiral R t _ (realSeed_real p.2) (realSeed_chiral p.2) q
 unfold totalEta etaLeft etaRight
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,vol_opposite _ L.2.1,vol_opposite _ Q.2.2.2,
 smul_neg,smul_neg,neg_add]
theorem full_time(R t:ℝ)(p:Seeds)(q:H)(j:S32):
 HasDerivAt (fun x=>totalEps R x p q j) ((T*ᵥ totalEta R t p q) j) t:=by
 have A:=time_Left R t (realSeed p.1) q j
 have B:=time_Right R t (realSeed p.2) q j
 unfold totalEps totalEta
 rw [Matrix.mulVec_add,Pi.add_apply]
 exact A.add B
theorem full_sphere(R t:ℝ)(h:R≠0)(p:Seeds){q:H}(hq:‖q‖=1)(i:Fin 3):
 sphereCov R (totalEps R t p) q i=sp i*ᵥ totalEta R t p q:=by
 let F:=epsLeft R t (realSeed p.1)
 let G:=epsRight R t (realSeed p.2)
 have f:DifferentiableAt ℝ F q:=differentiableAt_const _
 have g:DifferentiableAt ℝ G q:=by
  rw [show G=rightLin (wave (alphaR R) t (realSeed p.2)) from epsRight_form _ _ _]
  exact (rightLin _).toContinuousLinearMap.differentiableAt
 change sphereCov R (F+G) q i=_
 unfold sphereCov
 rw [fderiv_add f g]
 simp only [Pi.add_apply,Matrix.mulVec_add]
 have A:=spatial_Left R t h (realSeed p.1) hq i
 have B:=spatial_Right R t h (realSeed p.2) hq i
 change fderiv ℝ F q _+fderiv ℝ G q _+(trueSpin R q i*ᵥ F q+trueSpin R q i*ᵥ G q)=_
 rw [show fderiv ℝ F q (AdS5CFT4.SUSY.Cylinder.atRadius R true i q)+fderiv ℝ G q (AdS5CFT4.SUSY.Cylinder.atRadius R true i q)+(trueSpin R q i*ᵥ F q+trueSpin R q i*ᵥ G q)=sphereCov R F q i+sphereCov R G q i by unfold sphereCov;abel]
 rw [A,B,totalEta,Matrix.mulVec_add]
#print axioms full_real_positive
#print axioms full_opposite_eta
#print axioms full_time
#print axioms full_sphere
end AdS5CFT4.SUSY.IIBSpin.Cylinder
