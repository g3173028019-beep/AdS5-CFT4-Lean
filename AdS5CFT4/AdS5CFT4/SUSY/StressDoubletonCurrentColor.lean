import AdS5CFT4.SUSY.StressDoubletonCurrentRead
import AdS5CFT4.SUSY.DoubleQAdjointCasimir
/-! The selected two-charge current is a physical cyclic finite-N
free color bilinear. Reuses the measured adjoint Casimir, no new
color sum or asserted interacting current normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential
lemma even_Y:parityOp Y=Y:=by
 rw [y_occ,map_smul,parity_read]
 have H:shiftedLabels.card=2:=by decide
 simp [shiftedOcc,H]
lemma even_DY:parityOp DY=DY:=by
 rw [dy_occ,map_smul,parity_read]
 have H:shiftedLabels.card=2:=by decide
 simp [dyOcc,H]
lemma even_DZ:parityOp DZ=DZ:=by
 rw [dz_occ,parity_read]
 simp [dzOcc,labels_card]
lemma swap_even(u v:Fock)(hu:parityOp u=u)(hv:parityOp v=v):
 gradedSwap (u ⊗ₜ[ℂ] v)=v ⊗ₜ[ℂ] u:=by
 rw [gradedSwap_eigen false false _ _ (by simpa [paritySign] using hu) (by simpa [paritySign] using hv)]
 simp [swapSign]
lemma swap_odd(u v:Fock)(hu:parityOp u= -u)(hv:parityOp v= -v):
 gradedSwap (u ⊗ₜ[ℂ] v)= -(v ⊗ₜ[ℂ] u):=by
 have U:parityOp u=paritySign true • u:=hu.trans (neg_one_smul ℂ u).symm
 have V:parityOp v=paritySign true • v:=hv.trans (neg_one_smul ℂ v).symm
 rw [gradedSwap_eigen true true u v U V]
 exact neg_one_smul ℂ _
theorem actual_current_swap:gradedSwap currentPrimary=currentPrimary:=by
 rw [actual_primary_combination]
 simp only [map_add,map_sub,map_smul,swap_even DY Z even_DY Z_even,
   swap_even Z DY Z_even even_DY,swap_even DZ Y even_DZ even_Y,
   swap_even Y DZ even_Y even_DZ,swap_odd leftF rightF left_odd right_odd,
   swap_odd rightF leftF right_odd left_odd]
 have H:Z ⊗ₜ[ℂ] DY+DY ⊗ₜ[ℂ] Z-Y ⊗ₜ[ℂ] DZ-DZ ⊗ₜ[ℂ] Y=
     DY ⊗ₜ[ℂ] Z+Z ⊗ₜ[ℂ] DY-DZ ⊗ₜ[ℂ] Y-Y ⊗ₜ[ℂ] DZ:=by abel
 rw [H]
 abel
lemma legal_Y:central Y=0:=by
 rw [y_occ,map_smul,central_read]
 have H:shiftedLabels.card=2:=by decide
 rw [(charge_zero_iff _ _).mpr (by simp [shiftedOcc,legal,na,nb,H]),zero_smul,smul_zero]
lemma legal_DY:central DY=0:=by
 rw [dy_occ,map_smul,central_read]
 have H:shiftedLabels.card=2:=by decide
 rw [(charge_zero_iff _ _).mpr (by simp [dyOcc,legal,na,nb,H,aStep,bStep,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply]),zero_smul,smul_zero]
lemma legal_DZ:central DZ=0:=by
 rw [dz_occ,central_read]
 rw [(charge_zero_iff _ _).mpr (by simp [dzOcc,legal,na,nb,labels_card,aStep,bStep,Fin.sum_univ_two,Finsupp.add_apply,Finsupp.single_apply]),zero_smul]
lemma legal_left:central leftF=0:=by
 rw [left_occ,map_smul,central_read]
 have H:leftLabels.card=1:=by decide
 rw [(charge_zero_iff _ _).mpr (by simp [leftOcc,legal,na,nb,H,aStep,Fin.sum_univ_two,Finsupp.single_apply]),zero_smul,smul_zero]
lemma legal_right:central rightF=0:=by
 rw [right_occ,map_smul,central_read]
 have H:rightLabels.card=3:=by decide
 rw [(charge_zero_iff _ _).mpr (by simp [rightOcc,legal,na,nb,H,bStep,Fin.sum_univ_two,Finsupp.single_apply]),zero_smul,smul_zero]
theorem actual_current_central:cLeft currentPrimary=0∧cRight currentPrimary=0:=by
 constructor <;>rw [actual_primary_combination] <;>
 simp [map_add,map_sub,map_smul,cLeft_read,cRight_read,Z_physical,legal_Y,legal_DY,legal_DZ,legal_left,legal_right]
def colorCurrent{N:ℕ}(hN:0<N):ColorDouble N:=currentPrimary ⊗ₜ[ℂ] adjCasimir hN
theorem colorCurrent_physical{N:ℕ}(hN:0<N):colorPhysical (actualSU N) (colorCurrent hN):=by
 refine ⟨?_,?_,?_,?_⟩
 · rw [colorCurrent,letterLift_read,actual_current_central.1,TensorProduct.zero_tmul]
 · rw [colorCurrent,letterLift_read,actual_current_central.2,TensorProduct.zero_tmul]
 · rw [colorCurrent,totalSwap_read,actual_current_swap,adjCasimir_swap]
 · intro g hg
   rw [colorCurrent,gaugeAct_read,adjCasimir_conj]
def readCurrentColor(N:ℕ):ColorDouble N→ₗ[ℂ] ColorPair N:=
 (TensorProduct.lid ℂ (ColorPair N)).toLinearMap.comp
  (TensorProduct.map (doubleCoord (leftOcc,rightOcc)) LinearMap.id)
theorem read_colorCurrent{N:ℕ}(hN:0<N):readCurrentColor N (colorCurrent hN)= -(ε1*ε2) • adjCasimir hN:=by
 simp [readCurrentColor,colorCurrent,current_coordinate]
theorem physical_color_nonzero{N:ℕ}(hN:0<N)(i j:Fin N)(hne:i≠j):colorCurrent hN≠0:=by
 intro H
 have E:=read_colorCurrent hN
 rw [H,map_zero] at E
 exact (smul_eq_zero.mp E.symm).elim
  (fun h=>(mul_ne_zero eps_ne.1 eps_ne.2.1) (by simpa using h))
  (fun h=>adjCasimir_nonzero hN i j hne h)
#print axioms actual_current_swap
#print axioms colorCurrent_physical
#print axioms physical_color_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
