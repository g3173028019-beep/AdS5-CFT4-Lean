import AdS5CFT4.SUSY.InternalThreeHodge
import AdS5CFT4.Protected.IIBInternalTwoFormAmbient
/-! Actual ambient constant 3-form contraction into a tangential
two-form on the unit sphere. The six axial samples already
separate all twenty constant directions, hence also either
ten-dimensional complex Hodge eigenspace. This is an independent
rank bridge to the lowest internal IIB two-form angular sector.
The all-direction sphere curl spectrum is not inferred from rank. -/
noncomputable section
namespace AdS5CFT4.SUSY.InternalThree
open Finset Set Set.powersetCard
open AdS5CFT4.Protected.KK.InternalTwo (Chart6 basis6 linC linC_basis)
def orderedSign(i j k:Axis):ℂ:=
 (if j < i then -1 else 1)*(if k < i then -1 else 1)*(if k < j then -1 else 1)
lemma orderedSign_ne(i j k:Axis):orderedSign i j k≠0:=by
 unfold orderedSign
 split <;> split <;> split <;>norm_num
def coefficient(C:Form)(i j k:Axis):ℂ:=
 if h:({i,j,k}:Finset Axis).card=3 then orderedSign i j k*C ⟨{i,j,k},h⟩ else 0
def radialTwo(C:Form)(X:Chart6)(j k:Axis):ℂ:=linC (fun i=>coefficient C i j k) X
theorem measured_axis(C:Form)(i j k:Axis):
 radialTwo C (basis6 i) j k=coefficient C i j k:=
 linC_basis _ _
theorem actual_axial_geometry(i j k:Axis)(hij:i≠j)(hik:i≠k):
 (∑a:Axis,basis6 i a*basis6 i a)=1 ∧
 (∑a:Axis,basis6 i a*basis6 j a)=0 ∧
 (∑a:Axis,basis6 i a*basis6 k a)=0:=by
 simp [basis6,mul_ite,ite_mul,hij,hik,eq_comm]
theorem actual_direction_inj(C D:Form)
 (h:∀i j k:Axis,i ≠ j → i ≠ k → j ≠ k → radialTwo C (basis6 i) j k=radialTwo D (basis6 i) j k):C=D:=by
 funext J
 obtain ⟨i,j,k,hij,hik,hjk,E⟩:=Finset.card_eq_three.mp J.property
 have K:({i,j,k}:Finset Axis).card=3:=by rw [←E];exact J.property
 have E':(⟨{i,j,k},K⟩:Triple)=J:=Subtype.ext E.symm
 have H:=h i j k hij hik hjk
 rw [measured_axis,measured_axis] at H
 simp only [coefficient,K,dif_pos,E'] at H
 exact mul_left_cancel₀ (orderedSign_ne i j k) H
theorem physical_eigen_directions(e:ℂ)(he:e*e= -1):
 Module.finrank ℂ (eig e)=10 ∧
 (∀C D:eig e,(∀i j k:Axis,i ≠ j → i ≠ k → j ≠ k → 
 radialTwo C.val (basis6 i) j k=radialTwo D.val (basis6 i) j k)→C=D):=by
 refine ⟨actual_ten e he,?_⟩
 intro C D h
 apply Subtype.ext
 exact actual_direction_inj _ _ h
#print axioms measured_axis
#print axioms actual_axial_geometry
#print axioms physical_eigen_directions
end AdS5CFT4.SUSY.InternalThree
