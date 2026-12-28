import AdS5CFT4.Protected.S5FinitePointPacket
import AdS5CFT4.Protected.S5SpectralFischerDecomposition

/-! A true angular projection of a product, not an imposed R-channel
selection rule. The original compact measured projector acts on any
Cartesian homogeneous polynomial. Actual Fischer splitting supplies
a polynomial in the projected harmonic layer; lower powers of the
radius restrict to one without changing the boundary packet. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MeasureTheory RoundFive RoundFive.GeneralMoment KK.Polarization MvPolynomial TenGreen.Zonal S5Spectral
open scoped Classical ComplexConjugate
abbrev H(j:ℕ):=S5Spectral.Harmonic j

def angularProjectRead(j:ℕ)(F:P)(s:S):ℂ:=
 ∫t:S,conj (projector s t (j+2))*eval (real6 t) F ∂angular

lemma angularProject_integrable(j:ℕ)(F:P)(s:S):
 Integrable (fun t:S=>conj (projector s t (j+2))*eval (real6 t) F) angular:=by
 have H:Continuous (fun t:S=>projector s t (j+2)):=by
  unfold projector
  simp_rw [←evalCF_at]
  exact continuous_const.mul (evalCF _).continuous
 have Q:Continuous (fun t:S=>eval (real6 t) F):=by simp_rw [←evalCF_at];exact (evalCF F).continuous
 exact ((Complex.continuous_conj.comp H).mul Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma project_add(j:ℕ)(F G:P)(s:S):angularProjectRead j (F+G) s=angularProjectRead j F s+angularProjectRead j G s:=by
 unfold angularProjectRead;simp only [map_add,mul_add]
 exact integral_add (angularProject_integrable j F s) (angularProject_integrable j G s)

lemma project_radial(j:ℕ)(F:P)(s:S):angularProjectRead j (F*radiusSq) s=angularProjectRead j F s:=by
 unfold angularProjectRead;simp [true_radius_eval]
lemma project_hom_harm(j d:ℕ)(F:P)(h:F.IsHomogeneous d)(L:lap F=0):
 ∃A:H j,∀s:S,eval (real6 s) A.val.val=angularProjectRead j F s:=by
 by_cases e:d=j+2
 · subst d
   refine ⟨⟨⟨F,h⟩,Subtype.ext L⟩,?_⟩
   intro s;unfold angularProjectRead;rw [projector_all_degrees _ _ _ _ h L,if_pos rfl]
 · refine ⟨0,?_⟩
   intro s;unfold angularProjectRead;rw [projector_all_degrees _ _ _ _ h L,if_neg e];simp

theorem actual_project_exists(j d:ℕ)(F:P)(h:F.IsHomogeneous d):
 ∃A:H j,∀s:S,eval (real6 s) A.val.val=angularProjectRead j F s:=by
 induction d using Nat.strong_induction_on generalizing F with
 | _ d IH=>
   rcases d with _|_|d
   · exact project_hom_harm _ _ _ h (harmonic_low _ _ h (by omega))
   · exact project_hom_harm _ _ _ h (harmonic_low _ _ h (by omega))
   · let f:Shell (d+2):=⟨F,h⟩
     have E:=genuine_fischer d f
     obtain ⟨A,hA⟩:=project_hom_harm j (d+2) (harmonicPart d f).val (harmonicPart d f).property E.2
     obtain ⟨B,hB⟩:=IH d (by omega) (tracePart d f).val (tracePart d f).property
     refine ⟨A+B,?_⟩
     intro s
     have Q:F=(harmonicPart d f).val+(tracePart d f).val*radiusSq:=congrArg Subtype.val E.1
     rw [Q,project_add,project_radial]
     change eval (real6 s) (A.val.val+B.val.val)=_
     rw [map_add,hA,hB]

def angularProduct(j i l:ℕ)(A:H i)(B:H l):H j:=
 Classical.choose (actual_project_exists j (i+2+(l+2)) (A.val.val*B.val.val) (A.val.property.mul B.val.property))

theorem angularProduct_read(j i l:ℕ)(A:H i)(B:H l)(s:S):
 eval (real6 s) (angularProduct j i l A B).val.val=
 ∫t:S,conj (projector s t (j+2))*(eval (real6 t) A.val.val*eval (real6 t) B.val.val) ∂angular:=by
 have E:eval (real6 s) (angularProduct j i l A B).val.val=angularProjectRead j (A.val.val*B.val.val) s:=Classical.choose_spec (actual_project_exists j (i+2+(l+2)) (A.val.val*B.val.val) (A.val.property.mul B.val.property)) s
 rw [E,angularProjectRead]
 simp only [map_mul]

#print axioms actual_project_exists
#print axioms angularProduct_read
end AdS5CFT4.Protected.ThreeEdgeAngular
