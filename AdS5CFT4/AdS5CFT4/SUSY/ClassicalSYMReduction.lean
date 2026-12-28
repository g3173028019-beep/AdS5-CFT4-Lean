import AdS5CFT4.SUSY.ClassicalSYMVariation
import AdS5CFT4.Gauge.Noether

/-! Connect the actual for-all finite-color double supersymmetry
variation to the already checked four-dimensional gauge connection
and six scalar fields. The internal derivative slots are zero;
they are not physical spacetime coordinates. A constant translation
vector plus the infinitesimal gauge change −D(v·C) exactly equals
the computed contraction v^j H_{ji}. This uses no bosonic field
equation. Gaugino closure/full Fierz and QFT remain separate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin

def labelEquiv:I10≃AdS5CFT4.Gauge.Label where
 toFun:=Sum.elim (fun j=>Fin.lastCases (Sum.inr 0) (fun μ=>Sum.inl μ) j)
    (fun j=>Sum.inr j.succ)
 invFun:=Sum.elim (fun μ=>Sum.inl μ.castSucc)
    (fun j=>Fin.cases (Sum.inl (Fin.last 4)) (fun k=>Sum.inr k) j)
 left_inv:=by rintro (j|j) <;>fin_cases j <;>decide
 right_inv:=by rintro (j|j) <;>fin_cases j <;>decide

section Color
open AdS5CFT4.Gauge
variable {R:Type*}[CommRing R][Algebra ℂ R]{N:ℕ}

lemma tensor_diag(p:Chart R)(C:Bosons N R)(j:Label):tensor p C j j=0:=by simp [tensor,bracket]

def translation(p:Chart R)(C:Bosons N R)(v:Label→R)(i:Label):Colour N R:=
 ∑μ:Space,v (.inl μ) • entryD p μ (C i)
def gaugeParameter(C:Bosons N R)(v:Label→R):Colour N R:=
 ∑j:Label,v j • C j

theorem translation_plus_gauge(p:Chart R)(C:Bosons N R)(v:Label→R)
 (const:∀μ j,p.partialD μ (v j)=0)(i:Label):
 (∑j:Label,v j • tensor p C j i)=translation p C v i-coupled p C i (gaugeParameter C v):=by
 have H(j:Label):tensor p C j i=slotD p j (C i)-coupled p C i (C j):=by
  unfold tensor coupled bracket;abel
 simp_rw [H,smul_sub,Finset.sum_sub_distrib]
 unfold translation gaugeParameter
 rw [coupled_sum]
 simp_rw [coupled_smul_const p C i _ (fun μ=>const μ _)]
 rw [Fintype.sum_sum_type (f:=fun j:Label=>v j • slotD p j (C i))]
 simp [slotD]

def physicalV(ε η:V32)(j:Label):R:=algebraMap ℂ R (velocity ε η (labelEquiv.symm j))

theorem actual_reduced_closure(p:Chart R)(C:Bosons N R)(ε η:V32)
 (constants:∀μ:Space,∀z:ℂ,p.partialD μ (algebraMap ℂ R z)=0)(i:I10):
 oddBracket ε η (fun j k=>tensor p C (labelEquiv j) (labelEquiv k)) i=
   translation p C (physicalV ε η) (labelEquiv i)-
   coupled p C (labelEquiv i) (gaugeParameter C (physicalV ε η)):=by
 rw [gauge_field_closes ε η _ (fun j k=>tensor_skew p C (labelEquiv k) (labelEquiv j)) (fun j=>tensor_diag p C _)]
 rw [←translation_plus_gauge p C (physicalV ε η) (fun μ j=>constants μ _) (labelEquiv i)]
 unfold physicalV
 simp_rw [IsScalarTower.algebraMap_smul]
 have H:=Equiv.sum_comp labelEquiv (fun j:Label=>velocity ε η (labelEquiv.symm j) • tensor p C j (labelEquiv i))
 simpa using H

/-- In an honest polynomial chart all the constant-scalar
hypotheses of closure are independently checked. -/
theorem polynomial_actual_closure(C:Bosons N (MvPolynomial Space ℂ))(ε η:V32)(i:I10):
 oddBracket ε η (fun j k=>tensor (polynomialChart ℂ) C (labelEquiv j) (labelEquiv k)) i=
   translation (polynomialChart ℂ) C (physicalV ε η) (labelEquiv i)-
   coupled (polynomialChart ℂ) C (labelEquiv i) (gaugeParameter C (physicalV ε η)):=by
 apply actual_reduced_closure
 intro μ z
 change MvPolynomial.pderiv μ (MvPolynomial.C z)=0
 simp

theorem actual_scalar_closure(p:Chart R)(B:Connection N R)(Y:ScalarLabel→Colour N R)(ε η:V32)
 (const:∀μ:Space,∀z:ℂ,p.partialD μ (algebraMap ℂ R z)=0)(a:ScalarLabel):
 oddBracket ε η (fun j k=>tensor p (pack B Y) (labelEquiv j) (labelEquiv k)) (labelEquiv.symm (.inr a))=
 (∑μ:Space,physicalV (R:=R) ε η (.inl μ) • entryD p μ (Y a))-
 bracket (Y a) (gaugeParameter (pack B Y) (physicalV ε η)):=by
 rw [actual_reduced_closure p _ ε η const,Equiv.apply_symm_apply]
 rw [coupled_internal]
 rfl

#print axioms translation_plus_gauge
#print axioms polynomial_actual_closure
#print axioms actual_scalar_closure
end Color
end AdS5CFT4.SUSY.ClassicalSYM
