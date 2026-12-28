import AdS5CFT4.Gauge.TensorHorizonJets
/-! Local regular Taylor continuation at actual Matsubara resonances.
Exactly the degenerate row is unaffected by the next coefficient.
For every later row one can extend the Taylor jet without changing
earlier coefficients. This is a finite-order formal continuation
theorem (no global poles or analytic radius claimed). -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
theorem new_coefficient_response {m r:ℕ} (p:r≤m) (q κ c:ℂ):
    coeff r (residual q κ (monomial (m+1) c))=
      if r=m then indicial q m*c else 0:=by
  have p':r<m+1:=by omega
  rw [residual_coeff,lower_monomial_zero p',add_zero,coeff_monomial]
  by_cases e:r=m
  · subst r;simp
  · have n:r+1≠m+1:=by omega
    simp [n,e]
theorem extend_off_resonance (q κ:ℂ) (m:ℕ) (Y:ℂ⟦X⟧)
    (nz:indicial q m≠0) (previous:∀r<m,coeff r (residual q κ Y)=0):
    ∃Z:ℂ⟦X⟧,(∀r≤m,coeff r (residual q κ Z)=0) ∧ (∀r≤m,coeff r Z=coeff r Y):=by
  let c:ℂ:=-coeff m (residual q κ Y)/indicial q m
  let Z:=Y+monomial (m+1) c
  refine ⟨Z,?_,?_⟩
  · intro r hr
    unfold Z
    rw [residual_add,map_add,new_coefficient_response hr]
    by_cases e:r=m
    · subst r;rw [if_pos rfl]
      unfold c;field_simp [nz] <;>ring
    · rw [if_neg e,add_zero,previous r (lt_of_le_of_ne hr e)]
  · intro r hr
    unfold Z
    rw [map_add,coeff_monomial,if_neg (show r≠m+1 by omega),add_zero]
theorem resonant_jet_continuation {n:ℕ} (hn:0<n) (κ:ℂ) (a:Fin n→ℂ)
    (E:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n a))=0) (next:ℂ) (d:ℕ):
    ∃Y:ℂ⟦X⟧,(∀r<n+d,coeff r (residual (horizonQ n) κ Y)=0) ∧
      (∀i:Fin n,coeff i Y=a i) ∧ coeff n Y=next:=by
  induction d with
  | zero =>
    let Y:=jet n a+monomial n next
    refine ⟨Y,?_,?_,?_⟩
    · intro r hr
      have h:r<n:=by simpa using hr
      unfold Y
      rw [residual_add,map_add]
      have a0:=E ⟨r,h⟩
      have z:=nth_coefficient_free hn κ next (⟨r,h⟩:Fin n)
      change coeff r (residual (horizonQ n) κ (jet n a))=0 at a0
      change coeff r (residual (horizonQ n) κ (monomial n next))=0 at z
      rw [a0,z,add_zero]
    · intro i;unfold Y
      rw [map_add,coeff_monomial,if_neg i.isLt.ne,add_zero,jet_coeff]
    · unfold Y jet
      rw [map_add,coeff_monomial_same,map_sum]
      have z:(∑j:Fin n,coeff n (C (a j)*monomial j 1))=0:=Finset.sum_eq_zero (fun j _=>by
        rw [coeff_C_mul,coeff_monomial,if_neg j.isLt.ne.symm,mul_zero])
      rw [z,zero_add]
  | succ d ih =>
    obtain ⟨Y,E,A,B⟩:=ih
    have nz:indicial (horizonQ n) (n+d)≠0:=by
      intro e
      have z: n+d+1=n:=(indicial_matsubara n (n+d)).mp e
      omega
    obtain ⟨Z,F,G⟩:=extend_off_resonance (horizonQ n) κ (n+d) Y nz E
    refine ⟨Z,?_,?_,?_⟩
    · intro r hr;exact F r (by omega)
    · intro i
      have hi:i.val≤n+d:=by have z:=i.isLt;omega
      exact (G i hi).trans (A i)
    · exact (G n (by omega)).trans B
#print axioms extend_off_resonance
#print axioms resonant_jet_continuation
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

