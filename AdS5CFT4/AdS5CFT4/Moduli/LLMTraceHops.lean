import AdS5CFT4.Moduli.LLMSlaterTransitions
/-! Resolution of each fermion (not just the whole sum). For positive
winding, two distinct allowed raises from the same occupation cannot
lead to the same end state. Its unit-normalized measured squared
transition amplitude is the rising factorial, independent of sorting
sign; the sign remains in the amplitude. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Real MeasureTheory Ginibre Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualSchurCrossingParity (landing)
open AdS4CFT3.D4FluxActualDressedAlternantPieri (raise)
open scoped ComplexConjugate BigOperators
def upWeight(n k:ℕ):ℝ:=((n+k).factorial:ℝ)/n.factorial
theorem distinct_rows {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d){i j:Fin N}(ne:i≠j)
    (hi:Valid m d i)(hj:Valid m d j):
    sortedOccupation m d i hi≠sortedOccupation m d j hj:=by
  intro same
  let u:=fill m
  let p:=Tuple.sort (shifted m d i)
  let q:=Tuple.sort (shifted m d j)
  have e:=congrFun (congrArg Subtype.val same) (q.symm i)
  change shifted m d i (p (q.symm i))=shifted m d j (q (q.symm i)) at e
  rw [Equiv.apply_symm_apply] at e
  by_cases s:p (q.symm i)=i
  · rw [s] at e;simp [shifted,raise,ne] at e;omega
  · have bad:(fill m).val (p (q.symm i))=(fill m).val i:=by simpa [shifted,raise,ne,s] using e
    exact s ((fill m).property.injective bad)

theorem single_hop {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d)(i:Fin N)(h:Valid m d i):
    hop (fill m) (sortedOccupation m d i h) d=
      (-1:ℂ)^((landing (fill m) i d).val-i.val)*(metric (sortedOccupation m d i h):ℂ):=by
  classical
  rw [matrix_element,Finset.sum_eq_single i]
  · simp [h]
  · intro j _ ne;by_cases g:Valid m d j <;>simp [g,fun h'↦distinct_rows m hd ne.symm h h']
  · simp
theorem metric_ratio {N:ℕ}(m:GNO N)(d:ℕ)(i:Fin N)(h:Valid m d i):
    metric (sortedOccupation m d i h)=metric (fill m)*upWeight ((fill m).val i) d:=by
  let u:=fill m
  have re:(∏l:Fin N,(((sortedOccupation m d i h).val l).factorial:ℝ))=
      ∏l:Fin N,((shifted m d i l).factorial:ℝ):=Equiv.prod_comp (Tuple.sort _) (fun l:Fin N↦((shifted m d i l).factorial:ℝ))
  have fac(l:Fin N):((shifted m d i l).factorial:ℝ)=((u.val l).factorial:ℝ)*
      (if l=i then upWeight (u.val i) d else 1):=by
    by_cases e:l=i
    · subst l;simp [shifted,raise,upWeight,u];field_simp
    · simp [shifted,raise,e,u]
  unfold metric;rw [re];simp only [fac,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true];ring
def strength {N:ℕ}(u v:Occupation N)(d:ℕ):ℝ:=‖hop u v d‖^2/(metric u*metric v)
theorem oscillator_strength {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d)(i:Fin N)(h:Valid m d i):
    strength (fill m) (sortedOccupation m d i h) d=upWeight ((fill m).val i) d:=by
  unfold strength;rw [single_hop m hd i h]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (metric_pos _)]
  have hp:=metric_pos (fill m)
  have hu:0<upWeight ((fill m).val i) d:=by unfold upWeight;positivity
  rw [metric_ratio];field_simp

/-- For an occupied initial sea the Pauli tests only whether the
target level was occupied *before* the raising. -/
theorem vacancy {N:ℕ}(m:GNO N){d:ℕ}(hd:0<d)(i:Fin N):
    Valid m d i ↔ (fill m).val i+d ∉Set.range (fill m).val:=by
  constructor
  · intro h ex;obtain ⟨j,hj⟩:=ex
    have ej:j≠i:=by intro e;subst j;omega
    have eq:shifted m d i j=shifted m d i i:=by simpa [shifted,raise,ej] using hj
    exact ej (h eq)
  · intro vac j k e
    by_cases a:j=i <;>by_cases b:k=i
    · exact a.trans b.symm
    · subst j;exact False.elim (vac ⟨k,by simpa [shifted,raise,b] using e.symm⟩)
    · subst k;exact False.elim (vac ⟨j,by simpa [shifted,raise,a] using e⟩)
    · exact (fill m).property.injective (by simpa [shifted,raise,a,b] using e)
#print axioms oscillator_strength
#print axioms vacancy
end AdS5CFT4.Moduli.LLM.Edge
