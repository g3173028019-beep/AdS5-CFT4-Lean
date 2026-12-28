import AdS5CFT4.Protected.S5ActualProductProjection

/-! Exact finite angular completeness for polynomial data. A real
Fischer trace decomposition is iterated and the actual radius is one,
so a degree-D polynomial has only genuine spherical harmonics of
degree ≤D. We retain degrees 0 and 1, separately from the SU(N)
primitive single-particle layer. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.AngularSewing
open MvPolynomial Finset RoundFive KK.Polarization S5Spectral
open scoped Classical

def Valid(D:ℕ)(A:ℕ→P):Prop:=
 (∀j,(A j).IsHomogeneous j ∧ lap (A j)=0) ∧ (∀j,D<j→A j=0)
def Reads(D:ℕ)(A:ℕ→P)(F:P):Prop:=
 ∀s:S,eval (real6 s) F=∑ j∈range (D+1),eval (real6 s) (A j)

lemma harmonic_singleton(D:ℕ)(F:P)(h:F.IsHomogeneous D)(L:lap F=0):
 ∃A:ℕ→P,Valid D A∧Reads D A F:=by
 let A:=fun j:ℕ=>if j=D then F else (0:P)
 refine ⟨A,⟨?_,?_⟩,?_⟩
 · intro j
   by_cases e:j=D
   · subst j;simpa [A] using And.intro h L
   · simp [A,e,isHomogeneous_zero]
 · intro j hj;simp [A,show j≠D by omega]
 · intro s
   symm
   rw [sum_eq_single D]
   · simp [A]
   · intro j hj e;simp [A,e]
   · simp

theorem actual_finite_harmonics(D:ℕ)(F:P)(h:F.IsHomogeneous D):
 ∃A:ℕ→P,Valid D A∧Reads D A F:=by
 induction D using Nat.strong_induction_on generalizing F with
 | _ D IH=>
   rcases D with _|_|d
   · exact harmonic_singleton _ _ h (harmonic_low _ _ h (by omega))
   · exact harmonic_singleton _ _ h (harmonic_low _ _ h (by omega))
   · let f:Shell (d+2):=⟨F,h⟩
     let H: P:=(harmonicPart d f).val
     let R: P:=(tracePart d f).val
     have E:=genuine_fischer d f
     obtain ⟨A,V,U⟩:=IH d (by omega) R (tracePart d f).property
     let B:=fun j:ℕ=>if j=d+2 then H else A j
     refine ⟨B,⟨?_,?_⟩,?_⟩
     · intro j
       by_cases e:j=d+2
       · subst j
         rw [show B (d+2)=H by simp [B]]
         exact ⟨(harmonicPart d f).property,E.2⟩
       · simpa [B,e] using V.1 j
     · intro j hj
       simp only [B,if_neg (show j≠d+2 by omega)]
       exact V.2 j (by omega)
     · intro s
       have Q:F=H+R*radiusSq:=congrArg Subtype.val E.1
       rw [Q,map_add,map_mul,true_radius_eval,mul_one,U s]
       have G:∑ j∈range (d+1),eval (real6 s) (B j)=∑ j∈range (d+1),eval (real6 s) (A j):=by
        apply sum_congr rfl;intro j hj;simp [B,show j≠d+2 by have:=mem_range.mp hj;omega]
       have Z:A (d+1)=0:=V.2 _ (by omega)
       conv_rhs=>rw [show d+2+1=(d+1)+1+1 by omega,sum_range_succ,sum_range_succ,G]
       simp [B,show d+1≠d+2 by omega,Z,add_comm]

theorem raise_cutoff{D M:ℕ}(h:D≤M)(A:ℕ→P)(F:P)(V:Valid D A)(R:Reads D A F):
 Valid M A∧Reads M A F:=by
 refine ⟨⟨V.1,fun j hj=>V.2 j (by omega)⟩,?_⟩
 intro s
 rw [R s]
 apply sum_subset
 · exact range_mono (by omega)
 · intro j hj hnot
   have J:D<j:=by simp only [mem_range,not_lt] at hnot;omega
   simp [V.2 j J]

#print axioms actual_finite_harmonics
#print axioms raise_cutoff
end AdS5CFT4.Protected.RoundFive.AngularSewing
