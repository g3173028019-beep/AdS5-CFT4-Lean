import AdS5CFT4.Moduli.CoulombSoftRoot
/-! Canonical kinetic normalization of the actual selected scalar mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.SoftRoot
open Matrix Finset StaticForce
open scoped BigOperators ComplexConjugate Matrix
theorem actual_kinetic {N:ℕ}{g:ℝ}(gp:0<g){a b:Fin N}(ab:a≠b)
 (u:RealSix)(U:massSq u=1)(w:ℂ):
 (∑I,((heavy g a b u w I)ᴴ*heavy g a b u w I).trace.re)/(2*g^2)=Complex.normSq w:=by
 simp only [trace_adjoint_mul_self,Complex.ofReal_re,frobeniusSq]
 have S:(∑I,∑i,∑j,Complex.normSq (heavy g a b u w I j i))=
   ∑i,∑j,rootNormSq (fun I=>heavy g a b u w I i j):=by
  rw [sum_comm]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  rfl
 rw [S]
 simp_rw [heavy_norm,U,mul_one,rawRoot_entry ab,apply_ite Complex.normSq,Complex.normSq_conj,Complex.normSq_zero]
 have E(i j:Fin N):(g^2*(if i=a ∧ j=b then Complex.normSq w else if i=b ∧ j=a then Complex.normSq w else 0))=
  (if i=a ∧ j=b then g^2*Complex.normSq w else 0)+(if i=b ∧ j=a then g^2*Complex.normSq w else 0):=by
  by_cases h:i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩:=h;simp [ab,ab.symm]
  · simp [h]
 simp_rw [E,sum_add_distrib,ite_and,sum_ite_irrel,sum_ite_eq',mem_univ,ite_true,sum_const_zero]
 simp
 field_simp [gp.ne'] <;> ring

#print axioms actual_kinetic
end AdS5CFT4.Moduli.SoftRoot
