import AdS5CFT4.Localization.LensPrimitiveFlat
/-! Original adjoint color monomials for an actual primitive
almost-commuting unitary pair. The two finite adjoint actions
are simultaneously diagonalized; conjugation by either holonomy
preserves the trace Gram, giving exact orthogonality of their
distinct joint characters. -/
open Matrix Complex Module Finset
open scoped ComplexConjugate BigOperators
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open BetaMatrix BetaOrbit BetaMoment

def monomial{d:ℕ}(g h:MatC d)(p:Fin d × Fin d):MatC d:=g^p.1.val*h^p.2.val
lemma sim_g{d:ℕ}(g h:MatC d){q:ℂ}(G:twoSidedUnitary g)(R:g*h=q •(h*g)):
    sim g gᴴ h=q •h:=by rw [sim,R,Matrix.smul_mul,Matrix.mul_assoc,G.1,mul_one]
lemma sim_h{d:ℕ}(g h:MatC d){q:ℂ}(Q:q≠0)(H:twoSidedUnitary h)(R:g*h=q •(h*g)):
    sim h hᴴ g=q⁻¹ •g:=by
  have E:h*g=q⁻¹ •(g*h):=by rw [R,smul_smul,inv_mul_cancel₀ Q,one_smul]
  rw [sim,E,Matrix.smul_mul,Matrix.mul_assoc,H.1,mul_one]
theorem adjoint_g{d:ℕ}(g h:MatC d){q:ℂ}(G:twoSidedUnitary g)(R:g*h=q •(h*g))(p:Fin d×Fin d):
    sim g gᴴ (monomial g h p)=q^p.2.val •monomial g h p:=by
  unfold monomial
  rw [sim_mul _ _ _ _ G.2,sim_pow G g,sim_pow G h,sim_self G,sim_g g h G R,smul_pow,Matrix.mul_smul]
theorem adjoint_h{d:ℕ}(g h:MatC d){q:ℂ}(Q:q≠0)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(p:Fin d×Fin d):
    sim h hᴴ (monomial g h p)=(q⁻¹)^p.1.val •monomial g h p:=by
  unfold monomial
  rw [sim_mul _ _ _ _ H.2,sim_pow H g,sim_pow H h,sim_self H,sim_h g h Q H R,smul_pow,Matrix.smul_mul]
lemma unit_monomial{d:ℕ}(g h:MatC d)(G:twoSidedUnitary g)(H:twoSidedUnitary h)(p:Fin d×Fin d):
    twoSidedUnitary (monomial g h p):=unit_product (unit_pow G _) (unit_pow H _)
def pairing{d:ℕ}(A B:MatC d):ℂ:=trace (Aᴴ*B)
lemma trace_similarity{d:ℕ}(U A:MatC d)(U0:twoSidedUnitary U):
    trace (sim U Uᴴ A)=trace A:=by rw [sim,Matrix.trace_mul_cycle,U0.2,one_mul]
lemma adjoint_conj{d:ℕ}(U A:MatC d):
    (sim U Uᴴ A)ᴴ=sim U Uᴴ Aᴴ:=by
  unfold sim
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
lemma pairing_similarity{d:ℕ}(U A B:MatC d)(U0:twoSidedUnitary U):
    pairing (sim U Uᴴ A) (sim U Uᴴ B)=pairing A B:=by
  unfold pairing
  rw [adjoint_conj,←sim_mul _ _ _ _ U0.2,trace_similarity U _ U0]
lemma pairing_scale{d:ℕ}(A B:MatC d)(z w:ℂ):
    pairing (z •A) (w •B)=conj z*w*pairing A B:=by
  unfold pairing
  rw [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul]
  simp [Complex.star_def,smul_eq_mul,mul_comm w]
lemma pairing_eigen{d:ℕ}(U A B:MatC d)(U0:twoSidedUnitary U){z w:ℂ}
    (E:sim U Uᴴ A=z •A)(F:sim U Uᴴ B=w •B)(Z:‖z‖=1)(D:z≠w):
    pairing A B=0:=by
  have H:=pairing_similarity U A B U0
  rw [E,F,pairing_scale] at H
  by_contra N
  have C:conj z*w=1:=mul_right_cancel₀ N (H.trans (one_mul _).symm)
  have J:=congrArg (fun a:ℂ↦z*a) C
  rw [←mul_assoc,scalar_unit Z,one_mul,mul_one] at J
  exact D J.symm
theorem color_gram{d:ℕ}(D:0<d)(g h:MatC d){q:ℂ}(Q:IsPrimitiveRoot q d)
    (G:twoSidedUnitary g)(H:twoSidedUnitary h)(R:g*h=q •(h*g))(p s:Fin d×Fin d):
    pairing (monomial g h p) (monomial g h s)=if p=s then (d:ℂ) else 0:=by
  by_cases E:p=s
  · subst s
    rw [if_pos rfl,pairing,(unit_monomial g h G H p).2,Matrix.trace_one,Fintype.card_fin]
  · rw [if_neg E]
    by_cases B:p.2=s.2
    · have A:p.1≠s.1:=by intro U;exact E (Prod.ext U B)
      apply pairing_eigen h _ _ H (adjoint_h g h (Q.ne_zero D.ne') H R p) (adjoint_h g h (Q.ne_zero D.ne') H R s)
      · rw [norm_pow,primitive_norm D Q.inv,one_pow]
      · intro J
        exact A (Fin.ext (Q.inv.pow_inj p.1.isLt s.1.isLt J))
    · apply pairing_eigen g _ _ G (adjoint_g g h G R p) (adjoint_g g h G R s)
      · rw [norm_pow,primitive_norm D Q,one_pow]
      · intro J
        exact B (Fin.ext (Q.pow_inj p.2.isLt s.2.isLt J))
#print axioms adjoint_g
#print axioms adjoint_h
#print axioms color_gram
end AdS5CFT4.Localization.LensPrimitive
