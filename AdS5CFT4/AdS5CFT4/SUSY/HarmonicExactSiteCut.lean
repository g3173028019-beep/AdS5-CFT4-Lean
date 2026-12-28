import AdS5CFT4.SUSY.HarmonicSiteMark
/-! Exact finite-alphabet calculation for every two-singleton
state with total oscillator budget D. The full tensor square of
the independently marked alphabet can include pairs of total
degree >D; we do not assert that larger rectangle is invariant.
Within the true total-degree shell no physical output is lost. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed HarmonicPair Finset
open scoped Classical BigOperators

lemma phys_coord_zero (o:Occ) (P:¬(weightExp false o=2∧weightExp true o=2))
    (x:PairFock) (H:physical x=x):basis.coord o x=0 := by
  have E:(basis.coord o).comp physical=0 := by
    apply basis.ext
    intro w
    simp only [LinearMap.comp_apply,physical_basis,LinearMap.zero_apply]
    by_cases Q:weightExp false w=2∧weightExp true w=2
    · rw [if_pos Q]
      have J:w≠o:=fun R=>P (R ▸ Q)
      simp [Module.Basis.coord_apply,Module.Basis.repr_self_apply,J,Ne.symm J]
    · rw [if_neg Q,map_zero]
  have J:=LinearMap.congr_fun E x
  simpa only [LinearMap.comp_apply,H,LinearMap.zero_apply] using J

lemma coord_vector_at {K L:ℕ} (M:Mark K L) (o:Occ) (u:LPair K L):
    basis.coord o (vector M u)=if M.read u=o then M.scale u else 0 := by
  simp only [vector,map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  by_cases J:M.read u=o <;> simp [J]

theorem exact_read_bounded (D:ℕ) (x:PairFock) (H:physical x=x) (B:boundedSupport D x):
    x=∑u:LPair (evenCount D) (oddCount D),dual (siteMark D) u x • vector (siteMark D) u := by
  apply basis.repr.injective
  ext o
  change basis.coord o x=basis.coord o _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,coord_vector_at]
  by_cases E:∃u:LPair (evenCount D) (oddCount D),(siteMark D).read u=o
  · obtain ⟨u,J⟩:=E
    have R (w:LPair (evenCount D) (oddCount D)):
        (siteMark D).read w=o ↔ w=u:=by
      rw [←J,(siteMark D).injective.eq_iff]
    simp only [R,mul_ite,mul_zero,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
    change basis.coord o x=((siteMark D).scale u)⁻¹ * basis.coord ((siteMark D).read u) x *
      (siteMark D).scale u
    rw [J]
    field_simp [(siteMark D).nonzero u]
  · have W (u:LPair (evenCount D) (oddCount D)):(siteMark D).read u≠o:=fun J=>E ⟨u,J⟩
    simp only [W,if_false,mul_zero,sum_const_zero]
    by_cases Q:weightExp false o=2∧weightExp true o=2
    · have J:¬degree o≤D :=fun b=>E (complete_legal_pair D o Q b)
      exact B o (by omega)
    · exact phys_coord_zero o Q x H

theorem exact_angular_cut (D:ℕ) (u:LPair (evenCount D) (oddCount D))
    (H:degree ((siteMark D).read u)≤D):
    integratedH (vector (siteMark D) u)=
      ∑v:LPair (evenCount D) (oddCount D),matrixRead (siteMark D) integratedH v u • vector (siteMark D) v := by
  apply exact_read_bounded
  · exact LinearMap.congr_fun integrated_range (vector (siteMark D) u)
  · apply actual_degree_closed
    intro o h
    rw [coord_vector_at]
    have E:(siteMark D).read u≠o:=by intro J;rw [J] at H;omega
    simp [E]

#print axioms exact_read_bounded
#print axioms exact_angular_cut
end AdS5CFT4.SUSY.MarkedAngular
