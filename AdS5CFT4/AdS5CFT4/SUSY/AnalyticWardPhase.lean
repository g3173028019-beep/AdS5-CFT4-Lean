import AdS5CFT4.SUSY.AnalyticWardDictionary

/-! Bonus U(1)_Y selection: actual diagonal automorphism of exterior
coordinates, not an extra exact quantum symmetry postulated for
all correlators. At zero-body order the rescaled solution agrees
with the original. If the supplied Ward problem is covariant
under this rescaling, the checked uniqueness gives the selection
rule. Contact terms and Lagrangian-insertion reduction are not
proved by this argument. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
def diagonalScale(w:I→R):OddVec R I→ₗ[R]OddVec R I where
 toFun x:=fun i=>w i*x i
 map_add':=by intro x y;funext i;exact mul_add (w i) (x i) (y i)
 map_smul':=by intro a x;funext i;change w i*(a*x i)=a*(w i*x i);ring
def phase(w:I→R):Grass R I→ₐ[R]Grass R I:=ExteriorAlgebra.map (diagonalScale w)
lemma scale_basis(w:I→R)(i:I):diagonalScale w (oddBasis (R:=R) i)=w i • oddBasis (R:=R) i:=by
 rw [oddBasis,Pi.basisFun_apply]
 funext j
 change w j*((Pi.single i (1:R):OddVec R I) j)=w i*((Pi.single i (1:R):OddVec R I) j)
 by_cases E:j=i <;>simp [E,Pi.single_apply]

def enum(s:Finset I):Fin s.card→I:=Set.powersetCard.ofFinEmbEquiv.symm ⟨s,rfl⟩
def phaseWeight(w:I→R)(s:Finset I):R:=∏j:Fin s.card,w (enum s j)
lemma phase_basis(w:I→R)(s:Finset I):
 phase w (grassBasis (R:=R) s)=phaseWeight w s • grassBasis (R:=R) s:=by
 unfold grassBasis
 rw [ExteriorAlgebra.basis_apply]
 change phase w (ExteriorAlgebra.ιMulti R s.card (fun j=>oddBasis (R:=R) (enum s j)))=
   phaseWeight w s • ExteriorAlgebra.ιMulti R s.card (fun j=>oddBasis (R:=R) (enum s j))
 rw [phase,ExteriorAlgebra.map_apply_ιMulti]
 have H:(⇑(diagonalScale w) ∘ fun j:Fin s.card=>oddBasis (R:=R) (enum s j))=
   fun j=>w (enum s j) • oddBasis (R:=R) (enum s j):=by
  funext j;exact scale_basis w _
 rw [H,AlternatingMap.map_smul_univ,phaseWeight]
lemma phase_coeff(w:I→R)(f:Grass R I)(s:Finset I):
 coeff (phase w f) s=phaseWeight w s*coeff f s:=by
 conv_lhs=>rw [←basis_sum f]
 unfold coeff
 rw [map_sum]
 simp only [map_smul,phase_basis]
 rw [map_sum]
 change (Finsupp.lapply s : (Finset I →₀ R)→ₗ[R] R)
   (∑t:Finset I,grassBasis.repr (coeff f t • (phaseWeight w t • grassBasis t)))=_
 rw [map_sum]
 change (∑t:Finset I,grassBasis.repr (coeff f t • (phaseWeight w t • grassBasis t)) s)=_
 have E:∀t:Finset I,grassBasis.repr (coeff f t • (phaseWeight w t • grassBasis t)) s=
   if t=s then phaseWeight w t*coeff f t else 0:=by
  intro t
  rw [smul_smul,map_smul]
  change (coeff f t*phaseWeight w t)*(grassBasis.repr (grassBasis t) s)=_
  rw [Module.Basis.repr_self_apply]
  by_cases H:t=s <;>simp [H,mul_comm]
 simp_rw [E]
 simp [coeff]
lemma phase_bottom(w:I→R)(f:Grass R I):coeff (phase w f) ∅=coeff f ∅:=by
 rw [phase_coeff]
 unfold phaseWeight
 letI : IsEmpty (Fin (∅:Finset I).card):=by rw [Finset.card_empty];infer_instance
 rw [Finset.prod_of_isEmpty,one_mul]
lemma enum_mem(s:Finset I)(j:Fin s.card):enum s j∈s:=by
 change _ ∈ (⟨s,rfl⟩:Set.powersetCard I s.card).val
 apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨s,rfl⟩ _).mp
 exact ⟨j,rfl⟩
lemma uniform_weight {s:Finset I}(w:I→R)(a:R)(hw:∀i∈s,w i=a):
 phaseWeight w s=a^s.card:=by
 unfold phaseWeight
 have E:∀j:Fin s.card,w (enum s j)=a:=fun j=>hw _ (enum_mem s j)
 simp [E]
theorem charged_coefficient_zero(w:I→R)(f:Grass R I)(H:phase w f=f)
 (s:Finset I)(h:phaseWeight w s≠1):coeff f s=0:=by
 have E:=phase_coeff w f s
 rw [H] at E
 have z:(phaseWeight w s-1)*coeff f s=0:=by linear_combination -E
 exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr h)

/-- λ has bonus charge +1 and π −1 in the source convention. -/
def bonus {n:ℕ}(e:I≃Bool×Prefix n)(z:R):I→R:=fun i=>if (e i).1 then z⁻¹ else z
theorem pure_lambda4_zero {n:ℕ}(e:I≃Bool×Prefix n)(f:Grass R I)
 (H:phase (bonus e 2) f=f)(s:Finset I)(card:s.card=4)
 (pure:∀i∈s,(e i).1=false):coeff f s=0:=by
 apply charged_coefficient_zero (bonus e 2) f H s
 rw [uniform_weight _ (2:R) (fun i hi=>by simp [bonus,pure i hi]),card]
 norm_num

/-- Given the covariance of the actual differential Ward operators
under the bonus rescaling, body uniqueness prohibits a pure
four-λ insertion component at generic n≤4. This does not assert
the interacting reduction formula or eliminate contact terms. -/
theorem separated_lambda4 {n:ℕ}(h:n≤4)(e:I≃Bool×Prefix n)
 (W:Params K×Params K→Grass K I→+Grass K I)
 (law:LeadingLaw h e W)(f:Grass K I)(hf:∀u,W u f=0)
 (cov:∀u,W u (phase (bonus e 2) f)=0)
 (s:Finset I)(card:s.card=4)(pure:∀i∈s,(e i).1=false):coeff f s=0:=by
 have H:phase (bonus e 2) f=f:=
  actual_same_body h e W law _ _ (phase_bottom _ _) cov hf
 exact pure_lambda4_zero e f H s card pure

#print axioms phase_basis
#print axioms phase_coeff
#print axioms pure_lambda4_zero
#print axioms separated_lambda4
end AdS5CFT4.SUSY.AnalyticWard

