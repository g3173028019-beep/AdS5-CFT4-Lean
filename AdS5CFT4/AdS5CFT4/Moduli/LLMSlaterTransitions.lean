import AdS5CFT4.Moduli.LLMTraceStates
import AdS5CFT4.Moduli.LLMFermionHole
/-! True N-particle Bargmann matrix elements for a general single-trace
mode, in any finitely filled half-BPS sea. Unlike formal Schur labels,
these integrals retain the occupation-dependent normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Matrix MvPolynomial MeasureTheory Ginibre Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualSchurCrossingParity (landing)
open AdS4CFT3.D4FluxActualDressedAlternantPieri (raise)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (bare_overlap)
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped ComplexConjugate BigOperators
def metric {N:ℕ}(u:Occupation N):ℝ:=(N.factorial:ℝ)*∏i,((u.val i).factorial:ℝ)
theorem metric_pos {N:ℕ}(u:Occupation N):0<metric u:=mul_pos (by positivity) (prod_pos (fun _ _↦by positivity))
theorem wave_orth {N:ℕ}(u v:Occupation N)(ne:u≠v)(p q:Perm N):
    (∫x,rowPair u.val v.val p q x ∂ensemble (Fin N))=0:=by
  have mismatch:∃l,u.val (p l)≠v.val (q l):=by
    by_contra! h;apply ne;apply Subtype.ext;apply (u.property.range_inj_of_wellFoundedLT v.property).mp
    ext n;constructor
    · rintro ⟨a,rfl⟩;exact ⟨q (p.symm a),by simpa using (h (p.symm a)).symm⟩
    · rintro ⟨a,rfl⟩;exact ⟨p (q.symm a),by simpa using h (q.symm a)⟩
  obtain ⟨l,hl⟩:=mismatch
  unfold rowPair ensemble;rw [integral_const_mul,integral_fintype_prod_eq_prod]
  simp_rw [bare_overlap]
  rw [Finset.prod_eq_zero (mem_univ l) (if_neg hl),mul_zero]
theorem measured_orth {N:ℕ}(u v:Occupation N):
    (∫x,conj (slater u.val x)*slater v.val x ∂ensemble (Fin N))=
      if u=v then (metric u:ℂ) else 0:=by
  classical
  split_ifs with e
  · subst v;rw [slater_norm _ u.property.injective];simp [metric]
  · simp_rw [slater_pair]
    rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦pair_integrable _ _ p q))]
    simp_rw [integral_finsetSum _ (fun q _↦pair_integrable _ _ _ q),wave_orth u v e]
    simp

def levelTrace {N:ℕ}(d:ℕ)(x:Fin N→ℂ):ℂ:=∑j,x j^d
theorem eval_num {N:ℕ}(u:Fin N→ℕ)(x:Fin N→ℂ):eval x (numerator u)=slater u x:=by
  rw [numerator,RingHom.map_det,slater];congr 1;ext i j;simp [Matrix.map_apply]
theorem dressed_free {N:ℕ}(m:GNO N)(x:Fin N→ℂ):
    eval x (sea N)*eval x (schur (fill m).val)=slater (fill m).val x:=by rw [←map_mul,bialternant,eval_num]
theorem wave_shift {N:ℕ}(m:GNO N)(d:ℕ)(x:Fin N→ℂ):
    levelTrace d x*slater (fill m).val x=
      ∑i:Fin N,if h:Valid m d i then (-1:ℂ)^((landing (fill m) i d).val-i.val)*
        slater (sortedOccupation m d i h).val x else 0:=by
  classical
  have e:=congrArg (eval x) (sign_action m d)
  simp only [map_mul,monomialTrace,map_sum,map_pow,eval_X] at e
  rw [←dressed_free];unfold levelTrace
  rw [mul_left_comm, e,mul_sum]
  apply sum_congr rfl;intro i _
  by_cases h:Valid m d i
  · simp only [h,dif_pos,map_mul,map_pow,eval_C]
    rw [mul_left_comm,dressed_free,shift_fill]
  · simp [h]
def hop {N:ℕ}(u v:Occupation N)(d:ℕ):ℂ:=
  ∫x,conj (slater v.val x)*(levelTrace d x*slater u.val x) ∂ensemble (Fin N)
theorem matrix_element {N:ℕ}(m:GNO N)(v:Occupation N)(d:ℕ):
    hop (fill m) v d=∑i:Fin N,if h:Valid m d i then
      (if v=sortedOccupation m d i h then (-1:ℂ)^((landing (fill m) i d).val-i.val)*(metric v:ℂ) else 0) else 0:=by
  classical
  unfold hop;simp_rw [wave_shift,mul_sum]
  rw [integral_finsetSum _ (by
    intro i _;by_cases h:Valid m d i
    · simp only [h,dif_pos];simp_rw [mul_left_comm _ ((-1:ℂ)^_)]
      exact (Hole.spectator_good _ _).const_mul _
    · simp [h])]
  apply sum_congr rfl;intro i _
  by_cases h:Valid m d i
  · simp only [h,dif_pos];simp_rw [mul_left_comm _ ((-1:ℂ)^_)]
    rw [integral_const_mul,measured_orth];split_ifs <;>simp_all
  · simp [h]
#print axioms measured_orth
#print axioms matrix_element
end AdS5CFT4.Moduli.LLM.Edge
