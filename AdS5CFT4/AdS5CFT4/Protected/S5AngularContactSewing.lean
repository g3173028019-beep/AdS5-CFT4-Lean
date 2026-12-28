import AdS5CFT4.Protected.S5FiniteHarmonicDecomposition
import AdS5CFT4.Protected.S5PoissonMeasuredMass

/-! The local S⁵ quartic angular contact is a finite exact sum of
sewn harmonic cubic channels for any finite-charge sources. Each
channel projector is the same original measured zonal map, and its
Gram is the original round measure. This is angular completeness,
without assuming any equality of distinct dynamical KK propagators
or of finite-N CFT color coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.AngularSewing
open MvPolynomial Finset MeasureTheory RoundFive KK.Polarization RoundFive.GeneralMoment TenGreen.Zonal S5Packet.Poisson
open scoped Classical ComplexConjugate

def angularInner(F G:P):ℂ:=∫s:S,conj (eval (real6 s) F)*eval (real6 s) G ∂angular
lemma eval_cont(F:P):Continuous (fun s:S=>eval (real6 s) F):=by simp_rw [←evalCF_at];exact (evalCF F).continuous
lemma pair_integrable(F G:P):Integrable (fun s:S=>conj (eval (real6 s) F)*eval (real6 s) G) angular:=
 ((Complex.continuous_conj.comp (eval_cont F)).mul (eval_cont G)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma projected_integrable(j:ℕ)(F:P)(s:S):Integrable (fun t:S=>conj (projector s t j)*eval (real6 t) F) angular:=
 ((Complex.continuous_conj.comp (projector_continuous s j)).mul (eval_cont F)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem family_projector(M:ℕ)(A:ℕ→P)(F:P)(V:Valid M A)(R:Reads M A F)(j:ℕ)(s:S):
 eval (real6 s) (A j)=∫t:S,conj (projector s t j)*eval (real6 t) F ∂angular:=by
 unfold Reads at R
 simp_rw [R,mul_sum]
 rw [integral_finsetSum _ (fun k _=>projected_integrable _ _ _)]
 simp_rw [fun k:ℕ=>projector_all_degrees s j k (A k) (V.1 k).1 (V.1 k).2]
 by_cases h:j∈range (M+1)
 · rw [sum_eq_single j]
   · simp
   · intro k hk e;simp [e]
   · exact fun z=>(z h).elim
 · rw [sum_eq_zero]
   · have H:M<j:=by simp only [mem_range,not_lt] at h;omega
     simp [V.2 j H]
   · intro k hk
     have E:k≠j:=by intro e;subst k;exact h hk
     simp [E]

theorem contact_sewing(M:ℕ)(A B:ℕ→P)(F G:P)(VA:Valid M A)(VB:Valid M B)(RA:Reads M A F)(RB:Reads M B G):
 angularInner F G=∑j∈range (M+1),angularInner (A j) (B j):=by
 unfold angularInner Reads at *
 simp_rw [RA,RB,map_sum,sum_mul,mul_sum]
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>pair_integrable _ _))]
 simp_rw [integral_finsetSum _ (fun j _=>pair_integrable _ _)]
 apply sum_congr rfl;intro i hi
 rw [sum_eq_single i]
 · intro j hj h
   exact pair_unequal i j _ _ (VA.1 i).1 (VB.1 j).1 (VA.1 i).2 (VB.1 j).2 h
 · intro z;exact (z hi).elim

/-- A physical separated angular contact on products of any homogeneous
harmonics. The degree of each pair bounds the finite sewing sum; the
families themselves are uniquely read by the original projector.
-/
theorem actual_four_point_angular(D E L:ℕ)(hD:D≤L)(hE:E≤L)(F G:P)(HF:F.IsHomogeneous D)(HG:G.IsHomogeneous E):
 ∃A B:ℕ→P,Valid L A∧Valid L B∧
 (∀j:ℕ,∀s:S,eval (real6 s) (A j)=∫t:S,conj (projector s t j)*eval (real6 t) F ∂angular)∧
 (∀j:ℕ,∀s:S,eval (real6 s) (B j)=∫t:S,conj (projector s t j)*eval (real6 t) G ∂angular)∧
 angularInner F G=∑j∈range (L+1),angularInner (A j) (B j):=by
 obtain ⟨A,VA,RA⟩:=actual_finite_harmonics D F HF
 obtain ⟨B,VB,RB⟩:=actual_finite_harmonics E G HG
 obtain ⟨VA',RA'⟩:=raise_cutoff hD A F VA RA
 obtain ⟨VB',RB'⟩:=raise_cutoff hE B G VB RB
 exact ⟨A,B,VA',VB',family_projector L A F VA' RA',family_projector L B G VB' RB',contact_sewing L A B F G VA' VB' RA' RB'⟩

#print axioms family_projector
#print axioms contact_sewing
#print axioms actual_four_point_angular
end AdS5CFT4.Protected.RoundFive.AngularSewing
