import AdS5CFT4.Localization.ChiralSlater
import AdS5CFT4.Localization.ChiralExcitedGram
import AdS5CFT4.Localization.SpectralMoments
/-! # Exact finite-N selection for one-particle–one-hole protected excitations
If the raised level is already in the occupied sea, the whole excited wave
vanishes identically. Otherwise the original mixed line–local integral
receives precisely the marked hole orbital, no continuum approximation. -/
open MeasureTheory Finset Matrix Real
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.ChiralFermiEdge
open WilsonMultiplicative ChiralSlater ChiralExcitedGram

def level {N} (j : Fin N) (J : ℕ) (i : Fin N) := if i=j then j.val+J else i.val
def excited {N} (j : Fin N) (J : ℕ) := wave (level j J)
def particle {N} (j : Fin N) (J : ℕ) (x : cartan N) := S (excited j J) x/S (ground N) x
def occupiedEdge (N J : ℕ) := (univ : Finset (Fin N)).filter (fun j ↦N≤j.val+J)
def powerPrimary (N J : ℕ) (x : cartan N) := ∑j∈occupiedEdge N J,particle j J x

theorem blocked {N J : ℕ} (j : Fin N) (hJ : 0<J) (below : j.val+J<N) (x : cartan N) :
    S (excited j J) x=0 := by
  let i : Fin N := ⟨j.val+J,below⟩
  have ne : i≠j := by intro e;have := congrArg Fin.val e;dsimp only [i] at this;omega
  apply Matrix.det_zero_of_column_eq ne
  intro k;simp [excited,wave,level,ne,i]

theorem density {N J : ℕ} (j : Fin N) (x : cartan N) :
    weylWeight x*particle j J x=S (excited j J) x*S (ground N) x := by
  change (vandermonde x).det^2*(S (excited j J) x/S (ground N) x)=_
  rw [←vacuum]
  by_cases Z : S (ground N) x=0
  · simp [Z]
  field_simp

theorem det_one {N} (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin N)
    (diag : ∀i k,k≠j→ i≠k→M i k=0) : M.det=∏i,M i i := by
  rw [Matrix.det_apply',sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp
  · intro p _ hp
    have ex : ∃k,k≠j ∧ p k≠k := by
      by_contra! no;apply hp;apply Equiv.ext;intro k;change p k=k
      by_cases h : k=j
      · subst k;by_contra move
        exact move (p.injective (no (p j) move))
      · exact no k h
    obtain ⟨k,kj,pk⟩:=ex
    rw [prod_eq_zero (f:=fun i ↦ M (p i) i) (mem_univ k) (diag _ _ kj pk),mul_zero]
  · simp

def G1 {N} (j : Fin N) (J : ℕ) (k : Fin N) (t : ℝ) := G (excited j J) (marked (ground N) k (fun z ↦exp (t*z)))
theorem marked_int {N} (j : Fin N) (J : ℕ) (k i l : Fin N) (t : ℝ) :
    Integrable (fun z ↦excited j J i z*marked (ground N) k (fun s ↦exp (t*s)) l z) stdGaussian := by
  by_cases h : l=k
  · simpa [excited,wave,ground,marked,h,mul_assoc,mul_left_comm,mul_comm] using orbit_integrable (level j J i) l t
  · simpa [excited,wave,ground,marked,h] using orbit_int (level j J i) l

theorem G_unmarked {N} (j : Fin N) (J : ℕ) (k i l : Fin N) (h : l≠k) (t : ℝ) :
    G1 j J k t i l=if level j J i=l.val then ((level j J i).factorial:ℝ) else 0 := by
  simpa [G1,G,excited,wave,ground,marked,h] using hermite_G (level j J) (Fin.val : Fin N→ℕ) i l

theorem G_marked {N} (j : Fin N) (J : ℕ) (k i : Fin N) (t : ℝ) :
    G1 j J k t i k=hermiteGram (level j J i) k t := by
  unfold G1 G excited marked ground wave hermiteGram gaussianPoly hfun
  simp [Polynomial.eval_mul,mul_left_comm,mul_comm,mul_assoc]

theorem only_hole {N J : ℕ} (j k : Fin N) (high : N≤j.val+J) (t : ℝ) :
    (G1 j J k t).det=if j=k then normProduct N*transfer j J t else 0 := by
  by_cases eq : j=k
  · subst k;rw [if_pos rfl,det_one _ j]
    · rw [←prod_erase_mul univ (fun i ↦ G1 j J j t i i) (mem_univ j)]
      have P : (∏i∈univ.erase j,G1 j J j t i i)=∏i∈univ.erase j,(i.val.factorial:ℝ) := by
        apply prod_congr rfl;intro i hi
        have ne := (mem_erase.mp hi).1;rw [G_unmarked j J j i i ne];simp [level,ne]
      rw [P,G_marked,transfer,hermiteGram_comm j (j.val+J),normProduct,
        ←prod_erase_mul univ (fun i : Fin N ↦(i.val.factorial:ℝ)) (mem_univ j)]
      simp only [level,if_true]
      field_simp
    · intro i l lj il;rw [G_unmarked _ _ _ _ _ lj]
      by_cases ij : i=j
      · subst i;simp [level,show j.val+J≠l.val by have:=l.isLt;omega]
      · simp [level,ij,Fin.val_ne_of_ne il]
  · rw [if_neg eq]
    apply Matrix.det_eq_zero_of_column_eq_zero j;intro i
    rw [G_unmarked j J k i j eq]
    by_cases ij : i=j
    · subst i;simp [level,show J≠0 by have:=j.isLt;omega]
    · simp [level,ij,Fin.val_ne_of_ne ij]

theorem measured_hole {N J : ℕ} (j : Fin N) (high : N≤j.val+J) (t : ℝ) :
    (∫x,particle j J x*(∑i,exp (t*x i)) ∂weylMeasure N)/partition N=transfer j J t := by
  rw [integral_weylMeasure]
  have E (x : cartan N) : weylWeight x*(particle j J x*(∑i,exp (t*x i)))=
      ∑ k,S (excited j J) x*S (marked (ground N) k (fun z ↦exp (t*z))) x := by
    rw [←mul_assoc,density,←Finset.mul_sum,←one_body];ring
  simp_rw [E]
  have I (k : Fin N) := int_product (excited j J) (marked (ground N) k (fun z ↦exp (t*z))) (fun i l ↦marked_int j J k i l t)
  rw [integral_finsetSum _ (fun k _ ↦I k)]
  simp_rw [contract _ _ (fun _ _ ↦marked_int ..)]
  change (∑k,(N.factorial:ℝ)*(G1 j J k t).det)/partition N=_
  simp only [only_hole j _ high,←Finset.mul_sum,Finset.sum_ite_eq,mem_univ,if_true,partition_exact]
  field_simp [(normProduct_pos N).ne',Nat.factorial_ne_zero] <;> ring

#print axioms blocked
#print axioms measured_hole
end AdS5CFT4.Localization.ChiralFermiEdge

