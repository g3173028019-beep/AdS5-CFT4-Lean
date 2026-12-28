import AdS5CFT4.Localization.HeavyWilsonCrossMeasure
/-! Slater–Condon rule from the actual finite-color marked Gram.
A single Wilson one-body exponential replaces at most one orbital.
The zero rule is for arbitrary independently ordered occupations;
the one-replacement coefficient below uses aligned common orbitals,
with permutation signs explicitly restored. -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.HeavyWilsonCross
open ChiralArbitrary ChiralSlater ChiralFermiEdge ChiralExcitedGram

def missing{N:ℕ}(a b:Fin N→ℕ)(i:Fin N):Prop:=∀l,a i≠b l
theorem missing_unmarked{N:ℕ}(a b:Fin N→ℕ)(k i l:Fin N)(M:missing a b i)(K:l≠k)(t:ℝ):
    markedGram a b k t i l=0:=by rw [unmarked a b k i l K];simp [M l]
theorem two_missing_det{N:ℕ}(a b:Fin N→ℕ){i j:Fin N}(NE:i≠j)
    (I:missing a b i)(J:missing a b j)(k:Fin N)(t:ℝ):(markedGram a b k t).det=0:=by
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro p _
  by_cases K:p.symm i=k
  · have L:p.symm j≠k:=by intro e;exact NE (p.symm.injective (K.trans e.symm))
    rw [prod_eq_zero (f:=fun l↦markedGram a b k t (p l) l) (mem_univ (p.symm j))
      (by rw [p.apply_symm_apply];exact missing_unmarked a b k j _ J L t),mul_zero]
  · rw [prod_eq_zero (f:=fun l↦markedGram a b k t (p l) l) (mem_univ (p.symm i))
      (by rw [p.apply_symm_apply];exact missing_unmarked a b k i _ I K t),mul_zero]
theorem two_missing_zero{N:ℕ}(a b:Fin N→ℕ){i j:Fin N}(NE:i≠j)(I:missing a b i)(J:missing a b j)(t:ℝ):
    cross a b t=0:=by rw [actual_cross,sum_eq_zero (fun k _↦two_missing_det a b NE I J k t),zero_div]
theorem two_missing_other_zero{N:ℕ}(a b:Fin N→ℕ){i j:Fin N}(NE:i≠j)(I:missing b a i)(J:missing b a j)(t:ℝ):
    cross a b t=0:=by rw [symmetric,two_missing_zero b a NE I J]

def commonProduct{N:ℕ}(a:Fin N→ℕ)(k:Fin N):ℝ:=∏i∈univ.erase k,((a i).factorial:ℝ)
theorem common_pos{N:ℕ}(a:Fin N→ℕ)(k:Fin N):0<commonProduct a k:=by
  unfold commonProduct
  apply prod_pos;intro i _;exact_mod_cast Nat.factorial_pos (a i)

theorem one_aligned_missing{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k:Fin N)(C:∀l,l≠k→a l=b l)(D:a k≠b k):missing a b k ∧ missing b a k:=by
  constructor
  · intro l H
    by_cases E:l=k
    · exact D (by simpa [E] using H)
    · apply E;exact A ((C l E).trans H.symm)
  · intro l H
    by_cases E:l=k
    · exact D (by simpa [E] using H.symm)
    · apply E;exact B ((C l E).symm.trans H.symm)

theorem only_mark{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k l:Fin N)(C:∀i,i≠k→a i=b i)(D:a k≠b k)(t:ℝ):
    (markedGram a b l t).det=if l=k then commonProduct a k*hermiteGram (a k) (b k) t else 0:=by
  by_cases E:l=k
  · subst l;rw [if_pos rfl,det_one _ k]
    · rw [←prod_erase_mul univ (fun i↦markedGram a b k t i i) (mem_univ k),marked_entry]
      congr 1
      apply prod_congr rfl;intro i I
      have H: i≠k:=(mem_erase.mp I).1
      rw [unmarked a b k i i H,C i H,if_pos rfl]
    · intro i j J I
      rw [unmarked a b k i j J,←C j J,if_neg (fun H↦I (A H))]
  · rw [if_neg E]
    apply Matrix.det_eq_zero_of_column_eq_zero k;intro i
    rw [unmarked a b l i k (fun h↦E h.symm)]
    exact if_neg (fun H↦(one_aligned_missing A B k C D).2 i H.symm)
theorem actual_single_replacement{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k:Fin N)(C:∀i,i≠k→a i=b i)(D:a k≠b k)(t:ℝ):
    cross a b t=commonProduct a k*hermiteGram (a k) (b k) t/normProduct N:=by
  rw [actual_cross]
  simp_rw [only_mark A B k _ C D]
  simp
theorem actual_diagonal{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(t:ℝ):
    cross a a t=(∑k:Fin N,commonProduct a k*hermiteGram (a k) (a k) t)/normProduct N:=by
  rw [actual_cross]
  congr 1
  apply sum_congr rfl;intro k _
  rw [det_one _ k]
  · rw [←prod_erase_mul univ (fun i↦markedGram a a k t i i) (mem_univ k),marked_entry]
    congr 1
    apply prod_congr rfl;intro i I
    rw [unmarked a a k i i (mem_erase.mp I).1,if_pos rfl]
  · intro i j J I
    rw [unmarked a a k i j J,if_neg (fun H↦I (A H))]
theorem permute_right{N:ℕ}(a b:Fin N→ℕ)(p:Equiv.Perm (Fin N))(t:ℝ):
    cross a (b ∘ p) t=eps p*cross a b t:=by
  unfold cross
  have E(x:cartan N):localWave a x*localWave (b ∘ p) x*(∑i:Fin N,exp (t*x i))=
      eps p*(localWave a x*localWave b x*(∑i:Fin N,exp (t*x i))):=by rw [permuted_wave];ring
  simp_rw [E,integral_const_mul];ring
theorem permute_left{N:ℕ}(a b:Fin N→ℕ)(p:Equiv.Perm (Fin N))(t:ℝ):
    cross (a ∘ p) b t=eps p*cross a b t:=by rw [symmetric,permute_right,symmetric b a]
#print axioms two_missing_zero
#print axioms actual_single_replacement
#print axioms actual_diagonal
#print axioms permute_right
end AdS5CFT4.Localization.HeavyWilsonCross
