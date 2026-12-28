import AdS5CFT4.Localization.JointHermiteTripleRows
import AdS5CFT4.Localization.MassLinear
/-! # Actual measured distinct triple observation
After reducing to the three marked permutation, the sum over all
original ordered physical marks reindexes the occupied labels.
Repeated orbital columns have determinant zero, so the result is
the exact full finite three-orbital sum for any joint admissible test.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Matrix Polynomial
open scoped ENNReal Matrix
namespace AdS5CFT4.Localization.JointHermite3
open JointHermite

def orbitalMat{N:ℕ}(a:Fin 3→Fin N)(p:tripleR):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j↦orbitalPair (a i) (a j) (coords p i)

theorem matrix_det_expansion{N:ℕ}(g:tripleR→ℝ)(a:Fin 3→Fin N)(p:tripleR):
    g p*(orbitalMat a p).det=∑σ:Equiv.Perm (Fin 3),eps σ*(g p*testProd a (a∘σ) p):=by
  rw [←Matrix.det_transpose,Matrix.det_apply',mul_sum]
  apply sum_congr rfl
  intro σ _
  change g p*(eps σ*(∏i:Fin 3,orbitalPair (a i) (a (σ i)) (coords p i))) =
    eps σ*(g p*(∏i:Fin 3,orbitalPair (a i) (a (σ i)) (coords p i)))
  ring

theorem exchange3_integral{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a:Fin 3→Fin N):
    exchange3 g a=∫p,g p*(orbitalMat a p).det ∂tripleMeasure:=by
  simp_rw [matrix_det_expansion]
  have I(σ:Equiv.Perm (Fin 3)):Integrable (fun p:tripleR↦eps σ*(g p*testProd a (a∘σ) p)) tripleMeasure:=
    (G a (a∘σ)).const_mul _
  rw [integral_finsetSum univ (fun σ _↦I σ)]
  unfold exchange3 tripleGram
  simp_rw [integral_const_mul]

theorem exchange3_zero{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a:Fin 3→Fin N)
    (i j:Fin 3)(I:i≠j)(E:a i=a j):exchange3 g a=0:=by
  rw [exchange3_integral g G]
  have H(p:tripleR):(orbitalMat a p).det=0:=by
    apply Matrix.det_zero_of_column_eq I
    intro k
    unfold orbitalMat
    rw [E]
  simp [H]

theorem actual_marked_expand3(n:ℕ)(g:tripleR→ℝ)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1))(x:cartan (n+3)):
    weylWeight x*g (marked j k l x)=normProduct (n+3)*
      ∑p:Equiv.Perm (Fin (n+3)),∑q:Equiv.Perm (Fin (n+3)),sector3 g j (mark2 j k) (mark3 j k l) p q x:=by
  rw [weight_expand,mul_assoc]
  apply congrArg (fun r:ℝ↦normProduct (n+3)*r)
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_mul]
  apply sum_congr rfl
  intro q _
  unfold sector3 marked
  ring

theorem marked_int3(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):
    Integrable (fun x:cartan (n+3)↦g (marked j k l x)) (weylMeasure (n+3)):=by
  change Integrable (fun x:cartan (n+3)↦g (marked j k l x)) (weylMeasure (n+3))
  have W:Measurable (weylWeight (N:=n+3)):=by
    simp_rw [show (weylWeight : cartan (n+3)→ℝ)=(fun x↦(∏i:Fin (n+3),∏k∈Finset.Ioi i,(x k-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan (n+3)↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  have H:Integrable (fun x:cartan (n+3)↦normProduct (n+3)*
      ∑p:Equiv.Perm (Fin (n+3)),∑q:Equiv.Perm (Fin (n+3)),sector3 g j (mark2 j k) (mark3 j k l) p q x)
      (gaussianCartan (n+3)):=
    (integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector3_int n g G j k l p q))).const_mul _
  apply H.congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp only [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul]
    exact (actual_marked_expand3 n g j k l x).symm)

theorem measured_marked3(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g)(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):
    (∫x:cartan (n+3),g (marked j k l x) ∂weylMeasure (n+3))/partition (n+3)=
      (∑p:Equiv.Perm (Fin (n+3)),exchange3 g (p∘marks j k l))/(Nat.factorial (n+3):ℝ):=by
  rw [integral_weylMeasure]
  simp_rw [actual_marked_expand3]
  rw [integral_const_mul,integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector3_int n g G j k l p q))]
  simp_rw [integral_finsetSum _ (fun q _↦sector3_int n g G j k l _ q),sector3_integral,row3_sum]
  rw [partition_exact]
  field_simp [(normProduct_pos (n+3)).ne',Nat.factorial_ne_zero] <;>ring

def xchg{N:ℕ}(g:tripleR→ℝ)(a b c:Fin N):ℝ:=exchange3 g ![a,b,c]

theorem xchg12{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a c:Fin N):xchg g a a c=0:=
  exchange3_zero g G ![a,a,c] 0 1 (by decide) rfl
theorem xchg13{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a b:Fin N):xchg g a b a=0:=
  exchange3_zero g G ![a,b,a] 0 2 (by decide) rfl
theorem xchg23{N:ℕ}(g:tripleR→ℝ)(G:tripleAdmissible N g)(a b:Fin N):xchg g a b b=0:=
  exchange3_zero g G ![a,b,b] 1 2 (by decide) rfl

theorem marked_reindex3(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g)(p:Equiv.Perm (Fin (n+3))):
    (∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),exchange3 g (p∘marks j k l))=
      ∑a:Fin (n+3),∑b:Fin (n+3),∑c:Fin (n+3),xchg g a b c:=by
  have H(j:Fin (n+3))(k:Fin (n+2))(l:Fin (n+1)):
      p∘marks j k l=![p j,p (mark2 j k),p (mark3 j k l)]:=by
    funext i;fin_cases i <;> rfl
  simp_rw [H]
  change (∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),xchg g (p j) (p (mark2 j k)) (p (mark3 j k l)))=_
  have E(j:Fin (n+3))(k:Fin (n+2)):
      (∑l:Fin (n+1),xchg g (p j) (p (mark2 j k)) (p (mark3 j k l)))=
      ∑l:Fin (n+3),xchg g (p j) (p (mark2 j k)) (p l):=by
    rw [Fin.sum_univ_succAbove _ j,xchg13 g G,zero_add,Fin.sum_univ_succAbove _ k]
    change _ = xchg g (p j) (p (mark2 j k)) (p (mark2 j k))+_
    rw [xchg23 g G,zero_add]
    rfl
  simp_rw [E]
  have F(j:Fin (n+3)):(∑k:Fin (n+2),∑l:Fin (n+3),xchg g (p j) (p (mark2 j k)) (p l))=
      ∑k:Fin (n+3),∑l:Fin (n+3),xchg g (p j) (p k) (p l):=by
    rw [Fin.sum_univ_succAbove _ j]
    simp_rw [xchg12 g G,sum_const_zero,zero_add]
    rfl
  simp_rw [F]
  have K(a b:Fin (n+3)):(∑c:Fin (n+3),xchg g a b (p c))=∑c:Fin (n+3),xchg g a b c:=
    Equiv.sum_comp p (fun c↦xchg g a b c)
  simp_rw [K]
  have L(a:Fin (n+3)):(∑b:Fin (n+3),∑c:Fin (n+3),xchg g a (p b) c)=∑b:Fin (n+3),∑c:Fin (n+3),xchg g a b c:=
    Equiv.sum_comp p (fun b↦∑c:Fin (n+3),xchg g a b c)
  simp_rw [L]
  exact Equiv.sum_comp p (fun a↦∑b:Fin (n+3),∑c:Fin (n+3),xchg g a b c)

def observed3(n:ℕ)(g:tripleR→ℝ):ℝ:=
  (∫x:cartan (n+3),∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),g (marked j k l x) ∂weylMeasure (n+3))/partition (n+3)

theorem observed3_exchange(n:ℕ)(g:tripleR→ℝ)(G:tripleAdmissible (n+3) g):
    observed3 n g=∑a:Fin (n+3),∑b:Fin (n+3),∑c:Fin (n+3),xchg g a b c:=by
  unfold observed3
  rw [integral_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦integrable_finsetSum _ (fun l _↦marked_int3 n g G j k l)))]
  simp_rw [integral_finsetSum _ (fun k _↦integrable_finsetSum _ (fun l _↦marked_int3 n g G _ k l)),
    integral_finsetSum _ (fun l _↦marked_int3 n g G _ _ l),sum_div,measured_marked3 n g G,←sum_div]
  have E:(∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+3)),exchange3 g (p∘marks j k l))=
      ∑p:Equiv.Perm (Fin (n+3)),∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),exchange3 g (p∘marks j k l):=by
    have R(j:Fin (n+3))(k:Fin (n+2)):(∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+3)),exchange3 g (p∘marks j k l))=
      ∑p:Equiv.Perm (Fin (n+3)),∑l:Fin (n+1),exchange3 g (p∘marks j k l):=sum_comm
    simp_rw [R]
    have S(j:Fin (n+3)):(∑k:Fin (n+2),∑p:Equiv.Perm (Fin (n+3)),∑l:Fin (n+1),exchange3 g (p∘marks j k l))=
      ∑p:Equiv.Perm (Fin (n+3)),∑k:Fin (n+2),∑l:Fin (n+1),exchange3 g (p∘marks j k l):=sum_comm
    simp_rw [S]
    exact sum_comm
  rw [E]
  simp_rw [marked_reindex3 n g G]
  simp [Fintype.card_perm,nsmul_eq_mul,Nat.factorial_ne_zero]

#print axioms observed3_exchange
end AdS5CFT4.Localization.JointHermite3
