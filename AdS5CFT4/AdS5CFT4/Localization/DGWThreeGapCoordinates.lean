import AdS5CFT4.Localization.DGWGapGaussian
/-! # True three-colour relative Gaussian coordinates
For any ordered distinct i,j in rank 3, let z=x_i-x_j and
c=x_i+x_j−2x_k for the remaining k. The actual two-coordinate
unweighted Gaussian pushforward is N(0,2)×N(0,6), and the
true squared Vandermonde is z²(c²−z²)²/16. This brings in
the full third eigenvalue, not a fitted SU(2) density.
-/
noncomputable section
open ProbabilityTheory MeasureTheory Matrix Finset
open scoped ProbabilityTheory NNReal
namespace AdS5CFT4.Localization.DGWThreeGap
open DGWGapGaussian

def a(i j:Fin 3):Fin 3→ℝ:=fun k↦if k=i then 1 else if k=j then -1 else 0
def b(i j:Fin 3):Fin 3→ℝ:=fun k↦if k=i∨k=j then 1 else -2
def gap(i j:Fin 3)(x:cartan 3):ℝ:=x i-x j
def other(i j:Fin 3):cartan 3→ℝ:=lin (b i j)
theorem norm_a{i j:Fin 3}(H:i≠j):∑k:Fin 3,a i j k^2=2:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> norm_num [a] at *
theorem norm_b{i j:Fin 3}(H:i≠j):∑k:Fin 3,b i j k^2=6:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> norm_num [b] at *
theorem orthogonal{i j:Fin 3}(H:i≠j):∑k:Fin 3,a i j k*b i j k=0:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> norm_num [a,b] at *
theorem gap_linear{i j:Fin 3}(H:i≠j):lin (a i j)=gap i j:=by
  funext x
  fin_cases i <;> fin_cases j <;> simp_all [lin,a,gap,Fin.sum_univ_succ] <;>ring
theorem actual_joint{i j:Fin 3}(H:i≠j):
    (gaussianCartan 3).map (fun x↦(gap i j x,other i j x))=(gaussianReal 0 2).prod (gaussianReal 0 6):=by
  have J:=lin_pair_map (a i j) (b i j) (orthogonal H)
  have A:(⟨∑k,a i j k^2,by positivity⟩:ℝ≥0)=2:=NNReal.eq (norm_a H)
  have B:(⟨∑k,b i j k^2,by positivity⟩:ℝ≥0)=6:=NNReal.eq (norm_b H)
  rw [gap_linear H,A,B] at J
  exact J
theorem actual_vandermonde{i j:Fin 3}(H:i≠j)(x:cartan 3):
    weylWeight x=(gap i j x)^2*((other i j x)^2-(gap i j x)^2)^2/16:=by
  fin_cases i <;> fin_cases j <;>
    simp_all [weylWeight,Matrix.vandermonde,Matrix.det_fin_three,other,lin,b,gap,Fin.sum_univ_succ] <;>ring
theorem partition3:partition 3=12:=by norm_num [partition_exact,normProduct,Fin.prod_univ_succ,Nat.factorial]
#print axioms actual_joint
#print axioms actual_vandermonde
end AdS5CFT4.Localization.DGWThreeGap
