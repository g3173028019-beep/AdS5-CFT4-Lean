import AdS5CFT4.Localization.Hermite
import Mathlib.LinearAlgebra.Vandermonde
/-! # Exact B/C/D Weyl densities and half-oscillator Slater determinants
Use the actual unit-variance Gaussian convention of the existing
localization integral. The standard B_n,C_n,D_n positive root
systems and their localization measure are physical inputs as in
Fiol–Garolera–Torrents arXiv:1406.5129 §2.2–2.4/Appendix A.
D has pairs e_j±e_i; B adds e_i, C adds 2e_i. Derive the squared
root product and identify it, at every Cartan point including
coincidences and zero eigenvalues, with the square Slater
determinant of the even or odd Hermite oscillator levels.
-/
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators
namespace AdS5CFT4.Localization.OrientifoldHermiteParity

def pairProduct{N:ℕ}(x:cartan N):ℝ:=
  ∏i:Fin N,∏j∈Ioi i,(x j-x i)*(x j+x i)
def rootD{N:ℕ}(x:cartan N):ℝ:=pairProduct x
def rootB{N:ℕ}(x:cartan N):ℝ:=pairProduct x*∏i,x i
def rootC{N:ℕ}(x:cartan N):ℝ:=pairProduct x*∏i,2*x i
def parityWeyl{N:ℕ}(e:ℕ)(x:cartan N):ℝ:=
  (Matrix.vandermonde (fun i↦(x i)^2)).det^2 * (∏i,x i^(2*e))
theorem actual_pair{N:ℕ}(x:cartan N):
    pairProduct x=(Matrix.vandermonde (fun i↦(x i)^2)).det:=by
  rw [Matrix.det_vandermonde]
  unfold pairProduct
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _;ring
theorem rootD_sq{N:ℕ}(x:cartan N):rootD x^2=parityWeyl 0 x:=by
  simp [rootD,parityWeyl,actual_pair]
theorem rootB_sq{N:ℕ}(x:cartan N):rootB x^2=parityWeyl 1 x:=by
  unfold rootB parityWeyl
  rw [actual_pair,mul_pow,←Finset.prod_pow]
theorem rootC_sq{N:ℕ}(x:cartan N):rootC x^2=4^N*parityWeyl 1 x:=by
  have H:rootC x=2^N*rootB x:=by
    unfold rootC rootB
    simp [Finset.prod_mul_distrib]
    ring
  rw [H,mul_pow,←pow_mul,show N*2=2*N by omega,pow_mul,rootB_sq]
  norm_num

def parityPoly(e n:ℕ):ℝ[X]:=
  ∑j∈range (n+1),monomial j ((hermiteR (2*n+e)).coeff (2*j+e))
theorem parityCoeff(e n k:ℕ):
    (parityPoly e n).coeff k=if k ≤ n then (hermiteR (2*n+e)).coeff (2*k+e) else 0:=by
  simp [parityPoly,coeff_monomial,Finsupp.single_apply,Finset.mem_range,Nat.lt_succ_iff]
theorem parityTop(e n:ℕ):(parityPoly e n).coeff n=1:=by
  rw [parityCoeff,if_pos le_rfl]
  simp [hermiteR,Polynomial.coeff_map,Polynomial.coeff_hermite_self]
theorem parityDegree(e n:ℕ):(parityPoly e n).natDegree=n:=by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k K;rw [parityCoeff,if_neg (not_le.mpr K)]
  · apply le_natDegree_of_ne_zero
    rw [parityTop];norm_num
theorem parityMonic(e n:ℕ):Monic (parityPoly e n):=by
  unfold Monic leadingCoeff
  rw [parityDegree,parityTop]

theorem hermite_reassembled(e n:ℕ)(E:e ≤ 1)(x:ℝ):
    (hermiteR (2*n+e)).eval x=x^e*(parityPoly e n).eval (x^2):=by
  rw [Polynomial.eval_eq_sum_range,hermiteR_natDegree]
  unfold parityPoly
  simp only [eval_finsetSum,eval_monomial,mul_sum]
  let f:ℕ→ℕ:=fun j↦2*j+e
  have F:Function.Injective f:=by intro j k H;unfold f at H;omega
  have M: (range (n+1)).image f⊆range (2*n+e+1):=by
    intro i I
    obtain ⟨j,J,rfl⟩:=mem_image.mp I
    unfold f
    simp only [mem_range] at J ⊢
    omega
  have Z(i:ℕ)(I:i∈range (2*n+e+1))(H:i∉(range (n+1)).image f):
      (hermiteR (2*n+e)).coeff i*x^i=0:=by
    have I0:=mem_range.mp I
    have O:Odd (2*n+e+i):=by
      by_contra! K
      have A:Even (2*n+e+i):=K
      obtain ⟨a,A⟩:=A
      have T:i=2*(i/2)+e:=by omega
      apply H
      refine mem_image.mpr ⟨i/2,?_ ,?_⟩
      · exact mem_range.mpr (by omega)
      · unfold f;omega
    rw [hermiteR,Polynomial.coeff_map,Polynomial.coeff_hermite_of_odd_add O,map_zero,zero_mul]
  rw [←sum_subset M Z,sum_image F.injOn]
  apply sum_congr rfl
  intro j J
  unfold f
  rw [pow_add,pow_mul]
  ring

def occupation(e n:ℕ):ℕ:=2*n+e
def slater{N:ℕ}(e:ℕ)(x:cartan N):Matrix (Fin N) (Fin N) ℝ:=fun i j↦
  (hermiteR (occupation e j)).eval (x i)
theorem actual_slater{N:ℕ}(e:ℕ)(E:e ≤ 1)(x:cartan N):
    (slater e x).det=(∏i,x i^e)*(Matrix.vandermonde (fun i↦(x i)^2)).det:=by
  have M:slater e x=Matrix.diagonal (fun i↦x i^e)*
      Matrix.of (fun i j:Fin N=>(parityPoly e j).eval ((x i)^2)):=by
    ext i j
    rw [Matrix.diagonal_mul]
    exact hermite_reassembled e j E (x i)
  rw [M,Matrix.det_mul,Matrix.det_diagonal,
    ←Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i↦(x i)^2)
      (fun j↦parityPoly e j) (fun j↦parityDegree e j) (fun j↦parityMonic e j)]
theorem exact_parity_weight{N:ℕ}(e:ℕ)(E:e ≤ 1)(x:cartan N):
    parityWeyl e x=(slater e x).det^2:=by
  rw [actual_slater e E,mul_pow,←Finset.prod_pow]
  unfold parityWeyl
  simp_rw [←pow_mul,show e*2=2*e by omega]
  ring
#print axioms actual_pair
#print axioms rootD_sq
#print axioms rootB_sq
#print axioms rootC_sq
#print axioms hermite_reassembled
#print axioms exact_parity_weight
end AdS5CFT4.Localization.OrientifoldHermiteParity
