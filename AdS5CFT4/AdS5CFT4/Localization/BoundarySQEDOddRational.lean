import AdS5CFT4.Localization.BoundarySQEDThreeRational
import Mathlib.LinearAlgebra.Lagrange
/-! Actual arbitrary odd-flavor positive-half-line integral
for the boundary U(1) SQED node. Instead of fitting the three-flavor
case, the true partial-fraction coefficients are proved using the
polynomial Lagrange interpolation identity at the distinct
negative squared masses. Every summand is an integrable Cauchy
kernel on the whole line. -/
noncomputable section
open Real MeasureTheory Finset Set Polynomial
namespace AdS5CFT4.Localization.BoundarySQED
open DefectQuarticCauchy
def v{n:ℕ}(b:Fin n→ℝ)(i:Fin n):ℝ:=-(b i)^2
def coeff {n:ℕ}(m:ℕ)(b:Fin n→ℝ)(i:Fin n):ℝ:=
  Lagrange.nodalWeight univ (v b) i*(v b i)^m
def oddFrac {n:ℕ}(m:ℕ)(b:Fin n→ℝ)(t:ℝ):ℝ:=t^(2*m)/∏i,den (b i) t
theorem v_injective {n:ℕ}{b:Fin n→ℝ}(B:∀i,0<b i)(D:Function.Injective b):Function.Injective (v b):=by
  intro i j E
  apply D
  unfold v at E
  by_contra H
  exact (diffSq (B i) (B j) H) (by linarith)
theorem partialOdd {n m:ℕ}(M:m<n){b:Fin n→ℝ}(B:∀i,0<b i)(D:Function.Injective b)(t:ℝ):
    oddFrac m b t=∑i,coeff m b i*k1 (b i) t:=by
  have A:Set.InjOn (v b) (univ:Finset (Fin n)) :=(v_injective B D).injOn
  have T:(X^m:ℝ[X])=Lagrange.interpolate univ (v b) (fun i↦(v b i)^m):=by
    apply Lagrange.eq_interpolate_of_eval_eq _ A
    · rw [degree_X_pow,card_univ,Fintype.card_fin]
      exact_mod_cast M
    · intro i _;simp
  have H:=congrArg (Polynomial.eval (t^2)) T
  rw [eval_pow,eval_X,Lagrange.eval_interpolate_not_at_node _ (fun i _↦show t^2≠v b i from by
      unfold v; nlinarith [sq_pos_of_pos (B i),sq_nonneg t]),Lagrange.eval_nodal] at H
  have P : (∏ i : Fin n, (t^2-v b i)) = (∏ i : Fin n, den (b i) t):=by
    apply prod_congr rfl;intro i _
    unfold v den;ring
  rw [P] at H
  have E(i:Fin n):Lagrange.nodalWeight univ (v b) i*(t^2-v b i)⁻¹*(v b i)^m=
      coeff m b i*k1 (b i) t:=by
    unfold coeff k1
    rw [show t^2-v b i=den (b i) t by unfold v den;ring]
    ring
  simp_rw [E,←pow_mul] at H
  unfold oddFrac
  exact (div_eq_iff (prod_ne_zero_iff.mpr fun i _↦(pos (B i) t).ne')).mpr (by rw [mul_comm (∑i,coeff m b i*k1 (b i) t) (∏i,den (b i) t)];exact H)
theorem oddFracI {n m:ℕ}(M:m<n){b:Fin n→ℝ}(B:∀i,0<b i)(D:Function.Injective b):
    Integrable (oddFrac m b) :=by
  change Integrable (fun t↦oddFrac m b t)
  simp_rw [partialOdd M B D]
  exact integrable_finsetSum _ (fun i _↦(k1_integrable (B i)).const_mul _)
theorem oddRationalExact {n m:ℕ}(M:m<n){b:Fin n→ℝ}(B:∀i,0<b i)(D:Function.Injective b):
    (∫t:ℝ,oddFrac m b t)=π*∑i,coeff m b i/b i:=by
  simp_rw [partialOdd M B D]
  rw [integral_finsetSum _ (fun i _↦(k1_integrable (B i)).const_mul _),mul_sum]
  apply sum_congr rfl;intro i _
  rw [integral_const_mul,k1_integral (B i)]
  ring
theorem absOdd {n m:ℕ}(b:Fin n→ℝ)(t:ℝ):oddFrac m b |t| = oddFrac m b t:=by
  unfold oddFrac den
  simp_rw [pow_mul,sq_abs]
theorem oddHalfExact {n m:ℕ}(M:m<n){b:Fin n→ℝ}(B:∀i,0<b i)(D:Function.Injective b):
    (∫t in Ioi (0:ℝ),oddFrac m b t)=(π/2)*∑i,coeff m b i/b i:=by
  have H:=integral_comp_abs (f:=oddFrac m b)
  simp_rw [absOdd,oddRationalExact M B D] at H
  linarith
#print axioms oddHalfExact
end AdS5CFT4.Localization.BoundarySQED
