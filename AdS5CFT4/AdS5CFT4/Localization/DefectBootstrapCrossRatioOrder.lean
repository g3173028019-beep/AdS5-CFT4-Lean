import AdS5CFT4.Localization.DefectBootstrapDimensionOrder
/-! Finite-cutoff symmetrization of the actual hypergeometric coefficient
series, followed by their genuine convergence. This transfers the
coefficient likelihood order to every real bootstrap cross ratio, without
assuming pointwise derivative or uniform-in-dimension asymptotics. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

lemma power_order{x y:ℝ}(X:0 ≤ x)(Y:x ≤ y){i j:ℕ}(J:j ≤ i):
    x^i*y^j ≤ y^i*x^j:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le J
  have E:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X Y d)
      (mul_nonneg (pow_nonneg X j) (pow_nonneg (X.trans Y) j))
  simp only [pow_add]
  nlinarith only [E]

def symTerm(a b x y:ℝ)(i j:ℕ):ℝ:=hc b i*hc a j*(y^i*x^j-x^i*y^j)

lemma sym_term_nonneg{a b x y:ℝ}(A:1<a)(B:a<b)(X:0 ≤ x)(Y:x ≤ y)(i j:ℕ):
    0 ≤ symTerm a b x y i j+symTerm a b x y j i:=by
  have E:symTerm a b x y i j+symTerm a b x y j i=
      (hc b i*hc a j-hc b j*hc a i)*(y^i*x^j-x^i*y^j):=by unfold symTerm;ring
  rw [E]
  rcases le_total j i with K|K
  · exact mul_nonneg (sub_nonneg.mpr (coefficient_order A B K)) (sub_nonneg.mpr (power_order X Y K))
  · have P:hc b i*hc a j ≤ hc b j*hc a i:=coefficient_order A B K
    have Q:y^i*x^j ≤ x^i*y^j:=by simpa only [mul_comm] using power_order X Y K
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr P) (sub_nonpos.mpr Q)

def trunc(Δ x:ℝ)(n:ℕ):ℝ:=∑i∈range n,hc Δ i*x^i

lemma sum_sym(a b x y:ℝ)(n:ℕ):
    (∑i∈range n,∑j∈range n,symTerm a b x y i j)=
      trunc b y n*trunc a x n-trunc b x n*trunc a y n:=by
  unfold trunc
  rw [Finset.sum_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold symTerm
  ring

lemma trunc_order{a b x y:ℝ}(A:1<a)(B:a<b)(X:0 ≤ x)(Y:x ≤ y)(n:ℕ):
    trunc b x n*trunc a y n ≤ trunc b y n*trunc a x n:=by
  have P:0 ≤ ∑i∈range n,∑j∈range n,(symTerm a b x y i j+symTerm a b x y j i):=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>sym_term_nonneg A B X Y i j))
  simp only [sum_add_distrib] at P
  rw [sum_comm (s:=range n) (t:=range n) (f:=fun i j=>symTerm a b x y j i)] at P
  rw [sum_sym] at P
  linarith only [P]

theorem hypergeom_cross_order{a b x y:ℝ}(A:1<a)(B:a<b)(X:0 ≤ x)(Y:x ≤ y)(Z:y ≤ 1/2):
    H b x*H a y ≤ H b y*H a x:=by
  have BB:=A.trans B
  have FX:|x|<1:=by rw [abs_of_nonneg X];linarith
  have FY:|y|<1:=by rw [abs_of_nonneg (X.trans Y)];linarith
  have T1: Tendsto (trunc b x) atTop (𝓝 (H b x)):=(H_series BB FX).tendsto_sum_nat
  have T2: Tendsto (trunc a y) atTop (𝓝 (H a y)):=(H_series A FY).tendsto_sum_nat
  have T3: Tendsto (trunc b y) atTop (𝓝 (H b y)):=(H_series BB FY).tendsto_sum_nat
  have T4: Tendsto (trunc a x) atTop (𝓝 (H a x)):=(H_series A FX).tendsto_sum_nat
  exact le_of_tendsto_of_tendsto' (T1.mul T2) (T3.mul T4) (trunc_order A B X Y)

#print axioms trunc_order
#print axioms hypergeom_cross_order
end AdS5CFT4.Localization.DefectBootstrap
