import AdS5CFT4.Localization.ResolventSteinOne
import AdS5CFT4.Localization.ResolventWeylVariation
/-! # Marked nonpolynomial Gaussian Stein on the actual Cartan
An arbitrary real multivariate polynomial is tested against a single
bounded off-real complex resolvent. For each monomial, true product
Gaussian Fubini reduces the marked coordinate to the previous actual
one-dimensional integration by parts; other coordinates remain
ordinary moments. -/
open MvPolynomial Finset Complex MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open MatrixStein

def avgR{N:ℕ}(z:ℂ)(i:Fin N)(k:ℕ)(p:Poly N):ℂ:=
  ∫x:cartan N,evalC x p*(R z (x i))^k ∂gaussianCartan N

theorem marked_int{N:ℕ}{z:ℂ}(H:z.im≠0)(i:Fin N)(k:ℕ)(p:Poly N):
    Integrable (fun x:cartan N↦evalC x p*(R z (x i))^k) (gaussianCartan N):=by
  let B:ℝ:=|z.im|⁻¹^k
  have A:=((integrableP p).norm).const_mul B
  have P:(fun x:cartan N↦evalC x p) = (fun x↦((eval x p:ℝ):ℂ)):=rfl
  apply A.mono' ((by rw [P];exact (integrableP p).ofReal.aestronglyMeasurable :
    AEStronglyMeasurable (fun x:cartan N↦evalC x p) (gaussianCartan N)).mul
      (((R_continuous H).comp (continuous_apply i)).pow k).aestronglyMeasurable)
  filter_upwards with x
  change ‖evalC x p*(R z (x i))^k‖≤B*‖eval x p‖
  rw [norm_mul,norm_pow,evalC,Complex.norm_real,mul_comm B]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R_bound H (x i)) k) (norm_nonneg _)

theorem avgR_add{N:ℕ}{z:ℂ}(H:z.im≠0)(i:Fin N)(k:ℕ)(p q:Poly N):
    avgR z i k (p+q)=avgR z i k p+avgR z i k q:=by
  unfold avgR
  simp_rw [evalC,map_add,Complex.ofReal_add,add_mul]
  exact integral_add (marked_int H i k p) (marked_int H i k q)

theorem avgR_mono{N:ℕ}(z:ℂ)(i:Fin N)(k:ℕ)(a:Fin N→₀ℕ)(v:ℝ):
    avgR z i k (monomial a v)=(v:ℂ)*moment z (a i) k*
      ∏j∈univ.erase i,moment z (a j) 0:=by
  unfold avgR
  let f(j:Fin N)(x:ℝ):ℂ:=(x:ℂ)^(a j)*(R z x)^(if j=i then k else 0)
  have E(x:cartan N):evalC x (monomial a v)*(R z (x i))^k=(v:ℂ)*∏j:Fin N,f j (x j):=by
    rw [evalC,MatrixStein.mono]
    unfold MassRadius.mon f
    push_cast
    rw [prod_mul_distrib]
    have A:(∏j:Fin N,(R z (x j))^(if j=i then k else 0))=(R z (x i))^k:=by
      rw [prod_eq_single i]
      · simp
      · intro j _ h;simp [h]
      · simp
    rw [A]
    ring
  simp_rw [E]
  rw [integral_const_mul,integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N↦stdGaussian)]
  rw [←prod_erase_mul univ (fun j:Fin N↦∫x:ℝ,f j x ∂stdGaussian) (mem_univ i)]
  have A:(∏j∈univ.erase i,∫x:ℝ,f j x ∂stdGaussian)=∏j∈univ.erase i,moment z (a j) 0:=by
    apply prod_congr rfl
    intro j J
    simp [f,moment,(mem_erase.mp J).1]
  rw [A]
  simp [f,moment]
  ring

theorem marked_stein{N:ℕ}{z:ℂ}(H:z.im≠0)(i:Fin N)(p:Poly N):
    avgR z i 1 (X i*p)=avgR z i 1 (pderiv i p)+avgR z i 2 p:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q A B =>
    rw [mul_add,map_add,avgR_add H,avgR_add H,avgR_add H,A,B]
    ring
  | monomial a v =>
    rw [X,monomial_mul_monomial,one_mul,pderiv_monomial,avgR_mono,avgR_mono,avgR_mono]
    have E:(∏j∈univ.erase i,moment z ((Finsupp.single i 1+a : Fin N→₀ℕ) j) 0)=
        ∏j∈univ.erase i,moment z (a j) 0:=by
      apply prod_congr rfl;intro j J;simp [Finsupp.single_eq_of_ne (mem_erase.mp J).1]
    have F:(∏j∈univ.erase i,moment z ((a-Finsupp.single i 1 : Fin N→₀ℕ) j) 0)=
        ∏j∈univ.erase i,moment z (a j) 0:=by
      apply prod_congr rfl;intro j J;simp [Finsupp.single_eq_of_ne (mem_erase.mp J).1]
    rw [E,F]
    simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [Nat.add_comm 1 (a i),actual_gaussian_stein H]
    ring

#print axioms avgR_mono
#print axioms marked_stein
end AdS5CFT4.Localization.Resolvent
