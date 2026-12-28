import AdS5CFT4.Localization.JointHermiteMeasure
/-! # True nonnegative Hermite two-point marginal and admissible gap tests
The direct minus exchange kernel is nonnegative pointwise by
the actual finite Hermite Gram/Cauchy–Schwarz inequality. Its
mass is the actual N(N−1) ordered count, and arbitrary
quadratically bounded measurable gap tests satisfy the exact
joint integrability hypothesis, including the Barnes curvature.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Polynomial
namespace AdS5CFT4.Localization.JointHermite
open WilsonMultiplicative HermiteKernel
def orbital(n:ℕ)(x:ℝ):ℝ:=hfun n x/sqrt (n.factorial:ℝ)
theorem kernel_gram(N:ℕ)(x y:ℝ):
    kernel N x y=∑i:Fin N,orbital i x*orbital i y:=by
  rw [kernel_fin]
  apply sum_congr rfl
  intro i _
  unfold orbital
  have P:0<(i.val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos i.val
  rw [div_mul_div_comm,←sq,sq_sqrt P.le]
theorem pair_nonnegative(N:ℕ)(x y:ℝ):0≤pairKernel N x y:=by
  unfold pairKernel
  rw [kernel_gram,kernel_gram,kernel_gram]
  apply sub_nonneg.mpr
  simpa [pow_two] using
    (sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N)) (fun i↦orbital i x) (fun i↦orbital i y))
theorem pair_symmetric(N:ℕ)(x y:ℝ):pairKernel N x y=pairKernel N y x:=by
  unfold pairKernel
  rw [kernel_symmetric N y x]
  ring
theorem pair_diagonal(N:ℕ)(x:ℝ):pairKernel N x x=0:=by unfold pairKernel;ring

def orbitalPoly{N:ℕ}(a b:Fin N):ℝ[X]:=C (1/(a.val.factorial:ℝ))*hermiteR a.val*hermiteR b.val
theorem orbitalPoly_eval{N:ℕ}(a b:Fin N)(x:ℝ):(orbitalPoly a b).eval x=orbitalPair a b x:=by
  unfold orbitalPoly orbitalPair hfun
  simp
  ring
theorem weighted_orbital_integrable{N:ℕ}(a b:Fin N)(d:ℕ):
    Integrable (fun x:ℝ↦x^d*orbitalPair a b x) stdGaussian:=by
  have H:=integrable_gaussianPoly (X^d*orbitalPoly a b) 0
  simpa [orbitalPoly_eval,Polynomial.eval_mul] using H

theorem gap_admissible(N:ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0 ≤ C)
    (D:∀z,|g z|≤C*(1+z^2)):jointAdmissible N (fun p↦g (p.1-p.2)):=by
  intro a b c d
  let A:=orbitalPair a b
  let B:=orbitalPair c d
  have J0:Integrable (fun p:ℝ×ℝ↦‖A p.1‖*‖B p.2‖) (stdGaussian.prod stdGaussian):=
    (orbital_integrable a b).norm.mul_prod (orbital_integrable c d).norm
  have J1:Integrable (fun p:ℝ×ℝ↦‖p.1^2*A p.1‖*‖B p.2‖) (stdGaussian.prod stdGaussian):=
    (weighted_orbital_integrable a b 2).norm.mul_prod (orbital_integrable c d).norm
  have J2:Integrable (fun p:ℝ×ℝ↦‖A p.1‖*‖p.2^2*B p.2‖) (stdGaussian.prod stdGaussian):=
    (orbital_integrable a b).norm.mul_prod (weighted_orbital_integrable c d 2).norm
  change Integrable (fun p:ℝ×ℝ↦g (p.1-p.2)*A p.1*B p.2) _
  apply ((J0.add ((J1.add J2).const_mul 2)).const_mul C).mono' (by
    have F:Continuous A:=by unfold A orbitalPair hfun;fun_prop
    have G:Continuous B:=by unfold B orbitalPair hfun;fun_prop
    exact ((M.comp (measurable_fst.sub measurable_snd)).mul (F.measurable.comp measurable_fst) |>.mul
      (G.measurable.comp measurable_snd)).aestronglyMeasurable)
  filter_upwards with p
  have H: (p.1-p.2)^2≤2*(p.1^2+p.2^2):=by nlinarith [sq_nonneg (p.1+p.2)]
  have U:|g (p.1-p.2)|≤C*(1+2*(p.1^2+p.2^2)):=(D _).trans (by gcongr)
  change ‖g (p.1-p.2)*A p.1*B p.2‖≤
      C*(‖A p.1‖*‖B p.2‖+2*(‖p.1^2*A p.1‖*‖B p.2‖+‖A p.1‖*‖p.2^2*B p.2‖))
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p.1),abs_of_nonneg (sq_nonneg p.2)]
  calc
    _≤C*(1+2*(p.1^2+p.2^2))* |A p.1| * |B p.2|:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right U (abs_nonneg _)) (abs_nonneg _)
    _=_:=by ring

theorem joint_product_integrable(N:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible N f):
    Integrable (fun p:ℝ×ℝ↦f p*pairKernel N p.1 p.2) (stdGaussian.prod stdGaussian):=by
  have J:Integrable (fun p:ℝ×ℝ↦∑a:Fin N,∑b:Fin N,
    ((fun q:ℝ×ℝ↦f q*orbitalPair a a q.1*orbitalPair b b q.2)-
      (fun q:ℝ×ℝ↦f q*orbitalPair a b q.1*orbitalPair b a q.2)) p)
    (stdGaussian.prod stdGaussian):=
    integrable_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦(F a a b b).sub (F a b b a)))
  exact J.congr (Filter.Eventually.of_forall (fun p↦pair_kernel_sum N f p.1 p.2))
#print axioms pair_nonnegative
#print axioms gap_admissible
#print axioms joint_product_integrable
end AdS5CFT4.Localization.JointHermite
