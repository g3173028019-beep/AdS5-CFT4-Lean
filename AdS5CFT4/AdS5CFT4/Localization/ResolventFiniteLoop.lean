import AdS5CFT4.Localization.ResolventSteinCartan
/-! # Actual finite-rank complex resolvent loop equation
Every operation integrates against the original true Vandermonde²
Gaussian. Derivatives of the finite polynomial density are tested
with the bounded off-real rational kernel; no expansion at infinity
or formal moment series is used. -/
open Complex MeasureTheory Finset MvPolynomial
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open MatrixStein

def read{N:ℕ}(f:cartan N→ℂ):ℂ:=
  (∫x:cartan N,(weylWeight x:ℂ)*f x ∂gaussianCartan N)/(partition N:ℂ)

theorem trace_bound{N:ℕ}{z:ℂ}(H:z.im≠0)(x:cartan N):
    ‖traceR z x‖≤(N:ℝ)*|z.im|⁻¹:=by
  unfold traceR
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun i _↦R_bound H (x i))).trans_eq (by simp [nsmul_eq_mul])

theorem trace_continuous{N:ℕ}{z:ℂ}(H:z.im≠0):Continuous (traceR (N:=N) z):=by
  unfold traceR
  exact continuous_finsetSum _ (fun i _↦(R_continuous H).comp (continuous_apply i))

theorem weight_int{N:ℕ}:Integrable (weylWeight (N:=N)) (gaussianCartan N):=by
  simpa only [z_eval] using (integrableP (MatrixStein.z N))

theorem read_int{N:ℕ}(f:cartan N→ℂ)(F:Measurable f)(B:ℝ)(H:∀x,‖f x‖≤B):
    Integrable (fun x:cartan N↦(weylWeight x:ℂ)*f x) (gaussianCartan N):=by
  apply ((weight_int (N:=N)).norm.mul_const B).mono'
    ((weight_int (N:=N)).ofReal.aestronglyMeasurable.mul F.aestronglyMeasurable)
  filter_upwards with x
  change ‖(weylWeight x:ℂ)*f x‖≤‖weylWeight x‖*B
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (H x) (norm_nonneg _)

theorem actual_trace_int{N:ℕ}{z:ℂ}(H:z.im≠0)(k:ℕ):
    Integrable (fun x:cartan N↦(weylWeight x:ℂ)*(traceR z x)^k) (gaussianCartan N):=
  read_int _ ((trace_continuous H).pow k).measurable _ (fun x↦by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (trace_bound H x) k)

theorem read_one(N:ℕ):read (N:=N) (fun _↦1)=1:=by
  unfold read
  simp only [mul_one,integral_complex_ofReal]
  have E:(∫x:cartan N,weylWeight x ∂gaussianCartan N)=partition N:=by
    simp [partition,sourceIntegral,sourceWeight]
  rw [E,div_self (by exact_mod_cast (partition_pos N).ne')]

theorem actual_integrated_field(N:ℕ){z:ℂ}(H:z.im≠0):
    (∫x:cartan N,∑i:Fin N,(x i:ℂ)*R z (x i)*(weylWeight x:ℂ) ∂gaussianCartan N)=
      ∫x:cartan N,(weylWeight x:ℂ)*(traceR z x)^2 ∂gaussianCartan N:=by
  have L:∀i:Fin N, Integrable (fun x:cartan N↦(x i:ℂ)*R z (x i)*(weylWeight x:ℂ)) (gaussianCartan N):=by
    intro i
    apply (marked_int H i 1 (X i*MatrixStein.z N)).congr
    exact Filter.Eventually.of_forall (fun x↦by simp [evalC,z_eval];ring)
  have A: (∫x:cartan N,∑i:Fin N,(x i:ℂ)*R z (x i)*(weylWeight x:ℂ) ∂gaussianCartan N)=
      ∑i:Fin N,avgR z i 1 (X i*MatrixStein.z N):=by
    rw [integral_finsetSum _ (fun i _↦L i)]
    apply sum_congr rfl;intro i _
    unfold avgR
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x↦by simp [evalC,z_eval];ring)
  rw [A]
  simp_rw [marked_stein H,sum_add_distrib,avgR]
  rw [←integral_finsetSum _ (fun i _↦marked_int H i 1 (pderiv i (MatrixStein.z N))),
    ←integral_finsetSum _ (fun i _↦marked_int H i 2 (MatrixStein.z N)),
    ←integral_add (integrable_finsetSum _ (fun i _↦marked_int H i 1 (pderiv i (MatrixStein.z N))))
      (integrable_finsetSum _ (fun i _↦marked_int H i 2 (MatrixStein.z N)))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by
    have W:(∑i:Fin N,evalC x (pderiv i (MatrixStein.z N))*(R z (x i))^1)=V z x (MatrixStein.z N):=by
      unfold V;simp only [pow_one];apply sum_congr rfl;intro i _;ring
    change (∑i:Fin N,evalC x (pderiv i (MatrixStein.z N))*(R z (x i))^1)+
      (∑i:Fin N,evalC x (MatrixStein.z N)*(R z (x i))^2)=(weylWeight x:ℂ)*traceR z x^2
    rw [W,V_weight H,pair_square]
    simp only [evalC,z_eval,←mul_sum]
    ring)

theorem finite_loop(N:ℕ){z:ℂ}(H:z.im≠0):
    z*read (traceR (N:=N) z)-(N:ℂ)=read (fun x:cartan N↦(traceR z x)^2):=by
  have A:=actual_integrated_field N H
  simp_rw [derivative_sum H,mul_sub] at A
  have P:=actual_trace_int (N:=N) H 1
  have W:Integrable (fun x:cartan N↦(weylWeight x:ℂ)*(N:ℂ)) (gaussianCartan N):=
    ((weight_int (N:=N)).ofReal.mul_const _)
  simp_rw [show ∀x:cartan N,(weylWeight x:ℂ)*(z*traceR z x)=z*((weylWeight x:ℂ)*traceR z x) by intro x;ring] at A
  rw [integral_sub (by simpa only [pow_one] using P.const_mul z) W,integral_const_mul,integral_mul_const,
    integral_complex_ofReal] at A
  have E:(∫x:cartan N,weylWeight x ∂gaussianCartan N)=partition N:=by simp [partition,sourceIntegral,sourceWeight]
  rw [E] at A
  unfold read
  have K:(partition N:ℂ)≠0:=by exact_mod_cast (partition_pos N).ne'
  apply (eq_div_iff K).2
  rw [←A]
  field_simp [K] <;> ring

#print axioms actual_integrated_field
#print axioms finite_loop
end AdS5CFT4.Localization.Resolvent
