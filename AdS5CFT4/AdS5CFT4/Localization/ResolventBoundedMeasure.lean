import AdS5CFT4.Localization.JointHermiteOneMoment
/-! # Actual bounded measurable one- and two-marked Weyl tests
Extend the original Hermite projection marginal to all bounded
measurable real functions, including real/imaginary parts of an
off-real resolvent. This is an actual unbounded-eigenvalue measure,
not a compactly supported finite-rank approximation. -/
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.Resolvent.Bounded
open JointHermite HermiteKernel WilsonMultiplicative

def bounded(f:ℝ→ℝ)(C:ℝ):Prop:=∀x,|f x|≤C

theorem joint_bounded(N:ℕ)(f:ℝ×ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)
    (H:∀p,|f p|≤C):jointAdmissible N f:=by
  intro a b c d
  let A:=orbitalPair a b
  let B:=orbitalPair c d
  have I:=((orbital_integrable a b).norm.mul_prod (orbital_integrable c d).norm).const_mul C
  have A0:Continuous A:=by unfold A orbitalPair hfun;fun_prop
  have B0:Continuous B:=by unfold B orbitalPair hfun;fun_prop
  change Integrable (fun p:ℝ×ℝ↦f p*A p.1*B p.2) plane
  apply I.mono' ((M.mul (A0.measurable.comp measurable_fst)).mul (B0.measurable.comp measurable_snd)).aestronglyMeasurable
  filter_upwards with p
  change ‖f p*A p.1*B p.2‖≤C*(‖A p.1‖*‖B p.2‖)
  simp only [norm_mul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H _) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)

theorem diag_int(N:ℕ)(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Integrable (fun x:ℝ↦f x*kernel N x x) stdGaussian:=by
  have I:Integrable (fun x:ℝ↦kernel N x x) stdGaussian:=by simpa using diag_power_integrable N 0 0
  apply (I.norm.const_mul C).mono'
    (M.aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x*kernel N x x‖≤C*‖kernel N x x‖
  rw [norm_mul,Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (H x) (norm_nonneg _)

def traceTest(N:ℕ)(f:ℝ→ℝ)(x:cartan N):ℝ:=∑i:Fin N,f (x i)
def mean(n:ℕ)(f:ℝ→ℝ):ℝ:=(∫x:cartan (n+2),traceTest (n+2) f x ∂weylMeasure (n+2))/partition (n+2)
def diagMean(N:ℕ)(f:ℝ→ℝ):ℝ:=∫x:ℝ,f x*kernel N x x ∂stdGaussian

theorem coordinate_int(n:ℕ)(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C)(i:Fin (n+2)):
    Integrable (fun x:cartan (n+2)↦f (x i)) (weylMeasure (n+2)):=
  marked_integrable n (fun p↦f p.1) (joint_bounded _ _ (M.comp measurable_fst) C0 (fun p↦H p.1)) i 0

theorem trace_int(n:ℕ)(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Integrable (traceTest (n+2) f) (weylMeasure (n+2)):=
  integrable_finsetSum _ (fun i _↦coordinate_int n f M C0 H i)

theorem actual_one(n:ℕ)(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C):
    mean n f=diagMean (n+2) f:=by
  let N:=n+2
  let F:ℝ×ℝ→ℝ:=fun p↦f p.1
  have A:jointAdmissible N F:=joint_bounded _ _ (M.comp measurable_fst) C0 (fun p↦H p.1)
  have E:observed n F=(n+1:ℝ)*mean n f:=by
    unfold observed mean traceTest
    have Q(x:cartan N):(∑j:Fin N,∑l:Fin (n+1),F (x j,x (j.succAbove l)))=(n+1:ℝ)*(∑j:Fin N,f (x j)):=by
      simp [F,←mul_sum]
    change (∫x:cartan N,∑j:Fin N,∑l:Fin (n+1),F (x j,x (j.succAbove l)) ∂weylMeasure N)/partition N=
      (n+1:ℝ)*((∫x:cartan N,∑j:Fin N,f (x j) ∂weylMeasure N)/partition N)
    simp_rw [Q,integral_const_mul]
    ring
  have X:observed n F=(n+1:ℝ)*diagMean N f:=by
    rw [actual_joint_observed n F A]
    have K(p:ℝ×ℝ):F p*pairKernel N p.1 p.2=F p*directKernel N p-F p*exchangeKernel N p:=by
      unfold pairKernel directKernel exchangeKernel;ring
    change (∫p:ℝ×ℝ,F p*pairKernel N p.1 p.2 ∂plane)=_
    simp_rw [K]
    rw [integral_sub (direct_integrable N F A) (exchange_integrable N F A)]
    have D: (∫p:ℝ×ℝ,F p*directKernel N p ∂plane)=diagMean N f*N:=by
      rw [←diag_mass N,diagMean,←integral_prod_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p↦by unfold F directKernel;ring)
    have J:(∫p:ℝ×ℝ,F p*exchangeKernel N p ∂plane)=diagMean N f:=by
      rw [integral_prod _ (exchange_integrable N F A)]
      simp_rw [F,projection_x,diagMean]
    rw [D,J]
    simp only [N,Nat.cast_add,Nat.cast_ofNat]
    ring
  have Q:(n+1:ℝ)*mean n f=(n+1:ℝ)*diagMean N f:=E.symm.trans X
  exact mul_left_cancel₀ (by positivity:(n+1:ℝ)≠0) Q

#print axioms joint_bounded
#print axioms actual_one
end AdS5CFT4.Localization.Resolvent.Bounded
