import AdS5CFT4.Localization.AnnularTracelessCovLimit
import AdS5CFT4.Localization.AnnularChebyshev
/-! The exact real projected finite-rank polynomial covariance loses
only Fourier mode one in the limit. The Chebyshev family with m≥2
retains its diagonal variance m, whereas the literal m=1 trace vanishes. -/
open Real Finset Filter MvPolynomial MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter
open Annular MatrixStein

theorem one_mode(p:ℕ):annularCoefficient p 1=(circleVariable^p).coeff 1:=by
  rw [annular_extended (p+1) p 1 (by omega),sum_eq_single 0]
  · simp only [Nat.cast_zero,zero_add,pow_one,one_mul,Nat.cast_one]
    have E:circleVariable.coeff 1=1:=by rw [←pow_one circleVariable,←walk_coeff];norm_num [walk]
    rw [E,mul_one]
  · intro k _ K
    have J:(circleVariable^1).coeff (k+1:ℕ)=0:=by
      rw [←walk_coeff]
      exact walk_band 1 _ (Or.inl (by omega))
    rw [J,mul_zero]
  · simp

theorem center_mode(p:ℕ):(p:ℝ)*semicircleMoment (p-1)=(circleVariable^p).coeff 1:=by
  have L:=covariance_limit p 1
  simp_rw [SU_linear_cov_zero] at L
  have E:limitCov p 1=0:=tendsto_nhds_unique L tendsto_const_nhds
  unfold limitCov centerCorrection semicircleMoment at E
  simp only [Nat.cast_one,Nat.sub_self,pow_zero,semicircle_mass,mul_one] at E
  rw [one_mode] at E
  unfold semicircleMoment
  linarith

theorem correction_product(p q:ℕ):centerCorrection p q=
    (circleVariable^p).coeff 1*(circleVariable^q).coeff 1:=by
  unfold centerCorrection
  rw [show (p:ℝ)*(q:ℝ)*semicircleMoment (p-1)*semicircleMoment (q-1)=
    ((p:ℝ)*semicircleMoment (p-1))*((q:ℝ)*semicircleMoment (q-1)) by ring,center_mode,center_mode]

def polySU(N D:ℕ)(f:ℕ→ℝ):Poly N:=∑p∈range D,C (f p)*S N p

def polynomialCovSU(n D:ℕ)(f g:ℕ→ℝ):ℝ:=
  W (polySU (n+2) D f*polySU (n+2) D g)-
    W (polySU (n+2) D f)*W (polySU (n+2) D g)

theorem actual_poly_su{N:ℕ}(D:ℕ)(f:ℕ→ℝ)(x:cartan N):
    eval x (polySU N D f)=tracePolynomial N D f (traceFree x):=by
  simp [polySU,tracePolynomial,S_eval]

theorem actual_cov_su(n D:ℕ)(f g:ℕ→ℝ):polynomialCovSU n D f g=
    (∫x,tracePolynomial (n+2) D f (traceFree x)*tracePolynomial (n+2) D g (traceFree x) ∂weylMeasure (n+2))/partition (n+2)-
    ((∫x,tracePolynomial (n+2) D f (traceFree x) ∂weylMeasure (n+2))/partition (n+2))*
    ((∫x,tracePolynomial (n+2) D g (traceFree x) ∂weylMeasure (n+2))/partition (n+2)):=by
  simp [polynomialCovSU,measured,map_mul,actual_poly_su]

theorem poly_cov_linear(n D:ℕ)(f g:ℕ→ℝ):polynomialCovSU n D f g=
    ∑p∈range D,∑q∈range D,f p*g q*covarianceSU n p q:=by
  unfold polynomialCovSU polySU
  rw [sum_mul]
  simp_rw [mul_sum,W_sum,W_Cmul]
  rw [sum_mul]
  simp_rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  unfold covarianceSU meanSU productSU
  have E:C (f p)*S (n+2) p*(C (g q)*S (n+2) q)=
      C (f p*g q)*(S (n+2) p*S (n+2) q):=by rw [map_mul];ring
  rw [E,W_Cmul]
  ring

theorem poly_center_coeff(D:ℕ)(f g:ℕ→ℝ):
    (∑p∈range D,∑q∈range D,f p*g q*centerCorrection p q)=
      (polynomialLaurent D f).coeff 1*(polynomialLaurent D g).coeff 1:=by
  simp_rw [correction_product,laurent_poly_coeff,sum_mul,mul_sum]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  ring

theorem polynomial_cov_su_limit(D:ℕ)(f g:ℕ→ℝ):
    Tendsto (fun n:ℕ↦polynomialCovSU n D f g) atTop
      (𝓝 ((∑k∈range D,((k:ℝ)+1)*(polynomialLaurent D f).coeff (k+1:ℕ)*
        (polynomialLaurent D g).coeff (k+1:ℕ))-
        (polynomialLaurent D f).coeff 1*(polynomialLaurent D g).coeff 1)):=by
  have T:Tendsto (fun n:ℕ↦polynomialCovSU n D f g) atTop
      (𝓝 (∑p∈range D,∑q∈range D,f p*g q*limitCov p q)):=by
    simp_rw [poly_cov_linear]
    exact tendsto_finsetSum _ (fun p _↦tendsto_finsetSum _ (fun q _↦(covariance_limit p q).const_mul _))
  have U:Tendsto (fun n:ℕ↦polynomialConnected n D f g) atTop
      (𝓝 (∑p∈range D,∑q∈range D,f p*g q*annularCoefficient p q)):=by
    simp_rw [polynomial_connected_linear]
    exact tendsto_finsetSum _ (fun p _↦tendsto_finsetSum _ (fun q _↦(measured_annular_limit p q).const_mul _))
  have E:=tendsto_nhds_unique U (polynomial_annular_limit D f g)
  unfold limitCov at T
  simp_rw [mul_sub,sum_sub_distrib] at T
  rwa [E,poly_center_coeff] at T

theorem cheb_su_limit(D m n:ℕ)(M:0<m)(MD:m<D)(ND:n<D):
    Tendsto (fun N:ℕ↦polynomialCovSU N D (cheb m).coeff (cheb n).coeff) atTop
      (𝓝 (if m=n ∧ 1<m then (m:ℝ) else 0)):=by
  have H:=polynomial_cov_su_limit D (cheb m).coeff (cheb n).coeff
  have A:=cheb_positive_mode D m 0 MD
  have B:=cheb_positive_mode D n 0 ND
  norm_num at A B
  rw [diagonal_cheb_sum D m n M MD ND,A,B] at H
  have K:(if m=n then (m:ℝ) else 0)-
      (if 0+1=m then (1:ℝ) else 0)*(if 0+1=n then (1:ℝ) else 0)=
      (if m=n ∧ 1<m then (m:ℝ) else 0):=by
    by_cases E:m=n
    · subst n
      by_cases F:1<m
      · simp [F,show 1≠m by omega]
      · have J:m=1:=by omega
        simp [J]
    · simp only [E,false_and,if_false]
      by_cases F:1=m
      · simp [F,E]
      · simp [F]
  rw [K] at H
  exact H
#print axioms center_mode
#print axioms actual_cov_su
#print axioms polynomial_cov_su_limit
#print axioms cheb_su_limit
end AdS5CFT4.Localization.AnnularCenter
