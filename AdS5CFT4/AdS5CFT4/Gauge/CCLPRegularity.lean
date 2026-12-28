import AdS5CFT4.Gauge.CCLPMetric
/-! Necessary BPS regular-horizon condition from the *actual* K+ norm.
Assume a positive-area horizon with the original nondegenerate torus
completion in Eq.(18): the temporal Schur complement vanishes there,
and angular directions have positive quadratic coefficients. Then
the causal K+ must have zero norm. The following theorem derives the
parameter/charge choice, including the equal-spin branch, instead
of assuming the regularity equation (20). It does not assert global
causality for all mixed-sign rotation parameters. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real
theorem null_numerator {a b q x s:ℝ}(A:xi a≠0)(B:xi b≠0)(R:rho a b x s≠0)
    (H:tangentMetric a b (q*(1+a+b)) q x s spinK spinK=0):
    causalNumerator a b q x s=0:=by
  rw [causal_form_actual A B R] at H
  have Ap:1+a≠0:=by intro K;apply A;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-a)*K
  have Bp:1+b≠0:=by intro K;apply B;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-b)*K
  have Z:((1+a)*(1+b)*rho a b x s)^2≠0:=pow_ne_zero _ (mul_ne_zero (mul_ne_zero Ap Bp) R)
  have K:= (div_eq_zero_iff.mp H).resolve_right Z
  nlinarith
theorem regular_null_from_positive_square {a b q x s:ℝ}(A:xi a≠0)(B:xi b≠0)(R:rho a b x s≠0)
    {Bφ Bψ v1 v2:ℝ}(pφ:0<Bφ)(pψ:0<Bψ)
    (completion:tangentMetric a b (q*(1+a+b)) q x s spinK spinK=Bφ*v1^2+Bψ*v2^2):
    v1=0∧v2=0∧causalNumerator a b q x s=0:=by
  have H:0≤tangentMetric a b (q*(1+a+b)) q x s spinK spinK:=by rw [completion];positivity
  have N:tangentMetric a b (q*(1+a+b)) q x s spinK spinK≤0:=by
    rw [causal_form_actual A B R]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  have K: tangentMetric a b (q*(1+a+b)) q x s spinK spinK=0:=le_antisymm N H
  have Q:=null_numerator A B R K
  rw [completion] at K
  have F:0≤Bφ*v1^2:=by positivity
  have G:0≤Bψ*v2^2:=by positivity
  have F0:Bφ*v1^2=0:=by linarith
  have G0:Bψ*v2^2=0:=by linarith
  have U: v1^2=0:=(mul_eq_zero.mp F0).resolve_left pφ.ne'
  have V: v2^2=0:=(mul_eq_zero.mp G0).resolve_left pψ.ne'
  exact ⟨by nlinarith,by nlinarith,Q⟩
theorem endpoint_affinity {a b q x:ℝ}(A:1+a≠0)(B:1+b≠0)
    (N0:causalNumerator a b q x 0=0)(N1:causalNumerator a b q x 1=0):
    (1+b)*(x+a^2)=q ∧ (1+a)*(x+b^2)=q:=by
  unfold causalNumerator rho at N0 N1
  norm_num at N0 N1
  constructor
  · apply mul_left_cancel₀ A
    linear_combination N0
  · apply mul_left_cancel₀ B
    linear_combination N1
theorem necessary_regular_parameters {a b q x:ℝ}(al:-1<a)(bl:-1<b)(xp:0<x)
    (N0:causalNumerator a b q x 0=0)(N1:causalNumerator a b q x 1=0)
    (horizon:AdS5CFT4.SUSY.IndexHorizon.radial a b q (q*(1+a+b)) x=0):
    x=h a b ∧ q=charge a b:=by
  have A:1+a≠0:=by linarith
  have B:1+b≠0:=by linarith
  obtain ⟨U,V⟩:=endpoint_affinity A B N0 N1
  by_cases H:a=b
  · subst b
    have J:q=(1+a)*(x+a^2):=U.symm
    rw [J] at horizon
    have F:AdS5CFT4.SUSY.IndexHorizon.radial a a ((1+a)*(x+a^2)) (((1+a)*(x+a^2))*(1+a+a)) x=
        (a^2+x)*(x-h a a)^2:=by
      unfold AdS5CFT4.SUSY.IndexHorizon.radial h AdS5CFT4.SUSY.IndexHorizon.rad2;ring
    rw [F] at horizon
    have P:0<a^2+x:=by positivity
    have X:x=h a a:=by have E:=(mul_eq_zero.mp horizon).resolve_left P.ne';nlinarith
    refine ⟨X,?_⟩
    rw [J,X]
    unfold h charge AdS5CFT4.SUSY.IndexHorizon.rad2 AdS5CFT4.SUSY.IndexHorizon.q0
    ring
  · have E:(a-b)*(x-h a b)=0:=by unfold h AdS5CFT4.SUSY.IndexHorizon.rad2;linear_combination V-U
    have X:x=h a b:=sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr H))
    refine ⟨X,?_⟩
    rw [←U,X]
    unfold h charge AdS5CFT4.SUSY.IndexHorizon.rad2 AdS5CFT4.SUSY.IndexHorizon.q0
    ring
#print axioms regular_null_from_positive_square
#print axioms necessary_regular_parameters
end AdS5CFT4.Gauge.CCLP
