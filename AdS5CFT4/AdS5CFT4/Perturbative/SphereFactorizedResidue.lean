import AdS5CFT4.Perturbative.SphereGammaPole
import Mathlib.Analysis.Meromorphic.Complex

/-! The meromorphic Gamma quotient fixed by the true convergent
sphere integral has a genuine simple pole coefficient at each
a=-n for 0<b<1. The residue of this scalar beta factor is the
square of a finite polynomial divided by (n!)². This is a
closed-string scalar pole factorization, not a determination
of the full polarization-dependent string-state vertex sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Complex Filter Finset Set
open scoped Topology

def gammaContinuation(a b:ℂ):ℂ:=num a b/den a b

theorem continuation_meromorphic(b:ℂ):Meromorphic (fun a=>gammaContinuation a b):=by
  intro a
  have M(f:ℂ→ℂ)(h:AnalyticAt ℂ f a):MeromorphicAt (fun w=>Gamma (f w)) a:=
    (Meromorphic.Gamma (f a)).comp_analyticAt h
  have G1:MeromorphicAt (fun w=>Gamma (1-w-b)) a:=M _ (by fun_prop)
  have G2:MeromorphicAt (fun w=>Gamma (1-w)) a:=M _ (by fun_prop)
  have G3:MeromorphicAt (fun w=>Gamma (w+b)) a:=M _ (by fun_prop)
  exact ((((MeromorphicAt.const (Real.pi:ℂ) a).mul (Meromorphic.Gamma a)).mul
    (MeromorphicAt.const (Gamma b) a)).mul G1).div ((G2.mul
      (MeromorphicAt.const (Gamma (1-b)) a)).mul G3)

theorem continuation_agrees(a b:ℂ)(ha:0<a.re)(hb:0<b.re)(hs:a.re+b.re<1):
    gammaContinuation a b=complexIntegral a b:=(complex_beta a b ha hb hs).symm

lemma cont_shift(f:ℂ→ℂ)(C:Continuous f):
    Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (f 0)):=
  tendsto_nhdsWithin_of_tendsto_nhds (C.tendsto 0)

def rawResidue(n:ℕ)(b:ℝ):ℂ:=(Real.pi:ℂ)*((-1:ℂ)^n/(n.factorial:ℂ))*
    Gamma (b:ℂ)*Gamma (1+(n:ℂ)-b)/
    (Gamma (1+(n:ℂ))*Gamma (1-(b:ℂ))*Gamma ((b:ℂ)-n))

theorem raw_pole(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    Tendsto (fun w:ℂ=>w*gammaContinuation (w-n) b)
      (𝓝[≠] 0) (𝓝 (rawResidue n b)):=by
  have L:=gamma_pole n
  have H1:0<(1+(n:ℂ)-b).re:=by simp;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have H2:0<(1+(n:ℂ)).re:=by simp;positivity
  have H3:0<(1-(b:ℂ)).re:=by simp;linarith
  have G1:ContinuousAt Gamma (1+(n:ℂ)-b):=(gamma_diff _ H1).continuousAt
  have G2:ContinuousAt Gamma (1+(n:ℂ)):=(gamma_diff _ H2).continuousAt
  have G3:ContinuousAt Gamma ((b:ℂ)-n):=(differentiableAt_Gamma _ (noninteger_shift b hb hB n)).continuousAt
  have T1:Tendsto (fun w:ℂ=>Gamma (1-(w-n)-b)) (𝓝[≠] 0) (𝓝 (Gamma (1+(n:ℂ)-b))):=by
    have h:=cont_shift (fun w:ℂ=>1-(w-n)-b) (by fun_prop)
    simp only [zero_sub,sub_neg_eq_add] at h
    exact G1.tendsto.comp h
  have T2:Tendsto (fun w:ℂ=>Gamma (1-(w-n))) (𝓝[≠] 0) (𝓝 (Gamma (1+(n:ℂ)))):=by
    have h:=cont_shift (fun w:ℂ=>1-(w-n)) (by fun_prop)
    simp only [zero_sub,sub_neg_eq_add] at h
    exact G2.tendsto.comp h
  have T3:Tendsto (fun w:ℂ=>Gamma (w-n+b)) (𝓝[≠] 0) (𝓝 (Gamma ((b:ℂ)-n))):=by
    have h:=cont_shift (fun w:ℂ=>w-n+b) (by fun_prop)
    rw [show (0:ℂ)-n+b=(b:ℂ)-n by ring] at h
    exact G3.tendsto.comp h
  have DN:Gamma (1+(n:ℂ))*Gamma (1-(b:ℂ))*Gamma ((b:ℂ)-n)≠0:=
    mul_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos H2) (Gamma_ne_zero_of_re_pos H3))
      (shifted_gamma_nonzero b hb hB n)
  have U:=(((tendsto_const_nhds (x:=(Real.pi:ℂ))).mul L).mul
    (tendsto_const_nhds (x:=Gamma (b:ℂ)))).mul T1
  have D:=
    (T2.mul (tendsto_const_nhds (x:=Gamma (1-(b:ℂ))))).mul T3
  have J:=U.div D DN
  change Tendsto (fun w:ℂ=>((Real.pi:ℂ)*puncturedGamma n w*Gamma (b:ℂ)*Gamma (1-(w-n)-b))/
    (Gamma (1-(w-n))*Gamma (1-(b:ℂ))*Gamma (w-n+b))) _ (𝓝 (rawResidue n b)) at J
  refine J.congr' ?_
  exact Eventually.of_forall (fun w=>by unfold puncturedGamma gammaContinuation num den;ring)

theorem raw_factorized(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    rawResidue n b=(Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2:=by
  unfold rawResidue
  rw [shifted_gamma_product b hb hB n,positive_gamma_product b hb hB n]
  rw [add_comm 1 (n:ℂ),Gamma_nat_eq_factorial]
  have A:Gamma ((b:ℂ)-n)≠0:=shifted_gamma_nonzero b hb hB n
  have B:Gamma (1-(b:ℂ))≠0:=Gamma_ne_zero_of_re_pos (by simp;linarith)
  have F:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have S:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow];norm_num
  field_simp [A,B,F]
  -- The sign from the Gamma residue cancels the sign of the rising Pochhammer factor.
  have T:(-1:ℂ)^(n*2)=1:=by rw [pow_mul,pow_two,S]
  ring_nf
  rw [T,mul_one]

theorem genuine_factorized_pole(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    Tendsto (fun w:ℂ=>w*gammaContinuation (w-n) b) (𝓝[≠] 0)
      (𝓝 ((Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2)):=by
  rw [←raw_factorized n b hb hB]
  exact raw_pole n b hb hB

theorem diskPolynomial_nonzero(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    diskPolynomial n b≠0:=by
  unfold diskPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  intro E
  have J:=congrArg Complex.re E
  simp at J
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem actual_nonzero_residue(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    (Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2≠0:=by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (pow_ne_zero 2 (div_ne_zero (diskPolynomial_nonzero n b hb hB)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))
#print axioms continuation_meromorphic
#print axioms genuine_factorized_pole
#print axioms actual_nonzero_residue
end AdS5CFT4.Perturbative.Sphere
