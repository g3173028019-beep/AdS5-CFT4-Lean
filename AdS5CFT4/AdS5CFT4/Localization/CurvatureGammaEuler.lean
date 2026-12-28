import AdS5CFT4.Localization.CurvatureGammaPhaseSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
/-! Exact Euler finite Γ quotient equals the exponent of its actual
real arctan phase. All p_n are positive, so there is no cut/branch
ambiguity behind the limiting logarithmic derivative. -/
noncomputable section
open Complex Real Set Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureGammaPhase
open AdS5CFT4.Localization.CurvatureContour

lemma exp_arctan(u:ℝ):
    Complex.exp (2*I*(arctan u:ℂ))=(1+I*(u:ℂ))/(1-I*(u:ℂ)):=by
  have P:0<1+u^2:=by positivity
  have T:0<Real.sqrt (1+u^2):=Real.sqrt_pos.mpr P
  have B:(1-I*(u:ℂ))≠0:=by
    intro H
    have E:=congrArg Complex.re H
    norm_num [Complex.mul_re] at E
  have E:Complex.exp (I*(arctan u:ℂ))=
      (1+I*(u:ℂ))/(Real.sqrt (1+u^2):ℂ):=by
    rw [mul_comm I,Complex.exp_mul_I]
    simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_arctan,Real.sin_arctan,
      Complex.ofReal_div,Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr T.ne']
  rw [show 2*I*(arctan u:ℂ)=I*(arctan u:ℂ)+I*(arctan u:ℂ) by ring,Complex.exp_add,E]
  field_simp [B,Complex.ofReal_ne_zero.mpr T.ne']
  rw [show (Real.sqrt (1+u^2):ℂ)^2=1+(u:ℂ)^2 by
    rw [←Complex.ofReal_pow,Real.sq_sqrt P.le];push_cast;ring]
  ring_nf
  rw [Complex.I_sq,Complex.I_pow_three]
  ring

lemma exp_arctan_neg (u:ℝ):
    Complex.exp (-2*I*(arctan u:ℂ))=(1-I*(u:ℂ))/(1+I*(u:ℂ)):=by
  have H:=exp_arctan (-u)
  simp only [arctan_neg,Complex.ofReal_neg,mul_neg,←sub_eq_add_neg,sub_neg_eq_add] at H
  convert H using 2 <;> ring

lemma arctan_factor (u:ℝ)(j:ℕ):
    ((p j:ℂ)-I*(u:ℂ))/((p j:ℂ)+I*(u:ℂ))=
      Complex.exp (-2*I*(arctan (u/p j):ℂ)):=by
  rw [exp_arctan_neg,Complex.ofReal_div]
  have P:((p j:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (p_pos j).ne'
  have A:(p j:ℂ)+I*(u:ℂ)≠0:=by
    intro H
    have Q:=congrArg Complex.re H
    simp [Complex.mul_re] at Q
    exact (p_pos j).ne' Q
  have B:1+I*((u:ℂ)/(p j:ℂ))≠0:=by
    intro H
    apply A
    have H':(1+I*((u:ℂ)/(p j:ℂ)))*(p j:ℂ)=0:=by rw [H,zero_mul]
    rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ P] at H'
    exact H' 
  field_simp [P,A,B]

lemma finite_product_phase(u:ℝ)(N:ℕ):
    (∏j∈range N,((p j:ℂ)-I*(u:ℂ))/((p j:ℂ)+I*(u:ℂ)))=
      Complex.exp (-2*I*((∑j∈range N,arctan (u/p j)):ℝ)):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [prod_range_succ,sum_range_succ,arctan_factor,ih,←Complex.exp_add]
    congr 1
    push_cast
    ring

lemma gammaSeq_ratio(u:ℝ)(N:ℕ)(N0:N≠0):
    GammaSeq (1+I*(u:ℂ)) N/GammaSeq (1-I*(u:ℂ)) N=
      Complex.exp (2*I*((u*Real.log (N:ℝ)-(∑j∈range (N+1),arctan (u/p j))):ℝ)):=by
  have NN:0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero N0
  have Nc:(N:ℂ)≠0:=by exact_mod_cast N0
  have P(j:ℕ):(1+I*(u:ℂ)+(j:ℂ))≠0:=by
    intro E
    have H:=congrArg Complex.re E
    simp [Complex.mul_re] at H
    linarith only [H,Nat.cast_nonneg (α:=ℝ) j]
  have Q(j:ℕ):(1-I*(u:ℂ)+(j:ℂ))≠0:=by
    intro E
    have H:=congrArg Complex.re E
    simp [Complex.mul_re] at H
    linarith only [H,Nat.cast_nonneg (α:=ℝ) j]
  unfold Complex.GammaSeq
  rw [show (N:ℂ)^(1+I*(u:ℂ))=
      Complex.exp ((1+I*(u:ℂ))*Complex.log (N:ℂ)) by
      rw [Complex.cpow_def_of_ne_zero Nc,mul_comm],
    show (N:ℂ)^(1-I*(u:ℂ))=
      Complex.exp ((1-I*(u:ℂ))*Complex.log (N:ℂ)) by
      rw [Complex.cpow_def_of_ne_zero Nc,mul_comm]]
  have Aprod:(∏j∈range (N+1),(1+I*(u:ℂ)+(j:ℂ)))≠0:=prod_ne_zero_iff.mpr (fun j _=>P j)
  have Bprod:(∏j∈range (N+1),(1-I*(u:ℂ)+(j:ℂ)))≠0:=prod_ne_zero_iff.mpr (fun j _=>Q j)
  have Fac:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  have EQ:Complex.exp ((1+I*(u:ℂ))*Complex.log (N:ℂ))*(N.factorial:ℂ)/
        (∏j∈range (N+1),(1+I*(u:ℂ)+(j:ℂ))) /
      (Complex.exp ((1-I*(u:ℂ))*Complex.log (N:ℂ))*(N.factorial:ℂ)/
        (∏j∈range (N+1),(1-I*(u:ℂ)+(j:ℂ))))=
      (Complex.exp ((1+I*(u:ℂ))*Complex.log (N:ℂ))/Complex.exp ((1-I*(u:ℂ))*Complex.log (N:ℂ)))*
      ((∏j∈range (N+1),(1-I*(u:ℂ)+(j:ℂ)))/(∏j∈range (N+1),(1+I*(u:ℂ)+(j:ℂ)))):=by
    field_simp [Aprod,Bprod,Fac,Complex.exp_ne_zero]
  rw [EQ,←Complex.exp_sub,show (1+I*(u:ℂ))*Complex.log (N:ℂ)-(1-I*(u:ℂ))*Complex.log (N:ℂ)=2*I*(u:ℂ)*Complex.log (N:ℂ) by ring,
    ←Finset.prod_div_distrib]
  have E:(∏j∈range (N+1),(1-I*(u:ℂ)+(j:ℂ))/(1+I*(u:ℂ)+(j:ℂ)))=
    ∏j∈range (N+1),((p j:ℂ)-I*(u:ℂ))/((p j:ℂ)+I*(u:ℂ)):=by
    apply prod_congr rfl
    intro j _
    unfold p
    push_cast
    congr 1 <;> ring
  rw [E,finite_product_phase,←Complex.exp_add]
  rw [show Complex.log (N:ℂ)=(Real.log (N:ℝ):ℂ) by exact (Complex.ofReal_log NN.le).symm]
  congr 1
  push_cast
  ring

#print axioms gammaSeq_ratio
end AdS5CFT4.Localization.CurvatureGammaPhase
