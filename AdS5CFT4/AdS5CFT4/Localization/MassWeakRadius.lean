import AdS5CFT4.Localization.MassWeakPlanar
import AdS5CFT4.Localization.MassWeakGapCoefficients
/-! # Exact planar coefficient growth and weak-series radius
The genus-zero perturbative coefficient from the genuine measure
is explicit. The series converges for |u|<1/4 and fails even the
term test for |u|>1/4. No claim at the boundary is needed for
its exact open radius in the 't Hooft coupling variable.
-/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel

theorem c_formula(k:ℕ):c k=(k+3:ℝ)*(k+2)*(k+1)/6:=by
  have E:=choose_fact (k+3) 3 (by omega)
  rw [show k+3-3=k by omega] at E
  rw [show k+3=k+2+1 by omega,Nat.factorial_succ (k+2),
    show k+2=k+1+1 by omega,Nat.factorial_succ (k+1),Nat.factorial_succ k] at E
  norm_num at E;push_cast at E
  have F:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  unfold c
  have E0:((k+3).choose 3:ℝ)=(k+3:ℝ)*(k+2)*(k+1)/6:=by
    apply mul_left_cancel₀ F.ne'
    nlinarith only [E]
  exact E0

theorem d_formula(k:ℕ):d k=(k+2:ℝ)*(k+1)*k/6:=by
  cases k with
  | zero => norm_num [d]
  | succ k => rw [d_succ,c_formula];push_cast;ring
theorem A_formula(k:ℕ):A k=(k+1:ℝ)*(k+2)*(2*k+3)/2:=by
  unfold A;rw [c_formula,d_formula];ring

theorem planar_explicit(u:ℝ)(U:4*|u|<1):
    PlanarGap.average (fun z↦J (u*z))=
      ∑'k:ℕ,(-1)^k*((k+1:ℝ)*(k+2)*(2*k+3)/2)*u^(2*(k+1))*
        MassKernel.moment (2*k+3)*(cat (k+1)*cat (k+2)):=by
  rw [actual_planar_series u U]
  apply tsum_congr;intro k
  unfold planarCoeff gapMoment
  rw [gap_even_exact,A_formula]

theorem cat_pos(k:ℕ):0 < cat k:=by
  unfold cat
  have A:0<((2*k).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (2*k)
  have B:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have C:0<((k+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k+1)
  positivity

theorem cat_recurrence(k:ℕ):cat (k+1)=2*(2*k+1:ℝ)/(k+2)*cat k:=by
  unfold cat
  rw [show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ (k+1),Nat.factorial_succ k]
  push_cast
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity,
    show (k.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero k,
    show ((k+1).factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero (k+1)]
  ring

def growth(k:ℕ)(u:ℝ):ℝ:=cat (k+1)*cat (k+2)*(u^2)^(k+1)
def ratio(k:ℕ)(u:ℝ):ℝ:=u^2*((4:ℝ)-6/(k+3))*((4:ℝ)-6/(k+4))
theorem growth_pos(k:ℕ){u:ℝ}(U:u≠0):0 < growth k u:=by
  unfold growth
  have :=cat_pos (k+1);have :=cat_pos (k+2);positivity
theorem growth_step(k:ℕ)(u:ℝ):growth (k+1) u=ratio k u*growth k u:=by
  unfold growth
  conv_lhs => rw [cat_recurrence (k+1),cat_recurrence (k+2),pow_succ]
  unfold ratio
  push_cast
  field_simp [show (k:ℝ)+3≠0 by positivity,show (k:ℝ)+4≠0 by positivity]
  ring

theorem ratio_limit(u:ℝ):Tendsto (fun k:ℕ↦ratio k u) atTop (𝓝 (16*u^2)):=by
  have I(j:ℝ):Tendsto (fun k:ℕ↦6/((k:ℝ)+j)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ j tendsto_natCast_atTop_atTop)
  have H:=(((I 3).const_sub 4).mul ((I 4).const_sub 4)).const_mul (u^2)
  convert H using 1
  · funext k;unfold ratio;ring
  · congr 1;ring

theorem A_lower(k:ℕ):1≤A k:=by
  rw [A_formula]
  have a:0≤(k:ℝ):=by positivity
  calc
    (1:ℝ)≤(1:ℝ)*2*3/2:=by norm_num
    _≤_:=by gcongr <;>linarith
theorem moment_lower(k:ℕ):1≤MassKernel.moment (2*k+3):=by
  unfold MassKernel.moment
  have S:=sum_moment (show 1<2*k+3 by omega)
  have H:=S.sum_le_tsum ({0}:Finset ℕ) (fun j _↦by have :=p_pos j;positivity)
  simpa [p] using H

theorem exact_term_abs(k:ℕ)(u:ℝ):
    |planarCoeff k u|=A k*MassKernel.moment (2*k+3)*growth k u:=by
  unfold planarCoeff gapMoment growth
  rw [gap_even_exact]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (A_nonneg k),abs_of_nonneg (moment_nonneg _),
    abs_of_pos (cat_pos _)]
  rw [pow_mul,sq_abs]
  ring
theorem growth_le_term(k:ℕ)(u:ℝ):growth k u≤|planarCoeff k u|:=by
  rw [exact_term_abs]
  have H:0 ≤ growth k u:=by unfold growth;have A:=cat_pos (k+1);have B:=cat_pos (k+2);positivity
  calc
    _=1*growth k u:=by ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ H
      exact one_le_mul_of_one_le_of_one_le (A_lower _) (moment_lower _)

theorem outside_radius(u:ℝ)(U:1<4*|u|):¬Summable (fun k↦planarCoeff k u):=by
  have U0:u≠0:=by intro E;norm_num [E] at U
  have U1:1<16*u^2:=by
    have E:=pow_lt_pow_left₀ U (by norm_num:(0:ℝ)≤1) (by decide:2≠0)
    nlinarith [sq_abs u]
  have H:∀ᶠk:ℕ in atTop,1<ratio k u:=(ratio_limit u).eventually (Ioi_mem_nhds U1)
  obtain ⟨K,H⟩:=eventually_atTop.1 H
  have step(k:ℕ)(K0:K≤k):growth k u ≤ growth (k+1) u:=by
    rw [growth_step]
    exact le_mul_of_one_le_left (growth_pos k U0).le (H k K0).le
  have low(j:ℕ):growth K u≤growth (K+j) u:=by
    induction j with
    | zero=>simp
    | succ j IH=>exact IH.trans (step (K+j) (by omega))
  intro S
  have T:=S.tendsto_atTop_zero.abs
  have P:0<growth K u:=growth_pos K U0
  obtain ⟨J,J0⟩:=eventually_atTop.1 (T.eventually (Iio_mem_nhds P))
  have E:=low J
  have A:=growth_le_term (K+J) u
  have B:=J0 (K+J) (by omega)
  linarith
#print axioms planar_explicit
#print axioms outside_radius
end AdS5CFT4.Localization.MassWeakSeries
