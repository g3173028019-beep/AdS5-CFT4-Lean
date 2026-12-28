import AdS5CFT4.Localization.VirasoroEuler
import Mathlib.NumberTheory.ZetaValues

/-! # Genuine closed-string two-vertex contraction: leading small momentum
The Beta integral of the pair of flat transverse world-sheet exponentials
has shape Γ(1+s)/Γ(1+s/2)², s=α′ k₁·k₂. We use real Euler products,
not formal differentiation of divergent harmonic series. The linear
harmonic divergence cancels before passing to the limit. -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ColliderString
open Localization.VirasoroEuler
def amplitude(s:ℝ):=Gamma (1+s)/(Gamma (1+s/2))^2
def δ(s:ℝ)(j:ℕ):=s^2/(4*p j*(p j+s))
def term(s:ℝ)(j:ℕ):=log (1+δ s j)
def upper(s:ℝ):=1/(4*(1-|s|))
def lower(s:ℝ):=1/(4*(1+|s|)+s^2)
def mp(j:ℕ):=1/(p j)^2
theorem p_ge(j:ℕ):1≤p j:=by unfold p;linarith only [Nat.cast_nonneg (α:=ℝ) j]
theorem msum:HasSum mp (π^2/6):=by
  have T:=(hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  change HasSum (fun j:ℕ↦1/(p j)^2) (π^2/6);simpa [p,one_div] using T

theorem local_bound {s:ℝ}(h:|s|≤1/2)(j:ℕ):0<p j+s ∧ 0<p j+s/2 ∧ 0≤δ s j:=by
  have B:=abs_le.mp h
  have P:=p_ge j
  have H:0<p j+s:=by linarith
  exact ⟨H,by linarith,div_nonneg (sq_nonneg _) (by positivity)⟩
theorem log_row {s:ℝ}(h:|s|≤1/2)(j:ℕ):term s j=2*log (1+s/2+j)-log (1+s+j)-log (1+j:ℝ):=by
  obtain ⟨A,B,C⟩:=local_bound h j
  have P:0<p j:=(by linarith [p_ge j])
  have E:1+δ s j=(p j+s/2)^2/((p j+s)*p j):=by unfold δ;field_simp [A.ne',P.ne'] <;>ring
  unfold term;rw [E,log_div (pow_ne_zero 2 B.ne') (mul_ne_zero A.ne' P.ne'),log_pow,log_mul A.ne' P.ne']
  rw [show 1+s/2+j=p j+s/2 by unfold p;ring,show 1+s+j=p j+s by unfold p;ring,show 1+(j:ℝ)=p j by unfold p;ring];push_cast;ring

theorem euler {s:ℝ}(h:|s|≤1/2):
    Tendsto (fun n:ℕ↦∑j∈range (n+1),term s j) atTop (𝓝 (log (amplitude s))):=by
  have A:0<1+s:=by linarith [(abs_le.mp h).1]
  have B:0<1+s/2:=by linarith [(abs_le.mp h).1]
  have L (t:ℝ)(ht:0<t):Tendsto (fun n↦log (GammaSeq t n)) atTop (𝓝 (log (Gamma t))):=
    (GammaSeq_tendsto_Gamma _).log (Gamma_pos_of_pos ht).ne'
  have X:=((L (1+s) A).add (L 1 zero_lt_one)).sub ((L (1+s/2) B).const_mul 2)
  have E:log (amplitude s)=log (Gamma (1+s))+log (Gamma 1)-2*log (Gamma (1+s/2)):=by
    unfold amplitude;rw [log_div (Gamma_pos_of_pos A).ne' (pow_ne_zero _ (Gamma_pos_of_pos B).ne'),log_pow,Gamma_one,log_one,add_zero];norm_num
  rw [E];apply X.congr';filter_upwards [eventually_gt_atTop 0] with n hn
  try simp only [Pi.sub_apply,Pi.add_apply]
  simp_rw [log_row h]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,log_seq A hn,log_seq B hn,log_seq zero_lt_one hn];ring

theorem sandwich {s:ℝ}(h:|s|≤1/2)(j:ℕ):
    s^2*lower s*mp j≤term s j ∧ term s j≤s^2*upper s*mp j:=by
  obtain ⟨a,b,d⟩:=local_bound h j
  have P:=p_ge j
  have P':0<p j:=by linarith
  have A:4*p j*(p j+s)>0:=by positivity
  have B:0<1+δ s j:=by positivity
  have C:0<1-|s|:=by linarith
  have D:0<4*(1+|s|)+s^2:=by positivity
  have sp:s≤ |s| * p j:=(le_abs_self s).trans (le_mul_of_one_le_right (abs_nonneg s) P)
  have p2:1≤p j^2:=by nlinarith
  have LB:4*p j*(p j+s)+s^2≤(4*(1+|s|)+s^2)*p j^2:=by
    nlinarith [mul_nonneg P'.le (sub_nonneg.mpr sp),mul_nonneg (sq_nonneg s) (sub_nonneg.mpr p2)]
  have UB:4*(1-|s|)*p j^2≤4*p j*(p j+s):=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr P) (mul_nonneg (abs_nonneg s) P'.le),mul_le_mul_of_nonneg_left (neg_abs_le s) P'.le]
  have E:1-(1+δ s j)⁻¹=s^2/(4*p j*(p j+s)+s^2):=by
    unfold δ;field_simp [A.ne',(by positivity : 4*p j*(p j+s)+s^2≠0)] <;>ring
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos B);rw [E]
    unfold lower mp
    calc _=s^2/((4*(1+|s|)+s^2)*p j^2):=by field_simp [D.ne',P'.ne'] <;>ring
         _≤_:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) LB
  · apply (log_le_sub_one_of_pos B).trans;rw [add_sub_cancel_left];unfold δ upper mp
    calc _≤s^2/(4*(1-|s|)*p j^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) UB
         _=_:=by field_simp [C.ne',P'.ne'] <;>ring

theorem gamma_bounds {s:ℝ}(h:|s|≤1/2):s^2*lower s*(π^2/6)≤log (amplitude s) ∧
    log (amplitude s)≤s^2*upper s*(π^2/6):=by
  have T(c:ℝ):Tendsto (fun n:ℕ↦∑j∈range (n+1),c*mp j) atTop (𝓝 (c*(π^2/6))):=
    (msum.mul_left c).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact ⟨le_of_tendsto_of_tendsto' (T _) (euler h) (fun n↦sum_le_sum fun j _↦(sandwich h j).1),
    le_of_tendsto_of_tendsto' (euler h) (T _) (fun n↦sum_le_sum fun j _↦(sandwich h j).2)⟩

#print axioms gamma_bounds
end AdS5CFT4.SUSY.ColliderString
