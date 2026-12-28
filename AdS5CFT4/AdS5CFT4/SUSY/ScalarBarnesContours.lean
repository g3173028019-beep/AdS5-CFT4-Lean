import AdS5CFT4.SUSY.ScalarBarnesInversion
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The Barnes pole packet is an actual compact contour, not a list of numbers
Integrate the original Gamma quotient on disjoint half-unit circles in
x=(s−4)/2 about the integer poles; touching endpoints do not affect the
additive contour (we take radius 1/3). Cauchy with punctured-disk
continuity supplies the orientation and 2πi; no assertion of convergence
of an unclosed polynomially growing vertical line is required. -/
open Complex Real Filter Set Metric Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open Hahn OneLoopLC MixedString

def fallC (x:ℂ):ℕ→ℂ | 0=>1 | q+1=>(x-q)*fallC x q
def smallCircle (n j:ℕ)(f:ℂ→ℂ):=(2*(π:ℂ)*I)⁻¹*∮ h in C(0,1/3),kernelGamma n (j+h)*f (j+h)

theorem complex_fall (x:ℝ)(q:ℕ):fallC x q=(fall x q:ℝ):=by
  induction q with
  | zero=>simp [fallC,fall]
  | succ q ih=>simp [fallC,fall,ih]
theorem fall_diff (q:ℕ):Differentiable ℂ (fun x↦fallC x q):=by
  induction q with
  | zero=>exact differentiable_const _
  | succ q ih=>exact (differentiable_id.sub_const (q:ℂ)).mul ih

theorem small_regular {n j:ℕ}(J:j≤n){h:ℂ}(b:‖h‖≤1/3)(ne:h≠0)(m:ℕ):
    (j:ℂ)+h-n≠-m:=by
  have Q:=regular_disk (h:=-h) (by rw [norm_neg];linarith) (neg_ne_zero.mpr ne) (n-j) m
  rw [show (j:ℂ)+h-n= -((n-j:ℕ):ℂ)- -h by rw [Nat.cast_sub J];ring]
  exact Q

theorem small_real (n j:ℕ){h:ℂ}(b:‖h‖≤1/3):
    0<((j:ℂ)+h+1).re ∧ 0<((j:ℂ)+h+n+6).re:=by
  have k: -‖h‖≤h.re:=(abs_le.mp (Complex.abs_re_le_norm h)).1
  simp only [Complex.add_re,Complex.natCast_re,Complex.one_re,show (6:ℂ).re=6 by norm_num]
  constructor <;>linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) n]

theorem local_diff {n j:ℕ}(J:j≤n){h:ℂ}(b:‖h‖≤1/3)(ne:h≠0):
    DifferentiableAt ℂ (fun h:ℂ↦kernelGamma n (j+h)) h:=by
  have X:DifferentiableAt ℂ (fun z:ℂ↦(j:ℂ)+z) h:=(differentiableAt_const (c:=(j:ℂ))).add differentiableAt_id
  obtain ⟨L,U⟩:=small_real n j b
  have da:DifferentiableAt ℂ (fun z:ℂ↦Complex.Gamma (j+z-(n:ℂ))) h:=
    (Complex.differentiableAt_Gamma _ (small_regular J b ne)).comp h (X.sub_const (n:ℂ))
  have db:DifferentiableAt ℂ (fun z:ℂ↦Complex.Gamma ((j:ℂ)+z+n+6)) h:=
    (gamma_diff U).comp h ((X.add_const (n:ℂ)).add_const (6:ℂ))
  have dc:DifferentiableAt ℂ (fun z:ℂ↦Complex.Gamma ((j:ℂ)+z+1)) h:=
    (gamma_diff L).comp h (X.add_const (1:ℂ))
  exact (da.mul db).div (dc.pow 2) (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos L))

theorem integral_residue {n j:ℕ}(J:j≤n)(f:ℂ→ℂ)(F:Differentiable ℂ f):smallCircle n j f=res n j*f j:=by
  let G:=fun h:ℂ↦h*kernelGamma n (j+h)*f (j+h)
  have Hd {h:ℂ}(b:‖h‖≤1/3)(ne:h≠0):DifferentiableAt ℂ G h:=
    (differentiableAt_id.mul (local_diff J b ne)).mul ((F _).comp h (by fun_prop:DifferentiableAt ℂ (fun z:ℂ↦(j:ℂ)+z) h))
  have I0:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have T:Tendsto (fun h:ℂ↦(j:ℂ)+h) hole (𝓝 (j:ℂ)):=by simpa using I0.const_add (j:ℂ)
  have C:=Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
    (c:=(0:ℂ)) (R:=1/3) (f:=G) (by norm_num) Set.countable_empty
    (fun h H↦(Hd (by simpa [Metric.mem_closedBall,dist_zero_right] using H.1) H.2).continuousAt.continuousWithinAt)
    (fun h H↦Hd (le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using H.1.1)) H.1.2)
    ((actual_residue J).mul ((F j).continuousAt.tendsto.comp T))
  have A:(∮ h in C(0,1/3),kernelGamma n (j+h)*f (j+h))= 2*(π:ℂ)*I*(res n j*f j):=by
    simp only [smul_eq_mul] at C;rw [←C];apply circleIntegral.integral_congr (by norm_num)
    intro h H;have N:h≠0:=by intro e;subst h;norm_num [Metric.mem_sphere] at H
    change _=(h-0)⁻¹*G h;simp only [sub_zero,G];field_simp [N]
  unfold smallCircle;rw [A];field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Physical signed half-shift inversion, summed over all n+1 circles. -/
theorem integrated (n q:ℕ):
    (pref n:ℂ)*∑j∈range (n+1),smallCircle n j (fun x↦fallC x q)=(rho n q:ℝ):=by
  rw [sum_congr rfl (fun j hj↦integral_residue (Nat.lt_succ_iff.mp (mem_range.mp hj)) _ (fall_diff q))]
  simp_rw [show ∀j:ℕ,fallC (j:ℂ) q=(fall (j:ℝ) q:ℝ) by intro j;exact_mod_cast complex_fall (j:ℝ) q]
  have H:pref n*packet n (fun x↦fall x q)=rho n q:=by
    rw [←derivation];unfold inverse packet M
    simp_rw [show ∀j:ℕ,(4+2*(j:ℝ))/2-2=j by intro j;ring,
      show ∀a b:ℝ,a*(-4*b)= -4*(a*b) by intros;ring,←mul_sum];ring
  exact_mod_cast H

#print axioms integral_residue
#print axioms integrated
end AdS5CFT4.SUSY.StringTowers
