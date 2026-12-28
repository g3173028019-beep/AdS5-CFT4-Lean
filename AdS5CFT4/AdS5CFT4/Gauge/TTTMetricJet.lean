import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! The universal five-dimensional graviton self vertex uses the
actual inverse and volume of the four-by-four perturbed FG metric.
This independent finite-matrix lemma fixes their first jets, for an
arbitrary perturbation (no commutativity and no diagonal ansatz).
The inverse relation is the true nonsingular matrix identity near
the AdS background, not a postulated formal expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Real Matrix Filter
open scoped Topology BigOperators Polynomial
abbrev I:=Fin 4
abbrev M:=Matrix I I ℝ
def metric(H:M)(t:ℝ):M:=1+t•H
def inv(H:M)(t:ℝ):M:=(metric H t)⁻¹
def vol(H:M)(t:ℝ):ℝ:=sqrt (metric H t).det

@[simp] theorem metric_zero(H:M):metric H 0=1:=by simp [metric]
@[simp] theorem inv_zero(H:M):inv H 0=1:=by simp [inv]
@[simp] theorem vol_zero(H:M):vol H 0=1:=by simp [vol]

theorem det_jet(H:M):HasDerivAt (fun t=> (metric H t).det) H.trace 0:=by
  let P:ℝ[X]:=((Matrix.det (1+(Polynomial.X:ℝ[X])•H.map Polynomial.C)).divX).divX
  have D:HasDerivAt (fun t:ℝ=>P.eval t*t^2) 0 0:=by
    simpa using (P.hasDerivAt (0:ℝ)).fun_mul ((hasDerivAt_id' (0:ℝ)).pow 2)
  have U:HasDerivAt (fun t:ℝ=>1+H.trace*t) H.trace 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul H.trace).const_add 1
  have T:=U.add D
  convert T using 1
  · ext t
    exact Matrix.det_one_add_smul t H
  · ring

theorem volume_jet(H:M):HasDerivAt (vol H) (H.trace/2) 0:=by
  have D:HasDerivAt (fun t=>sqrt (metric H t).det)
      (H.trace/(2*sqrt ((metric H 0).det))) 0:=
    (det_jet H).sqrt (by simp)
  rw [metric_zero,Matrix.det_one,Real.sqrt_one,mul_one] at D
  exact D

theorem positive_det_near(H:M):∀ᶠ t:ℝ in 𝓝 0,0<(metric H t).det:=by
  apply continuousAt_const.eventually_lt (det_jet H).continuousAt
  simp

theorem true_inverse_near(H:M):∀ᶠ t:ℝ in 𝓝 0,metric H t*inv H t=1:=by
  filter_upwards [positive_det_near H] with t ht
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.ne')

theorem inv_cont_entry (H:M)(i j:I):ContinuousAt (fun t:ℝ=>inv H t i j) 0:=by
  have A(k m:I):Continuous (fun t:ℝ=>metric H t k m):=by
    unfold metric
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have B:ContinuousAt (fun t:ℝ=>(metric H t).det⁻¹) 0:=
    (det_jet H).continuousAt.inv₀ (by simp)
  unfold inv
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_succ_eq_det_submatrix]
  apply B.mul
  apply ContinuousAt.const_mul
  apply Continuous.continuousAt
  simp_rw [Matrix.det_apply',Matrix.submatrix_apply]
  fun_prop (disch:=apply A)

theorem actual_inverse_jet(H:M)(i j:I):
    HasDerivAt (fun t=>inv H t i j) (-H i j) 0:=by
  have C:ContinuousAt (fun t:ℝ=>-(H*inv H t) i j) 0:=by
    have a(k:I):ContinuousAt (fun t:ℝ=>H i k*inv H t k j) 0:=continuousAt_const.mul (inv_cont_entry H k j)
    simp only [Matrix.mul_apply,Fin.sum_univ_four]
    exact (((a 0).add (a 1)).add (a 2)).add (a 3) |>.neg
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have V:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  simp only [inv_zero,mul_one] at V
  apply V.congr'
  filter_upwards [ (true_inverse_near H).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ) ] with t ht tn
  have tn0:t≠0:=tn
  have E:inv H t+t•(H*inv H t)=1:=by
    simpa only [metric,add_mul,one_mul,Matrix.smul_mul] using ht
  have A:=congrArg (fun B:M=>B i j) E
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at A
  simp only [zero_add,inv_zero,smul_eq_mul,←div_eq_inv_mul]
  symm
  apply (div_eq_iff tn0).2
  linarith

#print axioms det_jet
#print axioms volume_jet
#print axioms actual_inverse_jet
end AdS5CFT4.Gauge.GravitonCubic
