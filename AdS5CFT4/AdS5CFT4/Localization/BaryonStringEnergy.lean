import AdS5CFT4.Localization.BaryonStringShape
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Finite-cutoff baryon-string energy and literal mass subtraction
The primitive sqrt(1−γ²u⁴)/u is differentiated on the regular
interval e≤u≤1. Its exact boundary term is rationalized before
taking e→0, so the displayed binding energy is a genuine limit
of finite NG integrals with straight-string subtraction, not a
rewritten divergent integral. The D5 mass contributes the 1/4
endpoint, canceled precisely by the actual force-balance solution.
-/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BaryonStringEnergy
open BaryonStringShape
def ng(γ u:ℝ):ℝ:=sqrt (1+(slope γ u)^2)/u^2
def primitive(γ u:ℝ):ℝ:=sqrt (den γ u)/u
theorem primitive_D {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1)(P:0 < u):
    HasDerivAt (primitive γ) (-ng γ u-γ^2*kernel γ u) u:=by
  have Q:=den_pos G U
  have D:HasDerivAt (den γ) (-4*γ^2*u^3) u:=by
    unfold den
    apply (((((hasDerivAt_id' u).pow 4).const_mul (γ^2)).neg.const_add 1)).congr_deriv
    ring
  have S:=D.sqrt Q.ne'
  apply ((S.div (hasDerivAt_id' u) P.ne')).congr_deriv
  unfold ng
  rw [NG_identity G U]
  unfold kernel
  field_simp [(sqrt_pos.2 Q).ne',P.ne']
  rw [sq_sqrt Q.le]
  unfold den;ring
theorem continuous_ng {γ e:ℝ}(G:γ∈Ico (0:ℝ) 1)(P:0 < e)(E:e≤1):
    ContinuousOn (ng γ) (Icc e 1):=by
  intro u U
  have T:u∈Icc (0:ℝ) 1:=⟨(P.trans_le U.1).le,U.2⟩
  have C:=slope_cont G T
  unfold ng
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch:=first | exact pow_ne_zero 2 (P.trans_le U.1).ne' | exact (P.trans_le U.1).ne' | positivity | exact (slope_cont G T))
theorem primitive_cont {γ e:ℝ}(G:γ∈Ico (0:ℝ) 1)(P:0 < e):
    ContinuousOn (primitive γ) (Icc e 1):=by
  intro u U
  exact (primitive_D G ⟨(P.trans_le U.1).le,U.2⟩ (P.trans_le U.1)).continuousAt.continuousWithinAt
theorem finite_identity {γ e:ℝ}(G:γ∈Ico (0:ℝ) 1)(P:0 < e)(E:e≤1):
    (∫u in e..1,ng γ u)=primitive γ e-primitive γ 1-γ^2*(∫u in e..1,kernel γ u):=by
  have C:IntervalIntegrable (ng γ) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E (continuous_ng G P E)
  have D:IntervalIntegrable (kernel γ) volume e 1:=ContinuousOn.intervalIntegrable_of_Icc E ((kernel_on G).mono (Icc_subset_Icc P.le le_rfl))
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le E (primitive_cont G P)
      (fun u U ↦primitive_D G ⟨(P.trans_le U.1.le).le,U.2.le⟩ (P.trans U.1)) (C.neg.sub (D.const_mul (γ^2)))
  change (∫u in e..1,(-ng γ) u-γ^2*kernel γ u)=_ at F
  rw [intervalIntegral.integral_sub C.neg (D.const_mul _)] at F
  simp only [Pi.neg_apply] at F
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at F
  linarith only [F]
def residual(γ e:ℝ):ℝ:= -(γ^2*e^3)/(sqrt (den γ e)+1)
theorem rationalized {γ e:ℝ}(G:γ∈Ico (0:ℝ) 1)(P:0 < e)(E:e≤1):
    primitive γ e-1/e=residual γ e:=by
  have Q:=den_pos G (show e∈Icc (0:ℝ) 1 from ⟨P.le,E⟩)
  have S:sqrt (den γ e)+1≠0:=by positivity
  unfold primitive residual
  field_simp [P.ne',S]
  have H:=sq_sqrt Q.le
  change (sqrt (den γ e))^2=1-γ^2*e^4 at H
  nlinarith only [H]
theorem residual_zero(γ:ℝ):ContinuousAt (residual γ) 0:=by
  unfold residual den
  fun_prop (disch:=norm_num)
theorem residual_limit(γ:ℝ):Tendsto (residual γ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:residual γ 0=0:=by simp [residual]
  simpa only [L] using (residual_zero γ).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem kernel_left {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    Tendsto (fun e ↦∫u in e..1,kernel γ u) (𝓝[>] (0:ℝ)) (𝓝 (∫u in (0:ℝ)..1,kernel γ u)):=by
  have A:IntervalIntegrable (kernel γ) volume 0 1:=ContinuousOn.intervalIntegrable_of_Icc zero_le_one (kernel_on G)
  have B:StronglyMeasurable (kernel γ):=by apply Measurable.stronglyMeasurable;unfold kernel den;fun_prop
  have D:=intervalIntegral.integral_hasDerivAt_left A B.stronglyMeasurableAtFilter (kernel_cont G (by norm_num))
  exact D.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
def normalized(γ e:ℝ):ℝ:=(∫u in e..1,ng γ u)-1/e+1/4
theorem renormalized {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    Tendsto (normalized γ) (𝓝[>] (0:ℝ))
      (𝓝 (1/4-sqrt (1-γ^2)-γ^2*(∫u in (0:ℝ)..1,kernel γ u))):=by
  have S:=((residual_limit γ).sub ((kernel_left G).const_mul (γ^2))).add_const (1/4-sqrt (1-γ^2))
  have L:0-γ^2*(∫u in (0:ℝ)..1,kernel γ u)+(1/4-sqrt (1-γ^2))=
      1/4-sqrt (1-γ^2)-γ^2*(∫u in (0:ℝ)..1,kernel γ u):=by ring
  rw [L] at S
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e E U
  unfold normalized
  rw [finite_identity G E.out U.le,show primitive γ 1=sqrt (1-γ^2) by simp [primitive,den]]
  rw [←rationalized G E.out U.le]
  ring
#print axioms finite_identity
#print axioms renormalized
end AdS5CFT4.Localization.BaryonStringEnergy
