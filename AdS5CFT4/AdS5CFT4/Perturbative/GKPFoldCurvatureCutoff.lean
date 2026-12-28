import AdS5CFT4.Perturbative.GKPLongitudinalFoldBasis

/-! Static-gauge folded induced-curvature density and its true
ordinary cutoff integral. Source 1001.4018v3 §3.2 discussion and
footnote 13: a turning-point regularization is relevant to the
formal total derivative. We distinguish improper integral divergence
from a finite part, not an assertion of a wrong worldsheet result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Perturbative.Pulse (clock clockRate clock_mono rate_cont)
set_option backward.isDefEq.respectTransparency false

theorem clock_half_reflect(p:Modulus)(q:ℝ):
    clock 1 p.k (π-q)=halfPeriod p-clock 1 p.k q:=by
  have C:Continuous (clockRate 1 p.k):=rate_cont p.ltSq
  have H:(∫x in (0:ℝ)..q,clockRate 1 p.k (π-x))=
      ∫x in (π-q)..π,clockRate 1 p.k x:=by
    convert intervalIntegral.integral_comp_sub_left (a:=0) (b:=q) (clockRate 1 p.k) π using 2 <;>ring
  simp_rw [rate_reflect] at H
  unfold halfPeriod clock
  rw [H]
  have E:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) 0 (π-q)) (C.intervalIntegrable (μ:=volume) (π-q) π)
  linarith [E]

theorem am_half_reflect(p:Modulus)(x:ℝ):am p (halfPeriod p-x)=π-am p x:=by
  apply (clock_mono p.ltSq).injective
  rw [am_inverse,clock_half_reflect,am_inverse]

theorem am_half(p:Modulus):am p (halfPeriod p)=π:=by
  rw [←sub_zero (halfPeriod p),am_half_reflect,am_zero,sub_zero]

theorem am_strictMono(p:Modulus):StrictMono (am p):=by
  intro x y H
  by_contra! K
  have E:clock 1 p.k (am p y)≤clock 1 p.k (am p x):=(clock_mono p.ltSq).monotone K
  rw [am_inverse,am_inverse] at E
  exact (not_le_of_gt H) E

theorem actual_fold_W_nonzero(p:Modulus)(x:ℝ)(X:x∈Ioo 0 π):radialVelocity p x≠0:=by
  have N:0<omega p*x:=mul_pos (omega_pos p) X.1
  have M:omega p*x<halfPeriod p:=by
    calc _<omega p*π:=mul_lt_mul_of_pos_left X.2 (omega_pos p)
         _=_:=by unfold omega;field_simp [pi_ne_zero]
  have H:0<am p (omega p*x):=by rw [←am_zero p];exact am_strictMono p N
  have J:am p (omega p*x)<π:=by rw [←am_half p];exact am_strictMono p M
  exact mul_ne_zero (neg_ne_zero.mpr (kappa_pos p).ne') (sin_pos_of_pos_of_lt_pi H J).ne'

theorem folded_half_reflect(p:Modulus)(x:ℝ):
    radialVelocity p (π-x)=radialVelocity p x ∧ accel p (π-x)= -accel p x:=by
  have T:omega p*(π-x)=halfPeriod p-omega p*x:=by
    unfold omega
    field_simp [pi_ne_zero]
  constructor
  · unfold radialVelocity sn
    rw [T,am_half_reflect,Real.sin_pi_sub]
  · unfold accel sh ch dn cn
    rw [T,am_half_reflect,Real.cos_pi_sub]
    have E:AdS5CFT4.Perturbative.Pulse.speed 1 p.k (π-am p (omega p*x))=
      AdS5CFT4.Perturbative.Pulse.speed 1 p.k (am p (omega p*x)):=by
      simp [AdS5CFT4.Perturbative.Pulse.speed,AdS5CFT4.Perturbative.Pulse.radicand,Real.sin_pi_sub]
    rw [E]
    ring

def foldCurvatureDensity(p:Modulus)(x:ℝ):ℝ:=-2*foldQvel p x

theorem actual_fold_curvature_mass_relation(p:Modulus)(x:ℝ):
    foldCurvatureDensity p x=longV p x-4*radialVelocity p x^2:=by
  unfold foldCurvatureDensity foldQvel longV
  ring

theorem actual_curvature_cutoff(p:Modulus){ε:ℝ}(E:0<ε)(P:ε<π/2):
    (∫x in ε..π-ε,foldCurvatureDensity p x)=4*foldQ p ε:=by
  have A:ε≤π-ε:=by linarith
  have B:∀x∈Icc ε (π-ε),radialVelocity p x≠0:=
    fun x X=>actual_fold_W_nonzero p x ⟨E.trans_le X.1,by linarith [X.2]⟩
  have C:ContinuousOn (foldQvel p) (Icc ε (π-ε)):=
    fun x X=>(foldQ_second p x (B x X)).continuousAt.continuousWithinAt
  have I:IntervalIntegrable (foldQvel p) volume ε (π-ε):=
    (show ContinuousOn (foldQvel p) (uIcc ε (π-ε)) by rwa [uIcc_of_le A]).intervalIntegrable
  simp_rw [foldCurvatureDensity]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=ε) (b:=π-ε)
      (fun x X=>foldQ_jet p x (B x (by rwa [uIcc_of_le A] at X))) I]
  have R:=folded_half_reflect p ε
  unfold foldQ
  rw [R.1,R.2,neg_div]
  ring

#print axioms actual_fold_W_nonzero
#print axioms actual_curvature_cutoff
end AdS5CFT4.Perturbative.GKP.Lame
