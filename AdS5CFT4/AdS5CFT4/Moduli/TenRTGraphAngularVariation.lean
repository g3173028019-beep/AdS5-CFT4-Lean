import AdS5CFT4.Moduli.TenRTGraphDensity
/-! Exact additional ten-dimensional graph area above the angularly
resolved five-dimensional slice, and its quadratic variation at an
angle-independent reference. This is an extra nonnegative gradient
term, not a claim that every five-dimensional saddle is stable. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT
open Real Filter Finset
open scoped Topology BigOperators

theorem intSq_eq_zero_iff(q:P5):intSq q=0 ↔ ∀i,q i=0:=by
  constructor
  · intro e i
    have h:q i^2≤ intSq q:=by unfold intSq;exact single_le_sum (fun j _=>sq_nonneg _) (mem_univ i)
    rw [e] at h
    nlinarith [sq_nonneg (q i)]
  · intro h;simp [intSq,h]

theorem exact_excess {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3)(q:P5):
    density10 L z p q-L^5*density5 L z p=
      L^8/z^5*intSq q/(sqrt (1+extSq p+intSq q/z^2)+sqrt (1+extSq p)):=by
  let A:=1+extSq p+intSq q/z^2
  let B:=1+extSq p
  have A0:0<A:=by unfold A;linarith [ext_nonneg p,div_nonneg (int_nonneg q) (sq_nonneg z)]
  have B0:0<B:=by unfold B;linarith [ext_nonneg p]
  have den:0<sqrt A+sqrt B:=add_pos (sqrt_pos.mpr A0) (sqrt_pos.mpr B0)
  unfold density10 density5
  rw [←mul_assoc,show L^5*(L^3/z^3)=L^8/z^3 by ring,←mul_sub]
  change (L^8/z^3)*(sqrt A-sqrt B)=L^8/z^5*intSq q/(sqrt A+sqrt B)
  have h:sqrt A-sqrt B=(intSq q/z^2)/(sqrt A+sqrt B):=by
    apply (eq_div_iff den.ne').2
    have e:(sqrt A-sqrt B)*(sqrt A+sqrt B)=A-B:=by
      nlinarith only [sq_sqrt A0.le,sq_sqrt B0.le]
    rw [e]
    unfold A B
    ring
  rw [h]
  field_simp [zp.ne',den.ne'] <;>ring

/-- The exact angular-gradient penalty for a smooth perturbation of a
wrapped graph. z and p may themselves vary along ε, but the original
internal derivative is ε·q. The excess over the 5d slices has the
stated coefficient, so nonzero angular gradients have a strictly
positive additional quadratic area cost. -/
theorem angular_quadratic {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3)(q:P5)(u:ℝ)(v:P3):
    Tendsto (fun ε=> (density10 L (z+ε*u) (fun i=>p i+ε*v i) (fun i=>ε*q i)-
      L^5*density5 L (z+ε*u) (fun i=>p i+ε*v i))/ε^2)
      (𝓝[≠] 0) (𝓝 (L^8/z^5*intSq q/(2*sqrt (1+extSq p)))):=by
  let Z:ℝ→ℝ:=fun ε=>z+ε*u
  let P:ℝ→P3:=fun ε i=>p i+ε*v i
  let K:ℝ→P5:=fun ε i=>ε*q i
  let D:ℝ→ℝ:=fun ε=>sqrt (1+extSq (P ε)+intSq (K ε)/(Z ε)^2)+sqrt (1+extSq (P ε))
  have Cz:ContinuousAt Z 0:=by unfold Z;fun_prop
  have Cd:ContinuousAt D 0:=by
    unfold D extSq intSq P K
    have nz:Z 0≠0:=by simpa [Z] using zp.ne'
    fun_prop (disch:=exact pow_ne_zero _ nz)
  have d0:D 0=2*sqrt (1+extSq p):=by simp [D,P,K,intSq,Z];ring
  have dn:D 0≠0:=by rw [d0];positivity [ext_nonneg p]
  have N:ContinuousAt (fun ε=>L^8/(Z ε)^5*intSq q/D ε) 0:=by
    have nz:Z 0≠0:=by simpa [Z] using zp.ne'
    fun_prop (disch:=first | exact dn | exact pow_ne_zero _ nz)
  have h:=N.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
  rw [d0,show Z 0=z by simp [Z]] at h
  apply h.congr'
  have ev:∀ᶠ ε:ℝ in 𝓝[≠] 0,0<Z ε:=
    (continuousAt_const.eventually_lt Cz (by simpa [Z] using zp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev,self_mem_nhdsWithin (s:={0}ᶜ)] with ε ep ne
  have en:ε≠0:=ne
  change L^8/(Z ε)^5*intSq q/D ε =
    (density10 L (Z ε) (P ε) (K ε)-L^5*density5 L (Z ε) (P ε))/ε^2
  rw [exact_excess Lp ep]
  have k:intSq (K ε)=ε^2*intSq q:=by
    unfold intSq K
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [k]
  have D_eq:D ε=sqrt (1+extSq (P ε)+ε^2*intSq q/(Z ε)^2)+sqrt (1+extSq (P ε)):=by unfold D;rw [k]
  rw [←D_eq]
  field_simp [en,ep.ne'] <;>ring

theorem positive_angular_quadratic {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3)(q:P5)
    (nonzero:∃i,q i≠0):
    0<L^8/z^5*intSq q/(2*sqrt (1+extSq p)):=by
  have g:0< intSq q:=by
    unfold intSq
    apply sum_pos'
    · intro i _;positivity
    · obtain ⟨i,hi⟩:=nonzero
      exact ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
  positivity [ext_nonneg p]

#print axioms exact_excess
#print axioms angular_quadratic
#print axioms positive_angular_quadratic
end AdS5CFT4.Moduli.TenRT
