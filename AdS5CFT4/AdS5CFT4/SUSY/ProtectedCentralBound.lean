import AdS5CFT4.SUSY.CurrentWardChannels

/-! # Recover protected 2222 OPE coefficients and the current obstruction
Use only the low rows of the BRR representation branching (Table 2), plus
the condition that the genuinely higher chiral contributions vanish to the
stated orders. The protected coefficients in Table 3 are *outputs*, not
assumptions. A free theory may have a nonzero higher-spin current multiplet
and may not use the no-current central-charge bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.CurrentWard
open AdS5CFT4.SUSY.StressChiral AdS5CFT4.SUSY.Blocks AdS5CFT4.Gauge.Anomaly
open Filter
open scoped Topology ENNReal

/-- T=[0,2,0], B=[2,0,2], P=[0,4,0]; α is the lowest higher-spin
current multiplet, separately from the protected stress tensor. -/
structure LowBranch (ξ T α B P:ℂ) where
  rem1 : ℂ→ℂ
  rem3 : ℂ→ℂ
  rem5 : ℂ→ℂ
  cont1 : ContinuousAt rem1 0
  cont3 : ContinuousAt rem3 0
  cont5 : ContinuousAt rem5 0
  one : ∀ᶠ z in 𝓝[≠] (0:ℂ), singlet ξ z=3+(T/2+3*α/2-6*B)*ha2 z+z^3*rem1 z
  three : ∀ᶠ z in 𝓝[≠] (0:ℂ), triplet ξ z= -T*ha1 z+z^2*rem3 z
  five : ∀ᶠ z in 𝓝[≠] (0:ℂ), quintet ξ z= -2*P*ha2 z+z^3*rem5 z

private theorem continuous_gauss (n:ℕ) (pos:0<n) :
    ContinuousAt (gauss n n (2*n)).sum 0 := by
  have h:Regular ((2:ℂ)*n) := by
    intro k h; have q:=congrArg Complex.re h; simp [Complex.mul_re] at q
    linarith [show 0<(n:ℝ) by exact_mod_cast pos,show 0≤(k:ℝ) by positivity]
  exact (slope_deriv (gauss n n (2*n)) (by simpa only [eNorm_zero] using zero_lt_one.trans_le (gauss_radius _ _ _ h))).continuousAt

private theorem origin {f g:ℂ→ℂ} (F:ContinuousAt f 0) (G:ContinuousAt g 0) (E:f=ᶠ[𝓝[≠] 0]g) :
    f 0=g 0 := tendsto_nhds_unique (F.tendsto.mono_left nhdsWithin_le_nhds)
      ((G.tendsto.mono_left nhdsWithin_le_nhds).congr' E.symm)

theorem extract {ξ T α B P:ℂ} (D:LowBranch ξ T α B P) :
    T=2*ξ ∧ B=2/3-ξ/2+α/4 ∧ P=2+ξ := by
  obtain ⟨j1,j3,j5,v1,v3,v5⟩:=jets ξ
  have g1:ContinuousAt (gauss 1 1 2).sum 0 := by simpa only [Nat.cast_one,mul_one] using continuous_gauss 1 (by decide)
  have g2:ContinuousAt (gauss 2 2 4).sum 0 := by simpa only [Nat.cast_ofNat,show (2:ℂ)*2=4 by norm_num] using continuous_gauss 2 (by decide)
  let a:=T/2+3*α/2-6*B
  have e1:(jet1 ξ)=ᶠ[𝓝[≠] 0] (fun z↦a*(-1/2)*(gauss 2 2 4).sum z+z*D.rem1 z) := by
    filter_upwards [D.one,self_mem_nhdsWithin] with z q nz
    apply mul_left_cancel₀ (pow_ne_zero 2 (show z≠0 from nz))
    unfold singlet ha2 at q; dsimp only [a];linear_combination q
  have e3:(jet3 ξ)=ᶠ[𝓝[≠] 0] (fun z↦ -T*(gauss 1 1 2).sum z+z*D.rem3 z) := by
    filter_upwards [D.three,self_mem_nhdsWithin] with z q nz
    apply mul_left_cancel₀ (show z≠0 from nz)
    unfold triplet ha1 at q;linear_combination q
  have e5:(jet5 ξ)=ᶠ[𝓝[≠] 0] (fun z↦ P*(gauss 2 2 4).sum z+z*D.rem5 z) := by
    filter_upwards [D.five,self_mem_nhdsWithin] with z q nz
    apply mul_left_cancel₀ (pow_ne_zero 2 (show z≠0 from nz))
    unfold quintet ha2 at q;linear_combination q
  have m1:=origin j1 (((g2.const_mul _).add (continuousAt_id.mul D.cont1))) e1
  have m3:=origin j3 (((g1.const_mul _).add (continuousAt_id.mul D.cont3))) e3
  have m5:=origin j5 (((g2.const_mul _).add (continuousAt_id.mul D.cont5))) e5
  simp only [Pi.add_apply,Pi.mul_apply,id_eq,v1,v3,v5,gauss_normalization,mul_one,zero_mul,add_zero,a] at m1 m3 m5
  exact ⟨by linear_combination m3,by linear_combination -(1/3:ℂ)*m1+(1/12:ℂ)*m3,m5.symm⟩

theorem current_cost {c T α B P:ℝ} (hc:0<c) (positive:0≤B)
    (D:LowBranch ((1/c:ℝ):ℂ) T α B P) : 2/c-8/3≤α := by
  have q:B=2/3-(1/c)/2+α/4 := by
    apply Complex.ofReal_injective;push_cast; simpa only [Complex.ofReal_div,Complex.ofReal_one] using (extract D).2.1
  rw [show 2/c=2*(1/c) by ring]; linarith

theorem no_current_threshold {c T B P:ℝ} (hc:0<c) (positive:0≤B)
    (D:LowBranch ((1/c:ℝ):ℂ) T 0 B P) : (3/4:ℝ)≤c ∧ (B=0 ↔ c=3/4) := by
  have H:=current_cost (α:=0) hc positive D
  have F:B=2/3-(1/c)/2 := by
    apply Complex.ofReal_injective;push_cast;simpa using (extract D).2.1
  have q:= (div_le_iff₀ hc).mp (show 2/c≤8/3 by linarith)
  refine ⟨by linarith,?_⟩
  constructor
  · intro b; rw [b] at F;field_simp [hc.ne'] at F;linarith
  · intro e;rw [F,e];norm_num

/-- At the same rank-dependent Ward normalization as the independent six-leg
measurement, and *if* no higher-spin currents are present, the quarter-BPS
coefficient vanishes precisely for SU(2), rather than every finite rank. -/
theorem su_quarter {N:ℕ} (N2:2≤N) {T B P:ℂ}
    (D:LowBranch (4/(adjointDim N:ℂ)) T 0 B P) :
    B=2*((N:ℂ)^2-4)/(3*((N:ℂ)^2-1)) ∧ (B=0 ↔ N=2) := by
  have nr:=actual_adjoint_rank N (by omega)
  have a:(adjointDim N:ℂ)+1=(N:ℂ)^2 := by exact_mod_cast nr
  have n4:4≤N^2 := by nlinarith [Nat.mul_le_mul N2 N2]
  have pos:0<adjointDim N:=by omega
  have nz:(adjointDim N:ℂ)≠0 := by exact_mod_cast pos.ne'
  rw [←a];have value:= (extract D).2.1; simp only [zero_div,add_zero] at value
  have id:B=2*((adjointDim N:ℂ)+1-4)/(3*((adjointDim N:ℂ)+1-1)) := by rw [value];field_simp [nz];ring
  refine ⟨id,?_⟩
  constructor
  · intro b;rw [b] at value;field_simp [nz] at value
    have k:adjointDim N=3 := by exact_mod_cast (show (adjointDim N:ℂ)=3 by linear_combination -value/4)
    rw [k] at nr;nlinarith [Nat.mul_self_le_mul_self N2]
  · intro n;subst N;norm_num at nr;have k:adjointDim 2=3:=by omega
    rw [value,k];norm_num

#print axioms extract
#print axioms no_current_threshold
#print axioms su_quarter
end AdS5CFT4.SUSY.CurrentWard
