import AdS5CFT4.Moduli.D3UniformShellPositiveRoot

/-! Pull back the genuinely constructed positive Dirichlet and
Neumann roots to the original shell wave equation. On each open
radial patch we use the actual divergence of the actual derivative,
not merely the symbolic Bessel operator. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Set Filter
open scoped Topology

theorem divergence_local (ell:ℕ) (Q R m2 r : ℝ) {f df:ℝ→ℝ} {ddf : ℝ}
    (h : ∀ᶠ x in 𝓝 r,HasDerivAt f (df x) x) (hh : HasDerivAt df ddf r) :
    divergenceOp ell Q R m2 f r=r^3*shellOp ell Q R m2 r (f r) (df r) ddf := by
  have D : HasDerivAt (fun x : ℝ ↦ x^5*df x) (5*r^4*df r+r^5*ddf) r := by
    convert (((hasDerivAt_id r).pow 5).fun_mul hh) using 1
    · funext t;simp
    · simp [Pi.pow_apply]
  have D' : HasDerivAt (fun x : ℝ ↦ x^5*deriv f x) (5*r^4*df r+r^5*ddf) r :=
    D.congr_of_eventuallyEq (h.mono fun t ht ↦ by change t^5*deriv f t=t^5*df t;rw [ht.deriv])
  unfold divergenceOp shellOp
  rw [D'.deriv]
  ring

def physicalMassSq (Q R k:ℝ):ℝ := k^2*R^2/Q

theorem spectral_physical {Q R:ℝ}(Qp:0<Q)(Rp:0<R)(k:ℝ):
    spectralK Q R (physicalMassSq Q R k)=k^2 := by
  unfold spectralK physicalMassSq
  field_simp [Qp.ne',Rp.ne']

theorem true_inside_wave {Q R r:ℝ}(Qp:0<Q)(Rp:0<R)(rp:0<r)(ri:r<R)(ell:ℕ)(k:ℝ):
    divergenceOp ell Q R (physicalMassSq Q R k) (insideProfile R (refU ell k)) r=0 := by
  have hj:∀ᶠ x in 𝓝 r,HasDerivAt (insideProfile R (refU ell k))
      (insideSlope R (refU ell k) (refD ell k) x) x := by
    filter_upwards [eventually_gt_nhds rp] with x xp
    exact inside_first Rp xp (refU_jet ell k (x/R))
  have hk:=inside_second Rp rp (refU_jet ell k (r/R)) (refU_second ell k (r/R))
  rw [divergence_local ell Q R (physicalMassSq Q R k) r hj hk,
    inside_op Rp rp ri.le,spectral_physical Qp Rp,actual_ref_bessel,mul_zero,mul_zero]

theorem true_outside_wave {Q R r:ℝ}(Qp:0<Q)(Rp:0<R)(ro:R<r)(ell:ℕ)(k σ:ℝ):
    divergenceOp ell Q R (physicalMassSq Q R k)
      (exteriorProfile R (fun x ↦ σ*refU ell k x)) r=0 := by
  let u := fun x:ℝ ↦ σ*refU ell k x
  let du := fun x:ℝ ↦ σ*refD ell k x
  let ddu := fun x:ℝ ↦ σ*refDD ell k x
  have rp:=Rp.trans ro
  have hj:∀ᶠ x in 𝓝 r,HasDerivAt (exteriorProfile R u) (exteriorSlope R u du x) x:=by
    filter_upwards [eventually_gt_nhds rp] with x xp
    exact exterior_first xp ((refU_jet ell k (R/x)).const_mul σ)
  have H:=exterior_second rp ((refU_jet ell k (R/r)).const_mul σ)
    ((refU_second ell k (R/r)).const_mul σ)
  change divergenceOp ell Q R (physicalMassSq Q R k) (exteriorProfile R u) r=0
  rw [divergence_local ell Q R (physicalMassSq Q R k) r hj H,
    outside_op Rp rp ro.le,spectral_physical Qp Rp]
  have E:=actual_ref_bessel ell k (R/r)
  unfold u du
  unfold besselOp at E ⊢
  linear_combination r^3*(R/r)^2*σ*E

/-- Actual nonzero positive physical mass-squared candidates in both
parity classes (σ=+1 or −1). This proves nonemptiness, not all the
radial eigenvalues or degeneracies. -/
theorem actual_physical_modes {Q R : ℝ} (Qp:0<Q)(Rp:0<R)(ell:ℕ)
    (σ:ℝ)(hσ:σ=1 ∨ σ= -1) :
    ∃ k>0, let u:=refU ell k
      let v:=fun x:ℝ ↦ σ*refU ell k x
      let du:=refD ell k
      let dv:=fun x:ℝ ↦ σ*refD ell k x
      0<physicalMassSq Q R k ∧
      (∃ x∈Ioo (0:ℝ) 1,u x≠0) ∧
      (∀r:ℝ,0<r → r<R → divergenceOp ell Q R (physicalMassSq Q R k) (insideProfile R u) r=0) ∧
      (∀r:ℝ,R<r → divergenceOp ell Q R (physicalMassSq Q R k) (exteriorProfile R v) r=0) ∧
      insideProfile R u R=exteriorProfile R v R ∧
      R^5*insideSlope R u du R=R^5*exteriorSlope R v dv R := by
  have build (k:ℝ)(kp:0<k)
      (M : refU ell k 1=σ*refU ell k 1 ∧ refD ell k 1+σ*refD ell k 1=0) :
      0<physicalMassSq Q R k ∧
      (∃ x∈Ioo (0:ℝ) 1,refU ell k x≠0) ∧
      (∀r:ℝ,0<r → r<R → divergenceOp ell Q R (physicalMassSq Q R k) (insideProfile R (refU ell k)) r=0) ∧
      (∀r:ℝ,R<r → divergenceOp ell Q R (physicalMassSq Q R k)
        (exteriorProfile R (fun x ↦ σ*refU ell k x)) r=0) ∧
      insideProfile R (refU ell k) R=exteriorProfile R (fun x ↦ σ*refU ell k x) R ∧
      R^5*insideSlope R (refU ell k) (refD ell k) R=
        R^5*exteriorSlope R (fun x ↦ σ*refU ell k x) (fun x ↦ σ*refD ell k x) R := by
    refine ⟨(by unfold physicalMassSq;positivity),reference_nonzero ell k,
      fun r rp ri ↦ true_inside_wave Qp Rp rp ri ell k,
      fun r ro ↦ true_outside_wave Qp Rp ro ell k σ,?_⟩
    exact (physical_matching Rp _ _ _ _).mpr M
  rcases hσ with rfl|rfl
  · obtain ⟨k,kp,E⟩ := positive_reference_neumann ell
    exact ⟨k,kp,build k kp (by simp [E])⟩
  · obtain ⟨k,kp,E⟩ := positive_reference_root ell
    exact ⟨k,kp,build k kp (by simp [E])⟩

#print axioms divergence_local
#print axioms true_inside_wave
#print axioms true_outside_wave
#print axioms actual_physical_modes
end AdS5CFT4.Moduli.UniformShell
