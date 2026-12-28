import AdS5CFT4.Moduli.D3ShellShearPositiveModes
/-! Final original-Ricci candidate readout on the two *open*
shell branches. The differentiability assumptions of the round
metric theorem are verified for the actual positive Bessel profiles
and smooth branch warp; no derivative of the joined warp at R
is substituted in the bulk equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Filter Set
open scoped Topology

def Ainner(Q R:ℝ):ℝ→ℝ:=fun _=>log (Q/R^4)/4
def Aouter(Q:ℝ)(r:ℝ):ℝ:=log Q/4-log r

theorem Ainner_eq(Q R r:ℝ)(h:r<R):Ainner Q R r=shellA Q R r:=by
  rw [shellA,inside_warp Q R r h.le];rfl
theorem Aouter_eq {Q R r:ℝ}(qp:0<Q)(Rp:0<R)(h:R<r):Aouter Q r=shellA Q R r:=by
  rw [shellA,outside_warp Q R r h.le]
  unfold Aouter
  rw [log_div qp.ne' (pow_ne_zero _ (Rp.trans h).ne'),log_pow]
  ring

theorem Aouter_jet(Q:ℝ){r:ℝ}(rp:0<r):HasDerivAt (Aouter Q) (-r⁻¹) r:=by
  change HasDerivAt (fun x:ℝ=>log Q/4-log x) (-r⁻¹) r
  simpa only [one_div] using (hasDerivAt_log rp.ne').const_sub (log Q/4)

theorem Aouter_second(Q:ℝ){r:ℝ}(rp:0<r):DifferentiableAt ℝ (deriv (Aouter Q)) r:=by
  have E:(deriv (Aouter Q))=ᶠ[𝓝 r]fun s:ℝ=> -s⁻¹:=by
    filter_upwards [Ioi_mem_nhds rp] with s sp using (Aouter_jet Q sp).deriv
  exact ((differentiableAt_id.inv rp.ne').neg).congr_of_eventuallyEq E

theorem real_harmonic_reg(u:ℝ→ℝ)(ω t r:ℝ)(hu:DifferentiableAt ℝ u r):
    fieldReg (harmonicMode u ω) t r:=by
  exact ⟨((((hasDerivAt_id' t).const_mul ω).cos).const_mul (u r)).differentiableAt,
    (hu.mul_const _)⟩

theorem real_harmonic_tt_reg(u:ℝ→ℝ)(ω t r:ℝ):
    DifferentiableAt ℝ (fun s=>ft (harmonicMode u ω) s r) t:=by
  simp_rw [harmonic_time]
  fun_prop

theorem real_harmonic_rr_reg(u:ℝ→ℝ)(ω t r:ℝ)
    (hu:∀ᶠ s in 𝓝 r,DifferentiableAt ℝ u s)(huu:DifferentiableAt ℝ (deriv u) r):
    DifferentiableAt ℝ (fr (harmonicMode u ω) t) r:=by
  have E:fr (harmonicMode u ω) t=ᶠ[𝓝 r]fun s=>deriv u s*cos (ω*t):=by
    filter_upwards [hu] with s hs using harmonic_radial u ω t s hs
  exact (huu.mul_const _).congr_of_eventuallyEq E

theorem actual_round_TT_modes {Q R:ℝ}(qp:0<Q)(Rp:0<R)(σ:ℝ)(σh:σ=1∨σ= -1):
    ∃ k>0,let ω:=sqrt (physicalMassSq Q R k)
      0<ω ∧ (∃x∈Ioo (0:ℝ) R,refInside R k x≠0) ∧
      (∀ε t r,0 < r → r<R → roundRicciDifference (Ainner Q R) (harmonicMode (refInside R k) ω) ε t r=0) ∧
      (∀ε t r,R<r → roundRicciDifference (Aouter Q) (harmonicMode (refOutside R k σ) ω) ε t r=0) ∧
      (∀t,harmonicMode (refInside R k) ω t R=harmonicMode (refOutside R k σ) ω t R) ∧
      (∀t ε,ε≠0→Israel.shearJunction 0 Q R (harmonicMode (refOutside R k σ) ω t)
        (harmonicMode (refInside R k) ω t) ε=Israel.junction 0 Q R):=by
  obtain ⟨k,kp,wp,nz,inside,outside,join,stress⟩:=actual_positive_TT_candidates qp Rp σ σh
  let ω:=sqrt (physicalMassSq Q R k)
  refine ⟨k,kp,wp,nz,?_,?_,join,stress⟩
  · intro ε t r rp ri
    let u:=refInside R k
    have hr:∀s,0 < s →DifferentiableAt ℝ u s:=fun s sp=>(ref_inside_deriv Rp k sp).differentiableAt
    have hA:∀r,0 < r →DifferentiableAt ℝ (Ainner Q R) r:=fun _ _=>differentiableAt_const _
    have hAA:DifferentiableAt ℝ (deriv (Ainner Q R)) r:=by
      unfold Ainner;simp
    rw [original_round_shear_equation _ _ ε t r rp hA hAA
      (fun t r rp=>real_harmonic_reg u ω t r (hr r rp)) (real_harmonic_tt_reg u ω t r)
      (real_harmonic_rr_reg u ω t r ((eventually_gt_nhds rp).mono fun s sp=>hr s sp)
        (ref_inside_second_reg Rp k rp))]
    unfold traceFreeOp
    rw [Ainner_eq Q R r ri]
    change -2*ε*traceFreeOp (shellA Q R) (harmonicMode u ω) t r=0
    rw [inside t r rp ri,mul_zero]
  · intro ε t r ri
    have rp:=Rp.trans ri
    let u:=refOutside R k σ
    have hr:∀s,0 < s →DifferentiableAt ℝ u s:=fun s sp=>(ref_outside_deriv Rp k σ sp).differentiableAt
    rw [original_round_shear_equation _ _ ε t r rp
      (fun r rp=>(Aouter_jet Q rp).differentiableAt) (Aouter_second Q rp)
      (fun t r rp=>real_harmonic_reg u ω t r (hr r rp)) (real_harmonic_tt_reg u ω t r)
      (real_harmonic_rr_reg u ω t r ((eventually_gt_nhds rp).mono fun s sp=>hr s sp)
        (ref_outside_second_reg Rp k σ rp))]
    unfold traceFreeOp
    rw [Aouter_eq qp Rp ri]
    change -2*ε*traceFreeOp (shellA Q R) (harmonicMode u ω) t r=0
    rw [outside t r ri,mul_zero]

#print axioms Aouter_second
#print axioms actual_round_TT_modes
end AdS5CFT4.Moduli.UniformShell.Shear
