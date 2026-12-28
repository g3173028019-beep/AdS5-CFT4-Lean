import AdS5CFT4.SUSY.RadialTubeJoint
import Mathlib.Analysis.Normed.Group.Tannery
/-! The jointly holomorphic function actually extends the original physical
Euclidean long radial-angle correlator at r=highR exp(-t). The highR reference
is already strictly inside the radius of OPE convergence. Its closed-tube
continuity therefore gives a genuine damped real cylinder-time boundary,
not an assertion of unsmeared Lorentzian continuation at r=1 or across cuts. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Filter Set PositiveCrossing RadialSpectralInverse Metric ContinuousLinearMap
open scoped Topology Classical

theorem actual_euclidean_tube_read{ι:Type*}(d:ι→AngularDatum)(t θ:ℝ):
    tubeJet d 0 0 t θ=(angularLong d (radialTime t) θ:ℂ):=by
  unfold tubeJet angularLong
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  unfold tubeCell
  simp only [pow_zero,mul_one,actual_angular_real,←Complex.ofReal_mul,←Complex.ofReal_neg,
    ←Complex.ofReal_exp]
  -- The physical cell at the damped radius has the same original weight
  -- times the genuine exponential of the full primary+descendant energy.
  have E:angCell d (radialTime t) p=tubeReference d p*Real.exp (-tubeEnergy d p*t):=by
    have Q:radialTime t=highR*Real.exp (-t):=rfl
    unfold tubeReference tubeEnergy angCell
    rw [Q,mul_rpow high_pos.le (Real.exp_pos _).le,rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    ring
  rw [E]

def closedTube:Set (ℂ × ℂ):={z| |z.2.im|≤z.1.re}

lemma closed_tube_cell_major{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)(z:ℂ × ℂ)
    (H:z∈closedTube)(p:AngularCell ι):‖tubeCell d 0 0 z.1 z.2 p‖≤tubeReference d p:=by
  have E:=actual_tube_cell_bound d D 0 0 z.1 z.2 p
  simp only [Nat.zero_add,pow_zero,mul_one] at E
  have U:|z.2.im|≤z.1.re:=H
  exact E.trans (mul_le_of_le_one_right (tube_ref_nonneg d p) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (tube_energy_pos d p).le)))

theorem actual_closed_tube_continuity{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(z:ℂ × ℂ):
    ContinuousWithinAt (fun x:ℂ × ℂ=>tubeJet d 0 0 x.1 x.2) closedTube z:=by
  have C (p:AngularCell ι):Tendsto (fun x:ℂ × ℂ=>tubeCell d 0 0 x.1 x.2 p)
      (𝓝[closedTube] z) (𝓝 (tubeCell d 0 0 z.1 z.2 p)):=
    (actual_joint_cell_derivative d 0 0 z p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_tsum_of_dominated_convergence R C
    ((show ∀ᶠ x in 𝓝[closedTube] z,x∈closedTube from self_mem_nhdsWithin).mono fun x hx p=>closed_tube_cell_major d D x hx p)

theorem actual_damped_time_boundary{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(T θ:ℝ):
    Tendsto (fun a:ℝ=>tubeJet d 0 0 ((a:ℂ)+Complex.I*T) θ) (𝓝[>] 0)
      (𝓝 (tubeJet d 0 0 (Complex.I*T) θ)):=by
  let path:=fun a:ℝ=>((a:ℂ)+Complex.I*T,(θ:ℂ))
  have C:ContinuousAt path 0:=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).prodMk continuousAt_const
  have E:path 0=(Complex.I*T,(θ:ℂ)):=by simp [path]
  have V:Tendsto path (𝓝[>] (0:ℝ)) (𝓝 (Complex.I*T,(θ:ℂ))):=by
    rw [←E]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  have Point (p:AngularCell ι):Tendsto (fun a:ℝ=>tubeCell d 0 0 (path a).1 (path a).2 p)
      (𝓝[>] (0:ℝ)) (𝓝 (tubeCell d 0 0 (Complex.I*T) θ p)):=
    (actual_joint_cell_derivative d 0 0 (Complex.I*T,θ) p).continuousAt.tendsto.comp V
  have P:∀ᶠ a:ℝ in 𝓝[>] (0:ℝ),∀p,‖tubeCell d 0 0 (path a).1 (path a).2 p‖≤tubeReference d p:=by
    have A:∀ᶠ a:ℝ in 𝓝[>] (0:ℝ),0<a:=self_mem_nhdsWithin
    filter_upwards [A] with a ha p
    apply closed_tube_cell_major d D (path a) _ p
    simpa [closedTube,path,Complex.mul_re] using ha.le
  exact tendsto_tsum_of_dominated_convergence R Point P

theorem actual_physical_joint_tube{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c)):
    (∀z:ℂ × ℂ, |z.2.im|<z.1.re→
      HasFDerivAt (fun x:ℂ × ℂ=>tubeJet d 0 0 x.1 x.2) (∑'p,jointCellDerivative d 0 0 z p) z) ∧
    (∀T θ:ℝ,Tendsto (fun a:ℝ=>tubeJet d 0 0 ((a:ℂ)+Complex.I*T) θ) (𝓝[>] 0)
      (𝓝 (tubeJet d 0 0 (Complex.I*T) θ))) :=by
  refine ⟨fun z h=>actual_tube_joint_derivative d D (tube_reference_summable d hc cross) 0 0 z h,?_⟩
  exact actual_damped_time_boundary d D (tube_reference_summable d hc cross)

#print axioms actual_euclidean_tube_read
#print axioms actual_closed_tube_continuity
#print axioms actual_damped_time_boundary
#print axioms actual_physical_joint_tube
end AdS5CFT4.SUSY.RadialAngular
