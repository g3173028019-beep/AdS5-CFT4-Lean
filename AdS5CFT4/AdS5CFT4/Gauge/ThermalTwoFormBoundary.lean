import AdS5CFT4.Gauge.ThermalTwoFormBasis
import Mathlib.Analysis.Calculus.LHopital
/-! Exact UV/regular-horizon constraints of the selected static
homogeneous topological mode. The normalizable branch behaves as
x/2 at the AdS boundary, but has a log divergence at the horizon.
The only solution with a finite horizon limit and vanishing
non-normalizable coefficient is zero in this static ansatz.
No all-frequency thermal spectrum or complete IIB field claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Filter Set
open scoped Topology

theorem actual_compact_surj {H x:ℝ}(hH:0<H)(hx:x∈Ioo (0:ℝ) 1):
    ∃r>H,xUV H r=x:=by
  let z:=x^(1/4:ℝ)
  have zp:0<z:=Real.rpow_pos_of_pos hx.1 _
  have z4:z^4=x:=by
    unfold z
    rw [←Real.rpow_mul_natCast hx.1.le (n:=4)]
    norm_num
  have z1:z<1:=by
    by_contra! G
    have W:=pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) G 4
    rw [one_pow,z4] at W
    linarith [hx.2]
  refine ⟨H/z,(lt_div_iff₀ zp).2 (by nlinarith [mul_pos hH (sub_pos.mpr z1)]),?_⟩
  unfold xUV
  field_simp [zp.ne',hH.ne'];rw [z4]

theorem logBranch_zero:Tendsto logBranch (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have D:=logBranch_jet (x:=0) zero_lt_one
  have L:=D.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa [logBranch] using L

theorem true_normalizable_coefficient:
    Tendsto (fun x=>mode2 x/x) (𝓝[>] (0:ℝ)) (𝓝 (1/2)):=by
  have V:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have G:Tendsto (fun x:ℝ=>x^2) (𝓝[>] 0) (𝓝 0):=by simpa using V.pow 2
  have D:Tendsto (fun x:ℝ=>x/(1-x)/(2*x)) (𝓝[>] 0) (𝓝 (1/2)):=by
    have F:Tendsto (fun x:ℝ=>1/(2*(1-x))) (𝓝[>] 0) (𝓝 (1/2)):=by
      have J:ContinuousAt (fun x:ℝ=>1/(2*(1-x))) 0:=by fun_prop (disch:=norm_num)
      simpa using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply F.congr'
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ x:ℝ in 𝓝[>] 0,x<1 from nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x hx hx1
    have xp:0<x:=hx
    have xy:x<1:=hx1
    field_simp [xp.ne',(sub_pos.mpr xy).ne']
  have T:=HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (g':=fun x:ℝ=>2*x) zero_lt_one
    (fun x hx=>logBranch_jet hx.2) (fun x hx=>by simpa using hasDerivAt_pow 2 x)
    (fun x hx=>mul_ne_zero (by norm_num) hx.1.ne')
    logBranch_zero G D
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold mode2
  ring

theorem true_log_divergence:Tendsto logBranch (𝓝[<] (1:ℝ)) atTop:=by
  have h:Tendsto (fun x:ℝ=>1-x) (𝓝[<] 1) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have c:Continuous (fun x:ℝ=>1-x):=by fun_prop
      simpa using c.continuousAt (x:=1).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx:x<1)
      change 0<1-x;linarith
  have V:Tendsto (fun x:ℝ=> -x) (𝓝[<] 1) (𝓝 (-1)):=(tendsto_id.mono_left nhdsWithin_le_nhds).neg
  have H:= (tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp h)).atTop_add V
  change Tendsto (fun x:ℝ=> -x-Real.log (1-x)) (𝓝[<] 1) atTop
  simpa [Function.comp_apply,sub_eq_add_neg,add_comm] using H

theorem regular_only (U:ℝ→ℝ)(h:Solution U){A:ℝ}(regular:Tendsto U (𝓝[<] 1) (𝓝 A)):
    ∀x∈Ioo (0:ℝ) 1,U x=A/x:=by
  obtain ⟨c,d,F⟩:=actual_basis U h
  have H:Tendsto (fun x=>x*U x) (𝓝[<] (1:ℝ)) (𝓝 A):=by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul regular
  have d0:d=0:=by
    by_contra d0
    have J:Tendsto (fun x=>(x*U x-c)/d) (𝓝[<] (1:ℝ)) (𝓝 ((A-c)/d)):=(H.sub_const c).div_const d
    have L:Tendsto logBranch (𝓝[<] (1:ℝ)) (𝓝 ((A-c)/d)):=by
      apply J.congr'
      filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ x:ℝ in 𝓝[<] 1,0<x from nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x hx1 hx0
      rw [F x ⟨hx0,hx1⟩]
      field_simp [d0];ring
    exact (not_tendsto_atTop_of_tendsto_nhds L) true_log_divergence
  have V:Tendsto (fun x=>x*U x) (𝓝[<] (1:ℝ)) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ x:ℝ in 𝓝[<] 1,0<x from nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x hx1 hx0
    simpa [d0] using (F x ⟨hx0,hx1⟩).symm
  have AC:A=c:=tendsto_nhds_unique H V
  intro x hx
  apply (eq_div_iff hx.1.ne').mpr
  simpa [AC,d0,mul_comm x (U x)] using F x hx

theorem source_free_zero (U:ℝ→ℝ)(h:Solution U){A:ℝ}
    (regular:Tendsto U (𝓝[<] 1) (𝓝 A))
    (uv:Tendsto (fun x=>x*U x) (𝓝[>] 0) (𝓝 0)):
    ∀x∈Ioo (0:ℝ) 1,U x=0:=by
  have F:=regular_only U h regular
  have T:Tendsto (fun x=>x*U x) (𝓝[>] (0:ℝ)) (𝓝 A):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ x:ℝ in 𝓝[>] 0,x<1 from nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x hx0 hx1
    rw [F x ⟨hx0,hx1⟩]
    field_simp [(show 0<x from hx0).ne']
  have A0:A=0:=tendsto_nhds_unique T uv
  intro x hx;rw [F x hx,A0,zero_div]
#print axioms actual_compact_surj
#print axioms true_normalizable_coefficient
#print axioms true_log_divergence
#print axioms regular_only
#print axioms source_free_zero
end AdS5CFT4.Gauge.ThermalTwoForm
