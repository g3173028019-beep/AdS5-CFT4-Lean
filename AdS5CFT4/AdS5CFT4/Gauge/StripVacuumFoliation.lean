import AdS5CFT4.Gauge.StripVacuumCrosscut
import AdS5CFT4.Gauge.StripVacuumRenormalized
/-! The centered vacuum strip chart really foliates each spatial
half-plane, rather than only providing special trial curves.
At fixed depth z>0, s↦s Tail(z/s) has positive true derivative
Tail+t p, vanishes at s=z and tends to infinity. Every x>0
therefore has precisely one turning-radius label s>z. Regular
lifts of actual crosscuts may use this label, with the explicit
central segment treated separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter
open scoped Topology
def layerX (z s:ℝ):ℝ:=chartX s (z/s)
theorem layer_jet {z s:ℝ}(zp:0<z)(zs:z<s):
    HasDerivAt (layerX z) (tail (z/s)+(z/s)*slope (z/s)) s:=by
  have sp:0<s:=zp.trans zs
  have ht:z/s∈Ioo (0:ℝ) 1:=⟨div_pos zp sp,(div_lt_one sp).mpr zs⟩
  have A:HasDerivAt (fun x:ℝ=>z/x) (-z/s^2) s:=by
    apply ((hasDerivAt_const s z).fun_div (hasDerivAt_id' s) sp.ne').congr_deriv
    ring
  unfold layerX chartX
  apply ((hasDerivAt_id' s).fun_mul ((tail_jet ht).comp s A)).congr_deriv
  simp only [Function.comp_apply]
  field_simp [sp.ne'] <;>ring
theorem layer_cont {z:ℝ}(zp:0<z):ContinuousOn (layerX z) (Ici z):=by
  have A:ContinuousOn (fun s:ℝ=>z/s) (Ici z):=
    continuousOn_const.div continuous_id.continuousOn (fun s hs=>(zp.trans_le hs).ne')
  have M:MapsTo (fun s:ℝ=>z/s) (Ici z) (Icc 0 1):=fun s hs=>
    ⟨(div_pos zp (zp.trans_le hs)).le,(div_le_one (zp.trans_le hs)).mpr hs⟩
  exact continuous_id.continuousOn.mul (tail_cont.comp A M)
theorem layer_origin {z:ℝ}(zp:0<z):layerX z z=0:=by
  simp [layerX,chartX,div_self zp.ne',tail_at_one]
theorem layer_strict {z:ℝ}(zp:0<z):StrictMonoOn (layerX z) (Ici z):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici z) (layer_cont zp)
  intro s hs
  rw [interior_Ici] at hs
  have S:0<s:=zp.trans hs
  rw [(layer_jet zp hs).deriv]
  have H:z/s∈Ioo (0:ℝ) 1:=⟨div_pos zp S,(div_lt_one S).mpr hs⟩
  have E:=tail_calibration H
  linarith [slope_pos H]
theorem layer_to_infty {z:ℝ}(zp:0<z):Tendsto (layerX z) atTop atTop:=by
  have Z:Tendsto (fun s:ℝ=>z/s) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_const_nhds.div_atTop tendsto_id,by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact div_pos zp hs⟩
  have J:=tail_zero.comp Z
  have F:∀ᶠ s:ℝ in atTop,widthConst/2<tail (z/s):=J.eventually (Ioi_mem_nhds (by linarith [width_positive]))
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [F,eventually_ge_atTop (max 0 (2*b/widthConst))] with s hs hb
  have P:0≤s:=(le_max_left _ _).trans hb
  have G:2*b/widthConst≤s:=(le_max_right _ _).trans hb
  have E:= (div_le_iff₀ width_positive).mp G
  unfold layerX chartX
  nlinarith [mul_le_mul_of_nonneg_left hs.le P]
theorem layer_unique {z x:ℝ}(zp:0<z)(xp:0<x):
    ∃!s:ℝ,z<s ∧ layerX z s=x:=by
  have G:∀ᶠu:ℝ in atTop,x≤layerX z u ∧ z≤u:=
    ((layer_to_infty zp).eventually (eventually_ge_atTop x)).and (eventually_ge_atTop z)
  obtain ⟨u,hu,H⟩:=G.exists
  have C:ContinuousOn (layerX z) (Icc z u):=(layer_cont zp).mono (fun s hs=>hs.1)
  have M:x∈Icc (layerX z z) (layerX z u):=⟨by rw [layer_origin zp];exact xp.le,hu⟩
  obtain ⟨v,hv,E⟩:=intermediate_value_Icc H C M
  have vz:z<v:=lt_of_le_of_ne hv.1 (by rintro rfl;rw [layer_origin zp] at E;linarith)
  refine ⟨v,⟨vz,E⟩,fun s hs=>?_⟩
  exact (layer_strict zp).injOn hs.1.le hv.1 (hs.2.trans E.symm)
#print axioms layer_jet
#print axioms layer_strict
#print axioms layer_unique
end AdS5CFT4.Gauge.StripVacuum
