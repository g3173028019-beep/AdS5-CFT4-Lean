import AdS5CFT4.Gauge.ThermalRingBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Exact convergent radial determinant after massless and first insertion
subtraction. The derivative of the actual logarithmic work is supplemented
by a genuine arctan primitive. Both endpoints are controlled, hence no
formal interchange of the divergent unsubtracted determinants. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalRing
open Real Filter Set MeasureTheory
open scoped Topology

def primitive(m p:ℝ):ℝ:=work m p+2*m^3/3*arctan (p/m)

theorem rem_jet {t:ℝ}(h:0≤t):HasDerivAt rem (t/(1+t)) t:=by
  unfold rem
  have D:=((Real.hasDerivAt_log (show 1+t≠0 by linarith)).comp t ((hasDerivAt_id' t).const_add 1))
  convert (hasDerivAt_id' t).sub D using 1
  · funext x;rfl
  · field_simp [show 1+t≠0 by linarith,show t+1≠0 by linarith];ring

theorem mass_ratio_jet (m:ℝ){p:ℝ}(h:0<p):HasDerivAt (fun x=>m^2/x^2) (-2*m^2/p^3) p:=by
  convert (hasDerivAt_const p (m^2)).div (hasDerivAt_pow 2 p) (pow_ne_zero _ h.ne') using 1 <;>first | rfl | (field_simp [h.ne'];ring)

theorem work_jet (m:ℝ){p:ℝ}(h:0<p):
    HasDerivAt (work m) (rad m p-2*m^4/(3*(p^2+m^2))) p:=by
  have D:= (rem_jet (show 0≤m^2/p^2 by positivity)).comp p (mass_ratio_jet m h)
  unfold work rad
  convert ((hasDerivAt_pow 3 p).mul D).div_const 3 using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp [h.ne',show p^2+m^2≠0 by positivity,show 1+m^2/p^2≠0 by positivity];ring

theorem primitive_jet {m p:ℝ}(hm:0<m)(h:0<p):HasDerivAt (primitive m) (rad m p) p:=by
  have A:=((Real.hasDerivAt_arctan (p/m)).comp p ((hasDerivAt_id' p).div_const m)).const_mul (2*m^3/3)
  unfold primitive
  convert (work_jet m h).add A using 1
  · rfl
  · field_simp [hm.ne',show p^2+m^2≠0 by positivity,show 1+(p/m)^2≠0 by positivity];ring

theorem work_uv (m:ℝ):Tendsto (work m) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have U:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have T:=((U.mul_const (m^2)).div_const 3)
  have E:Tendsto (fun x:ℝ=>x*m^2/3) (𝓝[>] 0) (𝓝 0):=by simpa using T
  apply squeeze_zero' _ _ E
  · filter_upwards [self_mem_nhdsWithin] with p (h:0<p);exact work_nonneg m h
  · filter_upwards [self_mem_nhdsWithin] with p (h:0<p);exact work_uv_bound m h

theorem work_ir (m:ℝ):Tendsto (work m) atTop (𝓝 0):=by
  have E:Tendsto (fun x:ℝ=>m^4/(6*x)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num :(0:ℝ)<6))
  apply squeeze_zero' _ _ E
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with p h;exact work_nonneg m h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with p h;exact work_ir_bound m h

theorem primitive_uv {m:ℝ}(hm:0<m):Tendsto (primitive m) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous (fun x:ℝ=>2*m^3/3*arctan (x/m)):=by fun_prop
  have A:Tendsto (fun x:ℝ=>2*m^3/3*arctan (x/m)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  change Tendsto (fun x=>work m x+2*m^3/3*arctan (x/m)) _ _
  simpa using (work_uv m).add A

theorem primitive_ir {m:ℝ}(hm:0<m):Tendsto (primitive m) atTop (𝓝 (π*m^3/3)):=by
  have A:Tendsto (fun x:ℝ=>x/m) atTop atTop:=by
    convert tendsto_id.const_mul_atTop (inv_pos.mpr hm) using 1
    funext x;simp only [id_eq];ring
  have B:=(tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp A
  have E:=(work_ir m).add (B.const_mul (2*m^3/3))
  convert E using 1
  · rfl
  · congr 1;ring

theorem actual_radial_integral {m:ℝ}(hm:0<m):IntegrableOn (rad m) (Ioi 0) ∧ (∫p in Ioi (0:ℝ),rad m p)=π*m^3/3:=by
  have Z:primitive m 0=0:=by simp [primitive,work,rem]
  have C:ContinuousWithinAt (primitive m) (Ici 0) 0:=by
    have E:Ici (0:ℝ)=insert 0 (Ioi 0):=by ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
    rw [E,continuousWithinAt_insert_self]
    change Tendsto _ _ (𝓝 (primitive m 0));rw [Z];exact primitive_uv hm
  have I:=integrableOn_Ioi_deriv_of_nonneg C (fun p hp=>primitive_jet hm hp) (fun p hp=>rad_nonneg m hp) (primitive_ir hm)
  refine ⟨I,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto C (fun p hp=>primitive_jet hm hp) I (primitive_ir hm),Z,sub_zero]
#print axioms primitive_jet
#print axioms actual_radial_integral
end AdS5CFT4.Gauge.ThermalRing
