import AdS5CFT4.Gauge.STURCurrentModePhysical
/-! Exact extremal three-charge planar STU double-root geometry.
Keep all three harmonic parameters independent and nonnegative.
The actual black polynomial factor and near-horizon AdS2 clock
derive the normalization of the vector mass matrix, rather than
importing an equal-charge RN result. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators

def totalQ(Q:Charge):ℝ:=Q 0+Q 1+Q 2
def pairQ(Q:Charge):ℝ:=Q 0*Q 1+Q 0*Q 2+Q 1*Q 2
def dHat(Q:Charge)(h r:ℝ):ℝ:=(r+h)^2*(r^2+2*h^2+totalQ Q)
def d2(Q:Charge)(h:ℝ):ℝ:=dHat Q h h
def extremal(Q:Charge)(h:ℝ):Prop:=DD Q (horizonM Q h) h=0

theorem pc_poly {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    P Q r*c Q r=3*r^4+2*totalQ Q*r^2+pairQ Q:=by
  have N(i:Fin 3):r^2+Q i≠0:=(Bpos rp qp i).ne'
  unfold P c w B totalQ pairQ
  field_simp [N 0,N 1,N 2] <;>ring

theorem extremal_mass {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    P Q h*c Q h=horizonM Q h ∧ c Q h=1/h^2:=by
  unfold extremal DD at ext
  have A:P Q h*c Q h=horizonM Q h:=
    sub_eq_zero.mp ((mul_eq_zero.mp ext).resolve_left (by positivity))
  refine ⟨A,?_⟩
  rw [horizonM] at A
  apply (eq_div_iff (pow_ne_zero _ hp.ne')).mpr
  field_simp [hp.ne'] at A
  apply mul_left_cancel₀ (Ppos hp qp).ne'
  linear_combination A

theorem double_root {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)(r:ℝ):
    D Q (horizonM Q h) r=(r-h)^2*dHat Q h r:=by
  have A:3*h^4+2*totalQ Q*h^2+pairQ Q=horizonM Q h:=by
    rw [←pc_poly hp qp,(extremal_mass hp qp ext).1]
  have B0:=horizon_zero (Q:=Q) hp
  unfold D P B at B0 ⊢
  unfold totalQ pairQ at A
  unfold dHat totalQ
  linear_combination B0+(r^2-h^2)*A

theorem actual_second_derivative {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h):HasDerivAt (DD Q (horizonM Q h)) (2*d2 Q h) h:=by
  apply (DD_jet hp qp (horizonM Q h)).congr_deriv
  unfold DDD
  rw [(extremal_mass hp qp ext).1,sub_self,mul_zero,zero_add,
      show 4*h^2*P Q h*(c Q h^2-c2 Q h)=4*h^2*(P Q h*(c Q h^2-c2 Q h)) by ring,
      bsum_identity hp qp]
  unfold d2 dHat bsum B totalQ
  ring

theorem d2_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<d2 Q h:=by
  unfold d2 dHat totalQ
  positivity [qp 0,qp 1,qp 2]

def f2(Q:Charge)(h:ℝ):ℝ:=d2 Q h/rootP Q h^4
def radius2(Q:Charge)(h:ℝ):ℝ:=(cEF Q h)^2/f2 Q h
def timeScale(Q:Charge)(h:ℝ):ℝ:=cEF Q h/f2 Q h

theorem actual_f2_limit {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    Tendsto (fun r=>fEF Q (horizonM Q h) 1 r/(r-h)^2) (𝓝[>] h) (𝓝 (f2 Q h)):=by
  have G:ContinuousAt (rootP Q) h:=by
    unfold rootP
    exact Real.continuous_exp.continuousAt.comp (((P_jet hp qp).continuousAt.log (Ppos hp qp).ne').div_const 6)
  have C:ContinuousAt (fun r=>dHat Q h r/rootP Q r^4) h:=
    (show ContinuousAt (dHat Q h) h from by unfold dHat;fun_prop).div (G.pow 4)
      (pow_ne_zero _ (root_pos Q h).ne')
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:h<r)
  unfold fEF
  rw [double_root hp qp ext r]
  norm_num
  field_simp [sub_ne_zero.mpr hr.ne'] <;>ring

theorem c0_positive (Q:Charge){h:ℝ}(hp:0<h):0<cEF Q h:=div_pos hp (root_pos Q h)

theorem f2_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<f2 Q h:=by
  unfold f2;positivity [d2_positive hp qp,root_pos Q h]

theorem radius_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<radius2 Q h:=by
  unfold radius2;positivity [c0_positive Q hp,f2_positive hp qp]

/-- Exact limiting time and radial metric coefficients at fixed
positive throat radius ρ under r=h+eρ, t=timeScale·τ/e.
Static g_rr=cEF²/fEF; ξ² coefficient is the actual AdS2 radius². -/
theorem actual_metric_throat {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(rp:0<ρ):
    Tendsto (fun e=>fEF Q (horizonM Q h) 1 (h+e*ρ)/e^2*(timeScale Q h)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (radius2 Q h*ρ^2)) ∧
    Tendsto (fun e=>(cEF Q (h+e*ρ))^2/fEF Q (horizonM Q h) 1 (h+e*ρ)*e^2)
      (𝓝[>] (0:ℝ)) (𝓝 (radius2 Q h/ρ^2)):=by
  have T0:Tendsto (fun e:ℝ=>h+e*ρ) (𝓝[>] (0:ℝ)) (𝓝[>] h):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C:ContinuousAt (fun e:ℝ=>h+e*ρ) 0:=by fun_prop
      simpa using C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
      change h<h+e*ρ
      exact lt_add_of_pos_right _ (mul_pos ep rp)
  have A:=(actual_f2_limit hp qp ext).comp T0
  have F:Tendsto (fun e=>fEF Q (horizonM Q h) 1 (h+e*ρ)/e^2) (𝓝[>] (0:ℝ))
      (𝓝 (f2 Q h*ρ^2)):=by
    apply (A.mul_const (ρ^2)).congr'
    filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
    simp only [Function.comp_apply,add_sub_cancel_left]
    field_simp [ep.ne',rp.ne'] <;>ring
  have G:ContinuousAt (rootP Q) h:=by
    unfold rootP
    exact Real.continuous_exp.continuousAt.comp (((P_jet hp qp).continuousAt.log (Ppos hp qp).ne').div_const 6)
  have C:ContinuousAt (cEF Q) h:=continuousAt_id.div G (root_pos Q h).ne'
  have B:=C.tendsto.comp (T0.mono_right nhdsWithin_le_nhds)
  have f2p:=f2_positive hp qp
  constructor
  · have L:=F.mul_const ((timeScale Q h)^2)
    convert L using 2
    unfold radius2 timeScale
    field_simp [f2p.ne'] <;>ring
  · have L:=(B.pow 2).div F (by positivity:f2 Q h*ρ^2≠0)
    convert L.congr' (show (fun e=>(cEF Q (h+e*ρ))^2/(fEF Q (horizonM Q h) 1 (h+e*ρ)/e^2))=ᶠ[𝓝[>] (0:ℝ)]
      fun e=>(cEF Q (h+e*ρ))^2/fEF Q (horizonM Q h) 1 (h+e*ρ)*e^2 from Eventually.of_forall fun e=>by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring) using 2
    unfold radius2
    ring

#print axioms double_root
#print axioms actual_second_derivative
#print axioms actual_metric_throat
end AdS5CFT4.Gauge.STURCurrentIR
