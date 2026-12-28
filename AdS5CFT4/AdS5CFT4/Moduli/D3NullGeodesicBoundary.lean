import AdS5CFT4.Moduli.D3ProductGeodesicBarrier

/-! On an actual future null affine geodesic of the original pulled-back
D3 throat metric, nonzero conserved S5 angular momentum precludes
approaching the conformal boundary in Poincaré z. The geodesic
Euler-Lagrange equations are explicit conditions from the original
action, with actual velocity/acceleration jets, not a QFT assertion
about all operators or all arbitrary causal curves. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter
open scoped Topology

structure ProductGeo(L:ℝ)(S:Set ℝ) where
  time:ℝ→ℝ
  parallel:ℝ→D3Parallel
  radial:ℝ→ℝ
  sphere:ℝ→FiveSphere
  dt:ℝ→ℝ
  dx:ℝ→D3Parallel
  dz:ℝ→ℝ
  u:ℝ→D3Transverse
  au:ℝ→D3Transverse
  jt:∀s∈S,HasDerivAt time (dt s) s
  jx:∀s∈S,HasDerivAt parallel (dx s) s
  jz:∀s∈S,HasDerivAt radial (dz s) s
  js:∀s∈S,HasDerivAt (fun t=>(sphere t).val) (u s) s
  ju:∀s∈S,HasDerivAt u (au s) s
  positive:∀s∈S,0<radial s
  future:∀s∈S,0≤dt s
  parallelEL:∀μ:Fin 4,∀s∈S,HasDerivAt
    (fun t=>cyclicMomentum L (radial t) (fourVelocity (dt t) (dx t)) μ) 0 s
  radialEL:∀s∈S,HasDerivAt
    (fun t=>radialMomentum L (radial t) (dz t))
    (-(L^2/(radial s)^3)*(minkowski4 (fourVelocity (dt s) (dx s)) (fourVelocity (dt s) (dx s))+(dz s)^2)) s
  sphereEL:∀s∈S,angularEL L (sphere s) (au s)
  null:∀s∈S,productThroatMetric L (radial s) (fourVelocity (dt s) (dx s))
    (fourVelocity (dt s) (dx s)) (dz s) (dz s) (u s) (u s)=0

def ProductGeo.E {L S}(D:ProductGeo L S)(s:ℝ):ℝ:=energy L (D.radial s) (D.dt s)
def ProductGeo.P {L S}(D:ProductGeo L S)(s:ℝ):D3Parallel:=parallelP L (D.radial s) (D.dx s)
def ProductGeo.J {L S}(D:ProductGeo L S)(s:ℝ):ℝ:=sphereJ L (D.u s)

theorem ProductGeo.conserved {L:ℝ}{S:Set ℝ}(D:ProductGeo L S)(Lp:0<L)
    (O:IsOpen S)(C:IsPreconnected S){s₀:ℝ}(h₀:s₀∈S):
    ∀s∈S,D.E s=D.E s₀ ∧ D.P s=D.P s₀ ∧ D.J s=D.J s₀:=by
  have E:=cyclicEL_conserved O C L D.radial (fun t=>fourVelocity (D.dt t) (D.dx t)) D.parallelEL h₀
  have J:=angular_speed_conserved O C Lp D.sphere D.u D.au D.js D.ju D.sphereEL h₀
  intro s hs
  have E0:=E 0 hs
  have P0(i:Fin 3):D.P s i=D.P s₀ i:=by
    have F:=E i.succ hs
    simpa [cyclicMomentum,sign,fourVelocity,ProductGeo.P,parallelP,PiLp.smul_apply,smul_eq_mul] using F
  refine ⟨?_,?_,?_⟩
  · unfold ProductGeo.E energy
    simpa [cyclicMomentum,sign,fourVelocity,neg_mul] using E0
  · ext i
    exact P0 i
  · unfold ProductGeo.J sphereJ
    rw [J s hs]

theorem ProductGeo.uniform_radial_barrier {L:ℝ}{S:Set ℝ}(D:ProductGeo L S)(Lp:0<L)
    (O:IsOpen S)(C:IsPreconnected S){s₀:ℝ}(h₀:s₀∈S)(spin:D.u s₀≠0):
    0<D.E s₀^2-‖D.P s₀‖^2 ∧
    0<D.J s₀/Real.sqrt (D.E s₀^2-‖D.P s₀‖^2) ∧
    ∀s∈S,D.J s₀/Real.sqrt (D.E s₀^2-‖D.P s₀‖^2)≤D.radial s:=by
  have Z:=z_barrier Lp (D.positive s₀ h₀) (D.dt s₀) (D.dz s₀) (D.dx s₀) (D.u s₀) spin (D.null s₀ h₀)
  have JP:0<D.J s₀:=by
    unfold ProductGeo.J sphereJ
    exact mul_pos (sq_pos_of_pos Lp) (norm_pos_iff.mpr spin)
  refine ⟨Z.1,div_pos JP (Real.sqrt_pos.2 Z.1),?_⟩
  intro s hs
  obtain ⟨E,P,J⟩:=D.conserved Lp O C h₀ s hs
  have spin':D.u s≠0:=by
    intro h
    have z:D.J s=0:=by simp [ProductGeo.J,sphereJ,h]
    exact JP.ne' (J.symm.trans z)
  have H:=z_barrier Lp (D.positive s hs) (D.dt s) (D.dz s) (D.dx s) (D.u s) spin' (D.null s hs)
  have B:=H.2
  change D.J s/Real.sqrt (D.E s^2-‖D.P s‖^2)≤D.radial s at B
  rwa [J,E,P] at B

theorem ProductGeo.no_boundary_nonzero_J {L:ℝ}{S:Set ℝ}(D:ProductGeo L S)(Lp:0<L)
    (O:IsOpen S)(C:IsPreconnected S){s₀:ℝ}(h₀:s₀∈S)(spin:D.u s₀≠0)
    {F:Filter ℝ}[NeBot F](st:∀ᶠs in F,s∈S):
    ¬ Tendsto D.radial F (𝓝 0):=by
  intro Z
  obtain ⟨_,pos,B⟩:=D.uniform_radial_barrier Lp O C h₀ spin
  have L:=le_of_tendsto_of_tendsto tendsto_const_nhds Z (st.mono (fun s hs=>B s hs))
  exact (not_le_of_gt pos) L

#print axioms ProductGeo.conserved
#print axioms ProductGeo.uniform_radial_barrier
#print axioms ProductGeo.no_boundary_nonzero_J
end AdS5CFT4.Moduli.Causal
