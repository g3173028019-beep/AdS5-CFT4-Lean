import AdS5CFT4.Gauge.VaidyaKGBox
/-! Finite-box symplectic conservation and explicitly driven
canonical energy balance for two actual smooth scalar solutions.
No boundary flux is discarded. Compact-box regularity is explicit,
and the energy inequality is net outward flux, not an assumption of
vanishing UV/horizon flux or an all-time quasinormal expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Set MeasureTheory
structure RegionMode (L k M2:ℝ)(m:ℝ→ℝ)(l u:World) where
  φ : ℝ→ℝ→ℝ
  a : ℝ→ℝ→ℝ
  b : ℝ→ℝ→ℝ
  c : ℝ→ℝ→ℝ
  d : ℝ→ℝ→ℝ
  φ_v : ∀q∈Icc l u,HasDerivAt (fun v=>φ v (q 1)) (a (q 0) (q 1)) (q 0)
  φ_r : ∀q∈Icc l u,HasDerivAt (φ (q 0)) (b (q 0) (q 1)) (q 1)
  b_v : ∀q∈Icc l u,HasDerivAt (fun v=>b v (q 1)) (c (q 0) (q 1)) (q 0)
  a_r : ∀q∈Icc l u,HasDerivAt (a (q 0)) (c (q 0) (q 1)) (q 1)
  b_r : ∀q∈Icc l u,HasDerivAt (b (q 0)) (d (q 0) (q 1)) (q 1)
  on_shell : ∀q∈Icc l u,rawEL L k M2 m φ a b (q 0) (q 1)=0
namespace RegionMode
variable {L k M2:ℝ}{m:ℝ→ℝ}{l u:World}
def symCurrent(S T:RegionMode L k M2 m l u)(i:Fin 2)(q:World):ℝ:=
  if i=0 then symV L (q 1) (S.φ (q 0) (q 1)) (T.φ (q 0) (q 1)) (S.b (q 0) (q 1)) (T.b (q 0) (q 1))
  else symR L (m (q 0)) (q 1) (S.φ (q 0) (q 1)) (T.φ (q 0) (q 1))
      (S.a (q 0) (q 1)) (T.a (q 0) (q 1)) (S.b (q 0) (q 1)) (T.b (q 0) (q 1))
def enCurrent(S:RegionMode L k M2 m l u)(i:Fin 2)(q:World):ℝ:=
  if i=0 then energy L (m (q 0)) (q 1) k M2 (S.φ (q 0) (q 1)) (S.b (q 0) (q 1))
  else energyFlux L (m (q 0)) (q 1) (S.a (q 0) (q 1)) (S.b (q 0) (q 1))
def drive(S:RegionMode L k M2 m l u)(md:ℝ→ℝ)(q:World):ℝ:=
  -md (q 0)*(q 1)/(2*L^5)*(S.b (q 0) (q 1))^2
theorem symplectic_box (S T:RegionMode L k M2 m l u)(box:l≤u)(rp:0<l 1)
    (H:∀q∈Icc l u,∀i:Fin 2,DifferentiableAt ℝ (symCurrent S T i) q):
    boxFlux (symCurrent S T) l u=0:=by
  have F:=actual_box_divergence (S:=fun _=>0) box H continuous_const.continuousOn
    (fun q hq=>by
      have D:=actual_symplectic_conservation (rp.trans_le (hq.1 1)) m S.φ T.φ S.a T.a S.b T.b
        (S.φ_v q hq) (T.φ_v q hq) (S.φ_r q hq) (T.φ_r q hq)
        (S.b_v q hq) (T.b_v q hq) (S.a_r q hq) (T.a_r q hq)
        (S.b_r q hq) (T.b_r q hq) (S.on_shell q hq) (T.on_shell q hq)
      simpa [symCurrent,leftLine,rightLine] using D)
  simpa using F
theorem energy_box (S:RegionMode L k M2 m l u)(box:l≤u)(lp:0<L)(rp:0<l 1)(md:ℝ→ℝ)
    (M:∀q∈Icc l u,HasDerivAt m (md (q 0)) (q 0))
    (H:∀q∈Icc l u,∀i:Fin 2,DifferentiableAt ℝ (enCurrent S i) q)
    (C:ContinuousOn (drive S md) (Icc l u)):
    boxFlux (enCurrent S) l u=∫q in Icc l u,drive S md q:=by
  apply actual_box_divergence box H C
  intro q hq
  have D:=actual_energy_balance lp (rp.trans_le (hq.1 1)) m S.φ S.a S.b
    (M q hq) (S.φ_v q hq) (S.b_v q hq) (S.a_r q hq) (S.b_r q hq) (S.on_shell q hq)
  simpa [enCurrent,drive,leftLine,rightLine] using D
theorem nonpositive_box_work (S:RegionMode L k M2 m l u)(box:l≤u)(lp:0<L)(rp:0<l 1)(md:ℝ→ℝ)
    (M:∀q∈Icc l u,HasDerivAt m (md (q 0)) (q 0))
    (H:∀q∈Icc l u,∀i:Fin 2,DifferentiableAt ℝ (enCurrent S i) q)
    (C:ContinuousOn (drive S md) (Icc l u))(P:∀q∈Icc l u,0≤md (q 0)):
    boxFlux (enCurrent S) l u≤0:=by
  rw [S.energy_box box lp rp md M H C]
  apply setIntegral_nonpos measurableSet_Icc
  intro q hq
  unfold drive
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P q hq)) (rp.trans_le (hq.1 1)).le) (by positivity)) (sq_nonneg _)
end RegionMode
#print axioms RegionMode.symplectic_box
#print axioms RegionMode.energy_box
#print axioms RegionMode.nonpositive_box_work
end AdS5CFT4.Gauge.VaidyaKG
