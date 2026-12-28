import AdS5CFT4.Gauge.STUTensorPhysicalMode
import AdS5CFT4.Gauge.STUTensorTemperature
/-! Actual selected original raised/lowered STU Einstein tensor row
for the real Fourier-mode of the compact solution, not only its
auxiliary radial flux. Ordinary second-coordinate differentiability
of the original connection is explicitly assumed as local regularity,
not as an Einstein field equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Filter Set AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.MagneticShear.Compact
open AdS5CFT4.Gauge.VectorKomar
open scoped Topology BigOperators

theorem actual_original_Einstein_row {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h){s:ℂ}(small:Near (coeff Q L h lp hp qp th) s)(t:ℝ)
    (F C X:ℝ→ℝ)
    (ef:F=fEF Q (horizonM Q h) L)(ec:C=cEF Q)(ex:X=xEF Q L)
    (hc:∀a i j k,DifferentiableAt ℝ
      (fun u=>conn (line F C X (fourier (coeff Q L h lp hp qp th) s h) t r a u) i j k) 0):
    let d:=point F C X (fourier (coeff Q L h lp hp qp th) s h) t r
    ∑j:I,inv d 3 j*ricci (conn d)
      (secondConn F C X (fourier (coeff Q L h lp hp qp th) s h) t r) 2 j=0:=by
  subst F C X
  intro d
  let H:=fourier (coeff Q L h lp hp qp th) s h
  have rp:0<r:=hp.trans hr
  have Pp:0<P Q r:=Ppos rp qp
  have rootD:DifferentiableAt ℝ (rootP Q) r:=by
    unfold rootP
    apply DifferentiableAt.exp
    exact (((P_jet rp qp).log Pp.ne').div_const 6).differentiableAt
  have cp:0<cEF Q r:=by unfold cEF;positivity [root_pos Q r]
  have xp:0<xEF Q L r:=by unfold xEF;positivity [root_pos Q r]
  have f:DifferentiableAt ℝ (fEF Q (horizonM Q h) L) r:=by
    unfold fEF
    exact (D_jet rp qp _).differentiableAt.div ((rootD.pow 4).const_mul (L^2)) (by positivity [root_pos Q r])
  have c:DifferentiableAt ℝ (cEF Q) r:=by unfold cEF;exact differentiableAt_id.div rootD (root_pos Q r).ne'
  have x:DifferentiableAt ℝ (xEF Q L) r:=by unfold xEF;exact (rootD.pow 2).div_const (L^2)
  have h0:DifferentiableAt ℝ (fun v=>H v r) t:=(actual_fourier_time _ s h t r).differentiableAt
  have h1:DifferentiableAt ℝ (H t) r:=(actual_fourier_radial _ s h t rp).differentiableAt
  have E:=original_flux_identity cp xp f c x h0 h1 hc
  have V:=actual_real_wave_divergence lp hp hr qp th small t
  have A:∀y:ℝ,xEF Q L y*sqrt (xEF Q L y)=area Q L y:=fun y=>actual_spatial_area lp
  simp_rw [A] at E
  rw [V] at E
  have B:0<dens d:=by unfold dens volume d point;positivity [cp,xp]
  exact (mul_eq_zero.mp (show -2*dens d*_=0 from E.symm)).resolve_left (by positivity)
#print axioms actual_original_Einstein_row
end AdS5CFT4.Gauge.STUTensor
