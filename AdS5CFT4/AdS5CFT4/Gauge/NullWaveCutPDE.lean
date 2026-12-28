import AdS5CFT4.Gauge.NullPlaneStationarity
/-! Actual unweighted second derivatives of the independently
constructed compact null-cut extension. These convert the weighted
vacuum extremality equation into a local geometric energy-current
identity; no stress/entropy coefficient has yet been assigned. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular)
abbrev CutW:=NullPlane.World
theorem grad_jet_match {D:Set ℂ} {R:ℝ}(hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ}(B:Continuous bdy)(q:CutW)(zp:0<q 0)
    (H:∀q:CutW,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)(i:Fin 3)
    (J:DifferentiableAt ℝ (fun x=>grad (cutGraph D bdy) x i) q):
    HasDerivAt (fun s=>cutGradient D bdy (NullPlane.shift q i s) i)
      (grad (fun x=>grad (cutGraph D bdy) x i) q i) 0:=by
  apply (direction_grad J i).congr_of_eventuallyEq
  filter_upwards [near_positive q zp i] with s hs
  exact (frechet_cut_gradient hD bd B _ hs (H _ hs) i).symm
theorem cut_laplacian {D:Set ℂ} {R:ℝ}(hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ}(B:Continuous bdy)(q:CutW)(zp:0<q 0)
    (H:∀q:CutW,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (J:∀i:Fin 3,DifferentiableAt ℝ (fun x=>grad (cutGraph D bdy) x i) q):
    (∑i:Fin 3,grad (fun x=>grad (cutGraph D bdy) x i) q i)=
      3*grad (cutGraph D bdy) q 0/(q 0):=by
  let F:=cutGraph D bdy
  have K0:grad (fun x=>grad F x 0) q 0=cutDD D bdy (q 1) (q 2) (q 0) 0 0 1:=by
    have A:=(cut_z_jets hD bd B (q 1) (q 2) zp).2.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 0)) (by simp)
    have C:HasDerivAt (fun s=>cutGradient D bdy (NullPlane.shift q 0 s) 0)
        (cutDD D bdy (q 1) (q 2) (q 0) 0 0 1) 0:=by
      simpa [cutGradient,NullPlane.shift,Function.comp_def] using A
    exact (grad_jet_match hD bd B q zp H 0 (J 0)).unique C
  have K1:grad (fun x=>grad F x 1) q 1=cutDD D bdy (q 1) (q 2) (q 0) 1 0 0:=by
    have A:=(cut_u_jets hD bd B (q 1) (q 2) zp).2.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 1)) (by simp)
    have C:HasDerivAt (fun s=>cutGradient D bdy (NullPlane.shift q 1 s) 1)
        (cutDD D bdy (q 1) (q 2) (q 0) 1 0 0) 0:=by
      simpa [cutGradient,NullPlane.shift,Function.comp_def] using A
    exact (grad_jet_match hD bd B q zp H 1 (J 1)).unique C
  have K2:grad (fun x=>grad F x 2) q 2=cutDD D bdy (q 1) (q 2) (q 0) 0 1 0:=by
    have A:=(cut_v_jets hD bd B (q 1) (q 2) zp).2.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 2)) (by simp)
    have C:HasDerivAt (fun s=>cutGradient D bdy (NullPlane.shift q 2 s) 2)
        (cutDD D bdy (q 1) (q 2) (q 0) 0 1 0) 0:=by
      simpa [cutGradient,NullPlane.shift,Function.comp_def] using A
    exact (grad_jet_match hD bd B q zp H 2 (J 2)).unique C
  change (∑i:Fin 3,grad (fun x=>grad F x i) q i)=_
  rw [Fin.sum_univ_three,K0,K1,K2,frechet_cut_gradient hD bd B q zp (H q zp),cutGradient]
  simp only [ite_true]
  have A:=cut_PDE hD bd B (q 1) (q 2) zp
  unfold Euler at A
  linarith
#print axioms cut_laplacian
end AdS5CFT4.Gauge.NullWave
