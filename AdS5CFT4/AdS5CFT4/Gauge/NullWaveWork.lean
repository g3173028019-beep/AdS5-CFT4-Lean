import AdS5CFT4.Gauge.NullWaveCutPDE
/-! Exact Stokes identity on a genuine regulated AdS half-space
box. The physical wave-response density z|∇F|² is the divergence
of z F ∇F−2F² e_z for the already checked vacuum extension.
All face terms are retained, including the UV F² term; dropping
them at finite regulator would give a wrong response coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular dot_cont)
def radialDelta(i:Fin 3):ℝ:=if i=0 then 1 else 0
def current (F:CutW→ℝ)(i:Fin 3)(q:CutW):ℝ:=
  q 0*F q*grad F q i-2*radialDelta i*(F q)^2
theorem current_differentiable {F:CutW→ℝ}{q:CutW}
    (H:DifferentiableAt ℝ F q)(J:DifferentiableAt ℝ (fun x=>grad F x i) q):
    DifferentiableAt ℝ (current F i) q:=by
  unfold current
  exact (((differentiableAt_apply (𝕜:=ℝ) 0 q).mul H).mul J).sub ((H.pow 2).const_mul (2*radialDelta i))
theorem current_jet {F:CutW→ℝ}{q:CutW}
    (H:DifferentiableAt ℝ F q)(i:Fin 3)
    (J:DifferentiableAt ℝ (fun x=>grad F x i) q):
    grad (current F i) q i=q 0*(grad F q i)^2+
      q 0*F q*grad (fun x=>grad F x i) q i-3*radialDelta i*F q*grad F q i:=by
  have A:HasDerivAt (fun s=>NullPlane.shift q i s 0) (radialDelta i) 0:=shift_jet q i 0
  have B:=direction_grad H i
  have C:=direction_grad J i
  have D0:=((A.fun_mul B).fun_mul C).fun_sub ((B.pow 2).const_mul (2*radialDelta i))
  have D:HasDerivAt (fun s=>current F i (NullPlane.shift q i s))
      (q 0*(grad F q i)^2+q 0*F q*grad (fun x=>grad F x i) q i-3*radialDelta i*F q*grad F q i) 0:=by
    unfold current
    apply D0.congr_deriv
    have E:NullPlane.shift q i 0=q:=by funext j;simp [NullPlane.shift]
    rw [E]
    ring
  exact (direction_grad (current_differentiable H J) i).unique D
theorem local_current_divergence {F:CutW→ℝ}{q:CutW}(zp:0<q 0)
    (H:DifferentiableAt ℝ F q)(J:∀i:Fin 3,DifferentiableAt ℝ (fun x=>grad F x i) q)
    (P:(∑i:Fin 3,grad (fun x=>grad F x i) q i)=3*grad F q 0/(q 0)):
    (∑i:Fin 3,grad (current F i) q i)=q 0*dot (grad F q) (grad F q):=by
  simp_rw [current_jet H _ (J _)]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,P]
  simp [Fin.sum_univ_three,radialDelta,dot]
  field_simp [zp.ne'] <;>ring
/-- Every face in the actual Lebesgue divergence theorem, with
outward signs. Only the z faces carry the F² boundary term. -/
def faceFlux (F:CutW→ℝ)(l u:CutW):ℝ:=
  ∑i:Fin 3,((∫p:Fin 2→ℝ in Icc (i.removeNth l) (i.removeNth u),
      current F i (i.insertNth (u i) p))-
    (∫p:Fin 2→ℝ in Icc (i.removeNth l) (i.removeNth u),
      current F i (i.insertNth (l i) p)))
theorem true_box_energy {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ}(B:Continuous bdy){l u:CutW}(box:l≤u)(lp:0<l 0)
    (H:∀q:CutW,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (C:regular (Icc l u) (cutGraph D bdy))
    (J:∀q∈Icc l u,∀i:Fin 3,DifferentiableAt ℝ (fun x=>grad (cutGraph D bdy) x i) q):
    (∫q in Icc l u,q 0*dot (grad (cutGraph D bdy) q) (grad (cutGraph D bdy) q))=
      faceFlux (cutGraph D bdy) l u:=by
  let F:=cutGraph D bdy
  let Q':=fun (i:Fin 3)(q:CutW)=>fderiv ℝ (current F i) q
  have positive(q:CutW)(hq:q∈Icc l u):0<q 0:=lp.trans_le (hq.1 0)
  have diff(q:CutW)(hq:q∈Icc l u)(i:Fin 3):DifferentiableAt ℝ (current F i) q:=
    current_differentiable (C.1 q hq) (J q hq i)
  have loc(q:CutW)(hq:q∈Icc l u):(∑i:Fin 3,Q' i q (Pi.single i 1))=q 0*dot (grad F q) (grad F q):=
    local_current_divergence (positive q hq) (C.1 q hq) (J q hq)
      (cut_laplacian hD bd B q (positive q hq) H (J q hq))
  have c(i:Fin 3):ContinuousOn (current F i) (Icc l u):=fun q hq=>(diff q hq i).continuousAt.continuousWithinAt
  have E:ContinuousOn (fun q:CutW=>q 0*dot (grad F q) (grad F q)) (Icc l u):=by
    unfold dot
    exact (continuous_apply 0).continuousOn.mul
      (((C.2 0).mul (C.2 0)).add ((C.2 1).mul (C.2 1)) |>.add ((C.2 2).mul (C.2 2)))
  have integ:IntegrableOn (fun q=>∑i:Fin 3,Q' i q (Pi.single i 1)) (Icc l u):=
    (E.integrableOn_compact isCompact_Icc).congr_fun (fun q hq=>(loc q hq).symm) measurableSet_Icc
  have S:=integral_divergence_of_hasFDerivAt_off_countable' (n:=2) l u box (current F) Q' ∅ countable_empty c
    (fun q hq i=>(diff q ⟨fun k=>(hq.1 k trivial).1.le,fun k=>(hq.1 k trivial).2.le⟩ i).hasFDerivAt) integ
  rw [setIntegral_congr_fun measurableSet_Icc loc] at S
  exact S
#print axioms local_current_divergence
#print axioms true_box_energy
end AdS5CFT4.Gauge.NullWave
