import AdS5CFT4.Gauge.NullWaveArea
import AdS5CFT4.Gauge.NullPlaneStationarity
/-! First state response allowing both normal graphs to move by a
linear first-order deformation. The X⁺ displacement has no local
first-order contribution, and the X⁻ displacement contributes
exactly the already checked vacuum weak work, zero for same-edge
compact variations. No exact finite-amplitude HRT branch is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular)
def slopePath (u p:W)(μ:ℝ):W:=fun i=>u i+μ*p i
def pathCoefficient (z:ℝ)(u p v:W)(μ:ℝ):ℝ:=
  let a:=slopePath u p μ;
  -2*dot a v+z^4*dot a a+
    μ*((dot a v)^2-dot a a*dot v v)
theorem path_coefficient_zero (z:ℝ)(u p v:W):
    pathCoefficient z u p v 0= -2*dot u v+z^4*dot u u:=by
  simp [pathCoefficient,slopePath,dot]
theorem actual_path_area {L z:ℝ}(lp:0<L)(zp:0<z)(u p v:W):
    HasDerivAt (fun μ:ℝ=>L^3/z^3*sqrt ((normGram μ z (slopePath u p μ) (μ • v)).det))
      (L^3*z*dot u u/2-L^3/z^3*dot u v) 0:=by
  have E(μ:ℝ):(normGram μ z (slopePath u p μ) (μ • v)).det=1+μ*pathCoefficient z u p v μ:=by
    rw [rank_two]
    unfold pathCoefficient dot
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [E]
  have C:DifferentiableAt ℝ (pathCoefficient z u p v) 0:=by
    unfold pathCoefficient slopePath dot
    fun_prop
  have K:HasDerivAt (fun μ:ℝ=>1+μ*pathCoefficient z u p v μ)
      (-2*dot u v+z^4*dot u u) 0:=by
    apply (((hasDerivAt_id' (0:ℝ)).fun_mul C.hasDerivAt).const_add 1).congr_deriv
    simp [path_coefficient_zero]
  have A:=(K.sqrt (by norm_num)).const_mul (L^3/z^3)
  apply A.congr_deriv
  norm_num
  field_simp [zp.ne'] <;>ring
theorem true_deformed_jet {L:ℝ}{F P V:W→ℝ}{q u p v:W}(lp:0<L)(zp:0<q 0)
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0)
    (DP:∀i,HasDerivAt (fun s=>P (NullPlane.shift q i s)) (p i) 0)
    (DV:∀i,HasDerivAt (fun s=>V (NullPlane.shift q i s)) (v i) 0):
    HasDerivAt (fun μ=>physicalArea L μ (fun x=>F x+μ*P x) (fun x=>μ*V x) q)
      (L^3*(q 0)*dot u u/2-L^3/(q 0)^3*dot u v) 0:=by
  apply (actual_path_area lp zp u p v).congr_of_eventuallyEq
  refine Eventually.of_forall (fun μ=>?_ )
  change physicalArea L μ (fun x=>F x+μ*P x) (fun x=>μ*V x) q=
    L^3/(q 0)^3*sqrt ((normGram μ (q 0) (slopePath u p μ) (μ • v)).det)
  rw [true_area lp zp (fun i=>(D i).fun_add ((DP i).const_mul μ)) (fun i=>(DV i).const_mul μ),rank_two]
  try rfl
set_option maxHeartbeats 600000 in
theorem physical_deformed_local_work {D:Set ℂ}{R L:ℝ}(hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ}(B:Continuous bdy)(lp:0<L){l u:W}(box:l≤u)(lp0:0<l 0)
    {P V:W→ℝ}(anchored:AdS5CFT4.Moduli.Shape.anchored l u V (cutGraph D bdy) 0)
    (H:∀q:W,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (HC:regular (Icc l u) (cutGraph D bdy))(PC:regular (Icc l u) P)(VC:regular (Icc l u) V)
    (J:∀q∈Icc l u,∀i:Fin 3,DifferentiableAt ℝ (fun x=>clWeight x*grad (cutGraph D bdy) x i) q):
    (∫q in Icc l u,deriv (fun μ=>physicalArea L μ (fun x=>cutGraph D bdy x+μ*P x) (fun x=>μ*V x) q) 0)
      =(∫q in Icc l u,L^3*(q 0)*dot (cutGradient D bdy q) (cutGradient D bdy q)/2):=by
  have pos(q:W)(hq:q∈Icc l u):0<q 0:=lp0.trans_le (hq.1 0)
  have A(q:W)(hq:q∈Icc l u):
    deriv (fun μ=>physicalArea L μ (fun x=>cutGraph D bdy x+μ*P x) (fun x=>μ*V x) q) 0=
      L^3*(q 0)*dot (cutGradient D bdy q) (cutGradient D bdy q)/2+
      (-(L^3/(q 0)^3)*dot (cutGradient D bdy q) (grad V q)):=by
    have E:=(true_deformed_jet lp (pos q hq) (actual_cut_gradient hD bd B q (pos q hq))
      (direction_grad (PC.1 q hq)) (direction_grad (VC.1 q hq))).deriv
    rw [E]
    ring
  have E:=actual_second_normal_zero_work hD bd lp B box lp0 anchored H HC VC J
  let F:=cutGraph D bdy
  have G(q:W)(hq:q∈Icc l u):grad F q=cutGradient D bdy q:=by
    funext i;exact frechet_cut_gradient hD bd B q (pos q hq) (H q (pos q hq)) i
  have Ddot (x y:W):dot x y=AdS5CFT4.Moduli.Shape.dot x y:=by
    simp [NullPlane.dot,AdS5CFT4.Moduli.Shape.dot,Fin.sum_univ_three]
  have X:ContinuousOn (fun q:W=>q 0) (Icc l u):=(continuous_apply 0).continuousOn
  have K1:ContinuousOn (fun q:W=>L^3*(q 0)*AdS5CFT4.Moduli.Shape.dot (grad F q) (grad F q)/2) (Icc l u):=
    ((X.const_mul (L^3)).mul (AdS5CFT4.Moduli.Shape.dot_cont HC.2 HC.2)).div_const 2
  have I1:IntegrableOn (fun q=>L^3*(q 0)*dot (cutGradient D bdy q) (cutGradient D bdy q)/2) (Icc l u):=
    (K1.integrableOn_compact isCompact_Icc).congr_fun (fun q hq=>by dsimp only; rw [Ddot,G q hq]) measurableSet_Icc
  have Z:ContinuousOn (fun q:W=> -(L^3/(q 0)^3)) (Icc l u):=
    (continuousOn_const.div (X.pow 3) (fun q hq=>pow_ne_zero _ (pos q hq).ne')).neg
  have K2:ContinuousOn (fun q:W=>-(L^3/(q 0)^3)*AdS5CFT4.Moduli.Shape.dot (grad F q) (grad V q)) (Icc l u):=
    Z.mul (AdS5CFT4.Moduli.Shape.dot_cont HC.2 VC.2)
  have I2:IntegrableOn (fun q=>-(L^3/(q 0)^3)*dot (cutGradient D bdy q) (grad V q)) (Icc l u):=
    (K2.integrableOn_compact isCompact_Icc).congr_fun (fun q hq=>by dsimp only; rw [Ddot,G q hq]) measurableSet_Icc
  rw [setIntegral_congr_fun measurableSet_Icc A,integral_add I1 I2,E,add_zero]
#print axioms true_deformed_jet
#print axioms physical_deformed_local_work
end AdS5CFT4.Gauge.NullWave
