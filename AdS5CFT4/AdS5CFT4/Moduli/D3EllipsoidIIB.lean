import AdS5CFT4.Moduli.D3EllipsoidWarpTrace
import AdS5CFT4.Moduli.D3WarpEinstein
/-! The true confocal D3 harmonic function and the full ten-dimensional
Einstein equation from actual Cartesian second derivatives. Uses the
global IIB D3 ansatz and existing self-dual five-form stress tensor
reduction, not a new assertion of arbitrary consistent truncation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology
def Hcart (L:ℝ)(a:R6)(y:D3Transverse):ℝ:=exp (logWarp L a y)
def warpA (L:ℝ)(a:R6)(y:D3Transverse):ℝ:=logWarp L a y/4
def dA (a:R6)(y:D3Transverse)(i:Fin 6):ℝ:=G a y i/4
def ddA (a:R6)(y:D3Transverse)(i j:Fin 6):ℝ:=HessG a y i j/4
theorem Hcart_pos (L:ℝ)(a:R6)(y:D3Transverse):0<Hcart L a y:=exp_pos _
theorem Hcart_literal {L:ℝ}{a:R6}{y:D3Transverse}(lp:0<L)(an:∀i,0≤a i)(hy:Exterior a y):
    Hcart L a y=L^4/(sqrt (∏i:Fin 6,p a (radiusSq a y) i)*radD a y):=by
  have Dp:=radD_pos an hy
  have sp:0<radiusSq a y:=(radius_spec hy).1
  have P:0<∏i:Fin 6,p a (radiusSq a y) i:=prod_pos (fun i _=>p_pos an sp i)
  have E:exp ((∑i:Fin 6,log (p a (radiusSq a y) i))/2)=sqrt (∏i:Fin 6,p a (radiusSq a y) i):=by
    symm;apply (sqrt_eq_iff_eq_sq P.le (exp_pos _).le).mpr
    rw [←exp_nat_mul];norm_num
    rw [show 2*((∑i:Fin 6,log (p a (radiusSq a y) i))/2)=(∑i:Fin 6,log (p a (radiusSq a y) i)) by ring,exp_sum]
    apply prod_congr rfl;intro i _;exact (exp_log (p_pos an sp i)).symm
  unfold Hcart logWarp
  rw [exp_sub,exp_sub,show 4*log L=↑(4:ℕ)*log L by norm_num,exp_nat_mul,exp_log lp,E,exp_log Dp]
  ring
theorem Hcart_original_chart {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u):
    Hcart L a (WithLp.toLp 2 (coord a r u))=rawH L a r u:=by
  let y:D3Transverse:=WithLp.toLp 2 (coord a r u)
  have c:confocal a (r^2) y=1:=by
    unfold confocal
    have e(i:Fin 6):(y i)^2/p a (r^2) i=u i^2:=by
      change (sqrt (axis a r i)*u i)^2/axis a r i=_
      rw [mul_pow,sq_sqrt (axis_pos an rp i).le];field_simp [(axis_pos an rp i).ne']
    simp_rw [e];exact un
  have ex:Exterior a y:=⟨r^2,sq_pos_of_pos rp,c⟩
  have E:radD a y=shape a r u:=by
    unfold radD crossD;rw [radius_unique an (sq_pos_of_pos rp) c]
    unfold shape;apply sum_congr rfl;intro i _
    change (sqrt (axis a r i)*u i)^2/(axis a r i*axis a r i)=u i^2/axis a r i
    rw [mul_pow,sq_sqrt (axis_pos an rp i).le];field_simp [(axis_pos an rp i).ne']
  change Hcart L a y=_
  rw [Hcart_literal lp an ex,radius_unique an (sq_pos_of_pos rp) c,E]
  rfl
theorem Hcart_jet {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>Hcart L a (ray y j t)) (Hcart L a y*G a y j) 0:=by
  simpa [Hcart,ray_zero] using (logWarp_jet (L:=L) an hy j).exp
theorem Hcart_hessian {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>Hcart L a (ray y j t)*G a (ray y j t) i)
      (Hcart L a y*(HessG a y i j+G a y i*G a y j)) 0:=by
  apply ((Hcart_jet an hy j).mul (actual_HessG an hy i j)).congr_deriv
  rw [ray_zero];ring
theorem raw_cartesian_laplacian {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,cartesianPartial (cartesianPartial (Hcart L a) i) i y)=0:=by
  have e(i:Fin 6):cartesianPartial (cartesianPartial (Hcart L a) i) i y=
      Hcart L a y*(HessG a y i i+G a y i^2):=by
    have rayT:Tendsto (ray y i) (𝓝 0) (𝓝 y):=by simpa [ray_zero] using ((ray_continuous y i).continuousAt (x:=0)).tendsto
    have near:∀ᶠ t in 𝓝 (0:ℝ),Exterior a (ray y i t):=rayT.eventually (near_exterior an hy)
    have eq:(fun t=>cartesianPartial (Hcart L a) i (ray y i t))=ᶠ[𝓝 0]
        (fun t=>Hcart L a (ray y i t)*G a (ray y i t) i):=by
      filter_upwards [near] with t ht
      exact (Hcart_jet an ht i).deriv
    change deriv (fun t=>cartesianPartial (Hcart L a) i (ray y i t)) 0=_
    rw [eq.deriv_eq,(Hcart_hessian an hy i i).deriv,pow_two]
  simp_rw [e]
  rw [←mul_sum,sum_add_distrib,actual_log_harmonic an hy,mul_zero]
theorem actual_A_jet {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i:Fin 6):
    HasDerivAt (fun t=>warpA L a (ray y i t)) (dA a y i) 0:=(logWarp_jet an hy i).div_const 4
theorem actual_A_hess {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>dA a (ray y j t) i) (ddA a y i j) 0:=(actual_HessG an hy i j).div_const 4
theorem A_hess_symm (a:R6)(y:D3Transverse)(i j:Fin 6):ddA a y i j=ddA a y j i:=by
  unfold ddA;rw [HessG_symm a y i j]
theorem log_trace {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    Warp.trD (ddA a y)= -4*Warp.norm2 (dA a y):=by
  unfold Warp.trD Warp.norm2 ddA dA
  have H:=actual_log_harmonic an hy
  have e:(∑i:Fin 6,G a y i/4*(G a y i/4))=(∑i:Fin 6,(G a y i)^2)/16:=by
    rw [sum_div];apply sum_congr rfl;intro i _;ring
  rw [←sum_div,e];linarith
theorem exact_ten_dimensional_Einstein {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Warp.Ix):
    Warp.cartRicci (warpA L a) y i j=Multi.curvedStress (warpA L a y) (dA a y) i j:=by
  rw [Multi.mapped_stress,←log_trace an hy]
  apply Warp.actual_Ricci
  · exact (near_exterior an hy).mono (fun w hw r=>actual_A_jet an hw r)
  · exact actual_A_hess an hy
  · exact A_hess_symm a y
theorem electric_potential {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i:Fin 6):
    exp (3*warpA L a y)*cartesianPartial (fun z=> -(Hcart L a z)⁻¹) i y=
      Multi.frameComponent (warpA L a y) (dA a y) i:=by
  have d:=Hcart_jet (L:=L) an hy i
  have nz:Hcart L a (ray y i 0)≠0:=(Hcart_pos _ _ _).ne'
  have dd:=(d.inv nz).neg.deriv
  change deriv (fun t=> -(Hcart L a (ray y i t))⁻¹) 0=_ at dd
  change exp (3*warpA L a y)*deriv (fun t=> -(Hcart L a (ray y i t))⁻¹) 0=_
  rw [dd,ray_zero]
  have f:exp (4*warpA L a y)=Hcart L a y:=by unfold warpA Hcart;congr 1;ring
  rw [show exp (3*warpA L a y)=exp (4*warpA L a y)*exp (-warpA L a y) by rw [←exp_add];congr 1;ring,f]
  unfold Multi.frameComponent dA
  field_simp [(Hcart_pos L a y).ne'] <;>ring
#print axioms Hcart_original_chart
#print axioms raw_cartesian_laplacian
#print axioms exact_ten_dimensional_Einstein
#print axioms electric_potential
end AdS5CFT4.Moduli.Ellipsoid
