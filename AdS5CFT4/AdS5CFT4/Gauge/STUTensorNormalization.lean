import AdS5CFT4.Gauge.STUTensorOriginal
import AdS5CFT4.Moduli.STUHorizon
/-! True Einstein-Hilbert normalization of the shear response.
For δg=∂_H g δH, the inverse-metric variation contracts an arbitrary
symmetric Ricci tensor to precisely −2R^x_y δH; trace term absent.
With the usual Einstein-Hilbert variation (boundary GH term input)
this reproduces the actual weighted Ricci current normalization.
The retarded momentum sign is the same as HotShearAction. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Matrix Real AdS5CFT4.Moduli.STU
open scoped BigOperators

def Hder(f c x H:ℝ):Mat:=!![0,0,0,0,0;0,0,0,0,0;0,0,0,x,0;0,0,x,2*x*H,0;0,0,0,0,0]
theorem actual_shape_deriv(f c x H:ℝ)(i j:I):
    HasDerivAt (fun s=>metric f c x s i j) (Hder f c x H i j) H:=by
  fin_cases i <;>fin_cases j <;>norm_num [metric,Hder]
  all_goals first | exact hasDerivAt_const _ _ | (simpa using (hasDerivAt_id' H).const_mul x) | skip
  convert (((hasDerivAt_id' H).pow 2).const_add 1).const_mul x using 1
  ring

theorem actual_trace_shape(f c x H:ℝ)(xn:x≠0):
    (∑i:I,∑j:I,inverse f c x H i j*Hder f c x H i j)=0:=by
  norm_num [inverse,Hder,Fin.sum_univ_succ]
  field_simp [xn] <;>ring

theorem actual_EH_pullback(f c x H:ℝ)(xn:x≠0)(R:Mat)(sym:∀i j,R i j=R j i):
    (∑i:I,∑j:I,(inverse f c x H*R*inverse f c x H) i j*Hder f c x H i j)=
      2*∑j:I,inverse f c x H 3 j*R 2 j:=by
  norm_num [inverse,Hder,Fin.sum_univ_succ,Matrix.mul_apply]
  norm_num [Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  rw [sym 3 2]
  field_simp [xn] <;>ring

/-- Effective shear kinetic density determined from the measured
original EH mixed row and Dirichlet variational normalization. -/
def kinDensity(G f c x Ht Hr:ℝ):ℝ:=
    -(x*sqrt x)/(16*π*G)*(Ht*Hr+f/c*Hr^2/2)
theorem actual_retarded_momentum(G f c x Ht Hr:ℝ):
    -deriv (fun p=>kinDensity G f c x Ht p) Hr=
      x*sqrt x/(16*π*G)*(Ht+f/c*Hr):=by
  have J:=((((hasDerivAt_id' Hr).const_mul Ht).add (((hasDerivAt_id' Hr).pow 2).const_mul (f/c/2)))).const_mul (-(x*sqrt x)/(16*π*G))
  unfold kinDensity
  have E:HasDerivAt (fun p=> -(x*sqrt x)/(16*π*G)*(Ht*p+f/c*p^2/2))
      (-(x*sqrt x)/(16*π*G)*(Ht+f/c*Hr)) Hr:=by
    convert J using 1 <;>first | (funext s;simp only [Pi.pow_apply,Pi.add_apply];ring) | ring
  rw [E.deriv];ring

theorem area_positive {Q:Charge}{L r:ℝ}(lp:0<L):0<rootP Q r^3/L^3:=by positivity [root_pos Q r]
theorem actual_spatial_area {Q:Charge}{L r:ℝ}(lp:0<L):
    xEF Q L r*sqrt (xEF Q L r)=rootP Q r^3/L^3:=by
  unfold xEF
  have E:sqrt (rootP Q r^2/L^2)=rootP Q r/L:=by
    rw [←div_pow,sqrt_sq (by positivity [root_pos Q r])]
  rw [E];ring

theorem horizon_absorption_ratio {Q:Charge}{L h G:ℝ}(lp:0<L)(hp:0<h)(gp:0<G)(qp:∀i,0≤Q i):
    (rootP Q h^3/L^3/(16*π*G))/(sqrt (xEF Q L h^3)/(4*G))=1/(4*π):=by
  rw [horizon_area lp hp qp,root_three hp qp]
  have H:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  field_simp [lp.ne',gp.ne',pi_ne_zero,H.ne'] <;>ring

#print axioms actual_EH_pullback
#print axioms actual_retarded_momentum
#print axioms horizon_absorption_ratio
end AdS5CFT4.Gauge.STUTensor
