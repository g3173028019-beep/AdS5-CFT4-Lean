import AdS5CFT4.Localization.ReplicaBlackHole
import AdS5CFT4.Localization.SurfaceSphereAnomaly
/-! # Zero-residue D3 surface on the ordinary hyperbolic replica
The classical probe is the totally geodesic H¹ slice of the H³
factor, with the internal great circle retained. The physical input is
the zero-residue and zero worldvolume-field classical D3, vanishing prefactor₄
pullback on this branch, ordinary ball-to-hyperbolic conformal map,
and the leading probe replica prescription. The period and bolt are
the same literal smooth hyperbolic black-hole family as ReplicaBlackHole.
The induced metric, both area determinants, finite UV subtraction
and actual derivative of the renormalized replica action are computed below. -/
open Real Filter MeasureTheory Matrix Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceReplicaProbe
open ReplicaBlackHole
def point(v:Fin 4→ℝ):Fin 7→ℝ:=![v 0,v 1,exp (v 2),0,0,cos (v 3),sin (v 3)]
def vel(v h:Fin 4→ℝ):Fin 7→ℝ:=![h 0,h 1,exp (v 2)*h 2,0,0,-sin (v 3)*h 3,cos (v 3)*h 3]
theorem tangent(v h:Fin 4→ℝ)(i:Fin 7):
    HasDerivAt (fun t:ℝ ↦point (fun j ↦v j+t*h j) i) (vel v h i) 0:=by
  have D(j:Fin 4):HasDerivAt (fun t:ℝ ↦v j+t*h j) (h j) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (h j)).const_add (v j))
  fin_cases i
  · exact D 0
  · exact D 1
  · convert (D 2).exp using 1 <;>simp [point,vel]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · convert (D 3).cos using 1 <;>simp [point,vel] <;>ring
  · convert (D 3).sin using 1 <;>simp [point,vel]
def metric(n:ℝ)(v a b:Fin 7→ℝ):ℝ:=
  f (mass (H n)) (v 1)*a 0*b 0+a 1*b 1/f (mass (H n)) (v 1)+
  (v 1)^2*(a 2*b 2+a 3*b 3+a 4*b 4)/(v 2)^2+a 5*b 5+a 6*b 6
theorem induced(n:ℝ)(v a b:Fin 4→ℝ):
    metric n (point v) (vel v a) (vel v b)=
      f (mass (H n)) (v 1)*a 0*b 0+a 1*b 1/f (mass (H n)) (v 1)+(v 1)^2*a 2*b 2+a 3*b 3:=by
  have S:=sin_sq_add_cos_sq (v 3)
  simp only [metric,point,vel,Matrix.cons_val,mul_zero,zero_mul,add_zero]
  have Z:(v 1)^2*(exp (v 2)*a 2*(exp (v 2)*b 2))/(exp (v 2))^2=(v 1)^2*a 2*b 2:=by
    field_simp [(exp_pos (v 2)).ne'] <;>ring
  rw [Z]
  linear_combination (a 3*b 3)*S
def gram(n:ℝ)(v:Fin 4→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=fun i j ↦
  metric n (point v) (vel v (Pi.single i 1)) (vel v (Pi.single j 1))
def boundaryGram(n r:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  diagonal ![f (mass (H n)) r,r^2,1]
theorem actual_gram(n:ℝ)(v:Fin 4→ℝ):
    gram n v=diagonal ![f (mass (H n)) (v 1),(f (mass (H n)) (v 1))⁻¹,(v 1)^2,1]:=by
  ext i j
  rw [gram,induced]
  fin_cases i <;>fin_cases j <;>simp [Pi.single_apply,Matrix.diagonal_apply,Matrix.cons_val,one_div]
theorem actual_density {n:ℝ}(P:0 < n)(v:Fin 4→ℝ)(R:H n < v 1):
    sqrt (gram n v).det=v 1:=by
  rw [actual_gram,det_diagonal,Fin.prod_univ_four]
  simp only [Matrix.cons_val]
  rw [mul_inv_cancel₀ (exterior P R).ne',one_mul,mul_one,sqrt_sq ((hpos P).trans R).le]
theorem boundary_density {n r:ℝ}(P:0 < n)(R:H n < r):
    sqrt (boundaryGram n r).det=r*sqrt (f (mass (H n)) r):=by
  rw [boundaryGram,det_diagonal,Fin.prod_univ_three]
  simp only [Matrix.cons_val,mul_one]
  rw [sqrt_mul (exterior P R).le,sqrt_sq ((hpos P).trans R).le,mul_comm]
/-- T=T₃ L⁴, and 2X is the actual unit H¹ coordinate interval. -/
def prefactor(T X n:ℝ):ℝ:=T*(2*π*n)*(2*π)*(2*X)
def action(T X n R:ℝ):ℝ:=
  prefactor T X n*(∫r in H n..R,sqrt (gram n ![0,r,0,0]).det)
def boundary(T X n R:ℝ):ℝ:=prefactor T X n/2*sqrt (boundaryGram n R).det
theorem finite {n R:ℝ}(P:0 < n)(K:H n < R)(T X:ℝ):
    action T X n R-boundary T X n R=
    prefactor T X n/2*(R^2-(H n)^2-R*sqrt (f (mass (H n)) R)):=by
  have I:(∫r in H n..R,sqrt (gram n ![0,r,0,0]).det)=∫r in H n..R,r:=by
    apply intervalIntegral.integral_congr_Ioo_of_le K.le
    intro r R
    exact actual_density P _ R.1
  rw [action,I,integral_id,boundary,boundary_density P K];ring
theorem residual_limit {n:ℝ}(P:0 < n):
    Tendsto (fun R:ℝ ↦R^2-R*sqrt (f (mass (H n)) R)) atTop (𝓝 (1/2)):=by
  let m:=mass (H n)
  let G:=fun x:ℝ ↦(1+m*x^2)/(1+sqrt (1-x^2-m*x^4))
  have A:ContinuousAt G 0:=by unfold G;fun_prop (disch:=norm_num)
  have K:=A.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  norm_num [G] at K
  apply K.congr'
  filter_upwards [eventually_gt_atTop (H n)] with R R0
  have Q:0 < R:=(hpos P).trans R0
  have F:0 < f m R:=exterior P R0
  have E:1-(R⁻¹)^2-m*(R⁻¹)^4=f m R/R^2:=by unfold f;field_simp [Q.ne'] <;>ring
  rw [Function.comp_apply,E,sqrt_div F.le,sqrt_sq Q.le]
  have S:0 < 1+sqrt (f m R)/R:=by positivity
  have V:(sqrt (f m R))^2=f m R:=sq_sqrt F.le
  change (1+m*(R⁻¹)^2)/(1+sqrt (f m R)/R)=R^2-R*sqrt (f m R)
  apply (div_eq_iff S.ne').mpr
  calc 1+m*(R⁻¹)^2=R^2-(sqrt (f m R))^2:=by rw [V];unfold f;field_simp [Q.ne'] <;>ring
       _=_:=by field_simp [Q.ne'] <;>ring
def ren(T X n:ℝ):ℝ:=prefactor T X n/2*(1/2-(H n)^2)
theorem ren_action {n:ℝ}(P:0 < n)(T X:ℝ):
    Tendsto (fun R ↦action T X n R-boundary T X n R) atTop (𝓝 (ren T X n)):=by
  have A:=((residual_limit P).sub_const ((H n)^2)).const_mul (prefactor T X n/2)
  apply A.congr'
  filter_upwards [eventually_gt_atTop (H n)] with R K
  rw [finite P K]
  ring
def entropy(T X:ℝ):ℝ:=deriv (ren T X) 1-ren T X 1
theorem entropy_exact(T X:ℝ):entropy T X=(2*π)^2*(2*X)*T/3:=by
  have A:HasDerivAt (fun n ↦prefactor T X n/2) (prefactor T X 1/2) 1:=by
    have J:(fun n:ℝ ↦prefactor T X n/2)=fun n:ℝ ↦(prefactor T X 1/2)*n:=by funext n;unfold prefactor;ring
    rw [J]
    simpa using (hasDerivAt_id (1:ℝ)).const_mul (prefactor T X 1/2)
  have B:=A.mul ((dH.pow 2).const_sub (1/2))
  have B':HasDerivAt (ren T X) _ 1:=B
  rw [entropy,B'.deriv,ren];simp only [Pi.pow_apply,one];unfold prefactor;ring
#print axioms tangent
#print axioms actual_density
#print axioms finite
#print axioms ren_action
#print axioms entropy_exact
end AdS5CFT4.Localization.SurfaceReplicaProbe
