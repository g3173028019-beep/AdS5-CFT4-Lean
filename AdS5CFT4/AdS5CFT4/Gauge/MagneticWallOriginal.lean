import AdS5CFT4.Gauge.MagneticWallMetric
/-! # Original gauge-potential and covariant field equations on the constructed geometry
A_y=Bx. Densitized Maxwell flux may run transversely but has no radial row;
all Maxwell divergences vanish even with varying W. F∧F vanishes, so the
minimal-supergravity Chern-Simons term produces no source. At the same
time check the signed metric and its connection jets on this radial curve. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real
open scoped BigOperators
def sky (B x:ℝ) (a:Dir):=if a=some 3 then B*x else 0
def fx (a:Dir) (F:ℝ→ℝ) (x:ℝ):=if a=some 2 then deriv F x else 0
theorem curl (B x:ℝ) (a b:Dir):fx a (fun x=>sky B x b) x-fx b (fun x=>sky B x a) x=xy B a b:=by
  have der:deriv (fun x:ℝ=>B*x) x=B:=by simpa using ((hasDerivAt_id' x).const_mul B).deriv
  by_cases ax:a=some 2 <;>by_cases ay:a=some 3 <;>by_cases bx:b=some 2 <;>by_cases by':b=some 3 <;>simp_all [fx,xy,sky,der]
def raisedF (B t:ℝ) (i j:Dir):=xy B i j/(diag (Z (P t) (W B t)) i*diag (Z (P t) (W B t)) j)
def density (B t:ℝ):=P t*W B t
def divF (B t:ℝ) (a:Dir):=∑k:Dir,if k=none then deriv (fun r=>density B r*raisedF B r k a) t else 0
theorem maxwell (B t:ℝ) (a:Dir):divF B t a=0:=by simp [divF,Fintype.sum_option,raisedF,xy,diag]
theorem cs (B:ℝ) (a b c d:Dir):xy B a b*xy B c d-xy B a c*xy B b d+xy B a d*xy B b c=0:=by
  unfold xy;split_ifs <;>simp_all <;>ring
theorem determinant_density {B:ℝ} (b:B≠0) (t:ℝ):
    (∏k:Dir,diag (Z (P t) (W B t)) k)= -(density B t)^2 ∧ 0<density B t:=by
  constructor
  · simp [Fintype.prod_option,Fin.prod_univ_four,diag,Z,density];ring
  · exact mul_pos (exp_pos _) (W_pos b t)
def zz (B t:ℝ):=Z (P t) (W B t)
def uu (t:ℝ):=slope (A0 t) (V0 t)
def vv (t:ℝ):=slope (deriv A0 t) (deriv V0 t)
theorem zjet {B:ℝ} (b:B≠0) (t:ℝ) (i:Ax):HasDerivAt (fun r=>zz B r i) (2*zz B t i*uu t i) t:=by
  fin_cases i <;>simp [zz,Z,uu,slope]
  · convert (P_jet t).neg using 1 <;>ring
  · exact P_jet t
  · exact W_jet b t
  · exact W_jet b t
theorem ujet (t:ℝ) (i:Ax):HasDerivAt (fun r=>uu r i) (vv t i) t:=by
  fin_cases i <;>simp [uu,vv,slope]
  all_goals first | exact (A0_jet t).differentiableAt | exact (everywhere t).2.differentiableAt
theorem metric_derivative {B:ℝ} (b:B≠0) (t:ℝ) (i j:Dir):
    HasDerivAt (fun r=>grid (zz B r) i j) (dgrid (zz B t) (uu t) none i j) t:=by
  cases i <;>cases j <;>simp [grid,dgrid,diag,hasDerivAt_const]
  split_ifs <;>subst_vars <;>first | apply zjet b | apply hasDerivAt_const
theorem connection_derivative {B:ℝ} (b:B≠0) (t:ℝ) (k i j:Dir):
    HasDerivAt (fun r=>raised (zz B r) (uu r) k i j) (ch1 (zz B t) (uu t) (vv t) k i j) t:=by
  have nz (t:ℝ) (i:Ax):zz B t i≠0:=by fin_cases i <;>simp [zz,Z,(W_pos b t).ne',show P t≠0 from (exp_pos _).ne']
  simp_rw [connection _ _ (nz _)]
  exact actual_connection_jet (vv t) (zjet b t) (ujet t) _ _ _
#print axioms curl
#print axioms maxwell
#print axioms cs
#print axioms connection_derivative
end AdS5CFT4.Gauge.MagneticWall.Flow
