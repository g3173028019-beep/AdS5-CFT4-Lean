import AdS5CFT4.Moduli.D3Throat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! General diagonal Coulomb branch of the classical S5 uplift. Six
independent nonnegative squared confocal semiaxes a_i, with spherical
direction cosines and a common positive chart radius. The real
Cartesian D3 transverse variable is never replaced by six independent
unconstrained angular directions. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology
abbrev R6:=Fin 6→ℝ
def axis (a:R6)(r:ℝ)(i:Fin 6):ℝ:=r^2+a i
def q (a:R6)(r:ℝ):ℝ:=exp ((∑i:Fin 6,log (axis a r i))/6)
def eig (a:R6)(r:ℝ)(i:Fin 6):ℝ:=q a r/axis a r i
def delta (a:R6)(r:ℝ)(u:R6):ℝ:=∑i:Fin 6,eig a r i*u i^2
def shape (a:R6)(r:ℝ)(u:R6):ℝ:=∑i:Fin 6,u i^2/axis a r i
def rawH (L:ℝ)(a:R6)(r:ℝ)(u:R6):ℝ:=
  L^4/(sqrt (∏i:Fin 6,axis a r i)*shape a r u)
def Unit (u:R6):Prop:=∑i:Fin 6,u i^2=1
def Tangent (u v:R6):Prop:=∑i:Fin 6,u i*v i=0
theorem axis_pos {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(i:Fin 6):0<axis a r i:=by
  unfold axis;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos rp) (an i)
theorem q_pos (a:R6)(r:ℝ):0<q a r:=exp_pos _
theorem eig_pos {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(i:Fin 6):0<eig a r i:=
  div_pos (q_pos a r) (axis_pos an rp i)
theorem unit_nonzero {u:R6}(h:Unit u):∃i,u i≠0:=by
  by_contra! g
  simp [Unit,g] at h
theorem shape_pos {a u:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(un:Unit u):0<shape a r u:=by
  rcases unit_nonzero un with ⟨i,hi⟩
  have p (j:Fin 6):0≤u j^2/axis a r j:=div_nonneg (sq_nonneg _) (axis_pos an rp j).le
  unfold shape
  exact (div_pos (sq_pos_of_ne_zero hi) (axis_pos an rp i)).trans_le
    (single_le_sum (fun j _=>p j) (mem_univ i))
theorem delta_shape (a u:R6)(r:ℝ):delta a r u=q a r*shape a r u:=by
  unfold delta shape eig;rw [mul_sum];apply sum_congr rfl;intro i _;ring
theorem delta_pos {a u:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(un:Unit u):0<delta a r u:=by
  rw [delta_shape];exact mul_pos (q_pos _ _) (shape_pos an rp un)
theorem q_power {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    q a r^6=∏i:Fin 6,axis a r i:=by
  unfold q
  rw [←exp_nat_mul];norm_num
  rw [show 6*((∑i:Fin 6,log (axis a r i))/6)=(∑i:Fin 6,log (axis a r i)) by ring,exp_sum]
  apply prod_congr rfl;intro i _;exact exp_log (axis_pos an rp i)
theorem prod_eig {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    (∏i:Fin 6,eig a r i)=1:=by
  simp only [eig,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,q_power an rp]
  apply div_self
  exact (prod_pos (fun i _=>axis_pos an rp i)).ne'
theorem rawH_sqrt {L r:ℝ}{a u:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(un:Unit u):
    sqrt (rawH L a r u)=L^2/(q a r*sqrt (delta a r u)):=by
  have qp:=q_pos a r
  have dp:=delta_pos an rp un
  have sp:=shape_pos an rp un
  have root:sqrt (∏i:Fin 6,axis a r i)=q a r^3:=by
    rw [←q_power an rp,show q a r^6=(q a r^3)^2 by ring,sqrt_sq (by positivity)]
  unfold rawH;rw [root]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,mul_pow,sq_sqrt dp.le,delta_shape]
  field_simp [qp.ne',sp.ne'] <;>ring

def coord (a:R6)(r:ℝ)(u:R6)(i:Fin 6):ℝ:=sqrt (axis a r i)*u i
def velocity (a:R6)(r dr:ℝ)(u v:R6)(i:Fin 6):ℝ:=
    (r/sqrt (axis a r i))*dr*u i+sqrt (axis a r i)*v i
theorem actual_coordinate_jet {a:R6}(an:∀i,0≤a i)
    {r:ℝ→ℝ}{u:ℝ→R6}{t dr:ℝ}{v:R6}(rp:0<r t)
    (hr:HasDerivAt r dr t)(hu:∀i,HasDerivAt (fun s=>u s i) (v i) t)(i:Fin 6):
    HasDerivAt (fun s=>coord a (r s) (u s) i) (velocity a (r t) dr (u t) v i) t:=by
  unfold coord velocity axis
  apply ((((hr.pow 2).add_const (a i)).sqrt (axis_pos an rp i).ne').mul (hu i)).congr_deriv
  simp only [Pi.pow_apply];ring
theorem actual_sphere_tangent {u:ℝ→R6}{t:ℝ}{v:R6}(un:∀s,Unit (u s))
    (hu:∀i,HasDerivAt (fun s=>u s i) (v i) t):
    Tangent (u t) v:=by
  have hh:HasDerivAt (fun s=>∑i:Fin 6,u s i^2) (∑i:Fin 6,2*u t i*v i) t:=
    by simpa only [Pi.pow_apply, Nat.cast_ofNat, show 2-1=1 by decide, pow_one] using (HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=> (hu i).pow 2))
  have eq:(fun s=>∑i:Fin 6,u s i^2)=fun _ : ℝ=>1:=funext un
  rw [eq] at hh
  have e:=hh.unique (hasDerivAt_const t (1:ℝ))
  unfold Tangent
  rw [show (∑i:Fin 6,2*u t i*v i)=2*(∑i:Fin 6,u t i*v i) by rw [mul_sum];apply sum_congr rfl;intro i _;ring] at e
  linarith
theorem actual_euclidean_pair {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)
    (dr dR:ℝ)(u v w:R6)(tv:Tangent u v)(tw:Tangent u w):
    (∑i:Fin 6,velocity a r dr u v i*velocity a r dR u w i)=
      r^2*dr*dR*shape a r u+∑i:Fin 6,axis a r i*v i*w i:=by
  have e (i:Fin 6):velocity a r dr u v i*velocity a r dR u w i=
      r^2*dr*dR*(u i^2/axis a r i)+axis a r i*v i*w i+
      r*dr*(u i*w i)+r*dR*(u i*v i):=by
    have p:=axis_pos an rp i
    have hh:0<sqrt (axis a r i):=sqrt_pos.2 p
    unfold velocity
    calc
      _=r^2*dr*dR*(u i^2/(sqrt (axis a r i))^2)+(sqrt (axis a r i))^2*v i*w i+
          r*dr*(u i*w i)+r*dR*(u i*v i):=by field_simp [hh.ne'];ring
      _=_:=by rw [sq_sqrt p.le]
  simp_rw [e,sum_add_distrib,←mul_sum]
  change (∑i:Fin 6,u i*v i)=0 at tv
  change (∑i:Fin 6,u i*w i)=0 at tw
  rw [tv,tw];simp [shape]
#print axioms q_power
#print axioms prod_eig
#print axioms rawH_sqrt
#print axioms actual_coordinate_jet
#print axioms actual_sphere_tangent
#print axioms actual_euclidean_pair
end AdS5CFT4.Moduli.Ellipsoid
