import AdS5CFT4.Moduli.TenS5ChiralStaticPhysical
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset ChiralTTGeometry
open scoped BigOperators
def applyStrain(s x:Vec):Vec:=fun i=>s i*x i
def nRad(n:Vec)(F:Three):Two:=fun j k=>∑i:Axis,n i*F i j k
lemma actual_rho_eval(s:Vec)(F:Three)(x y v:Vec):
 eval3 (fun i j k=>weight s i j k*F i j k) x y v=eval3 F (applyStrain s x) y v+eval3 F x (applyStrain s y) v+eval3 F x y (applyStrain s v):=by
 have E(i j k:Axis):weight s i j k*F i j k*x i*y j*v k=F i j k*(s i*x i)*y j*v k+F i j k*x i*(s j*y j)*v k+F i j k*x i*y j*(s k*v k):=by unfold weight;ring
 unfold eval3 applyStrain;simp_rw [E,sum_add_distrib]
lemma actual_slot_add(F:Three)(x y v n:Vec)(l:ℝ):
 eval3 F (x+l•n) y v=eval3 F x y v+l*eval3 F n y v ∧
 eval3 F x (y+l•n) v=eval3 F x y v+l*eval3 F x n v ∧
 eval3 F x y (v+l•n)=eval3 F x y v+l*eval3 F x y n:=by
 have E1(i j k:Axis):F i j k*(x i+l*n i)*y j*v k=F i j k*x i*y j*v k+l*(F i j k*n i*y j*v k):=by ring
 have E2(i j k:Axis):F i j k*x i*(y j+l*n j)*v k=F i j k*x i*y j*v k+l*(F i j k*x i*n j*v k):=by ring
 have E3(i j k:Axis):F i j k*x i*y j*(v k+l*n k)=F i j k*x i*y j*v k+l*(F i j k*x i*y j*n k):=by ring
 constructor
 · unfold eval3;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];simp_rw [E1,sum_add_distrib,←mul_sum]
 · constructor
   · unfold eval3;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];simp_rw [E2,sum_add_distrib,←mul_sum]
   · unfold eval3;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];simp_rw [E3,sum_add_distrib,←mul_sum]
lemma actual_n_eval(F:Three)(n y v:Vec):eval3 F n y v=∑j:Axis,∑k:Axis,nRad n F j k*y j*v k:=by
 unfold eval3
 calc
  _=∑j:Axis,∑i:Axis,∑k:Axis,F i j k*n i*y j*v k:=sum_comm
  _=∑j:Axis,∑k:Axis,∑i:Axis,F i j k*n i*y j*v k:=by apply sum_congr rfl;intro j _;exact sum_comm
  _=_:=by
   apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _
   unfold nRad;rw [sum_mul,sum_mul];apply sum_congr rfl;intro i _;ring
/-- For oriented ambient alternating F, SW/CY are the actual
multilinear pullback alternating identities. x',y',v' are projected
S_t actions; orthogonal projection Sx−(Sn·x)n supplies hx etc.
The two wedges in acceleration come independently from projection
and actual star-accel. -/
theorem actual_projection_rho(s:Vec)(F:Three)(n x y v x' y' v':Vec)(lx ly lv:ℝ)
 (hx:applyStrain s x=x'+lx•n)(hy:applyStrain s y=y'+ly•n)(hv:applyStrain s v=v'+lv•n)
 (hlx:lx=∑i:Axis,(applyStrain s n) i*x i)(hly:ly=∑i:Axis,(applyStrain s n) i*y i)(hlv:lv=∑i:Axis,(applyStrain s n) i*v i)
 (SW:eval3 F x n v= -eval3 F n x v)(CY:eval3 F x y n=eval3 F n x y):
 eval3 F x' y v+eval3 F x y' v+eval3 F x y v'-wedgeTest (applyStrain s n) (nRad n F) x y v=
 eval3 (fun i j k=>weight s i j k*F i j k) x y v-2*wedgeTest (applyStrain s n) (nRad n F) x y v:=by
 rw [actual_rho_eval,hx,hy,hv,(actual_slot_add F x' y v n lx).1,(actual_slot_add F x y' v n ly).2.1,(actual_slot_add F x y v' n lv).2.2,SW,CY,hlx,hly,hlv]
 simp_rw [actual_n_eval F n];unfold wedgeTest;ring
/-- Unit radial n=z/a and a²=Δ, actual normal wedge scale. -/
def normalAt(a:ℝ)(t u:Vec):Vec:=fun i=>z t u i/a
lemma actual_nRad_scale(a:ℝ)(t u:Vec)(F:Three)(i j:Axis):nRad (normalAt a t u) F i j=rad t F u i j/a:=by
 unfold nRad normalAt rad;rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro c _;ring
lemma actual_wedge_scale(a:ℝ)(ha:a≠0)(t s u:Vec)(F:Three)(i j k:Axis)(hΔ:a^2=Δ t u):
 wedge (applyStrain s (normalAt a t u)) (nRad (normalAt a t u) F) i j k=wedge (applyStrain s (z t u)) (rad t F u) i j k/Δ t u:=by
 unfold wedge;simp_rw [actual_nRad_scale];unfold applyStrain normalAt;rw [←hΔ];field_simp [ha] <;>ring
#print axioms actual_rho_eval
#print axioms actual_slot_add
#print axioms actual_n_eval
#print axioms actual_projection_rho
#print axioms actual_wedge_scale
end AdS5CFT4.Moduli.ChiralStaticAmbient
