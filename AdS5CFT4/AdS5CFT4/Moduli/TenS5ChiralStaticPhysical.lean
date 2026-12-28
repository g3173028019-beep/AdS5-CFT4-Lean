import AdS5CFT4.Moduli.TenS5ChiralStaticResidual
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
def eval3(F:Three)(x y v:Vec):ℝ:=∑i:Axis,∑j:Axis,∑k:Axis,F i j k*x i*y j*v k
lemma actual_wedge_eval(w0:Vec)(F:Two)(x y v:Vec):eval3 (wedge w0 F) x y v=wedgeTest w0 F x y v:=by
 have E(i j k:Axis):wedge w0 F i j k*x i*y j*v k=w0 i*F j k*x i*y j*v k-w0 j*F i k*x i*y j*v k+w0 k*F i j*x i*y j*v k:=by unfold wedge;ring
 unfold eval3 wedgeTest;simp_rw [E,sum_add_distrib,sum_sub_distrib]
 have A:(∑i:Axis,∑j:Axis,∑k:Axis,w0 i*F j k*x i*y j*v k)=(∑i:Axis,w0 i*x i)*(∑j:Axis,∑k:Axis,F j k*y j*v k):=by
   rw [sum_mul];apply sum_congr rfl;intro i _;simp_rw [mul_sum];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring
 have B:(∑i:Axis,∑j:Axis,∑k:Axis,w0 j*F i k*x i*y j*v k)=(∑j:Axis,w0 j*y j)*(∑i:Axis,∑k:Axis,F i k*x i*v k):=by
   calc _=∑j:Axis,∑i:Axis,∑k:Axis,w0 j*F i k*x i*y j*v k:=sum_comm
        _=_:=by rw [sum_mul];apply sum_congr rfl;intro j _;simp_rw [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro k _;ring
 have C:(∑i:Axis,∑j:Axis,∑k:Axis,w0 k*F i j*x i*y j*v k)=(∑k:Axis,w0 k*v k)*(∑i:Axis,∑j:Axis,F i j*x i*y j):=by
   calc _=∑i:Axis,∑k:Axis,∑j:Axis,w0 k*F i j*x i*y j*v k:=by apply sum_congr rfl;intro i _;exact sum_comm
        _=∑k:Axis,∑i:Axis,∑j:Axis,w0 k*F i j*x i*y j*v k:=sum_comm
        _=_:=by rw [sum_mul];apply sum_congr rfl;intro k _;simp_rw [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 rw [A,B,C]
/-- Complete stationary tangent projection for any actual triple form
with eigenweight s,s2 and complementary sum o; tangent ext forms are
actual multilinear evaluation. Standard Hodge physical inputs from
ChiralStaticHodge, no other mode/geometry claim. -/
theorem actual_stationary_test(t:Vec)(F:Three)(s o s2 m c:ℝ)(u x y v:Vec)(hp:Δ t u≠0)
 (sw:∀i j k,F j i k= -F i j k)(cyc:∀i j k,F k i j=F i j k)
 (h1:∀i j k,weight t i j k*F i j k=s*F i j k)(h2:∀i j k,weight (sqT t) i j k*F i j k=s2*F i j k)(hs:tr t=s+o)
 (stat:∀i,W t i=c)(hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hz:∑i:Axis,z t u i*v i=0):
 eval3 (residual t F o m u) x y v=(m+s^2-2*s2)*eval3 F x y v:=by
 have E(i j k:Axis):residual t F o m u i j k=(m+s^2-2*s2)*F i j k+(2/Δ t u)*wedge (fun a=>W t a*z t u a) (rad t F u) i j k:=by
   rw [actual_residual t F s o s2 m u i j k hp (sw i j k) (cyc i j k) (h1 i j k) (h2 i j k) hs];ring
 unfold eval3
 simp_rw [E,add_mul,sum_add_distrib]
 have A(i j k:Axis):((m+s^2-2*s2)*F i j k)*x i*y j*v k=(m+s^2-2*s2)*(F i j k*x i*y j*v k):=by ring
 have B(i j k:Axis):((2/Δ t u)*wedge (fun a=>W t a*z t u a) (rad t F u) i j k)*x i*y j*v k=(2/Δ t u)*(wedge (fun a=>W t a*z t u a) (rad t F u) i j k*x i*y j*v k):=by ring
 simp_rw [A,B,←mul_sum]
 change (m+s^2-2*s2)*eval3 F x y v+(2/Δ t u)*eval3 (wedge (fun a=>W t a*z t u a) (rad t F u)) x y v=_
 rw [actual_wedge_eval,actual_stationary_wedge t c stat u (rad t F u) x y v hx hy hz,mul_zero,add_zero];rfl
def tripleA(e:Equiv.Perm Axis):Three:=eps (e 0) (e 1) (e 2)
def tripleB(e:Equiv.Perm Axis)(σ:ℝ):Three:=fun i j k=>σ*eps (e 3) (e 4) (e 5) i j k
/-- Actual complementary chiral basis trial, all 20 real triple labels
covered by permutations and orientation sign on Hodge partner. At
stationary SL6 background, same mass for the two real components. -/
theorem actual_all_triple_stationary(t:Vec)(e:Equiv.Perm Axis)(σ c m:ℝ)(u x y v:Vec)(hp:Δ t u≠0)
 (stat:∀i,W t i=c)(hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hz:∑i:Axis,z t u i*v i=0):
 eval3 (residual t (tripleA e) (sJ t e) m u) x y v=(m-mass t e)*eval3 (tripleA e) x y v∧
 eval3 (residual t (tripleB e σ) (sI t e) m u) x y v=(m-mass t e)*eval3 (tripleB e σ) x y v:=by
 constructor
 · rw [actual_stationary_test t (tripleA e) (sI t e) (sJ t e) (sI (sqT t) e) m c u x y v hp
      (fun i j k=>actual_eps_swap _ _ _ i j k) (fun i j k=>actual_eps_cycle _ _ _ i j k)
      (fun i j k=>actual_eps_weight t _ _ _ i j k) (fun i j k=>actual_eps_weight (sqT t) _ _ _ i j k)
      (actual_trace_split t e) stat hx hy hz];unfold mass;ring
 · have SW(i j k:Axis):tripleB e σ j i k= -tripleB e σ i j k:=by unfold tripleB;rw [actual_eps_swap];ring
   have CY(i j k:Axis):tripleB e σ k i j=tripleB e σ i j k:=by unfold tripleB;rw [actual_eps_cycle]
   have WJ(t0:Vec)(i j k:Axis):weight t0 i j k*tripleB e σ i j k=sJ t0 e*tripleB e σ i j k:=by unfold tripleB sJ;linear_combination σ*actual_eps_weight t0 (e 3) (e 4) (e 5) i j k
   have HS:tr t=sJ t e+sI t e:=by rw [actual_trace_split t e];ring
   rw [actual_stationary_test t (tripleB e σ) (sJ t e) (sI t e) (sJ (sqT t) e) m c u x y v hp SW CY (WJ t) (WJ (sqT t)) HS stat hx hy hz,actual_complement_mass t e c stat]
   ring
#print axioms actual_wedge_eval
#print axioms actual_stationary_test
#print axioms actual_all_triple_stationary
end AdS5CFT4.Moduli.ChiralStaticAmbient
