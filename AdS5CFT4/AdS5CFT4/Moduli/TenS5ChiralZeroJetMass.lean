import AdS5CFT4.Moduli.TenS5ChiralZeroJetProjection
import AdS5CFT4.Moduli.TenS5ChiralZeroJetEuler
import AdS5CFT4.Moduli.TenS5ChiralZeroJetPhysicalRead
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset ChiralTTGeometry
open scoped BigOperators
def drift(t:Vec):ℝ:=(∑i:Axis,W t i)/6
def dynMass(t:Vec)(e:Equiv.Perm Axis):ℝ:=sI t e*sJ t e+(∑i:Axis,W t i)/2
/-- Actual dynamic (5,3) residual at DT=0. ChiralZeroJetRead uses
original BHS C2 second derivative; ChiralZeroJetHodge.actual_accel_hodge
and actual_projection_rho give ambient strain weight and TWO tangent
wedges. actual_wedge_scale gives Δ⁻¹. The original external Hodge
coefficient is stationary to first order (DT=0), and original F5
mixed DT terms vanish there. This is the explicit remaining local
linearized G3 row; exterior derivative/Hodge frame inputs are as above. -/
def dynResidual(t p:Vec)(F:Three)(o m:ℝ)(u:Vec)(i j k:Axis):ℝ:=
 residual t F o m u i j k+weight p i j k*F i j k-2*wedge (applyStrain p (z t u)) (rad t F u) i j k/Δ t u
lemma actual_dynamic_component(t p:Vec)(F:Three)(s o s2 m:ℝ)(u:Vec)(i j k:Axis)(hp:Δ t u≠0)
 (sw:F j i k= -F i j k)(cyc:F k i j=F i j k)
 (h1:weight t i j k*F i j k=s*F i j k)(h2:weight (sqT t) i j k*F i j k=s2*F i j k)(ht:tr t=s+o)
 (strain:∀a,p a=W t a-drift t):
 dynResidual t p F o m u i j k=(m-s*o-(∑a:Axis,W t a)/2)*F i j k+(2*drift t/Δ t u)*wedge (z t u) (rad t F u) i j k:=by
 have H:weight p i j k=2*weight (sqT t) i j k-tr t*weight t i j k-3*drift t:=by
   unfold weight;rw [strain i,strain j,strain k];unfold W sqT;ring
 have Q:weight p i j k*F i j k=(2*s2-tr t*s-3*drift t)*F i j k:=by rw [H];linear_combination 2*h2-tr t*h1
 have C:wedge (fun a=>W t a*z t u a) (rad t F u) i j k-wedge (applyStrain p (z t u)) (rad t F u) i j k=drift t*wedge (z t u) (rad t F u) i j k:=by
   unfold applyStrain wedge;dsimp only;rw [strain i,strain j,strain k];ring
 unfold dynResidual;rw [actual_residual t F s o s2 m u i j k hp sw cyc h1 h2 ht,Q]
 calc _=(m+s^2-2*s2+2*s2-tr t*s-3*drift t)*F i j k+2*(wedge (fun a=>W t a*z t u a) (rad t F u) i j k-wedge (applyStrain p (z t u)) (rad t F u) i j k)/Δ t u:=by ring
      _=_:=by rw [C,ht];unfold drift;ring
/-- All physical tangent slots of actual row; the surviving wedge is
normal and vanishes. No scalar mass ansatz used. -/
theorem actual_dynamic_test(t p:Vec)(F:Three)(s o s2 m:ℝ)(u x y v:Vec)(hp:Δ t u≠0)
 (sw:∀i j k,F j i k= -F i j k)(cyc:∀i j k,F k i j=F i j k)
 (h1:∀i j k,weight t i j k*F i j k=s*F i j k)(h2:∀i j k,weight (sqT t) i j k*F i j k=s2*F i j k)(ht:tr t=s+o)
 (strain:∀a,p a=W t a-drift t)(hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hz:∑i:Axis,z t u i*v i=0):
 eval3 (dynResidual t p F o m u) x y v=(m-s*o-(∑a:Axis,W t a)/2)*eval3 F x y v:=by
 let M:=m-s*o-(∑a:Axis,W t a)/2
 let G:=2*drift t/Δ t u
 have E(i j k:Axis):dynResidual t p F o m u i j k=M*F i j k+G*wedge (z t u) (rad t F u) i j k:=actual_dynamic_component t p F s o s2 m u i j k hp (sw i j k) (cyc i j k) (h1 i j k) (h2 i j k) ht strain
 unfold eval3;simp_rw [E,add_mul,sum_add_distrib]
 have A(i j k:Axis):(M*F i j k)*x i*y j*v k=M*(F i j k*x i*y j*v k):=by ring
 have B(i j k:Axis):(G*wedge (z t u) (rad t F u) i j k)*x i*y j*v k=G*(wedge (z t u) (rad t F u) i j k*x i*y j*v k):=by ring
 simp_rw [A,B,←mul_sum]
 change M*eval3 F x y v+G*eval3 (wedge (z t u) (rad t F u)) x y v=M*eval3 F x y v
 rw [actual_wedge_eval];unfold wedgeTest;rw [hx,hy,hz];ring
/-- Complete complementary trial closure at arbitrary positive diagonal
T and selected on-shell scalar acceleration. Actual original F5
Bianchi (all chart/tangent rows) gives exact strain via earlier Euler. -/
theorem actual_all_triple_dynamic(t p:Vec)(e:Equiv.Perm Axis)(σ m:ℝ)(u x y v:Vec)(hp:Δ t u≠0)
 (tp:∀a,0<t a)(p0:∑a:Axis,p a=0)
 (row:∃c:ℝ,ScalarBianchiEuler.reducedRow 1 (Matrix.diagonal t:D6) (fun _=>0) (accDP t p) (fun _ _=>0)=c•1)
 (hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hz:∑i:Axis,z t u i*v i=0):
 eval3 (dynResidual t p (tripleA e) (sJ t e) m u) x y v=(m-dynMass t e)*eval3 (tripleA e) x y v∧
 eval3 (dynResidual t p (tripleB e σ) (sI t e) m u) x y v=(m-dynMass t e)*eval3 (tripleB e σ) x y v:=by
 have OS:∀a,p a=W t a-drift t:=actual_acc_onShell t p tp p0 row
 constructor
 · rw [actual_dynamic_test t p (tripleA e) (sI t e) (sJ t e) (sI (sqT t) e) m u x y v hp
      (fun i j k=>actual_eps_swap _ _ _ i j k) (fun i j k=>actual_eps_cycle _ _ _ i j k)
      (fun i j k=>actual_eps_weight t _ _ _ i j k) (fun i j k=>actual_eps_weight (sqT t) _ _ _ i j k)
      (actual_trace_split t e) OS hx hy hz];unfold dynMass;ring
 · have SW(i j k:Axis):tripleB e σ j i k= -tripleB e σ i j k:=by unfold tripleB;rw [actual_eps_swap];ring
   have CY(i j k:Axis):tripleB e σ k i j=tripleB e σ i j k:=by unfold tripleB;rw [actual_eps_cycle]
   have WJ(t0:Vec)(i j k:Axis):weight t0 i j k*tripleB e σ i j k=sJ t0 e*tripleB e σ i j k:=by unfold tripleB sJ;linear_combination σ*actual_eps_weight t0 (e 3) (e 4) (e 5) i j k
   have HS:tr t=sJ t e+sI t e:=by rw [actual_trace_split t e];ring
   rw [actual_dynamic_test t p (tripleB e σ) (sJ t e) (sI t e) (sJ (sqT t) e) m u x y v hp SW CY (WJ t) (WJ (sqT t)) HS OS hx hy hz];unfold dynMass;ring
#print axioms actual_dynamic_component
#print axioms actual_dynamic_test
#print axioms actual_all_triple_dynamic
end AdS5CFT4.Moduli.ChiralStaticAmbient
