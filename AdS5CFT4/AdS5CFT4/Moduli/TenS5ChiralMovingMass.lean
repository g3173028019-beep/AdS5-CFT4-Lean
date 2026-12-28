import AdS5CFT4.Moduli.TenS5ChiralMovingRR
import AdS5CFT4.Moduli.TenS5ChiralMovingEuler
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset ChiralTTGeometry
open ChiralMoving (normZ wedgeAt den30 den3 Bpath source41 actual_original_external)
open ScalarBianchiEuler (reducedRow)
open scoped BigOperators
def movingMass(t s:Vec)(e:Equiv.Perm Axis):ℝ:=dynMass t e+(sI s e)^2
def movingResidual(t s peff:Vec)(F:Three)(o m:ℝ)(u:Vec)(i j k:Axis):ℝ:=dynResidual t peff F o m u i j k-(weight s i j k)^2*F i j k
lemma actual_norm_read(t u:Vec):normZ (z t u)=Δ t u:=by simp [normZ,Δ,moment]
lemma actual_wedgeAt_read(t s u:Vec)(F:Three)(i j k:Axis):wedgeAt (z t u) s F i j k=wedge (applyStrain s (z t u)) (rad t F u) i j k/Δ t u:=by unfold wedgeAt;rw [actual_norm_read];rfl
/-- True normalized original d*G−iF5∧G (5,3): actual moving external
derivative minus actual F41 source, plus angular magnetic/electric
static terms (StaticResidual). χ=1 at event, arbitrary χ′ and χ″.
z=T u=d y (actual moving coframe relation, verified in Coframe).
No other nonlinear matter modes are assumed present. -/
theorem actual_original_moving_row(d s p y t u:Vec)(dn:∀i,d i≠0)(F:Three)(o b m h:ℝ)(i j k:Axis)(hp:Δ t u≠0)(hz:z t u=(fun a=>d a*y a))(J:ℝ→ℝ)(Jn:J 0≠0)(hJ:HasDerivAt J (h*J 0) 0):
 (den30 d i j k/J 0)*deriv (fun x=>J x*Bpath (fun a=>d a*y a) s p F 1 b m x i j k/den3 d s p x i j k) 0-source41 d s p y F 1 b m i j k+residual t F o 0 u i j k=movingResidual t s (p+h•s) F o (m+h*b) u i j k:=by
 have H:normZ (fun a=>d a*y a)≠0:=by rw [←hz,actual_norm_read];exact hp
 rw [actual_original_external d s p y dn F 1 b m h i j k H J Jn hJ,←hz,actual_wedgeAt_read]
 unfold movingResidual dynResidual residual;ring
lemma actual_weight_square(w f q:ℝ)(H:w*f=q*f):w^2*f=q^2*f:=by linear_combination (w+q)*H
lemma actual_moving_trialA(t s peff:Vec)(e:Equiv.Perm Axis)(m:ℝ)(u:Vec):
 movingResidual t s peff (tripleA e) (sJ t e) m u=dynResidual t peff (tripleA e) (sJ t e) (m-(sI s e)^2) u:=by
 funext i j k
 have H:weight s i j k*tripleA e i j k=sI s e*tripleA e i j k:=actual_eps_weight s _ _ _ i j k
 unfold movingResidual;rw [actual_weight_square _ _ _ H];unfold dynResidual residual;ring
lemma actual_moving_trialB(t s peff:Vec)(e:Equiv.Perm Axis)(σ m:ℝ)(u:Vec)(hs:∑i:Axis,s i=0):
 movingResidual t s peff (tripleB e σ) (sI t e) m u=dynResidual t peff (tripleB e σ) (sI t e) (m-(sI s e)^2) u:=by
 have C:sJ s e= -sI s e:=by have H:=actual_trace_split s e;unfold tr at H;rw [hs] at H;linarith
 funext i j k
 have H:weight s i j k*tripleB e σ i j k=sJ s e*tripleB e σ i j k:=by unfold tripleB sJ;linear_combination σ*actual_eps_weight s (e 3) (e 4) (e 5) i j k
 have Q:=actual_weight_square _ _ _ H;rw [C,neg_sq] at Q
 unfold movingResidual;rw [Q];unfold dynResidual residual;ring
/-- The original physical two-form branch (each complementary
three-form polarization) is linear and stays within the same retained
selected mode on arbitrary commuting diagonal T(x), with true
strain-squared kinetic correction and on-shell neutral scalar row.
m=□5χ at χ=1; no global spectrum or full nonlinear χ claim. -/
theorem actual_all_triple_moving(t s p:Vec)(e:Equiv.Perm Axis)(σ h m:ℝ)(u x y v:Vec)(hp:Δ t u≠0)
 (tp:∀i,0<t i)(hs:∑i:Axis,s i=0)(hp0:∑i:Axis,p i=0)
 (row:∃a:ℝ,reducedRow 1 (Matrix.diagonal t:D6) (movingP t s) (movingDP t s (p+h•s)) (fun _ _=>0)=a•1)
 (hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hv:∑i:Axis,z t u i*v i=0):
 eval3 (movingResidual t s (p+h•s) (tripleA e) (sJ t e) m u) x y v=(m-movingMass t s e)*eval3 (tripleA e) x y v∧
 eval3 (movingResidual t s (p+h•s) (tripleB e σ) (sI t e) m u) x y v=(m-movingMass t s e)*eval3 (tripleB e σ) x y v:=by
 rw [actual_moving_row t s (p+h•s) tp] at row
 obtain ⟨A,B⟩:=actual_all_triple_dynamic t (p+h•s) e σ (m-(sI s e)^2) u x y v hp tp (actual_eff_trace s p h hs hp0) row hx hy hv
 rw [actual_moving_trialA,actual_moving_trialB t s (p+h•s) e σ m u hs,A,B]
 unfold movingMass;constructor <;>ring
/-- Explicit nonzero tangent test of each actual triple; no fake mode
from identically vanishing pullback. -/
lemma actual_eval_axes(F:Three)(a b c:Axis):eval3 F (axis a) (axis b) (axis c)=F a b c:=by unfold eval3 axis delta;simp [mul_ite,ite_mul,eq_comm]
lemma actual_trial_nonzero(e:Equiv.Perm Axis):eval3 (tripleA e) (axis (e 0)) (axis (e 1)) (axis (e 2))=1:=by
 rw [actual_eval_axes];unfold tripleA eps
 have a:e 0≠e 1:=fun h=>(by decide:(0:Axis)≠1) (e.injective h)
 have b:e 0≠e 2:=fun h=>(by decide:(0:Axis)≠2) (e.injective h)
 have c:e 1≠e 2:=fun h=>(by decide:(1:Axis)≠2) (e.injective h)
 simp [delta,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
#print axioms actual_original_moving_row
#print axioms actual_all_triple_moving
#print axioms actual_trial_nonzero
end AdS5CFT4.Moduli.ChiralStaticAmbient
