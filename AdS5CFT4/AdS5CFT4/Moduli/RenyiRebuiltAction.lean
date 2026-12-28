import AdS5CFT4.Localization.ReplicaEinstein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Post-CP3 reconstruction of the ordinary ball replica's actual
EH+GH+counterterm regulated action. Radius L=1, common prefactor
β Vol(H³)/(16πG) suppressed. Both stationary fillings separately use
the smooth bolt period, not a mismatched boundary-temperature quotient. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Matrix MeasureTheory Filter Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (eDiag)
open AdS5CFT4.Localization.ReplicaBlackHole
open AdS5CFT4.Localization.ReplicaHyperbolicFrame AdS5CFT4.Localization.ReplicaEinstein
open scoped Topology Interval
def invScalar(m u:ℝ):ℝ:=sum5 (fun a=>ric (f m) u a a/(eDiag (f m) u a))
theorem scalar {m u:ℝ}(up:0<u)(fp:0<f m u):invScalar m u= -20:=by
  have a(i:Ix):ric (f m) u i i/eDiag (f m) u i= -4:=by
    rw [einstein up fp,AdS5CFT4.Localization.ReplicaHyperbolicFrame.metric,if_pos rfl]
    cases i <;>simp [eDiag,fp.ne',up.ne'] <;>field_simp [fp.ne',up.ne'] <;>ring
  unfold invScalar;rw [show (fun i:Ix=>ric (f m) u i i/eDiag (f m) u i)=fun _=> -4 from funext a]
  norm_num [sum5,Fin.sum_univ_three]

def gram5(m u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal ![f m u,(f m u)⁻¹,u^2,u^2,u^2]
def edge(m u:ℝ):Fin 4→ℝ:=![f m u,u^2,u^2,u^2]
def gram4(m u:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (edge m u)
theorem volumes {m u:ℝ}(up:0<u)(fp:0<f m u):
    sqrt (gram5 m u).det=u^3 ∧ sqrt (gram4 m u).det=sqrt (f m u)*u^3:=by
  have e:(gram5 m u).det=(u^3)^2:=by simp [gram5,det_diagonal,Fin.prod_univ_succ,fp.ne'];ring
  have b:(gram4 m u).det=f m u*(u^3)^2:=by simp [gram4,edge,det_diagonal,Fin.prod_univ_succ] <;> ring <;>simp
  rw [e,b,sqrt_mul fp.le,sqrt_sq (by positivity)]
  exact ⟨rfl,rfl⟩
def Ktrace(m u:ℝ):ℝ:=sqrt (f m u)/2*∑i:Fin 4,deriv (fun w=>edge m w i) u/edge m u i
theorem boundary_curvature {m u:ℝ}(up:0<u)(fp:0<f m u):
    sqrt (gram4 m u).det*Ktrace m u=u^3*fd m u/2+3*u^2*f m u:=by
  have du:deriv (fun v:ℝ=>v^2) u=2*u:=by simpa using (hasDerivAt_pow 2 u).deriv
  rw [(volumes up fp).2];simp [Ktrace,Fin.sum_univ_succ,edge,(f_der up m).deriv,du]
  field_simp [up.ne',fp.ne'];ring_nf;rw [sq_sqrt fp.le];ring
def cutoff (h R:ℝ):ℝ:=
  -(∫u in h..R,(invScalar (mass h) u+12)*sqrt (gram5 (mass h) u).det)-
  2*sqrt (gram4 (mass h) R).det*Ktrace (mass h) R+
  sqrt (gram4 (mass h) R).det*(6-3/R^2)
theorem actual_cutoff {q R:ℝ}(qp:0<q)(hr:H q<R):
    cutoff (H q) R= -6*R^4+6*R^2+4*mass (H q)-2*(H q)^4+
      (6*R^3-3*R)*sqrt (f (mass (H q)) R):=by
  have rp:0<R:=(hpos qp).trans hr
  have i:(∫u in H q..R,(invScalar (mass (H q)) u+12)*sqrt (gram5 (mass (H q)) u).det)=
      -2*(R^4-(H q)^4):=by
    calc
      _=∫u in H q..R,-8*u^3:=by
        apply intervalIntegral.integral_congr_Ioo_of_le hr.le;intro u hu
        change (invScalar (mass (H q)) u+12)*sqrt (gram5 (mass (H q)) u).det= -8*u^3
        rw [scalar ((hpos qp).trans hu.1) (exterior qp hu.1),(volumes ((hpos qp).trans hu.1) (exterior qp hu.1)).1];ring
      _=_:=by rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
  unfold cutoff;rw [i,show 2*sqrt (gram4 (mass (H q)) R).det*Ktrace (mass (H q)) R=
    2*(R^3*fd (mass (H q)) R/2+3*R^2*f (mass (H q)) R) by rw [mul_assoc,boundary_curvature rp (exterior qp hr)] ]
  rw [(volumes rp (exterior qp hr)).2]
  unfold fd f;field_simp [rp.ne'];ring
private theorem rootScale {m R:ℝ}(rp:0<R):
    sqrt (f m R)/R=sqrt (1-(R⁻¹)^2-m*(R⁻¹)^4):=by
  have e:f m R=R^2*(1-R⁻¹^2-m*R⁻¹^4):=by unfold f;field_simp [rp.ne'] <;>ring
  rw [e,sqrt_mul (sq_nonneg _),sqrt_sq rp.le];field_simp [rp.ne'] <;>ring

private theorem scaled_limit(m:ℝ):Tendsto (fun R=>sqrt (f m R)/R) atTop (𝓝 1):=by
  let p:=fun t:ℝ=>sqrt (1-t^2-m*t^4)
  have c:ContinuousAt p 0:=by unfold p;fun_prop
  have h:=c.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0))
  simp [p] at h
  apply h.congr';filter_upwards [eventually_gt_atTop 0] with R rp;exact (rootScale rp).symm
theorem action_limit {q:ℝ}(qp:0<q):
    Tendsto (fun R=>(cutoff (H q) R-cutoff 1 R)/2) atTop (𝓝 (1-((H q)^4+(H q)^2)/2)):=by
  let m:=mass (H q)
  have top:=scaled_limit m;have zero:=scaled_limit 0
  have i:Tendsto (fun R:ℝ=>6-3*(R⁻¹)^2) atTop (𝓝 6):=by
    have :=((tendsto_inv_atTop_zero : Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0)).pow 2).const_mul 3
    simpa using tendsto_const_nhds.sub this
  have frac:=i.div (top.add zero) (by norm_num : (1:ℝ)+1≠0)
  have j:=((frac.const_mul m).const_sub (4*m-2*(H q)^4+2)).div_const 2
  have eq:(4*m-2*(H q)^4+2-m*(6/(1+1)))/2=1-((H q)^4+(H q)^2)/2:=by unfold m mass;ring
  change Tendsto _ _ (𝓝 ((4*m-2*(H q)^4+2-m*(6/(1+1)))/2)) at j
  rw [eq] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop (H q),eventually_gt_atTop (1:ℝ)] with R hr r1
  have zf:0<f 0 R:=by simpa [one,mass] using exterior (by norm_num:0<(1:ℝ)) (show H 1<R by simpa [one] using r1)
  have mf:0<f m R:=exterior qp hr
  have rel:(sqrt (f m R)-sqrt (f 0 R))*(sqrt (f m R)+sqrt (f 0 R))= -m/R^2:=by
    rw [show ∀a b:ℝ,(a-b)*(a+b)=a^2-b^2 by intro a b;ring,sq_sqrt mf.le,sq_sqrt zf.le];unfold f;ring
  have nz:(sqrt (f m R)+sqrt (f 0 R))≠0:=by positivity
  have r:R≠0:=by linarith
  have aux:= (eq_div_iff nz).mpr rel
  have z:cutoff 1 R= -6*R^4+6*R^2-2+(6*R^3-3*R)*sqrt (f 0 R):=by
    have A:=actual_cutoff (by norm_num:0<(1:ℝ)) (show H 1<R by simpa [one] using r1)
    simpa [one,mass] using A
  have J:(6*R^3-3*R)*(sqrt (f m R)-sqrt (f 0 R))=
      -m*((6-3*R⁻¹^2)/(sqrt (f m R)/R+sqrt (f 0 R)/R)):=by
    rw [aux]
    have d:(sqrt (f m R)/R+sqrt (f 0 R)/R)≠0:=by positivity
    field_simp [r,nz,d] <;>ring
  change (4*m-2*(H q)^4+2-m*((6-3*R⁻¹^2)/(sqrt (f m R)/R+sqrt (f 0 R)/R)))/2=(cutoff (H q) R-cutoff 1 R)/2
  have K:m*((6-3*R⁻¹^2)/(sqrt (f m R)/R+sqrt (f 0 R)/R))=-(6*R^3-3*R)*(sqrt (f m R)-sqrt (f 0 R)):=by linarith [J]
  rw [K,actual_cutoff qp hr,z]
  change _=( -6*R^4+6*R^2+4*m-2*(H q)^4+(6*R^3-3*R)*sqrt (f m R)-(-6*R^4+6*R^2-2+(6*R^3-3*R)*sqrt (f 0 R)))/2
  ring

#print axioms scalar
#print axioms actual_cutoff
#print axioms action_limit
end AdS5CFT4.Moduli.RenyiRebuilt
