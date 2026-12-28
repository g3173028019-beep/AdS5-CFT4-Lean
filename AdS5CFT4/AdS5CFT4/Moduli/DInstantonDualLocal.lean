import AdS5CFT4.Moduli.DInstantonDualAction
import AdS5CFT4.Localization.DInstantonBPS
/-! The actual existing localized ten-dimensional D-instanton profile is
now substituted in the independently derived real positive dual action.
The weighted RR current has the sign of the previously checked axion
continuation C0=θ+i(H⁻¹−g_s⁻¹). No newly postulated harmonic profile,
source normalization or BPST density is needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set Finset
open scoped BigOperators Topology
open AdS5CFT4.Localization.DInstantonCoordinates
open AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS
open AdS5CFT4.Localization.DInstantonFluxJet

def Hfield(a:X)(g c:ℝ):X→ℝ:=field a g c
def frameEquiv:I≃J:=(Fintype.equivFin I).trans (finCongr count)
def frameGrad(u:X→ℝ)(x:X):One:=fun j=>sqrt (s x)*derivative (frameEquiv.symm j) u x

def dualVector(a:X)(g c:ℝ)(x:X):One:=fun j=> -frameGrad (Hfield a g c) x j
def actualNine(a:X)(g c:ℝ)(x:X):Nine:=star1 (dualVector a g c x)
def dualDensity(a:X)(g c:ℝ)(x:X):ℝ:=volume x*kinetic (phi a g c x) (frameGrad (phi a g c) x) (actualNine a g c x)

theorem true_frame_norm {x:X}(S:0<s x)(u:X→ℝ):
    inner1 (frameGrad u x) (frameGrad u x)=s x*∑i,(derivative i u x)^2:=by
  unfold inner1 frameGrad
  rw [←Equiv.sum_comp frameEquiv (fun j=>sqrt (s x)*derivative (frameEquiv.symm j) u x*
    (sqrt (s x)*derivative (frameEquiv.symm j) u x))]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc _=(sqrt (s x))^2*(derivative i u x)^2:=by ring
    _=_:=by rw [sq_sqrt S.le]

theorem profile_BPS {a x:X}{g c:ℝ}(G:0<g)(C:0≤c)(Q:q a x≠0)(j:J):
    bpsSquare (phi a g c x) (frameGrad (phi a g c) x) (dualVector a g c x) j=0:=by
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  simp only [bpsSquare,dualVector,Hfield,frameGrad]
  rw [(gradients G C Q _).1,phi,exp_neg,exp_log hp]
  ring

theorem actual_dual_profile_stress_zero {a x:X}{g c:ℝ}(G:0<g)(C:0≤c)(Q:q a x≠0)(i j:J):
    traceReverse (phi a g c x) (frameGrad (phi a g c) x) (dualVector a g c x) i j=0:=
  BPS_gravity_source_zero _ _ _ (profile_BPS G C Q) i j

theorem actual_dual_density {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    dualDensity a g c x=(s x)^(-4:ℤ)/(field a g c x)^2*∑i,(derivative i (field a g c) x)^2:=by
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have p:∀i,bpsSquare (phi a g c x) (frameGrad (phi a g c) x) (dualVector a g c x) i=0:=profile_BPS G C Q
  have e:inner1 (bpsSquare (phi a g c x) (frameGrad (phi a g c) x) (dualVector a g c x))
    (bpsSquare (phi a g c x) (frameGrad (phi a g c) x) (dualVector a g c x))=0:=(norm1_zero _).mpr p
  unfold dualDensity actualNine
  rw [actual_square_completion,e,zero_div,zero_sub]
  have h:inner1 (frameGrad (phi a g c) x) (dualVector a g c x)=
      -inner1 (frameGrad (field a g c) x) (frameGrad (field a g c) x)/field a g c x:=by
    unfold inner1 dualVector Hfield frameGrad
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [(gradients G C Q _).1]
    ring
  rw [h,phi,exp_neg,exp_log hp,true_frame_norm S]
  unfold volume
  rw [zpow_neg]
  field_simp [S.ne',hp.ne']
  <;>ring

/-- In oriented Cartesian coordinates, the 9-form missing coordinate i
has coefficient ε_i J_i. The actual J is the weighed inverse-metric
scalar gradient with its sign fixed by the Euclidean axion continuation. -/
def dualCurrent(a:X)(g c:ℝ)(i:I)(x:X):ℝ:= -current (field a g c) i x

theorem actual_RR_current {a x:X}{g c:ℝ}(G:0<g)(C:0≤c)(Q:q a x≠0)(i:I):
    dualCurrent a g c i x=rr a g c i x:=(rr_flux G C Q i).symm

theorem dual_current_closed {a x:X}{g c:ℝ}(S:0<s x)(Q:q a x≠0):
    (∑i,derivative i (dualCurrent a g c i) x)=0:=by
  have h:=exp_harmonic (a:=a) S.ne' Q g c
  unfold lap at h
  have v:volume x≠0:=by unfold volume;positivity
  have z:∑i,derivative i (current (field a g c) i) x=0:=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero v)
  have eq(i:I):derivative i (dualCurrent a g c i) x= -derivative i (current (field a g c) i) x:=by
    change deriv (-(fun t:ℝ=>current (field a g c) i (line x i t))) 0= -deriv (fun t=>current (field a g c) i (line x i t)) 0
    exact deriv.neg
  simp_rw [eq]
  rw [Finset.sum_neg_distrib,z,neg_zero]
#print axioms actual_dual_profile_stress_zero
#print axioms actual_dual_density
#print axioms dual_current_closed
end AdS5CFT4.Moduli.IIB.DualInstanton
