import AdS5CFT4.Gauge.BulkSoundEFRecoveryMatrix
/-! Actual change of scalar metric amplitudes under the regular
EF coordinate pullback and a Fourier-mode infinitesimal
diffeomorphism. The master observable is exactly unchanged.
The three radial gauge-fixing equations are triangular, with
no division by F. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex

def blackening(r:ℂ):ℂ:=1-1/r^4
def oldTangential(r:ℂ)(J:Jet)(i j:Ix):ℂ:=
  if i=0∧j=0 then F r*J.A else
  if (i=0∧j=2)∨(i=2∧j=0) then r^2*J.B else if i=2∧j=2 then r^2*J.C
  else if i=j∧(i=3∨i=4) then r^2*J.D else 0
def jac(r:ℂ)(i j:Ix):ℂ:=
  if i=0∧j=1 then -2/F r else if i=1∧j=1 then -2/r^3
  else if i=j then 2 else 0
def pulled(r:ℂ)(J:Jet)(i j:Ix):ℂ:=
  S (fun b=>S (fun c=>jac r b i*jac r c j*oldTangential r J b c))/4

theorem actual_pulled_components {r:ℂ}(rn:r≠0)(fn:F r≠0)(J:Jet):
    pulled r J 0 0=F r*J.A ∧ pulled r J 0 2=r^2*J.B ∧
    pulled r J 2 2=r^2*J.C ∧ pulled r J 3 3=r^2*J.D ∧
    pulled r J 1 1=J.A/F r ∧ pulled r J 1 0= -J.A ∧
    pulled r J 1 2= -r^2*J.B/F r:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [pulled,S,jac,oldTangential] <;>field_simp [rn,fn] <;>ring

structure Xi where
  v : ℂ
  r : ℂ
  z : ℂ
def vector(ξ:Xi)(i:Ix):ℂ:=if i=0 then ξ.v else if i=1 then ξ.r else if i=2 then ξ.z else 0
def vectorPart(s p:ℂ)(ξ d:Xi)(a i:Ix):ℂ:=
  if a=1 then vector d i else freq s p a*vector ξ i

def metricD(r:ℂ)(i j:Ix):ℂ:=
  if i=0∧j=0 then -Fd r
  else if i=j∧i≠0∧i≠1 then 2*r else 0

def lie(r s p:ℂ)(ξ d:Xi)(i j:Ix):ℂ:=
  ξ.r*metricD r i j+S (fun l=>metric r l j*vectorPart s p ξ d i l+
    metric r i l*vectorPart s p ξ d j l)

theorem actual_radial_lie(r s p:ℂ)(ξ d:Xi):
    lie r s p ξ d 1 1=2*d.v ∧
    lie r s p ξ d 1 0=d.r-F r*d.v+s*ξ.v ∧
    lie r s p ξ d 1 2=r^2*d.z+p*ξ.v:=by
  refine ⟨?_,?_,?_⟩ <;>norm_num [lie,metricD,metric,S,vector,vectorPart,freq] <;>ring

def tangentLie(r s p:ℂ)(ξ:Xi):Jet:=
  ⟨(-Fd r*ξ.r+2*s*(-F r*ξ.v+ξ.r))/r^2,
    (p*(-F r*ξ.v+ξ.r)+s*r^2*ξ.z)/r^2,2*ξ.r/r+2*p*ξ.z,2*ξ.r/r⟩

theorem actual_tangent_lie {r:ℂ}(rn:r≠0)(s p:ℂ)(ξ d:Xi):
    lie r s p ξ d 0 0=r^2*(tangentLie r s p ξ).A ∧
    lie r s p ξ d 0 2=r^2*(tangentLie r s p ξ).B ∧
    lie r s p ξ d 2 2=r^2*(tangentLie r s p ξ).C ∧
    lie r s p ξ d 3 3=r^2*(tangentLie r s p ξ).D:=by
  refine ⟨?_,?_,?_,?_⟩ <;>norm_num [lie,metricD,metric,S,vector,vectorPart,freq,tangentLie] <;>
    field_simp [rn] <;>ring

def invariant(s p r:ℂ)(J:Jet):ℂ:=
  -2*p^2*J.A+4*s*p*J.B-2*s^2*J.C+2*(s^2-p^2*(1+1/r^4))*J.D

theorem actual_master_gauge {r:ℂ}(rn:r≠0)(s p:ℂ)(ξ:Xi):
    invariant s p r (tangentLie r s p ξ)=0:=by
  unfold invariant tangentLie F Fd
  dsimp
  field_simp [rn]
  ring

theorem actual_old_master {r:ℂ}(rn:r≠0)(w q:ℂ)(J:Jet):
    invariant (-2*I*w) (2*I*q) r ⟨blackening r*J.A,J.B,J.C,J.D⟩=
      4*soundZ w q (1/r^2) J.A J.B J.C (2*J.D):=by
  unfold invariant blackening soundZ f
  dsimp
  field_simp [rn]
  ring_nf
  simp [Complex.I_sq] <;>ring

theorem tracefree_invariant(s p r a b c:ℂ):
    invariant s p r (tracefree a b c)=masterEF s p r (tracefree a b c):=by
  simp [invariant,masterEF,tracefree]
  ring

def radialGaugeSlope(r s p rr vr rz:ℂ)(ξ:Xi):Xi:=
  ⟨-rr/2,-vr+F r*(-rr/2)-s*ξ.v,(-rz-p*ξ.v)/r^2⟩

theorem actual_gauge_cancels_radial {r:ℂ}(rn:r≠0)(s p rr vr rz:ℂ)(ξ:Xi):
    rr+lie r s p ξ (radialGaugeSlope r s p rr vr rz ξ) 1 1=0 ∧
    vr+lie r s p ξ (radialGaugeSlope r s p rr vr rz ξ) 1 0=0 ∧
    rz+lie r s p ξ (radialGaugeSlope r s p rr vr rz ξ) 1 2=0:=by
  obtain ⟨A,B,C⟩:=actual_radial_lie r s p ξ (radialGaugeSlope r s p rr vr rz ξ)
  rw [A,B,C]
  refine ⟨?_,?_,?_⟩ <;>simp [radialGaugeSlope] <;>field_simp [rn] <;>ring

theorem residual_gauge_trace {r:ℂ}(rn:r≠0)(s p a b c:ℂ):
    trace (tangentLie r s p ⟨a,b-s*a*r,c+p*a/r⟩)=
      -6*s*a+2*p*c+(6*b+2*p^2*a)/r:=by
  unfold trace tangentLie
  dsimp
  field_simp [rn]
  ring

#print axioms actual_pulled_components
#print axioms actual_master_gauge
#print axioms actual_old_master
#print axioms actual_gauge_cancels_radial
#print axioms residual_gauge_trace
end AdS5CFT4.Gauge.BulkSound.EF
