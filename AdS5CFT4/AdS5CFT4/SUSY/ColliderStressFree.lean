import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! # The stress tensor's finite-N free stress collider
Use the rest-frame transverse two-particle amplitudes: the spin-2 scalar
source emits along its longitudinal quadratic form; the Weyl pair couples
to the transverse vector; the gauge-field strength pair couples to the
traceless transverse shear. The detector direction is aligned with the
third axis in an orthonormal spatial frame. Rotational covariance of
the physical amplitudes permits this frame. The c weights are the true
real-scalar, Weyl and gauge-vector free coefficients. No interacting
all-coupling operator statement is assumed. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.StressCollider
structure Polar where
  xx:ℝ
  yy:ℝ
  zz:ℝ
  xy:ℝ
  xz:ℝ
  yz:ℝ
def trace(p:Polar):=p.xx+p.yy+p.zz
def N(p:Polar):=p.xx^2+p.yy^2+p.zz^2+2*p.xy^2+2*p.xz^2+2*p.yz^2
def a(p:Polar):=p.zz^2
def b(p:Polar):=p.xz^2+p.yz^2+p.zz^2
def scalar(p:Polar):ℝ:=p.zz^2
def fermion(p:Polar):ℝ:=p.xz^2+p.yz^2
def vector(p:Polar):ℝ:=
  (p.xx-(p.xx+p.yy)/2)^2+(p.yy-(p.xx+p.yy)/2)^2+2*p.xy^2
theorem physical_contractions(p:Polar)(H:trace p=0):
    scalar p=a p ∧ fermion p=b p-a p ∧ vector p=N p-2*b p+a p/2:=by
  constructor
  · rfl
  constructor
  · simp [fermion,a,b] <;>ring
  · simp [vector,N,a,b];unfold trace at H;linear_combination (norm:=ring_nf) -((p.xx+p.yy-p.zz)/2)*H
def scalarFlux(p:Polar):ℝ:=15/2*scalar p
def fermionFlux(p:Polar):ℝ:=5*fermion p
def vectorFlux(p:Polar):ℝ:=5/2*vector p
def centralScalar:ℝ:=1/120
def centralWeyl:ℝ:=1/40
def centralVector:ℝ:=1/10
def actualC:ℝ:=6*centralScalar+4*centralWeyl+centralVector
theorem c_total:actualC=1/4:=by norm_num [actualC,centralScalar,centralWeyl,centralVector]
theorem finite_isotropic(p:Polar)(h:trace p=0)(Ncolor:ℕ):
    ((Ncolor:ℝ)^2-1)*(6*centralScalar*scalarFlux p+4*centralWeyl*fermionFlux p+centralVector*vectorFlux p)=
    ((Ncolor:ℝ)^2-1)*actualC*N p:=by
  obtain ⟨S,F,V⟩:=physical_contractions p h
  unfold scalarFlux fermionFlux vectorFlux;rw [S,F,V,c_total]
  norm_num [centralScalar,centralWeyl,centralVector];ring
theorem normalized(p:Polar)(h:trace p=0)(P:N p≠0)(Nc:ℝ)(c:Nc^2-1≠0):
    (Nc^2-1)*(6*centralScalar*scalarFlux p+4*centralWeyl*fermionFlux p+centralVector*vectorFlux p)/
    ((Nc^2-1)*actualC*N p)=1:=by
  obtain ⟨S,F,V⟩:=physical_contractions p h
  unfold scalarFlux fermionFlux vectorFlux;rw [S,F,V,c_total]
  norm_num [centralScalar,centralWeyl,centralVector];field_simp [P,c];ring
#print axioms physical_contractions
#print axioms finite_isotropic
#print axioms normalized
end AdS5CFT4.SUSY.StressCollider
