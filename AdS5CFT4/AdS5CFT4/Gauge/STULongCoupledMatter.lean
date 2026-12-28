import AdS5CFT4.Gauge.STULongScalarFourier
import AdS5CFT4.Gauge.STULongReduction
/-! Actual six scalar longitudinal radial equations after the
3D Einstein-frame dualization. Three axions couple to breathing
and two constrained Cartan scalar modes through the same
background (A,D,C,ρ,B,x_i,q_i) and metric perturbation.
No assumption of a diagonal/master-potential spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
-- Common geometric/scalar perturbation and all three electric axions.
structure CoupledProfile where
  L : ℝ
  M : ℝ→Base
  B : ℝ→ℝ
  BD : ℝ→ℝ
  x : N→ℝ→ℝ
  xD : N→ℝ→ℝ
  q : V
  φ : ℝ→ℂ
  φD : ℝ→ℂ
  ξ : N→ℝ→ℂ
  ξD : N→ℝ→ℂ
  ψ : N→ℝ→ℂ
  ψD : N→ℝ→ℂ
  tt : ℝ→ℂ
  tz : ℝ→ℂ
  zz : ℝ→ℂ
  s : ℂ
  k : ℂ
  xConstraint : ∀r,∑i:N,x i r=0
  ξConstraint : ∀r,∑i:N,ξ i r=0
def axionData(P:CoupledProfile)(i:N):Profile where
  M:=P.M
  B:=P.B
  x:=P.x i
  q:=P.q i
  ψ:=P.ψ i
  ψD:=P.ψD i
  tt:=P.tt
  tz:=P.tz
  zz:=P.zz
  db:=P.φ
  dx:=P.ξ i
  s:=P.s
  k:=P.k
def breathingData(P:CoupledProfile):ScalarProfile where
  M:=P.M
  b:=P.BD
  ψ:=P.φ
  ψD:=P.φD
  tt:=P.tt
  zz:=P.zz
  s:=P.s
  k:=P.k
def cartanData(P:CoupledProfile)(i:N):ScalarProfile where
  M:=P.M
  b:=P.xD i
  ψ:=P.ξ i
  ψD:=P.ξD i
  tt:=P.tt
  zz:=P.zz
  s:=P.s
  k:=P.k
def axionForce(P:CoupledProfile)(i:N)(r:ℝ):ℂ:=
  (Y (P.B r) (P.x i r):ℂ)/((P.M r).C:ℂ)*
    (2*(P.q i:ℂ)*Complex.I*P.k*P.ψ i r+(P.q i:ℂ)^2*(-4*P.φ r+2*P.ξ i r-P.zz r))
def potForce(P:CoupledProfile)(i:N)(r:ℝ):ℂ:=
  (U P.L (P.B r) (P.x i r):ℂ)*(-4*P.φ r-P.ξ i r)
def cartanForce(P:CoupledProfile)(i:N)(r:ℝ):ℂ:=axionForce P i r+potForce P i r
def projectC(v:N→ℂ)(i:N):ℂ:=v i-(∑j:N,v j)/3
def breathingForce(P:CoupledProfile)(r:ℝ):ℂ:=
  ∑i:N,(potForce P i r/3-axionForce P i r/6)
theorem actual_normal_to_coord(P:CoupledProfile)(i:N)(r:ℝ):
    (Y (P.B r) (P.x i r):ℂ)*
      (2*(P.q i/Real.sqrt (P.M r).C:ℝ)*(Complex.I*P.k*P.ψ i r/(Real.sqrt (P.M r).C:ℂ))+
       ((P.q i/Real.sqrt (P.M r).C:ℝ):ℂ)^2*(-4*P.φ r+2*P.ξ i r-P.zz r))=
      axionForce P i r:=by
  have C:(Real.sqrt (P.M r).C:ℂ)^2=((P.M r).C:ℂ):=by exact_mod_cast sq_sqrt (P.M r).Cpos.le
  have N:(Real.sqrt (P.M r).C:ℂ)≠0:=ofReal_ne_zero.mpr (sqrt_pos.mpr (P.M r).Cpos).ne'
  unfold axionForce
  rw [←C]
  push_cast
  field_simp [N] <;>ring
def actualScalarCondition(P:CoupledProfile)(r:ℝ):Prop:=
  variedLap (breathingData P) r=breathingForce P r∧
  ∀i:N,variedLap (cartanData P i) r=projectC (fun j=>cartanForce P j r) i
def actualAxionCondition(P:CoupledProfile)(r:ℝ):Prop:=
  ∀i:N,divergence (axionData P i) 0 r 0=0
def reducedMatterCondition(P:CoupledProfile)(r:ℝ):Prop:=
  reducedLap (breathingData P) r=breathingForce P r∧
  (∀i:N,reducedLap (cartanData P i) r=projectC (fun j=>cartanForce P j r) i)∧
  ∀i:N,residual (axionData P i) r=0
def goodScalar(P:ScalarProfile)(r:ℝ):Prop:=
  DifferentiableAt ℝ (fun r=>ker P r*P.ψD r) r ∧
  DifferentiableAt ℝ (tr P) r∧DifferentiableAt ℝ (bgFlux P) r
theorem actual_matter_iff(P:CoupledProfile)(r:ℝ)
    (B:goodScalar (breathingData P) r)(X:∀i:N,goodScalar (cartanData P i) r)
    (A:∀i:N,DifferentiableAt ℝ (radialCurrent (axionData P i)) r):
    actualScalarCondition P r∧actualAxionCondition P r↔reducedMatterCondition P r:=by
  have E:=actual_scalar_radial (breathingData P) r B.1 B.2.1 B.2.2
  have F(i:N):=actual_scalar_radial (cartanData P i) r (X i).1 (X i).2.1 (X i).2.2
  have G(i:N):=exact_mode_iff (axionData P i) 0 r 0 (A i)
  unfold actualScalarCondition actualAxionCondition reducedMatterCondition
  simp_rw [E,F,G]
  tauto
#print axioms actual_normal_to_coord
#print axioms actual_matter_iff
end AdS5CFT4.Gauge.STULongDual
