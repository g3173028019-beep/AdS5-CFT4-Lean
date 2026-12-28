import AdS5CFT4.Localization.WallHiggsMomentMap
/-! Independent normal-order polynomial calculation for the
quantum Hamiltonian reduction of two Weyl pairs, in the ordered
convention in which the signed jump is [P,Q]=−1 after length
rescaling. The quantum moment-map level is a named physical
input; this proves the algebraic Casimir relation, not the
isomorphism of the complete physical Higgs OPE to the quotient. -/
noncomputable section
namespace AdS5CFT4.Localization.WallHiggs
structure WeylPairs (A:Type*) [Ring A] where
  q₁ : A
  q₂ : A
  p₁ : A
  p₂ : A
  qq : q₁*q₂=q₂*q₁
  pp : p₁*p₂=p₂*p₁
  pq₁ : p₁*q₁=q₁*p₁-1
  pq₂ : p₂*q₂=q₂*p₂-1
  cross₁ : p₁*q₂=q₂*p₁
  cross₂ : p₂*q₁=q₁*p₂
namespace WeylPairs
variable {A:Type*} [Ring A] (w:WeylPairs A)
def h₁:A:=w.q₁*w.p₁
def h₂:A:=w.q₂*w.p₂
def e:A:=w.q₁*w.p₂
def f:A:=w.q₂*w.p₁
def gauge:A:=w.h₁+w.h₂
def c4:A:=(w.h₁-w.h₂)^2+2*(w.e*w.f+w.f*w.e)

theorem ef:w.e*w.f=w.h₁*w.h₂-w.h₁:=by
  unfold e f h₁ h₂
  calc _=w.q₁*(w.p₂*w.q₂)*w.p₁:=by noncomm_ring
       _=w.q₁*w.q₂*(w.p₂*w.p₁)-w.q₁*w.p₁:=by rw [w.pq₂];noncomm_ring
       _=w.q₁*w.q₂*(w.p₁*w.p₂)-w.q₁*w.p₁:=by rw [w.pp]
       _=(w.q₁*(w.q₂*w.p₁))*w.p₂-w.q₁*w.p₁:=by noncomm_ring
       _=_:=by rw [←w.cross₁];noncomm_ring

theorem fe:w.f*w.e=w.h₂*w.h₁-w.h₂:=by
  unfold e f h₁ h₂
  calc _=w.q₂*(w.p₁*w.q₁)*w.p₂:=by noncomm_ring
       _=w.q₂*w.q₁*(w.p₁*w.p₂)-w.q₂*w.p₂:=by rw [w.pq₁];noncomm_ring
       _=w.q₂*w.q₁*(w.p₂*w.p₁)-w.q₂*w.p₂:=by rw [w.pp]
       _=(w.q₂*(w.q₁*w.p₂))*w.p₁-w.q₂*w.p₂:=by noncomm_ring
       _=_:=by rw [←w.cross₂];noncomm_ring

theorem cartan_commute:w.h₁*w.h₂=w.h₂*w.h₁:=by
  unfold h₁ h₂
  calc _=w.q₁*(w.p₁*w.q₂)*w.p₂:=by noncomm_ring
       _=(w.q₁*w.q₂)*(w.p₁*w.p₂):=by rw [w.cross₁];noncomm_ring
       _=(w.q₂*w.q₁)*(w.p₂*w.p₁):=by rw [w.qq,w.pp]
       _=w.q₂*(w.q₁*w.p₂)*w.p₁:=by noncomm_ring
       _=_:=by rw [←w.cross₂];noncomm_ring

theorem root_commutator:w.e*w.f-w.f*w.e= -(w.h₁-w.h₂):=by
  rw [w.ef,w.fe,w.cartan_commute]
  noncomm_ring

theorem casimir_polynomial:w.c4=w.gauge^2-2*w.gauge:=by
  unfold c4 gauge
  rw [w.ef,w.fe]
  noncomm_ring

theorem central_level [Algebra ℂ A](η:ℝ)
    (level:w.gauge-1=algebraMap ℂ A ((η:ℂ)*Complex.I)):
    w.c4=algebraMap ℂ A (-(1+(η:ℂ)^2)):=by
  have E:w.gauge=algebraMap ℂ A (1+(η:ℂ)*Complex.I):=by
    rw [map_add,map_one,←level]
    noncomm_ring
  rw [w.casimir_polynomial,E,←map_pow,←map_ofNat (algebraMap ℂ A) 2,←map_mul,←map_sub]
  congr 1
  calc _= -1+(η:ℂ)^2*Complex.I^2:=by ring
       _=_:=by rw [Complex.I_sq];ring

end WeylPairs
#print axioms WeylPairs.root_commutator
#print axioms WeylPairs.casimir_polynomial
#print axioms WeylPairs.central_level
end AdS5CFT4.Localization.WallHiggs
