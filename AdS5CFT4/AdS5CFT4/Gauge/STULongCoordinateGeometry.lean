import AdS5CFT4.Gauge.STULongLinearGeometry
/-! Coordinate linearized connection and coordinate inverse derivative.
Unlike the normal-event simplification, this retains all first
metric derivatives of the actual static exterior (including f′).
All entries follow from ordinary physical matrix inverse and
coordinate Christoffel derivative; no gauge-fixed master ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Finset Real
open scoped BigOperators
def linearΓ (J V0:Mat)(d e:J1)(i j k:N):ℝ:=
  christoffel V0 d i j k+christoffel J e i j k
def invD (J:Mat)(d:J1)(a i l:N):ℝ:= -∑p:N,∑q:N,J i p*d a p q*J q l
def linInvD (J V0:Mat)(d e:J1)(a i l:N):ℝ:=
  -∑p:N,∑q:N,(V0 i p*d a p q*J q l+J i p*e a p q*J q l+J i p*d a p q*V0 q l)
def firstPath(d e:J1)(ε:ℝ):J1:=fun a b c=>d a b c+ε*e a b c
def secondPath(G H:J2)(ε:ℝ):J2:=fun a b c f=>G a b c f+ε*H a b c f
theorem firstPath_jet(d e:J1)(a b c:N):
    HasDerivAt (fun ε:ℝ=>firstPath d e ε a b c) (e a b c) 0:=by
  simpa [firstPath] using ((hasDerivAt_id' (0:ℝ)).mul_const (e a b c)).const_add (d a b c)
theorem secondPath_jet(G H:J2)(a b c f:N):
    HasDerivAt (fun ε:ℝ=>secondPath G H ε a b c f) (H a b c f) 0:=by
  simpa [secondPath] using ((hasDerivAt_id' (0:ℝ)).mul_const (H a b c f)).const_add (G a b c f)
theorem coord_Γ_jet(I:ℝ→Mat)(J V0:Mat)(d e:J1)(i j k:N)
    (I0:∀i j,I 0 i j=J i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (V0 i j) 0):
    HasDerivAt (fun ε=>christoffel (I ε) (firstPath d e ε) i j k) (linearΓ J V0 d e i j k) 0:=by
  have C (l:N):HasDerivAt (fun ε:ℝ=>I ε i l*(firstPath d e ε j l k+firstPath d e ε k l j-firstPath d e ε l j k))
      (V0 i l*(d j l k+d k l j-d l j k)+J i l*(e j l k+e k l j-e l j k)) 0:=by
    apply ((IJ i l).mul (((firstPath_jet d e j l k).add (firstPath_jet d e k l j)).sub (firstPath_jet d e l j k))).congr_deriv
    simp [firstPath,I0] <;>ring
  have E:=(HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>C l)).div_const 2
  unfold linearΓ christoffel
  convert E using 1
  rw [sum_add_distrib];ring
theorem coord_inverseD_jet(I:ℝ→Mat)(J V0:Mat)(d e:J1)(a i l:N)
    (I0:∀i j,I 0 i j=J i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (V0 i j) 0):
    HasDerivAt (fun ε=>invD (I ε) (firstPath d e ε) a i l) (linInvD J V0 d e a i l) 0:=by
  have C (p q:N):HasDerivAt (fun ε=>I ε i p*firstPath d e ε a p q*I ε q l)
      (V0 i p*d a p q*J q l+J i p*e a p q*J q l+J i p*d a p q*V0 q l) 0:=by
    apply (((IJ i p).mul (firstPath_jet d e a p q)).mul (IJ q l)).congr_deriv
    simp [firstPath,I0] <;>ring
  have E (p:N):HasDerivAt (fun ε=>∑q:N,I ε i p*firstPath d e ε a p q*I ε q l)
      (∑q:N,(V0 i p*d a p q*J q l+J i p*e a p q*J q l+J i p*d a p q*V0 q l)) 0:=
    HasDerivAt.fun_sum (fun q _=>C p q)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun p _=>E p)).neg
#print axioms coord_Γ_jet
#print axioms coord_inverseD_jet
end AdS5CFT4.Gauge.STULongDual
