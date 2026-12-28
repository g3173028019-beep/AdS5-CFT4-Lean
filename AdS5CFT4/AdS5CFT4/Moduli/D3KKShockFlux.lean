import AdS5CFT4.Moduli.D3KKShockHorizon
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! F5 junction cross-check. Original IIB product five-form has
electric external volume and magnetic S5 volume with equal norm
and appropriate orientation (previously checked product solution).
For a V→V+h(x,Ω) null gluing, all actual tangent evaluations of
the electric five-form vanish because U is constant on the shell,
and the internal magnetic pullback is unchanged. Thus the standard
distributional exterior-derivative junction has no delta F5 source.
Piecewise regular bulk stress and standard Einstein null junction
are physical inputs, not a nonlinear smoothed shock theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Matrix Finset
open scoped BigOperators Matrix
open Ix
abbrev FiveTangents:=Fin 5→Ix Screen→ℝ

def shiftedTangent(g:Screen→ℝ)(T:FiveTangents):FiveTangents:=fun j i=>
  match i with
  | v=>T j v+∑a,g a*T j (y a)
  | _=>T j i

def extIx:Fin 5→Ix Screen:=![u,v,y (.inl 0),y (.inl 1),y (.inl 2)]
def electricMat(T:FiveTangents):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>T j (extIx i)
def magneticMat(T:FiveTangents):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>T j (y (.inr i))

theorem electric_pull_zero(T:FiveTangents)(U:∀i,T i u=0):(electricMat T).det=0:=by
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  exact U j

theorem electric_shift_zero(g:Screen→ℝ)(T:FiveTangents)(U:∀i,T i u=0):
    (electricMat (shiftedTangent g T)).det=0:=by
  apply electric_pull_zero
  exact U

theorem magnetic_unchanged(g:Screen→ℝ)(T:FiveTangents):
    magneticMat (shiftedTangent g T)=magneticMat T:=rfl

/-- Measured alternating volume components, with arbitrary actual
background density factors E,M. At the shared U=0 point those
factors do not depend on the shift of V. -/
def pullF5(E M:ℝ)(T:FiveTangents):ℝ:=E*(electricMat T).det+M*(magneticMat T).det

theorem full_F5_tangential_jump(E M:ℝ)(g:Screen→ℝ)(T:FiveTangents)(U:∀i,T i u=0):
    pullF5 E M (shiftedTangent g T)=pullF5 E M T:=by
  unfold pullF5
  rw [electric_pull_zero T U,electric_shift_zero g T U,magnetic_unchanged]

#print axioms full_F5_tangential_jump
end AdS5CFT4.Moduli.KKShock
