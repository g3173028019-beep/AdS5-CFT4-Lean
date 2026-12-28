import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Actual parity-even minimal Einstein-Maxwell local photon
shock vertex, selected eikonal transverse null field, not the
full boundary TJJ Witten integral. Coordinates (u,v,y¹,y²,y³):
g=s²[-2 du dv+h du²+Σdy²], s>0 (s=L/z in AdS).
The original inverse, determinant and both metric raises are
computed, not imported from the previous WFF quadrupole. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentCollider.EMShock
open Matrix Finset Real
open scoped BigOperators
abbrev I:=Fin 2⊕Fin 3
abbrev Mat:=Matrix I I ℝ
abbrev V:=Fin 3→ℝ

def block(h:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![h,-1;-1,0]
def blockInv(h:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![0,-1;-1,-h]
def bare(h:ℝ):Mat:=Matrix.fromBlocks (block h) 0 0 1
def bareInv(h:ℝ):Mat:=Matrix.fromBlocks (blockInv h) 0 0 1
def metric(s h:ℝ):Mat:=s^2 • bare h
def inverse(s h:ℝ):Mat:=(1/s^2) • bareInv h

theorem bare_inverse (h:ℝ):bare h*bareInv h=1:=by
  unfold bare bareInv
  rw [Matrix.fromBlocks_multiply]
  have A:block h*blockInv h=1:=by
    ext i j;fin_cases i <;>fin_cases j <;>norm_num [block,blockInv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  simp [A,Matrix.fromBlocks_one]

theorem true_inverse {s:ℝ}(hs:0<s)(h:ℝ):metric s h*inverse s h=1:=by
  rw [metric,inverse,smul_mul_assoc,mul_smul_comm,smul_smul,bare_inverse]
  simp [hs.ne']

theorem bare_det (h:ℝ):(bare h).det= -1:=by
  unfold bare
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_fin_two]
  norm_num [block]
theorem true_det (s h:ℝ):(metric s h).det= -s^10:=by
  rw [metric,Matrix.det_smul,bare_det]
  norm_num
  ring
theorem true_volume {s:ℝ}(hs:0<s)(h:ℝ):Real.sqrt (-(metric s h).det)=s^5:=by
  rw [true_det,neg_neg,show s^10=(s^5)^2 by ring,Real.sqrt_sq (by positivity)]

/-- Dominant field of a photon with large v-momentum. A is an
arbitrary real transverse polarization-times-derivative vector;
two real copies encode complex polarization if desired. -/
def field (A:V):I→I→ℝ
  | .inl a,.inr i=>if a=1 then A i else 0
  | .inr i,.inl a=>if a=1 then -A i else 0
  | _,_=>0
def originalF2(s h:ℝ)(A:V):ℝ:=
  ∑i:I,∑j:I,∑k:I,∑l:I,field A i j*inverse s h i k*inverse s h j l*field A k l

theorem actual_null_F2 (s h:ℝ)(A:V):
    originalF2 s h A= -2*h/(s^4)*∑i:Fin 3,A i^2:=by
  unfold originalF2 inverse bareInv
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,field,blockInv,Matrix.smul_apply,Matrix.one_apply]
  ring

def originalAction(s h g:ℝ)(A:V):ℝ:=
  -Real.sqrt (-(metric s h).det)/(4*g^2)*originalF2 s h A

theorem true_null_action {s g:ℝ}(hs:0<s)(hg:0<g)(h:ℝ)(A:V):
    originalAction s h g A=s*h/(2*g^2)*∑i:Fin 3,A i^2:=by
  rw [originalAction,true_volume hs h,actual_null_F2]
  field_simp [hs.ne',hg.ne'] <;>ring

/-- Actual first graviton insertion from the original minimally
coupled spin-one Maxwell action. Its coefficient is exactly the
isotropic transverse length; the Weyl-FF quadratic direction
would require a separate higher derivative coupling. -/
theorem minimal_vertex {s g:ℝ}(hs:0<s)(hg:0<g)(A:V):
    HasDerivAt (fun h=>originalAction s h g A) (s/(2*g^2)*∑i:Fin 3,A i^2) 0:=by
  have E:(fun h=>originalAction s h g A)=fun h=>s/(2*g^2)*(∑i:Fin 3,A i^2)*h:=by
    funext h;rw [true_null_action hs hg];ring
  rw [E]
  simpa using (hasDerivAt_id' (0:ℝ)).const_mul (s/(2*g^2)*∑i:Fin 3,A i^2)
#print axioms true_inverse
#print axioms true_det
#print axioms actual_null_F2
#print axioms minimal_vertex
end AdS5CFT4.Gauge.RCurrentCollider.EMShock
