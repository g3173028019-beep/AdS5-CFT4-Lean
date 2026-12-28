import AdS5CFT4.Perturbative.BCFWSuperShift
import Mathlib.Analysis.Complex.Basic
/-! # Actual channel pole of the BCFW deformation.
A partial sum of the external momenta is unchanged if it contains
both or neither shifted legs. Exactly one gives a genuine affine
rank-one deformation of its 2×2 bispinor. Its squared momentum is
linear, not quadratic, and a generic nonzero slope produces one
simple on-shell pole. No dynamical factorization residue is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Matrix Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Matrix Topology
variable {n:ℕ}
def channel (s:Finset (Fin n)) (u v:Fin n→Weyl):Mat:=∑k∈s,mom (u k) (v k)
def sign (s:Finset (Fin n)) (i j:Fin n):ℂ:=(if i∈s then 1 else 0)-(if j∈s then 1 else 0)
theorem actual_channel (s:Finset (Fin n)) (u v:Fin n→Weyl) (i j:Fin n) (H:i≠j) (z:ℂ):
    channel s (shiftU u i j z) (shiftV v i j z)=
      channel s u v+(sign s i j*z)•mom (u j) (v i):=by
  ext α d
  simp only [channel,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  change (∑k∈s,momentum (shiftU u i j z k) (shiftV v i j z k) α d)=
    (∑k∈s,momentum (u k) (v k) α d)+(sign s i j*z)*(u j α*v i d)
  simp only [actual_shift_momentum u v i j H z,sum_sub_distrib,sum_add_distrib,sign]
  by_cases I:i∈s <;>by_cases J:j∈s <;>simp [I,J] <;>ring
def slope (P:Mat) (u v:Weyl):ℂ:=
    P 0 0*u 1*v 1+u 0*v 0*P 1 1-P 0 1*u 1*v 0-u 0*v 1*P 1 0
theorem true_det_affine (P:Mat) (u v:Weyl) (z:ℂ):
    (P+z•mom u v).det=P.det+z*slope P u v:=by
  simp [Matrix.det_fin_two,slope,mom,Matrix.vecMulVec,smul_apply,add_apply,smul_eq_mul]
  ring
theorem actual_channel_square (s:Finset (Fin n)) (u v:Fin n→Weyl) (i j:Fin n) (H:i≠j) (z:ℂ):
    (channel s (shiftU u i j z) (shiftV v i j z)).det=
      (channel s u v).det+z*(sign s i j*slope (channel s u v) (u j) (v i)):=by
  rw [actual_channel s u v i j H z,true_det_affine]
  ring
theorem internal_pole (P:Mat) (u v:Weyl) {σ:ℂ} (A:σ*slope P u v≠0):
    (P+(σ*(-P.det/(σ*slope P u v)))•mom u v).det=0:=by
  rw [true_det_affine]
  calc
    _=P.det+(-P.det/(σ*slope P u v))*(σ*slope P u v):=by ring
    _=0:=by rw [div_mul_cancel₀ _ A];ring
theorem unique_internal_pole (P:Mat) (u v:Weyl) {σ:ℂ} (A:σ*slope P u v≠0) (z:ℂ):
    (P+(σ*z)•mom u v).det=0↔z=(-P.det)/(σ*slope P u v):=by
  rw [true_det_affine,show P.det+σ*z*slope P u v=P.det+z*(σ*slope P u v) by ring]
  constructor
  · intro H
    apply (eq_div_iff A).mpr
    exact eq_neg_of_add_eq_zero_right H
  · intro H
    rw [H,div_mul_cancel₀ _ A]
    ring
theorem propagator_residue (P:Mat) (u v:Weyl) {σ:ℂ} (A:σ*slope P u v≠0) :
    let z₀:=(-P.det)/(σ*slope P u v)
    Filter.Tendsto (fun z:ℂ=>(z-z₀)*( (P+(σ*z)•mom u v).det)⁻¹)
      (𝓝[≠] z₀) (𝓝 (σ*slope P u v)⁻¹):=by
  dsimp only
  let c:=σ*slope P u v
  let z₀:=(-P.det)/c
  change Filter.Tendsto (fun z:ℂ=>(z-z₀)*((P+(σ*z)•mom u v).det)⁻¹) (𝓝[≠] z₀) (𝓝 c⁻¹)
  have E:(fun z:ℂ=>(z-z₀)*((P+(σ*z)•mom u v).det)⁻¹)=ᶠ[𝓝[≠] z₀](fun _=>c⁻¹):=by
    filter_upwards [self_mem_nhdsWithin] with z Z
    have B:z-z₀≠0:=sub_ne_zero.mpr Z
    have D:(P+(σ*z)•mom u v).det=(z-z₀)*c:=by
      have G:z₀*c= -P.det:=div_mul_cancel₀ _ A
      rw [true_det_affine,show P.det+σ*z*slope P u v=P.det+z*c by ring]
      linear_combination G
    rw [D]
    field_simp [B,(show c≠0 from A)]
  exact tendsto_const_nhds.congr' E.symm
/-- On any nonzero coordinate patch a null channel has actual internal
Weyl spinors, rather than a formal scalar propagator with no state. -/
theorem pole_spinors (P:Mat) (D:P.det=0) (A:P 0 0≠0):
    ∃u v:Weyl,mom u v=P:=by
  refine ⟨fun i=>P i 0,fun j=>P 0 j/P 0 0,?_⟩
  ext i j
  fin_cases i <;>fin_cases j <;>simp [mom,Matrix.vecMulVec]
  · field_simp
  · field_simp
  · field_simp
  · rw [Matrix.det_fin_two] at D
    field_simp [A]
    linear_combination -D
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_channel_square
#print axioms AdS5CFT4.Perturbative.BCFW.propagator_residue
#print axioms AdS5CFT4.Perturbative.BCFW.pole_spinors
