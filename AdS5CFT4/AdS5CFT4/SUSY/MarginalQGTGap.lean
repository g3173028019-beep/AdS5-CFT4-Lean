import AdS5CFT4.SUSY.MarginalSpectralCurvature

/-! Genuine two-direction quantum geometric tensor of an
isolated nonprotected eigenstate in a closed finite
orthonormal marginal spectral packet. The directions
are actual differentiable eigenpaths in the SAME fixed
physical frame with a common initial eigenstate. The
component parallel to that state is removed, leaving
measured transverse tangent overlaps. Their spectral
gap-squared formula follows from the actual first
eigen-equation, not from assumed Berry response. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open Complex Finset
open scoped ComplexConjugate

variable {I:Type*}[Fintype I][DecidableEq I]
open MarginalSpectral

def tensor(a:I)(x y:I→ℂ):ℂ:=∑i∈univ.erase a,conj (x i)*y i

def projected(a:I)(x:I→ℂ):I→ℂ:=fun i=>if i=a then 0 else x i

theorem actual_projected_tensor(a:I)(x y:I→ℂ):
    (∑i,conj (projected a x i)*projected a y i)=tensor a x y:=by
  have H:=sum_erase_add (s:=univ) (f:=fun i=>conj (projected a x i)*projected a y i) (mem_univ a)
  have K:(∑i∈univ.erase a,conj (projected a x i)*projected a y i)=tensor a x y:=by
    unfold tensor
    apply sum_congr rfl
    intro i I
    simp [projected,(mem_erase.mp I).1]
  rw [K] at H
  simpa [projected] using H.symm

/-- Independent infinitesimal rephasings of the two
directions have different parallel phase derivatives,
but one common unit base phase. All these disappear
from the actual projected tensor. -/
theorem actual_gauge_invariant(a:I)(x y:I→ℂ)(z zx zy:ℂ)(Z:conj z*z=1):
    tensor a (fun i=>z*x i+(if i=a then zx else 0))
      (fun i=>z*y i+(if i=a then zy else 0))=tensor a x y:=by
  unfold tensor
  apply sum_congr rfl
  intro i H
  simp only [(mem_erase.mp H).1,if_false,add_zero,map_mul]
  calc
    _=(conj z*z)*(conj (x i)*y i):=by ring
    _=_:=by rw [Z,one_mul]

def pathTensor(P Q:SpectralPath I)(a:I):ℂ:=tensor a (P.v1 0) (Q.v1 0)

def gapTensor(a:I)(E:I→ℝ)(X Y:I→I→ℂ):ℂ:=
  ∑i∈univ.erase a,conj (X i a)*Y i a/((E a-E i:ℝ):ℂ)^2

theorem actual_gap_squared(P Q:SpectralPath I){a:I}{E:I→ℝ}
    (F:InitialFrame P a E)(G:InitialFrame Q a E):
    pathTensor P Q a=gapTensor a E (P.H1 0) (Q.H1 0):=by
  unfold pathTensor tensor gapTensor
  apply sum_congr rfl
  intro i H
  have N:i≠a:=(mem_erase.mp H).1
  rw [actual_offdiag_vector P F N,actual_offdiag_vector Q G N,map_div₀]
  simp only [map_sub,Complex.conj_ofReal]
  have D:((E a:ℂ)-(E i:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast (F.isolated i N).symm)
  push_cast
  rw [div_mul_div_comm,←pow_two]

#print axioms actual_projected_tensor
#print axioms actual_gauge_invariant
#print axioms actual_gap_squared
end AdS5CFT4.SUSY.MarginalQGT
