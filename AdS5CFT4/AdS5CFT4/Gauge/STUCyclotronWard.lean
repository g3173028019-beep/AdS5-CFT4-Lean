import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! Real four-dimensional current Ward-source geometry for
three external Cartan fields. Each magnetic field has the same
spatial axis, with independent physical strengths B_i.
Transverse homogeneous electric perturbations have no F_i∧F_j
anomaly density. The complex transverse packing has a verified
orientation, not a sign chosen to get a damped pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCyclotron
open Real Complex Matrix Finset
open scoped BigOperators
abbrev RVec:=Fin 3→ℝ
abbrev ZVec:=Fin 3→ℂ

def sourceF(E:ℂ)(B:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![0,-E.re,-E.im,0; E.re,0,B,0; E.im,-B,0,0;0,0,0,0]
def current(n:ℝ)(J:ℂ):Fin 4→ℝ:=![n,J.re,J.im,0]
def firstVelocity(v:ℂ):Fin 4→ℝ:=![1,v.re,v.im,0]
def pack(x y:ℝ):ℂ:=(x:ℂ)+Complex.I*(y:ℂ)
def force(E:ℂ)(B n:ℝ)(J:ℂ):Fin 4→ℝ:=
  fun μ=>∑ν:Fin 4,sourceF E B μ ν*current n J ν

theorem actual_energy_force(E:ℂ)(B n:ℝ)(J:ℂ):
    force E B n J 0= -(star E*J).re:=by
  norm_num [force,sourceF,current,Fin.sum_univ_four,Complex.mul_re];ring

theorem actual_transverse_force(E:ℂ)(B n:ℝ)(J:ℂ):
    pack (force E B n J 1) (force E B n J 2)= (n:ℂ)*E-Complex.I*(B:ℂ)*J:=by
  apply Complex.ext <;>
    norm_num [force,pack,sourceF,current,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im] <;>ring

def fluidField(E:ℂ)(B:ℝ)(v:ℂ)(μ:Fin 4):ℝ:=
  ∑ν:Fin 4,sourceF E B μ ν*firstVelocity v ν
theorem actual_comoving_field(E:ℂ)(B:ℝ)(v:ℂ):
    pack (fluidField E B v 1) (fluidField E B v 2)=E-Complex.I*(B:ℂ)*v:=by
  apply Complex.ext <;>
    norm_num [fluidField,pack,sourceF,firstVelocity,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im] <;>ring

theorem source_antisymmetric(E:ℂ)(B:ℝ):(sourceF E B)ᵀ= -sourceF E B:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [sourceF,Matrix.transpose_apply,Matrix.neg_apply]
def exteriorPair(M N:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=
  M 0 1*N 2 3-M 0 2*N 1 3+M 0 3*N 1 2+
    M 1 2*N 0 3-M 1 3*N 0 2+M 2 3*N 0 1
theorem all_mixed_anomalies_zero(E F:ℂ)(B C:ℝ):
    exteriorPair (sourceF E B) (sourceF F C)=0:=by
  norm_num [exteriorPair,sourceF]

/-- Exact covector Lie source jet in the Ward argument.
The exact gauge term combines with current conservation; the
remaining genuine source term is ξ^ν F_{νμ}. -/
def lieSource(A ξ:Fin 4→ℝ)(dA dξ:Fin 4→Fin 4→ℝ)(μ:Fin 4):ℝ:=
  ∑ν:Fin 4,(ξ ν*dA ν μ+A ν*dξ μ ν)
def gaugeJet(A ξ:Fin 4→ℝ)(dA dξ:Fin 4→Fin 4→ℝ)(μ:Fin 4):ℝ:=
  ∑ν:Fin 4,(ξ ν*dA μ ν+A ν*dξ μ ν)
theorem actual_Lie_source_split(A ξ:Fin 4→ℝ)(dA dξ:Fin 4→Fin 4→ℝ)(μ:Fin 4):
    lieSource A ξ dA dξ μ=
      (∑ν:Fin 4,ξ ν*(dA ν μ-dA μ ν))+gaugeJet A ξ dA dξ μ:=by
  norm_num [lieSource,gaugeJet,Fin.sum_univ_four];ring

def allForce(E J:ZVec)(B n:RVec):ℂ:=
  pack (∑i:Fin 3,force (E i) (B i) (n i) (J i) 1)
       (∑i:Fin 3,force (E i) (B i) (n i) (J i) 2)
def dot(n:RVec)(J:ZVec):ℂ:=∑i:Fin 3,(n i:ℂ)*J i

theorem actual_total_force(E J:ZVec)(B n:RVec):
    allForce E J B n=dot n E-Complex.I*dot B J:=by
  apply Complex.ext <;>
    norm_num [allForce,pack,force,sourceF,current,dot,Fin.sum_univ_four,Fin.sum_univ_three,
      Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring

#print axioms actual_transverse_force
#print axioms actual_comoving_field
#print axioms all_mixed_anomalies_zero
#print axioms actual_Lie_source_split
#print axioms actual_total_force
end AdS5CFT4.Gauge.STUCyclotron
