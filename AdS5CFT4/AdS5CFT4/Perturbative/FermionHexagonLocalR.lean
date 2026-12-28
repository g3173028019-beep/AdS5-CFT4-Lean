import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Literal phase-stripped six weights of Caetano–Fleury
1607.02542 Fig.6. Color 2 is false, fermion 3 is true.
The horizontal/vertical input order follows Fig.4, ordinary
matrix output (before optional braid swapping). All six
weights have common denominator v^-−u^+. The underlying
physical centrally extended S and crossing/gauge factors
are source inputs. Here unitarity and local free-fermion relation are actual finite
matrix identities even for independent algebraic x±. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionHexagon
open Matrix Finset

structure Rap where
  xp:ℂ
  xm:ℂ

abbrev Pair:=Bool×Bool
abbrev Triple:=Bool×Bool×Bool

def den(u v:Rap):ℂ:=v.xm-u.xp

def num(u v:Rap):Matrix Pair Pair ℂ
  | ⟨false,false⟩,⟨false,false⟩=>v.xp-u.xm
  | ⟨true,false⟩,⟨true,false⟩=>v.xm-u.xm
  | ⟨false,true⟩,⟨true,false⟩=>u.xp-u.xm
  | ⟨false,true⟩,⟨false,true⟩=>v.xp-u.xp
  | ⟨true,false⟩,⟨false,true⟩=>v.xp-v.xm
  | ⟨true,true⟩,⟨true,true⟩=>u.xp-v.xm
  | _,_=>0

def vertex(u v:Rap):Matrix Pair Pair ℂ:=(den u v)⁻¹ • num u v

def swapped(M:Matrix Pair Pair ℂ):Matrix Pair Pair ℂ:=
  fun a b=>M (a.2,a.1) (b.2,b.1)

theorem actual_num_unitarity(u v:Rap):
    num u v * swapped (num v u)= (den u v*den v u) • (1:Matrix Pair Pair ℂ):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [num,swapped,den,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.one_apply] <;>ring

theorem swapped_scale(a:ℂ)(M:Matrix Pair Pair ℂ):
    swapped (a•M)=a•swapped M:=by ext i j;rfl

theorem actual_unitarity(u v:Rap)(H:den u v≠0)(K:den v u≠0):
    vertex u v * swapped (vertex v u)=(1:Matrix Pair Pair ℂ):=by
  unfold vertex
  rw [swapped_scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,actual_num_unitarity,smul_smul]
  have L:(den u v)⁻¹*(den v u)⁻¹*(den u v*den v u)=1:=by field_simp [H,K]
  rw [L,one_smul]

-- Adjacent braid order: the outgoing one-particle basis is reversed.
-- Its actual 2×2 minor satisfies fermionic determinant law.
theorem free_fermion_identity(u v:Rap):
    num u v (false,true) (true,false)*num u v (true,false) (false,true)-
      num u v (false,true) (false,true)*num u v (true,false) (true,false)=
      num u v (false,false) (false,false)*num u v (true,true) (true,true):=by
  simp [num]
  ring

#print axioms actual_unitarity
#print axioms free_fermion_identity
end AdS5CFT4.Perturbative.FermionHexagon
