import AdS5CFT4.SUSY.ConformalPfaffian
import Mathlib.Tactic.FieldSimp

/-! # A null complex antisymmetric four-tensor is exactly a decomposable bivector
A pivot construction on the 01 minor reconstructs the pair of four-vectors.
A permutation transports it to any nonzero minor; the zero tensor is handled
separately. Thus no particular polarization plane is silently omitted. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open scoped Matrix
open AdS5CFT4.SUSY.Scalar
open AdS5CFT4.SUSY.ProjectiveSix

def blade (u v : RVector) : FourByFour := fun i j ↦ u i*v j-v i*u j

theorem blade_skew (u v : RVector) : (blade u v).transpose= -blade u v := by
  ext i j; simp [blade,Matrix.transpose_apply]; ring

theorem blade_pf (u v : RVector) : pf (blade u v)=0 := by simp [pf,blade]; ring

private theorem pivot01 {M : FourByFour} (sk : M.transpose= -M) (null : pf M=0) (h : M 0 1≠0) :
    M=blade (fun i ↦ M i 0) (fun i ↦ M i 1/(M 0 1)) := by
  have diag (i : Fin 4) : M i i=0 := by linear_combination (1/2:ℂ)*skew_reverses sk i i
  unfold pf at null
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blade,diag,skew_reverses sk 0 1,skew_reverses sk 0 2,skew_reverses sk 0 3,
      skew_reverses sk 1 2,skew_reverses sk 1 3,skew_reverses sk 2 3,h] <;>
    field_simp [h] <;> first | (ring <;> done) | (linear_combination null <;> done) | linear_combination -null

private def perm (e : Equiv.Perm (Fin 4)) : FourByFour := fun i j ↦ if j=e i then 1 else 0

private theorem permute (e : Equiv.Perm (Fin 4)) (M : FourByFour) (a b : Fin 4) :
    transform (perm e) M a b=M (e a) (e b) := by
  simp [transform,perm,Matrix.mul_apply,Matrix.transpose_apply]

private theorem move_pair {i j : Fin 4} (ne : i≠j) :
    ∃e : Equiv.Perm (Fin 4), e 0=i ∧ e 1=j := by
  let t := Equiv.swap (0:Fin 4) i
  have h0 : t 0=i := Equiv.swap_apply_left ..
  have hj : t.symm j≠0 := by
    intro k; apply ne
    rw [← h0,← k,Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap (1:Fin 4) (t.symm j)).trans t,?_,?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠1) hj.symm,h0]
  · simp

theorem klein_null_iff {M : FourByFour} (sk : M.transpose= -M) :
    pf M=0 ↔ ∃u v : RVector, M=blade u v := by
  constructor
  · intro nul
    by_cases hz:M=0
    · exact ⟨0,0,by ext; simp [hz,blade]⟩
    obtain ⟨i,j,nonzero⟩ : ∃i j : Fin 4, M i j≠0 := by
      by_contra! h; apply hz; ext i j; exact h i j
    have ne : i≠j := by
      rintro rfl; apply nonzero; linear_combination (1/2:ℂ)*skew_reverses sk i i
    obtain ⟨e,e0,e1⟩:=move_pair ne
    let N:=transform (perm e) M
    have skN : N.transpose= -N := transform_skew _ _ sk
    have nN : pf N=0 := by change pf (transform (perm e) M)=0; rw [transform_pf _ _ sk,nul,mul_zero]
    have pv : N 0 1≠0 := by simpa only [N,permute,e0,e1] using nonzero
    have w:=pivot01 skN nN pv
    refine ⟨fun i ↦ N (e.symm i) 0,fun i ↦ N (e.symm i) 1/(N 0 1),?_⟩
    ext i j
    have z:=congrFun (congrFun w (e.symm i)) (e.symm j)
    simpa only [N,permute,Equiv.apply_symm_apply,blade] using z
  · rintro ⟨u,v,rfl⟩; exact blade_pf u v

#print axioms klein_null_iff
end AdS5CFT4.SUSY.Polarized
