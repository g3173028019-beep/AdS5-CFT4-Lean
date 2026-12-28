import AdS5CFT4.Moduli.CoulombRInertia

/-! The rank-one Coulomb direction breaks SO(6) to SO(5). The five
actual infinitesimal rotations have all the same positive inertia;
the statement is an explicit image/kernel computation in six real
scalar coordinates, not a generator-counting analogy. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Matrix Finset
open scoped BigOperators

def axial (v:ℝ):Fin 6→ℝ:=fun i=>if i=0 then v else 0
def angularGen (i:Fin 5):RGen:=fun a b=>
    (if a=i.succ ∧ b=0 then 1 else 0)-(if a=0 ∧ b=i.succ then 1 else 0)

theorem angular_skew(i:Fin 5):(angularGen i).transpose= -(angularGen i):=by
  ext a b
  simp [angularGen,Matrix.transpose_apply,Matrix.neg_apply,and_comm]

theorem axial_action(A:RGen)(v:ℝ)(i:Fin 6):
    A.mulVec (axial v) i=v*A i 0:=by
  simp [axial,Matrix.mulVec,dotProduct,mul_comm]

theorem angular_action (i:Fin 5)(v:ℝ)(j:Fin 6):
    (angularGen i).mulVec (axial v) j=if j=i.succ then v else 0:=by
  rw [axial_action]
  have E:(0:Fin 6)≠i.succ:=(Fin.succ_ne_zero i).symm
  simp [angularGen,E]

theorem axial_tangent_space {A:RGen}(sk:A.transpose= -A)(v:ℝ):
    A.mulVec (axial v) 0=0:=by
  rw [axial_action]
  have H:=congrArg (fun M:RGen=>M 0 0) sk
  simp only [Matrix.transpose_apply,Matrix.neg_apply] at H
  have E:A 0 0=0:=by linarith
  rw [E,mul_zero]

/-- Every tangent of the five-dimensional equator is obtained by an
actual skew generator, for v≠0. -/
theorem axial_tangent_surj {v:ℝ}(vp:v≠0)(w:Fin 6→ℝ)(w0:w 0=0):
    ∃A:RGen,A.transpose= -A ∧ A.mulVec (axial v)=w:=by
  let A:RGen:=fun i j=>(if j=0 then w i/v else 0)-(if i=0 then w j/v else 0)
  refine ⟨A,?_,?_⟩
  · ext i j
    change A j i= -(A i j)
    unfold A
    ring
  · funext i
    rw [axial_action]
    by_cases h:i=0
    · subst i
      simp [A,w0]
    · simp [A,h]
      field_simp [vp]

theorem angular_inertia (g v:ℝ)(i j:Fin 5):
    inertia g (fun _ : Fin 1=>axial v) (angularGen i) (angularGen j)=
      if i=j then v^2/g^2 else 0:=by
  unfold inertia contraction action
  simp only [Fin.sum_univ_one,angular_action]
  by_cases h:i=j
  · subst j
    simp [←pow_two]
  · have H:i.succ≠j.succ:=fun e=>h (Fin.succ_injective _ e)
    simp [h,Ne.symm h]

theorem angular_inertia_pos {g v:ℝ}(gp:g≠0)(vp:v≠0)(i:Fin 5):
    0 < inertia g (fun _ : Fin 1=>axial v) (angularGen i) (angularGen i):=by
  rw [angular_inertia,if_pos rfl]
  exact div_pos (sq_pos_of_ne_zero vp) (sq_pos_of_ne_zero gp)

#print axioms axial_tangent_surj
#print axioms angular_inertia
#print axioms angular_inertia_pos
end AdS5CFT4.Moduli.CoulombR
