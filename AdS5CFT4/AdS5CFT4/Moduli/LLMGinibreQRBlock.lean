import AdS5CFT4.Moduli.LLMGinibreRotation

/-! One true QR reduction, at a fixed original row. Its aligning
unitary is allowed to depend on that row, but no dubious simultaneous
measurable choice is made. Removing the first coordinate in all
remaining independent rows leaves the smaller Ginibre measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open Matrix MeasureTheory Set
open scoped BigOperators Topology ENNReal
abbrev Rows(n d:ℕ):=Fin n→Fin d→ℂ
def rows(n d:ℕ):Measure (Rows n d):=Measure.pi fun _:Fin n↦ensemble (Fin d)
instance ensemble_prob(ι:Type*)[Fintype ι]:IsProbabilityMeasure (ensemble ι):=by unfold ensemble;infer_instance
instance row_prob(n d:ℕ):IsProbabilityMeasure (rows n d):=by unfold rows;infer_instance

def rotateRows{n d:ℕ}(u:Vec (Fin d)≃ₗᵢ[ℂ]Vec (Fin d))(Y:Rows n d):Rows n d:=fun i↦action u (Y i)
def minorTail{n:ℕ}(Y:Rows n (n+1)):Rows n n:=fun i j↦Y i j.succ
def appendRow{n d:ℕ}(x:Fin d→ℂ)(Y:Rows n d):Matrix (Fin (n+1)) (Fin d) ℂ:=Matrix.of (Fin.cons x Y)

theorem rows_rotate_law {n d:ℕ}(u:Vec (Fin d)≃ₗᵢ[ℂ]Vec (Fin d)):
    MeasurePreserving (rotateRows (n:=n) u) (rows n d) (rows n d):=by
  unfold rows rotateRows;exact measurePreserving_pi (fun _:Fin n↦ensemble (Fin d)) (fun _↦ensemble (Fin d)) (f:=fun _↦action u) (fun _↦columns_unitary u)

theorem tail_law(n:ℕ):
    MeasurePreserving (fun x:Fin (n+1)→ℂ↦fun i:Fin n↦x i.succ) (ensemble _) (ensemble _):=by
  have p:=measurePreserving_piFinSuccAbove (fun _:Fin (n+1)↦AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.μ) 0
  have q:=measurePreserving_snd (μ:=AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.μ) (ν:=ensemble (Fin n))
  convert q.comp p using 1 <;> try rfl

theorem minor_law(n:ℕ):MeasurePreserving (minorTail (n:=n)) (rows n (n+1)) (rows n n):=by
  unfold rows minorTail;exact measurePreserving_pi (fun _:Fin n↦ensemble (Fin (n+1))) (fun _↦ensemble (Fin n)) (fun _:Fin n↦tail_law n)

theorem splitRows_law(n d:ℕ):
    MeasurePreserving (fun z:(Fin d→ℂ)×Rows n d↦(Fin.cons z.1 z.2 : Rows (n+1) d))
      ((ensemble (Fin d)).prod (rows n d)) (rows (n+1) d):=by
  have p:= (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)↦ensemble (Fin d)) 0).symm
  convert p using 1 <;> try rfl
  funext ⟨x,Y⟩ i
  simp [appendRow,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]

def axes{d:ℕ}(u:Vec (Fin d)≃ₗᵢ[ℂ]Vec (Fin d)):Matrix (Fin d) (Fin d) ℂ:=
  u.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis (EuclideanSpace.basisFun (Fin d) ℂ).toBasis

theorem action_mulVec {d:ℕ}(u:Vec (Fin d)≃ₗᵢ[ℂ]Vec (Fin d))(x:Fin d→ℂ):action u x=axes u *ᵥ x:=by
  let b:=EuclideanSpace.basisFun (Fin d) ℂ
  have comp:=LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis u.toLinearEquiv.toLinearMap (pack _ x)
  have ident(v:Vec (Fin d)):(fun i↦b.toBasis.repr v i)=fun i↦v i:=by
    funext i;rw [OrthonormalBasis.coe_toBasis_repr_apply];rfl
  change axes u *ᵥ (fun i↦b.toBasis.repr (pack _ x) i)=fun i↦b.toBasis.repr (u (pack _ x)) i at comp
  rw [ident,ident] at comp;exact comp.symm

theorem rotate_det_norm {n:ℕ}(u:Vec (Fin n)≃ₗᵢ[ℂ]Vec (Fin n))(A:Matrix (Fin n) (Fin n) ℂ):
    ‖(Matrix.of (rotateRows u A)).det‖=‖A.det‖:=by
  have eq:Matrix.of (rotateRows u A)=A*(axes u)ᵀ:=by
    apply Matrix.ext;intro i j
    change action u (A i) j=_;rw [action_mulVec,Matrix.mulVec,Matrix.mul_apply];simp [dotProduct,mul_comm]
  have unit:=Matrix.det_of_mem_unitary (u.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin n) ℂ) (EuclideanSpace.basisFun (Fin n) ℂ))
  have mag:‖(axes u).det‖=1:=by
    have h:=unit.2
    change (axes u).det*star (axes u).det=1 at h
    have v:=congrArg norm h;simp only [norm_mul,norm_star,norm_one] at v
    nlinarith [norm_nonneg (axes u).det]
  rw [eq,Matrix.det_mul,Matrix.det_transpose,norm_mul,mag,mul_one]

theorem append_axis {n:ℕ}(q:ℂ)(Y:Rows n (n+1)):
    (appendRow (Pi.single 0 q) Y).det=q*(Matrix.of (minorTail Y)).det:=by
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (0:Fin (n+1))]
  · simp [appendRow,Matrix.submatrix,Fin.zero_succAbove];left;rfl
  · intro j _ ne;simp [appendRow,Pi.single_eq_of_ne ne]
  · simp

theorem rotate_append{n:ℕ}(u:Vec (Fin (n+1))≃ₗᵢ[ℂ]Vec (Fin (n+1)))
    (x:Fin (n+1)→ℂ)(Y:Rows n (n+1)):
    Matrix.of (rotateRows u (appendRow x Y))=appendRow (action u x) (rotateRows u Y):=by
  apply Matrix.ext;intro i j;refine Fin.cases ?_ (fun t↦?_) i <;> rfl
#print axioms rows_rotate_law
#print axioms splitRows_law
#print axioms rotate_det_norm
#print axioms append_axis
end AdS5CFT4.Moduli.LLM.Ginibre
