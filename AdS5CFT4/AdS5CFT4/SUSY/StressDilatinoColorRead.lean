import AdS5CFT4.SUSY.StressDilatinoThreeQ
/-! Literal finite-color evaluation of the Q³ descendant. The
self-dual bosonic component has central complex entries; the
single fermion can have genuine exterior-algebra entries (any
complex algebra). Its color trace is the coefficient of
Tr(F01 λ0 − F00 λ1), not a fitted bilinear. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix
open scoped TensorProduct
variable {A:Type*}[Ring A][Algebra ℂ A]
abbrev MatA(N:ℕ)(A:Type*):=Matrix (Fin N) (Fin N) A

def scalarEmbed{N:ℕ}(X:MatA N ℂ):MatA N A:=X.map (algebraMap ℂ A)
def dilBosRead{N:ℕ}(X:Fin 2→MatA N ℂ):Fock→ₗ[ℂ]MatA N A:=
  (coordinate (dilFOcc 0 0)).smulRight (scalarEmbed (X 0))+
  (coordinate (dilFOcc 0 1)).smulRight (scalarEmbed (X 1))
def dilFermRead{N:ℕ}(ferm:Fin 2→MatA N A):Fock→ₗ[ℂ]MatA N A:=
  (coordinate (tenOcc true 0)).smulRight (ferm 0)+
  (coordinate (tenOcc true 1)).smulRight (ferm 1)
lemma dil_fields_distinct:dilFOcc 0 0≠dilFOcc 0 1:=by
  intro E
  have H:=congrArg (fun p:Occupation=>p.1 (.inl 1)) E
  simp [dilFOcc,aStep,Finsupp.add_apply,Finsupp.single_apply] at H
lemma dil_fermions_distinct:tenOcc true 0≠tenOcc true 1:=by
  intro E
  have H:=congrArg (fun p:Occupation=>p.1 (.inl 1)) E
  simp [tenOcc,aStep,Finsupp.single_apply] at H
lemma dil_field_ferm_distinct(i j k:Fin 2):dilFOcc i j≠tenOcc true k:=by
  intro E
  have H:=congrArg (fun p:Occupation=>p.2.card) E
  simp [dilFOcc,tenOcc,leftLabels] at H

lemma dil_read_F00{N:ℕ}(X:Fin 2→MatA N ℂ):
    (dilBosRead (A:=A) X) (field 0 0)=scalarEmbed (X 0):=by
  change dilBosRead X (basis (dilFOcc 0 0))=_
  simp [dilBosRead,LinearMap.smulRight_apply,coord_read,dil_fields_distinct,dil_fields_distinct.symm]
lemma dil_read_F01{N:ℕ}(X:Fin 2→MatA N ℂ):
    (dilBosRead (A:=A) X) (field 0 1)=scalarEmbed (X 1):=by
  change dilBosRead X (basis (dilFOcc 0 1))=_
  simp [dilBosRead,LinearMap.smulRight_apply,coord_read,dil_fields_distinct,dil_fields_distinct.symm]
lemma dil_read_bos_odd{N:ℕ}(X:Fin 2→MatA N ℂ)(i:Fin 2):
    (dilBosRead (A:=A) X) (dilLetter i)=0:=by
  simp [dilBosRead,dilLetter,LinearMap.smulRight_apply,coord_read,dil_field_ferm_distinct,Ne.symm (dil_field_ferm_distinct _ _ _)]
lemma dil_read_ferm_even{N:ℕ}(ferm:Fin 2→MatA N A)(i j:Fin 2):
    dilFermRead ferm (field i j)=0:=by
  change dilFermRead ferm (basis (dilFOcc i j))=0
  simp [dilFermRead,LinearMap.smulRight_apply,coord_read,dil_field_ferm_distinct,Ne.symm (dil_field_ferm_distinct _ _ _)]
lemma dil_read_ferm{N:ℕ}(ferm:Fin 2→MatA N A)(i:Fin 2):
    dilFermRead ferm (dilLetter i)=ferm i:=by
  fin_cases i <;>simp [dilFermRead,dilLetter,LinearMap.smulRight_apply,coord_read,dil_fermions_distinct,dil_fermions_distinct.symm]

lemma trace_even_odd_cyclic{N:ℕ}(X:MatA N ℂ)(Y:MatA N A):
    Matrix.trace (scalarEmbed X*Y)=Matrix.trace (Y*scalarEmbed X):=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,scalarEmbed,Matrix.map_apply]
  calc
    _=∑i,∑j,Y j i*algebraMap ℂ A (X i j):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      exact (Algebra.commutes (X i j) (Y j i))
    _=_:=Finset.sum_comm

def dilBilinear{N:ℕ}(X:Fin 2→MatA N ℂ)(ferm:Fin 2→MatA N A):Fock→ₗ[ℂ]Fock→ₗ[ℂ]A where
  toFun u:=
    {toFun:=fun v=>(dilBosRead X u*dilFermRead ferm v+dilFermRead ferm u*dilBosRead X v).trace
     map_add':=by intro v w;simp [map_add,mul_add,Matrix.trace_add] <;>abel
     map_smul':=by intro z v;simp [map_smul,mul_smul_comm,Matrix.trace_smul,smul_add]}
  map_add' u v:=by
    apply LinearMap.ext;intro w
    change (dilBosRead X (u+v)*dilFermRead ferm w+dilFermRead ferm (u+v)*dilBosRead X w).trace=
      (dilBosRead X u*dilFermRead ferm w+dilFermRead ferm u*dilBosRead X w).trace+
      (dilBosRead X v*dilFermRead ferm w+dilFermRead ferm v*dilBosRead X w).trace
    simp only [map_add,add_mul,Matrix.trace_add,LinearMap.add_apply]
    abel
  map_smul' z u:=by
    apply LinearMap.ext;intro w
    change (dilBosRead X (z•u)*dilFermRead ferm w+dilFermRead ferm (z•u)*dilBosRead X w).trace=
      z • (dilBosRead X u*dilFermRead ferm w+dilFermRead ferm u*dilBosRead X w).trace
    simp only [map_smul,smul_mul_assoc,←smul_add,Matrix.trace_smul,LinearMap.smul_apply]

def dilPhysicalRead{N:ℕ}(X:Fin 2→MatA N ℂ)(ferm:Fin 2→MatA N A):DoubleFock→ₗ[ℂ]A:=
  TensorProduct.lift (dilBilinear X ferm)
lemma dil_pair_read{N:ℕ}(X:Fin 2→MatA N ℂ)(ferm:Fin 2→MatA N A)(u v:Fock):
    dilPhysicalRead X ferm (u ⊗ₜ[ℂ] v)=(dilBosRead X u*dilFermRead ferm v+dilFermRead ferm u*dilBosRead X v).trace:=by
  simp [dilPhysicalRead,dilBilinear]

theorem actual_dilatino_F_lambda{N:ℕ}(X:Fin 2→MatA N ℂ)(ferm:Fin 2→MatA N A):
    dilPhysicalRead X ferm dilatinoQ3=((2:ℂ)*dilPhase) •
      ((scalarEmbed (X 1)*ferm 0).trace-(scalarEmbed (X 0)*ferm 1).trace):=by
  rw [actual_dilatino_Q3]
  simp only [map_smul,map_add,map_sub,dil_pair_read,dil_read_F00,dil_read_F01,dil_read_bos_odd,dil_read_ferm_even,
    dil_read_ferm,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,trace_even_odd_cyclic]
  rw [mul_smul,two_smul]
  simp only [smul_add,smul_sub]
  abel

#print axioms actual_dilatino_F_lambda
end AdS5CFT4.SUSY.Singleton.Stress
