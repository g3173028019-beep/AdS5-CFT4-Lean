import AdS5CFT4.Perturbative.BCFWSuperShift
/-! # Actual integration over the four internal Grassmann generators.
The anti-MHV three-point odd delta is the exterior wedge of the four
linear forms η_P^A−F^A where F lies in the original external space.
Prove that multiplying by this literal kernel and contracting all
four internal Grassmann generators really substitutes η_P=F in a
multileg MHV eight-form. No formal commuting odd symbols. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW.Berezin
open Finset AdS5CFT4.SUSY
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
abbrev W (V:Type*):=V×RVector
abbrev A (V:Type*) [AddCommGroup V] [Module ℂ V]:=ExteriorAlgebra ℂ (W V)
def X (F:Fin 4→V) (a:Fin 4):W V:=(-F a,Pi.single a 1)
def D (F:Fin 4→V):A V:=ExteriorAlgebra.ιMulti ℂ 4 (X F)
def substGen (F:Fin 4→V) (w:W V):W V:=(w.1+∑a:Fin 4,w.2 a•F a,0)
theorem remainder (F:Fin 4→V) (w:W V):
    w-substGen F w=∑a:Fin 4,w.2 a•X F a:=by
  apply Prod.ext
  · simp only [substGen,X,Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,smul_neg,sum_neg_distrib]
    abel
  · ext a
    simp [substGen,X,Prod.snd_sum,Pi.single_apply]
theorem D_commute (F:Fin 4→V) (w:W V):
    D F*ExteriorAlgebra.ι ℂ w=ExteriorAlgebra.ι ℂ w*D F:=by
  unfold D
  symm
  rw [ExteriorAlgebra.ι_mul_ιMulti_anticomm,show ((-1:ℤˣ)^4)=1 by decide,one_smul]
theorem D_annihilate (F:Fin 4→V) (a:Fin 4):
    D F*ExteriorAlgebra.ι ℂ (X F a)=0:=by
  rw [D_commute,D,ExteriorAlgebra.ιMulti_apply]
  exact ExteriorAlgebra.ι_mul_prod_list (R:=ℂ) (X F) a
theorem replaceOne (F:Fin 4→V) (w:W V):
    D F*ExteriorAlgebra.ι ℂ w=D F*ExteriorAlgebra.ι ℂ (substGen F w):=by
  apply sub_eq_zero.mp
  rw [←mul_sub,←map_sub,remainder,map_sum,mul_sum]
  apply sum_eq_zero
  intro a _
  rw [map_smul,mul_smul_comm,D_annihilate,smul_zero]
theorem replaceMulti (F:Fin 4→V) {r:ℕ} (w:Fin r→W V):
    D F*ExteriorAlgebra.ιMulti ℂ r w=
      D F*ExteriorAlgebra.ιMulti ℂ r (fun i=>substGen F (w i)):=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,←mul_assoc,replaceOne]
    rw [D_commute,mul_assoc]
    rw [ih (Matrix.vecTail w),←mul_assoc,←D_commute,mul_assoc]
    rfl
def cov (a:Fin 4):Module.Dual ℂ (W V):=
  (LinearMap.proj a).comp (LinearMap.snd ℂ V RVector)
def contract (a:Fin 4) (P:A V):A V:=CliffordAlgebra.contractLeft (cov a) P
theorem cov_X (F:Fin 4→V) (a b:Fin 4):
    cov a (X F b)=if b=a then 1 else 0:=by
  simp [cov,X,Pi.single_apply,eq_comm]
theorem cov_subst (F:Fin 4→V) (a:Fin 4) (w:W V):cov a (substGen F w)=0:=by rfl
theorem killed_multi (F:Fin 4→V) (a:Fin 4) {r:ℕ} (w:Fin r→W V):
    contract a (ExteriorAlgebra.ιMulti ℂ r (fun i=>substGen F (w i)))=0:=by
  induction r with
  | zero=>simp [contract]
  | succ r ih=>
    unfold contract
    rw [ExteriorAlgebra.ιMulti_succ_apply,CliffordAlgebra.contractLeft_ι_mul,cov_subst,zero_smul]
    have H:=ih (Matrix.vecTail w)
    unfold contract at H
    have T:Matrix.vecTail (fun i=>substGen F (w i))=(fun i=>substGen F (Matrix.vecTail w i)):=rfl
    rw [T,H,mul_zero,sub_zero]
def read4 (P:A V):A V:=contract 3 (contract 2 (contract 1 (contract 0 P)))
theorem D_explicit (F:Fin 4→V):
    D F=ExteriorAlgebra.ι ℂ (X F 0)*(ExteriorAlgebra.ι ℂ (X F 1)*
      (ExteriorAlgebra.ι ℂ (X F 2)*ExteriorAlgebra.ι ℂ (X F 3))) :=by
  unfold D
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ]
theorem read_external (F:Fin 4→V) (P:A V) (H:∀a,contract a P=0):
    read4 (D F*P)=P:=by
  rw [D_explicit]
  simp only [read4,mul_assoc,contract]
  simp [CliffordAlgebra.contractLeft_ι_mul,cov_X,show ∀a:Fin 4,CliffordAlgebra.contractLeft (cov a) P=0 from H]
theorem actual_sewing (F:Fin 4→V) {r:ℕ} (w:Fin r→W V):
    read4 (D F*ExteriorAlgebra.ιMulti ℂ r w)=
      ExteriorAlgebra.ιMulti ℂ r (fun i=>substGen F (w i)):=by
  rw [replaceMulti]
  exact read_external F _ (fun a=>killed_multi F a w)
end AdS5CFT4.Perturbative.BCFW.Berezin
#print axioms AdS5CFT4.Perturbative.BCFW.Berezin.actual_sewing
