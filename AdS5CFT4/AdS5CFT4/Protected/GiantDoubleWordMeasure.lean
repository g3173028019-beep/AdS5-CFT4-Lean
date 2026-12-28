import AdS5CFT4.Protected.GiantDoubleCofactorCovariance
import AdS5CFT4.Protected.FlavorWickWords
import AdS5CFT4.Perturbative.BargmannTransport
/-! Three independent genuine matrix flavors A,B,C. The two
marked packets are (AB,C) and (AC,B). Every physical flavor
occurs once, so the actual full finite-color Gaussian pairing
fixes each flavor endpoint; no factorization of compound words
or planar limit is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial
open AdS5CFT4.Protected.FlavorWick (sew actual_sewing)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

abbrev WEdge(N:ℕ):=Fin 3×Exterior.Edge N
abbrev WP(N:ℕ):=MvPolynomial (WEdge N) ℂ
def paint(c:Fin 3→Exterior.Edge N):Fin 3→WEdge N:=fun i=>(i,c i)
def lineWord(c:Fin 3→Exterior.Edge N):WP N:=∏i:Fin 3,X (paint c i)

lemma one_sewing(c d:Fin 3→Exterior.Edge N):sew (paint c) (paint d)=if c=d then 1 else 0:=by
 unfold sew
 rw [sum_eq_single 1]
 · have E:paint c∘(1:Equiv.Perm (Fin 3))=paint d↔c=d:=by
     constructor
     · intro h;funext i;exact congrArg Prod.snd (congrFun h i)
     · rintro rfl;rfl
   by_cases h:c=d
   · rw [if_pos h,if_pos (E.mpr h)]
   · rw [if_neg h,if_neg (fun q=>h (E.mp q))]
 · intro p hp ne
   have E:paint c∘p≠paint d:=by intro h;apply ne;apply Equiv.ext;intro i;exact congrArg Prod.fst (congrFun h i)
   simp [E]
 · simp

theorem line_Gram(c d:Fin 3→Exterior.Edge N):
 Gaussian.inner (lineWord c) (lineWord d)=if c=d then 1 else 0:=by
 have E(c:Fin 3→Exterior.Edge N)(X:WEdge N→ℂ):eval X (lineWord c)=∏i:Fin 3,X (paint c i):=by simp [lineWord]
 simp_rw [Gaussian.inner,E]
 rw [actual_sewing,one_sewing]
 by_cases h:c=d
 · simp [h]
 · simp [h,Ne.symm h]

def qPacket(e f:Exterior.Edge N):WP N:=∑g:I N,lineWord ![(e.1,g),(g,e.2),f]
def rPacket(e f:Exterior.Edge N):WP N:=∑g:I N,lineWord ![(e.1,g),f,(g,e.2)]
def crossColumn(e f:Exterior.Edge N):Exterior.Edge N×Exterior.Edge N:=((e.1,f.2),(f.1,e.2))

lemma same_packet_conditions(e f E F:Exterior.Edge N)(g h:I N):
 (![ (e.1,g),(g,e.2),f ]:Fin 3→Exterior.Edge N)=![ (E.1,h),(h,E.2),F ]↔
 e=E∧f=F∧g=h:=by
 simp only [funext_iff,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Fin.forall_fin_zero,Prod.ext_iff]
 tauto

lemma second_packet_conditions(e f E F:Exterior.Edge N)(g h:I N):
 (![ (e.1,g),f,(g,e.2) ]:Fin 3→Exterior.Edge N)=![ (E.1,h),F,(h,E.2) ]↔
 e=E∧f=F∧g=h:=by
 simp only [funext_iff,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Fin.forall_fin_zero,Prod.ext_iff]
 tauto

lemma crossed_packet_conditions(e f E F:Exterior.Edge N)(g h:I N):
 (![ (e.1,g),(g,e.2),f ]:Fin 3→Exterior.Edge N)=![ (E.1,h),F,(h,E.2) ]↔
 (E,F)=crossColumn e f∧g=f.1∧h=f.1:=by
 simp only [funext_iff,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Fin.forall_fin_zero,Prod.ext_iff,crossColumn]
 aesop

theorem q_Gram(e f E F:Exterior.Edge N):
 Gaussian.inner (qPacket e f) (qPacket E F)=if e=E∧f=F then (N:ℂ) else 0:=by
 unfold qPacket
 rw [inner_sum_left]
 simp_rw [inner_sum_right,line_Gram,same_packet_conditions]
 by_cases H:e=E∧f=F
 · simp [H.1,H.2]
 · have K(g h:I N):¬(e=E∧f=F∧g=h):=fun J=>H ⟨J.1,J.2.1⟩
   simp [K,H]

theorem r_Gram(e f E F:Exterior.Edge N):
 Gaussian.inner (rPacket e f) (rPacket E F)=if e=E∧f=F then (N:ℂ) else 0:=by
 unfold rPacket
 rw [inner_sum_left]
 simp_rw [inner_sum_right,line_Gram,second_packet_conditions]
 by_cases H:e=E∧f=F
 · simp [H.1,H.2]
 · have K(g h:I N):¬(e=E∧f=F∧g=h):=fun J=>H ⟨J.1,J.2.1⟩
   simp [K,H]

theorem exchange_Gram(e f E F:Exterior.Edge N):
 Gaussian.inner (qPacket e f) (rPacket E F)=if (E,F)=crossColumn e f then 1 else 0:=by
 unfold qPacket rPacket
 rw [inner_sum_left]
 simp_rw [inner_sum_right,line_Gram,crossed_packet_conditions]
 by_cases H:(E,F)=crossColumn e f
 · rw [if_pos H,sum_eq_single f.1]
   · simp [H]
   · intro g _ ne;simp [H,ne]
   · simp
 · simp [H]

#print axioms q_Gram
#print axioms r_Gram
#print axioms exchange_Gram
end AdS5CFT4.Protected.GiantCofactor
