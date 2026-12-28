import AdS5CFT4.Protected.SO6ColorCompleteness
import AdS5CFT4.Protected.FlavorWickWords
/-! True weighted four-letter trace packets in the actual
independent generator Gaussian coordinates. The color coefficient
can be ANY tensor; exact flavor matching follows from the original
measured Wick sewing, with no planar or distinct-index assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open MvPolynomial Finset
open AdS5CFT4.Protected.FlavorWick
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {σ ι:Type*}[Fintype σ][Fintype ι][DecidableEq σ][DecidableEq ι]{n:ℕ}
abbrev Colors(ι:Type*)(n:ℕ):=Fin n→ι

def jointWord(f:Fin n→σ)(u:Colors ι n):P σ ι:=∏i:Fin n,x (f i) (u i)
def weightedPacket(f:Fin n→σ)(A:Colors ι n→ℂ):P σ ι:=∑u:Colors ι n,C (A u)*jointWord f u

lemma actual_joint_pair(f g:Fin n→σ)(u v:Colors ι n):
 Gaussian.inner (jointWord f u) (jointWord g v)=
 (sew (fun i=>(g i,v i)) (fun i=>(f i,u i)):ℂ):=by
 unfold Gaussian.inner jointWord x
 simp only [map_prod,eval_X]
 simpa only [map_prod] using actual_sewing (fun i=>(g i,v i)) (fun i=>(f i,u i))

lemma joint_match(f g:Fin n→σ)(u v:Colors ι n)(p:Equiv.Perm (Fin n)):
 ((fun i=>(g i,v i))∘p=(fun i=>(f i,u i)))↔g∘p=f ∧ v∘p=u:=by
 constructor
 · intro E
   exact ⟨funext (fun i=>congrArg Prod.fst (congrFun E i)),
          funext (fun i=>congrArg Prod.snd (congrFun E i))⟩
 · rintro ⟨F,U⟩;funext i
   exact Prod.ext (congrFun F i) (congrFun U i)

lemma color_match(p:Equiv.Perm (Fin n))(u v:Colors ι n):
 v∘p=u↔v=u∘p.symm:=by
 constructor
 · intro H
   funext i
   have J:=congrFun H (p.symm i)
   simpa [Function.comp_def] using J
 · rintro rfl;funext i;simp [Function.comp_def]

theorem actual_weighted_packet(f g:Fin n→σ)(A B:Colors ι n→ℂ):
 Gaussian.inner (weightedPacket f A) (weightedPacket g B)=
   ∑p:Equiv.Perm (Fin n),if g∘p=f then ∑u:Colors ι n,conj (A u)*B (u∘p.symm) else 0:=by
 unfold weightedPacket
 simp only [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,actual_joint_pair,sew,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 simp_rw [mul_sum]
 let W (u v:Colors ι n)(p:Equiv.Perm (Fin n)):ℂ:=
   B v*(conj (A u)*(if (fun i=>(g i,v i))∘p=(fun i=>(f i,u i)) then 1 else 0))
 change (∑v:Colors ι n,∑u:Colors ι n,∑p:Equiv.Perm (Fin n),W u v p)=_
 have E:(∑v:Colors ι n,∑u:Colors ι n,∑p:Equiv.Perm (Fin n),W u v p)=
   ∑p:Equiv.Perm (Fin n),∑u:Colors ι n,∑v:Colors ι n,W u v p:=by
   calc
    _ = (∑v:Colors ι n,∑p:Equiv.Perm (Fin n),∑u:Colors ι n,W u v p) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = (∑p:Equiv.Perm (Fin n),∑v:Colors ι n,∑u:Colors ι n,W u v p) := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
 rw [E]
 unfold W
 apply sum_congr rfl;intro p _
 by_cases H:g∘p=f
 · rw [if_pos H]
   simp_rw [joint_match,H,true_and,color_match,mul_ite,mul_one,mul_zero]
   apply sum_congr rfl;intro u _
   simp [mul_comm]
 · rw [if_neg H]
   simp [joint_match,H]

#print axioms actual_weighted_packet
end AdS5CFT4.Protected.RectangularGram
