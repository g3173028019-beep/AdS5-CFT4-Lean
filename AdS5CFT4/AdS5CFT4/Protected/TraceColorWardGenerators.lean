import AdS5CFT4.Protected.QuarticShortSPODictionary
import AdS5CFT4.Protected.HolomorphicInvariantTraceRing

/-! Actual left and right infinitesimal color changes of the
holomorphic matrix variables. Their equality on every original
trace word follows from the true matrix-power derivative, and on
the full compact-invariant homogeneous ring by the earlier equality
of that ring with literal trace span. This is the finite-color Ward
identity, not an assumption on a chosen Schur state. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr mat derivative_trace)
open AdS5CFT4.Protected.SingleParticle
open scoped Classical
variable {N:ℕ}

def leftColor(a b:Fin N):P N→ₗ[ℂ]P N where
 toFun F:=∑i:Fin N,X (a,i)*pderiv (b,i) F
 map_add' F G:=by simp only [map_add,mul_add,sum_add_distrib]
 map_smul' c F:=by
  simp only [smul_eq_C_mul,RingHom.id_apply,pderiv_C_mul,mul_sum]
  apply sum_congr rfl;intro i hi;ring

def rightColor(a b:Fin N):P N→ₗ[ℂ]P N where
 toFun F:=∑i:Fin N,X (i,b)*pderiv (i,a) F
 map_add' F G:=by simp only [map_add,mul_add,sum_add_distrib]
 map_smul' c F:=by
  simp only [smul_eq_C_mul,RingHom.id_apply,pderiv_C_mul,mul_sum]
  apply sum_congr rfl;intro i hi;ring

lemma leftColor_product(a b:Fin N)(F G:P N):
 leftColor a b (F*G)=leftColor a b F*G+F*leftColor a b G:=by
 change (∑i:Fin N,X (a,i)*pderiv (b,i) (F*G))=(∑i:Fin N,X (a,i)*pderiv (b,i) F)*G+F*(∑i:Fin N,X (a,i)*pderiv (b,i) G)
 rw [sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i hi;rw [pderiv_mul];ring
lemma rightColor_product(a b:Fin N)(F G:P N):
 rightColor a b (F*G)=rightColor a b F*G+F*rightColor a b G:=by
 change (∑i:Fin N,X (i,b)*pderiv (i,a) (F*G))=(∑i:Fin N,X (i,b)*pderiv (i,a) F)*G+F*(∑i:Fin N,X (i,b)*pderiv (i,a) G)
 rw [sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i hi;rw [pderiv_mul];ring

lemma leftColor_X(a b c d:Fin N):leftColor a b (X (c,d))=if b=c then X (a,d) else 0:=by
 change (∑i:Fin N,X (a,i)*pderiv (b,i) (X (c,d)))=_
 by_cases h:b=c
 · subst c
   rw [sum_eq_single d]
   · simp [pderiv_X]
   · intro i hi hne;simp [pderiv_X,Pi.single_apply,hne,Ne.symm hne]
   · simp
 · simp [pderiv_X,Pi.single_apply,h,Ne.symm h]

lemma left_eq_right_trace(a b:Fin N)(k:ℕ)(hk:0<k):leftColor a b (tr N k)=rightColor a b (tr N k):=by
 obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
 change (∑i:Fin N,X (a,i)*pderiv (b,i) (tr N (k+1)))=(∑i:Fin N,X (i,b)*pderiv (i,a) (tr N (k+1)))
 simp_rw [derivative_trace,nsmul_eq_mul]
 have L(i:Fin N):X (a,i)*(((k+1:ℕ):P N)*(mat N^k) i b)=((k+1:ℕ):P N)*(mat N a i*(mat N^k) i b):=by unfold mat;ring
 have R(i:Fin N):X (i,b)*(((k+1:ℕ):P N)*(mat N^k) a i)=((k+1:ℕ):P N)*((mat N^k) a i*mat N i b):=by unfold mat;ring
 simp_rw [L,R,←mul_sum]
 change ((k+1:ℕ):P N)*(mat N*mat N^k) a b=((k+1:ℕ):P N)*(mat N^k*mat N) a b
 rw [←pow_succ',←pow_succ]

lemma left_eq_right_word(a b:Fin N)(ks:List ℕ)(hp:∀k∈ks,0<k):
 leftColor a b (word N ks)=rightColor a b (word N ks):=by
 induction ks with
 | nil=>simp [word,leftColor,rightColor]
 | cons k ks IH=>
  rw [word_cons,leftColor_product,rightColor_product,left_eq_right_trace a b k (hp k (by simp)),IH (fun j hj=>hp j (by simp [hj]))]

theorem actual_color_Ward(a b:Fin N){p:ℕ}(F:P N)(hd:F.IsHomogeneous p)(H:invariantU F):
 leftColor a b F=rightColor a b F:=by
 have h:F∈wordSpan N p:=(full_invariant_ring F).mpr ⟨hd,H⟩
 have E:wordSpan N p≤LinearMap.ker (leftColor a b-rightColor a b):=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hs,rfl⟩
  change leftColor a b (word N ks)-rightColor a b (word N ks)=0
  rw [left_eq_right_word a b ks hp,sub_self]
 exact sub_eq_zero.mp (E h)

#print axioms actual_color_Ward
end AdS5CFT4.Protected.OneBridge
