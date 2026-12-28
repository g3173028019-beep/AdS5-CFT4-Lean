import AdS5CFT4.Protected.FourBPSWordBracket
/-! Actual Lorentz SU(2) bosonic oscillator bracket with each
selected physical supercharge. The same-chirality two spin
components are an exterior doublet, not a symmetric spin-one
pair; no spin label is assigned from the desired KK match. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false

def fermAction(ch:Bool):Op:=if ch then fAnnih 1 else fCreate 2
def spinOp(ch:Bool)(i j:Fin 2):Op:=bCreate (spinLabel ch i)*bAnnih (spinLabel ch j)
lemma active_read(ch:Bool)(s:Fin 2):activeQ ch s=bCreate (spinLabel ch s)*fermAction ch:=by
 cases ch <;>rfl
lemma ferm_create_comm(ch:Bool)(b:BI):bCreate b*fermAction ch=fermAction ch*bCreate b:=by
 cases ch
 · exact bos_ferm_C_C _ _
 · exact bos_ferm_C_A _ _
lemma ferm_annih_comm(ch:Bool)(b:BI):bAnnih b*fermAction ch=fermAction ch*bAnnih b:=by
 cases ch
 · exact bos_ferm_A_C _ _
 · exact bos_ferm_A_A _ _
lemma spin_even(ch:Bool)(i j:Fin 2):spinOp ch i j*parityOp=parityOp*spinOp ch i j:=by
 unfold spinOp
 rw [mul_assoc,←parity_bAnnih,←mul_assoc,←parity_bCreate,mul_assoc]
lemma active_odd(ch:Bool)(s:Fin 2):parityOp*activeQ ch s= -(activeQ ch s*parityOp):=by
 rw [active_read,←mul_assoc,parity_bCreate,mul_assoc]
 have H:parityOp*fermAction ch= -(fermAction ch*parityOp):=by
   cases ch
   · exact parity_fCreate _
   · exact parity_fAnnih _
 rw [H]
 apply LinearMap.ext
 intro v
 simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]
lemma active_local_square(ch:Bool)(s:Fin 2):activeQ ch s*activeQ ch s=0:=by
 have F:fermAction ch*fermAction ch=0:=by
   have E:fermAction ch*fermAction ch+fermAction ch*fermAction ch=0:=by
     cases ch
     · exact ferm_create_anti _ _
     · exact ferm_annih_anti _ _
   have T:(2:ℂ) • (fermAction ch*fermAction ch)=0:=by rw [two_smul,E]
   exact (smul_eq_zero.mp T).resolve_left (by norm_num)
 rw [active_read]
 calc
   _=bCreate (spinLabel ch s)*(fermAction ch*bCreate (spinLabel ch s))*fermAction ch:=by noncomm_ring
   _=bCreate (spinLabel ch s)*bCreate (spinLabel ch s)*(fermAction ch*fermAction ch):=by
     rw [←ferm_create_comm];noncomm_ring
   _=0:=by rw [F,mul_zero]

lemma spin_label_eq(ch d:Bool)(i j:Fin 2):spinLabel ch i=spinLabel d j↔ch=d∧i=j:=by
 cases ch <;>cases d <;>simp [spinLabel]

theorem actual_spin_singleton_bracket(ch d:Bool)(i j s:Fin 2):
 spinOp ch i j*activeQ d s-activeQ d s*spinOp ch i j=
 if ch=d∧j=s then activeQ ch i else 0:=by
 unfold spinOp
 rw [active_read d s]
 have C:=bos_CCR (spinLabel ch j) (spinLabel d s)
 have swap:(bCreate (spinLabel d s)*fermAction d)*(bCreate (spinLabel ch i)*bAnnih (spinLabel ch j))=
   ((bCreate (spinLabel ch i)*bCreate (spinLabel d s))*bAnnih (spinLabel ch j))*fermAction d:=by
   calc
     _=bCreate (spinLabel d s)*((fermAction d*bCreate (spinLabel ch i))*bAnnih (spinLabel ch j)):=by noncomm_ring
     _=bCreate (spinLabel d s)*((bCreate (spinLabel ch i)*fermAction d)*bAnnih (spinLabel ch j)):=by rw [←ferm_create_comm]
     _=bCreate (spinLabel d s)*(bCreate (spinLabel ch i)*(fermAction d*bAnnih (spinLabel ch j))):=by noncomm_ring
     _=bCreate (spinLabel d s)*(bCreate (spinLabel ch i)*(bAnnih (spinLabel ch j)*fermAction d)):=by rw [←ferm_annih_comm]
     _=(bCreate (spinLabel d s)*bCreate (spinLabel ch i))*(bAnnih (spinLabel ch j)*fermAction d):=by noncomm_ring
     _=_:=by rw [bos_create_comm (spinLabel d s) (spinLabel ch i)];noncomm_ring
 rw [swap]
 calc
   _=bCreate (spinLabel ch i)*(bAnnih (spinLabel ch j)*bCreate (spinLabel d s)-
     bCreate (spinLabel d s)*bAnnih (spinLabel ch j))*fermAction d:=by
       apply LinearMap.ext
       intro v
       simp only [Module.End.mul_apply,LinearMap.sub_apply,map_sub]
   _=_:=by
     rw [C]
     by_cases h:ch=d∧j=s
     · rcases h with ⟨rfl,rfl⟩;simp [active_read]
     · have H:spinLabel ch j≠spinLabel d s:=fun E=>h ((spin_label_eq ch d j s).mp E)
       simp [H,h]

def Wspin(ch:Bool)(i j:Fin 2):WOp 4:=wordEven 4 (spinOp ch i j)
def Wq(ch:Bool)(s:Fin 2):WOp 4:=wordOdd 4 (activeQ ch s)

lemma wordOdd_zero(n:ℕ):wordOdd n 0=0:=by simp [wordOdd,odd_site_zero]
theorem actual_spin_word_bracket(ch d:Bool)(i j s:Fin 2):
 Wspin ch i j*Wq d s-Wq d s*Wspin ch i j=
 if ch=d∧j=s then Wq ch i else 0:=by
 unfold Wspin Wq
 rw [word_even_odd_bracket 4 _ _ (spin_even ch i j),actual_spin_singleton_bracket]
 split_ifs <;>simp [wordOdd_zero]
theorem actual_word_Qsquare(ch:Bool)(s:Fin 2):Wq ch s*Wq ch s=0:=
 actual_word_odd_square 4 _ (active_odd ch s) (active_local_square ch s)

#print axioms actual_spin_singleton_bracket
#print axioms actual_spin_word_bracket
#print axioms actual_word_Qsquare
end AdS5CFT4.Protected.FourBPS
