import AdS5CFT4.Protected.GlobalQuarticFock
/-! Actual two distinct bosonic species in occupation coordinates.
The selected matrix element of the literal normal-ordered A² B
has exactly one surviving word from |2,0> to |0,1>, including
its √2 canonical oscillator coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real Finset
open scoped BigOperators

abbrev State2:=ℕ×ℕ→ℝ
def stateBasis(m n:ℕ):State2:=fun x=>if x=(m,n) then 1 else 0
def aA(f:State2):State2:=fun x=>sqrt ((x.1:ℝ)+1)*f (x.1+1,x.2)
def adA(f:State2):State2:=fun x=>if x.1=0 then 0 else sqrt x.1*f (x.1-1,x.2)
def aB(f:State2):State2:=fun x=>sqrt ((x.2:ℝ)+1)*f (x.1,x.2+1)
def adB(f:State2):State2:=fun x=>if x.2=0 then 0 else sqrt x.2*f (x.1,x.2-1)

lemma aA_adB_comm(f:State2):aA (adB f)=adB (aA f):=by
 funext x
 by_cases h:x.2=0 <;>simp [aA,adB,h] <;>ring
lemma aA_aB_comm(f:State2):aA (aB f)=aB (aA f):=by
 funext x;simp [aA,aB];ring
lemma adA_aB_comm(f:State2):adA (aB f)=aB (adA f):=by
 funext x
 by_cases h:x.1=0 <;>simp [adA,aB,h] <;>ring
lemma adA_adB_comm(f:State2):adA (adB f)=adB (adA f):=by
 funext x
 by_cases h:x.1=0 <;>by_cases j:x.2=0 <;>simp [adA,adB,h,j] <;>ring

def normalAA(b c:Bool)(f:State2):State2:=
 if b&&c then adA (adA f) else if b||c then adA (aA f) else aA (aA f)

def normalWord(c:Bool×Bool×Bool)(f:State2):State2:=
 if c.2.2 then adB (normalAA c.1 c.2.1 f) else aB (normalAA c.1 c.2.1 f)

def normalAAB(f:State2):State2:=fun x=>∑c:Bool×Bool×Bool,normalWord c f x
def read2(m n:ℕ)(f:State2):ℝ:=∑'i:ℕ,∑'j:ℕ,stateBasis m n (i,j)*f (i,j)

theorem actual_read2(m n:ℕ)(f:State2):read2 m n f=f (m,n):=by
 unfold read2
 rw [tsum_eq_single m,tsum_eq_single n]
 · simp [stateBasis]
 · intro b hb;simp [stateBasis,hb]
 · intro a ha;simp [stateBasis,ha]

theorem true_cubic_transition:
 read2 0 1 (normalAAB (stateBasis 2 0))=sqrt 2:=by
 rw [actual_read2,normalAAB,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
 norm_num [normalWord,normalAA,aA,adA,aB,adB,stateBasis]

#print axioms true_cubic_transition
end AdS5CFT4.Protected.GlobalCubicExchange
