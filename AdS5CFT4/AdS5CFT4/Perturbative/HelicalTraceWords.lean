import AdS5CFT4.Perturbative.HelicalProjectedLimit
import AdS5CFT4.Perturbative.TextureColorPacket
/-! # Real cyclic single-trace words for the fixed-spin helix
Identify the ordered Bool row on which the XXX R matrix acts with the
actual two-letter single-trace coordinates. The entire sitewise phase
differing between the two conventions is independent of the color word. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.TraceWords
open Complex Finset XXX CircularCurve MagnonRep Texture
open scoped Topology BigOperators ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def readRow:(n:ℕ)→(Fin n→Bool)≃Row n
  | 0=>Equiv.ofUnique (Fin 0→Bool) Unit
  | n+1=>(Fin.consEquiv (fun _:Fin (n+1)=>Bool)).symm.trans ((Equiv.refl Bool).prodCongr (readRow n))
def bits (n:ℕ):Finset (Fin n)≃(Fin n→Bool) where
  toFun:=fun s i=>decide (i∈s)
  invFun:=fun f=>univ.filter (fun i=>f i=true)
  left_inv s:=by ext i;simp
  right_inv f:=by funext i;simp
def word (n:ℕ):Finset (Fin n)≃Row n:=(bits n).trans (readRow n)
theorem number_read (n:ℕ) (f:Fin n→Bool):number n (readRow n f)=∑i,bit (f i):=by
  induction n with
  | zero=>simp [number]
  | succ n I=>
    rw [Fin.sum_univ_succ];change bit (f 0)+number n (readRow n (Fin.tail f))=_;rw [I];rfl
theorem number_word (n:ℕ) (s:Finset (Fin n)):number n (word n s)=s.card:=by
  rw [word,Equiv.trans_apply,number_read];simp [bits,bit]
theorem amplitude_read (f:ℕ→Spin) (n j:ℕ) (x:Fin n→Bool):
    amplitude f j n (readRow n x)=∏i,f (j+i.val) (x i):=by
  induction n generalizing j with
  | zero=>simp [amplitude]
  | succ n H=>
    rw [Fin.prod_univ_succ];change f j (x 0)*amplitude f (j+1) n (readRow n (Fin.tail x))=_
    rw [H];simp [Nat.add_assoc,Nat.add_comm 1,Fin.tail]
def globalPhase (h:ℕ) (m:ℤ):ℂ:=∏i:Fin (L h),(CircularString.rad:ℂ)*phase (-(i.val:ℝ)*θ h m)
theorem amp_word (h:ℕ) (m:ℤ) (s:Finset (Fin (L h))):
    amplitude (seq (θ h m)) 0 (L h) (word (L h) s)=globalPhase h m*Texture.amp (character h m) s:=by
  have J (i:Fin (L h)):character h m i=phase (2*((i.val:ℝ)*θ h m)):=by
    simp only [character,twist,phase,←Complex.exp_natCast_mul];congr 1;push_cast;ring
  rw [word,Equiv.trans_apply,amplitude_read]
  have M (i:Fin (L h)):seq (θ h m) (0+i.val) (bits (L h) s i)=
      ((CircularString.rad:ℂ)*phase (-(i.val:ℝ)*θ h m))*(if i∈s then character h m i else 1):=by
    by_cases E:i∈s
    · simp only [bits,Equiv.coe_fn_mk,seq,zero_add,helix,E,decide_true,ite_true,J,mul_assoc,←phase_add]
      congr 2;ring
    · simp [bits,seq,helix,E,neg_mul]
  simp_rw [M];rw [Finset.prod_mul_distrib];simp [globalPhase,Texture.amp]
def packet (h:ℕ) (m:ℤ) (s:Finset (Fin (L h))):ℂ:=
    if s.card=h+1 then amplitude (seq (θ h m)) 0 (L h) (word (L h) s) else 0
theorem same_packet (h:ℕ) (m:ℤ) (s:Finset (Fin (L h))):
    packet h m s=globalPhase h m*Texture.projected h m s:=by
  by_cases S:s.card=h+1 <;>simp [packet,Texture.projected,S,amp_word]
theorem cyclic (h:ℕ) (m:ℤ) (p:Equiv.Perm (Fin (L h))) (P:finRotate (L h)*p=p*finRotate (L h)) (s):
    packet h m (Finset.map p.toEmbedding s)=packet h m s:=by rw [same_packet,same_packet,commuting_projected _ _ _ P]
end AdS5CFT4.Perturbative.HelicalTransfer.TraceWords
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.TraceWords.cyclic
