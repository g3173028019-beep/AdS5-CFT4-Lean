import AdS5CFT4.SUSY.CompactMixedCartanTrace
/-! Literal one-odd single traces of arbitrary scalar degree
preserve the real Gauss and both central constraints, and add
exactly b+1 letters. Arbitrary ordered products are genuine
vectors in the finite physical Fock cut. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def traceOddMat (N:ℕ):ℕ→Fin N→Fin N→Op N
  | 0=>cartFC
  | b+1=>matProduct cartBC (traceOddMat N b)
def traceOdd(N b:ℕ):Op N:=opTrace (traceOddMat N b)
lemma oddMat_cov{N:ℕ}(a b:Fin N)(k:ℕ):upperCov a b (traceOddMat N k):=by
  induction k with
  | zero=>exact cartFC_cov a b
  | succ k ih=>exact product_cov a b _ _ (cartBC_cov a b) ih
lemma G_traceOdd{N:ℕ}(a b:Fin N)(k:ℕ):comm (G a b) (traceOdd N k)=0:=
  trace_cov a b _ (oddMat_cov a b k)

lemma ZB_oddMat{N:ℕ}(hN:0<N)(k:ℕ)(i j:Fin N):comm (ZB N) (traceOddMat N k i j)=0:=by
  induction k generalizing i j with
  | zero=>exact ZB_cartFC i j
  | succ k ih=>simp [traceOddMat,matProduct,comm_sumR,comm_mulR,ZB_cartBC hN,ih]
lemma ZF_oddMat{N:ℕ}(hN:0<N)(k:ℕ)(i j:Fin N):anti (ZF N) (traceOddMat N k i j)=0:=by
  induction k generalizing i j with
  | zero=>exact ZF_cartFC hN i j
  | succ k ih=>simp [traceOddMat,matProduct,anti_sumR,anti_mul_first_even,ZF_cartBC,ih]
lemma ZB_traceOdd{N:ℕ}(hN:0<N)(k:ℕ):comm (ZB N) (traceOdd N k)=0:=by
  simp [traceOdd,opTrace,comm_sumR,ZB_oddMat hN]
lemma ZF_traceOdd{N:ℕ}(hN:0<N)(k:ℕ):anti (ZF N) (traceOdd N k)=0:=by
  simp [traceOdd,opTrace,anti_sumR,ZF_oddMat hN]

lemma length_oddMat(N k:ℕ)(i j:Fin N):
    comm (flavorLength N) (traceOddMat N k i j)=(k+1:ℂ) • traceOddMat N k i j:=by
  induction k generalizing i j with
  | zero=>simpa [traceOddMat] using length_cartFC i j
  | succ k ih=>
    have E:=weight_mat (N:=N) cartBC (traceOddMat N k) 1 ((k:ℂ)+1)
      (fun i j=>by rw [length_cartBC,one_smul]) ih i j
    simpa only [traceOddMat,Nat.cast_succ,add_assoc,add_left_comm,add_comm] using E
lemma length_traceOdd(N k:ℕ):comm (flavorLength N) (traceOdd N k)=(k+1:ℂ) • traceOdd N k:=
  weight_sum _ _ _ fun i _=>length_oddMat N k i i

def traceOddList(N:ℕ):List ℕ→Mix N
  | []=>noZ 1
  | k::l=>traceOdd N k (traceOddList N l)
def oddListLength:List ℕ→ℕ
  | []=>0
  | k::l=>k+1+oddListLength l

theorem actual_traceOddList_physical{N:ℕ}(hN:0<N)(l:List ℕ):
    traceOddList N l∈physicalCut N (oddListLength l):=by
  induction l with
  | nil=>
    exact physicalCut_mem.mpr ⟨by simpa [traceOddList,oddListLength] using length_empty N,
      ZB_empty N,ZF_empty N,G_empty⟩
  | cons k l ih=>
    obtain ⟨hl,hb,hf,hg⟩:=physicalCut_mem.mp ih
    apply physicalCut_mem.mpr
    refine ⟨?_,annihilated_comm _ _ (ZB_traceOdd hN k) hb,
      annihilated_anti _ _ (ZF_traceOdd hN k) hf,
      fun a b=>annihilated_comm _ _ (G_traceOdd a b k) (hg a b)⟩
    have E:=weighted_apply (traceOdd N k) ((k:ℂ)+1) (oddListLength l) (length_traceOdd N k) hl
    simpa only [traceOddList,oddListLength,Nat.cast_add,Nat.cast_one] using E

#print axioms G_traceOdd
#print axioms actual_traceOddList_physical
end AdS5CFT4.SUSY.CompactMixed
