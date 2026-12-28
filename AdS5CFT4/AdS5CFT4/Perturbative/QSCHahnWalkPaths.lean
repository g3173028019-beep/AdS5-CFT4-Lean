import AdS5CFT4.Perturbative.QSCHahnWalkMatrix

/-! Actual arbitrary-length paths in the measured scaled Jacobi
matrix. Boundary crossings have zero weight; each path starts at
a real physical color-chain index, not an infinite-chain guess. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Matrix Finset
abbrev Word(n:ℕ):=Fin n→Bool
def dir(b:Bool):ℤ:=if b then 1 else -1
def valid(S:ℕ)(i:ℤ):Prop:=0 ≤ i ∧ i < (S : ℤ)
instance (S:ℕ)(i:ℤ):Decidable (valid S i):=
    inferInstanceAs (Decidable (0 ≤ i ∧ i < (S : ℤ)))

def edgeWeight(S:ℕ)(i:ℤ)(b:Bool):ℝ:=
    if valid S i∧valid S (i+dir b) then
      if b then 1 else jacBeta (i-1).toNat/(S:ℝ)^2 else 0

def disp: (r:ℕ)→Word r→ℤ
  | 0,_=>0
  | r+1,w=>dir (w 0)+disp r (Fin.tail w)
def pathWeight(S:ℕ):(r:ℕ)→ℤ→Word r→ℝ
  | 0,_,_=>1
  | r+1,i,w=>edgeWeight S i (w 0)*pathWeight S r (i+dir (w 0)) (Fin.tail w)

def walkSum(S r:ℕ)(i j:ℤ):ℝ:=
    ∑w:Word r,if i+disp r w=j then pathWeight S r i w else 0

theorem walkSum_zero(S:ℕ)(i j:ℤ):walkSum S 0 i j=if i=j then 1 else 0:=by
  simp [walkSum,disp,pathWeight]

theorem walkSum_succ(S r:ℕ)(i j:ℤ):
    walkSum S (r+1) i j=edgeWeight S i true*walkSum S r (i+1) j+
      edgeWeight S i false*walkSum S r (i-1) j:=by
  unfold walkSum
  rw [←Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (r+1)=>Bool))
      (fun bw:Bool×Word r=>if i+disp (r+1) (Fin.cons bw.1 bw.2)=j then
        pathWeight S (r+1) i (Fin.cons bw.1 bw.2) else 0) _ (fun _=>rfl),
    Fintype.sum_prod_type]
  simp only [disp,pathWeight,Fin.cons_zero,Fin.tail_cons,←add_assoc,←mul_ite,mul_zero]
  simp [dir,Finset.mul_sum,sub_eq_add_neg,add_comm]

theorem cast_valid(S:ℕ)(i:Fin S):valid S (i.val:ℤ):=by
  have H:=i.isLt
  unfold valid;omega
theorem up_edge(S:ℕ)(i:Fin S):
    edgeWeight S (i.val:ℤ) true=if i.val+1<S then 1 else 0:=by
  have E:valid S ((i.val:ℤ)+1)↔i.val+1<S:=by unfold valid;omega
  simp [edgeWeight,dir,cast_valid,E]
theorem down_edge(S:ℕ)(i:Fin S):
    edgeWeight S (i.val:ℤ) false=if i.val=0 then 0 else jacBeta (i.val-1)/(S:ℝ)^2:=by
  have H:=i.isLt
  have E:valid S ((i.val:ℤ)+ -1)↔i.val≠0:=by unfold valid;omega
  have F:((i.val:ℤ)-1).toNat=i.val-1:=by omega
  by_cases I:i.val=0
  · simp [edgeWeight,dir,I,valid]
  · simp [edgeWeight,dir,cast_valid,E,I,F]

theorem actual_walk_matrix_power(S r:ℕ)(i j:Fin S):
    (walkMatrix S^r) i j=walkSum S r (i.val:ℤ) (j.val:ℤ):=by
  induction r generalizing i with
  | zero=>
    rw [pow_zero,walkSum_zero,Matrix.one_apply]
    have E:((i.val:ℤ)=(j.val:ℤ))↔i=j:=by
      rw [Int.ofNat_inj];exact Fin.ext_iff.symm
    simp [E]
  | succ r ih=>
    rw [pow_succ']
    change (walkMatrix S*ᵥ(fun k=> (walkMatrix S^r) k j)) i=_
    rw [actual_walk_row,walkSum_succ,up_edge,down_edge]
    unfold plusRow minusRow
    have A:(if H:i.val+1<S then (walkMatrix S^r) ⟨i.val+1,H⟩ j else 0)=
        (if i.val+1<S then 1 else 0)*walkSum S r ((i.val:ℤ)+1) (j.val:ℤ):=by
      by_cases H:i.val+1<S
      · rw [dif_pos H,if_pos H,one_mul,ih]
        push_cast; rfl
      · rw [dif_neg H,if_neg H,zero_mul]
    have B:(if i.val=0 then 0 else jacBeta (i.val-1)/(S:ℝ)^2*(walkMatrix S^r) ⟨i.val-1,by omega⟩ j)=
        (if i.val=0 then 0 else jacBeta (i.val-1)/(S:ℝ)^2)*walkSum S r ((i.val:ℤ)-1) (j.val:ℤ):=by
      by_cases I:i.val=0
      · rw [if_pos I,if_pos I,zero_mul]
      · rw [if_neg I,if_neg I,ih]
        have E:((i.val-1:ℕ):ℤ)=(i.val:ℤ)-1:=by omega
        rw [E]
    rw [A,B]

theorem actual_closed_trace(S r:ℕ):
    (∑i:Fin S,(eigval S i)^r)=
      ∑i:Fin S,∑w:Word r,if disp r w=0 then pathWeight S r (i.val:ℤ) w else 0:=by
  rw [←actual_trace_moments,Matrix.trace]
  apply sum_congr rfl;intro i _
  change (walkMatrix S^r) i i=_
  rw [actual_walk_matrix_power,walkSum]
  simp

#print axioms actual_walk_matrix_power
#print axioms actual_closed_trace
end AdS5CFT4.Perturbative.QSC.Hahn
