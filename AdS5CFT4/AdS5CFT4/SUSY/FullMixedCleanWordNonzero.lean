import AdS5CFT4.SUSY.FullMixedInventoryLine
/-! A word of distinct actual mixed modes is nonzero, with
the exact normalized CCR/CAR basis. Use the existing measured
occupation count to ensure that the freshly created odd
species is not already present. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open DerivativeFermion (ixEquiv ebasis)
open scoped Classical

lemma basisState_nonzero {K L N:ℕ}(o:Occ K N)(s:FS L N):
    basisState o s≠0:=by simp [basisState,(ebasis L N).ne_zero]

theorem distinct_word_nonzero {K L N:ℕ}(w:Word K L N)(H:w.Nodup):
    wordState w≠0:=by
  induction w with
  | nil=>simp [wordState,vacuum]
  | cons p w IH=>
    rw [List.nodup_cons] at H
    have V:=IH H.2
    obtain Z|⟨o,s,c,E,D⟩:=word_occupations w
    · exact False.elim (V Z)
    have C:c≠0:=by
      intro T
      exact V (by rw [E,T,zero_smul])
    rw [wordState,E,map_smul]
    apply smul_ne_zero C
    rcases p with ⟨a,i,j⟩
    cases a with
    | inl a=>
      rw [create,basisState,BC_single]
      exact basisState_nonzero _ _
    | inr a=>
      let r:=ixEquiv L N (a,i,j)
      have T:r∉s:=by
        have W:=D ((Sum.inr a,i,j):MMode K L N)
        have A:List.count ((Sum.inr a,i,j):MMode K L N) w=0:=List.count_eq_zero.mpr H.1
        rw [A] at W
        by_contra J
        simpa [basisCount,r,J] using W
      obtain ⟨ε,A,B⟩:=DerivativeFermion.C_basis_absent r s T
      rw [show (ixEquiv L N).symm r=(a,i,j) by simp [r]] at B
      have EN:ε≠0:=by rcases A with rfl|rfl <;> norm_num
      have Q:create (K:=K) (Sum.inr a,i,j) (basisState o s)=
        ((fscale (a,i,j))⁻¹*ε) • basisState o (Insert.insert r s):=by
        simp [create,FC,basisState,FCraw_single,DerivativeFermion.C,LinearMap.mulLeft_apply,
          B,smul_smul,←Finsupp.single_smul]
      rw [Q]
      exact smul_ne_zero (mul_ne_zero (inv_ne_zero (fscale_ne _)) EN) (basisState_nonzero _ _)

theorem distinct_tuple_nonzero {K L N m:ℕ}(f:Fin m→MMode K L N)(I:Function.Injective f):
    wordState (List.ofFn f)≠0:=
  distinct_word_nonzero _ (List.nodup_ofFn.mpr I)

#print axioms distinct_word_nonzero
#print axioms distinct_tuple_nonzero
end AdS5CFT4.SUSY.FullMixed
