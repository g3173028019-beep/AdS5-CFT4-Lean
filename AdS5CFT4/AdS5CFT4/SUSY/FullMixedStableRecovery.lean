import AdS5CFT4.SUSY.FullMixedStableSlice
/-! Recover full SU traces from their stable injective-color
slice. The true color-linear Fock substitution sums over
*every* assignment into a possibly different target rank M,
including collisions and SU center subtraction. A constant
|S_n| multiplier appears by actual reindexing of color sums.
No independent-necklace assumption or explicit Koszul signs
are needed; the full graded substitution preserves them. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Equiv.Perm
open scoped Classical BigOperators
open SL2Finite (Ix PE E)

lemma color_center_word {K L N M:ℕ}(w:Word K L N)(f:Ix N→Ix M):
    colorMap (fun p=>PE (1/(M:ℂ)) (f p)) (wordState w)=
      suWordState (w.map (fun p=>(p.1,f p.2))):=by
  induction w with
  | nil=>simp [wordState,suWordState,color_vacuum]
  | cons p w IH=>
    rw [wordState,color_create,IH,List.map_cons,suWordState]
    simp [suCreator,projectedMode,modeLinear,Cmat]

def recoveryColor {m N M:ℕ}(hm:0<M)(c:Fin m→Fin M)(i:Fin N):Fin M:=
  if hi:i.val<m then c ⟨i.val,hi⟩ else ⟨0,hm⟩
lemma recovery_embedded {m N M:ℕ}(h:m≤N)(hm:0<M)(c:Fin m→Fin M)(i:Fin m):
    recoveryColor hm c (Fin.castLE h i)=c i:=by
  simp [recoveryColor,i.isLt]
def recoveryMode {m N M:ℕ}(hm:0<M)(c:Fin m→Fin M)(p:Ix N):Ix M:=
  (recoveryColor hm c p.1,recoveryColor hm c p.2)
def recover {K L N M m:ℕ}(hm:0<M):Mix K L N→ₗ[ℂ]Mix K L M:=
  ∑c:Fin m→Fin M,colorMap (fun p=>PE (1/(M:ℂ)) (recoveryMode hm c p))

theorem recover_word {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(a:Fin (m+2)→Label K L)
    (π τ:Equiv.Perm (Fin (m+2))):
    recover (m:=m+2) hm (wordState (List.ofFn (colorWord a π (fixedColors h τ))))=
      suPermTrace (N:=M) a π:=by
  unfold recover
  simp only [LinearMap.sum_apply,color_center_word,List.map_ofFn]
  have E(c:Fin (m+2)→Fin M):
      (fun p:MMode K L N=>(p.1,recoveryMode hm c p.2)) ∘ colorWord a π (fixedColors h τ)=
        colorWord a π (colorReindex τ c):=by
    funext i
    simp [colorWord,fixedColors,recoveryMode,recovery_embedded,colorReindex]
  simp_rw [E]
  change (∑c:Fin (m+2)→Fin M,suWordState (List.ofFn (colorWord a π (colorReindex τ c))))=_
  exact Equiv.sum_comp (colorReindex τ) (fun c=>suWordState (List.ofFn (colorWord a π c)))

theorem recovered_sign_trace {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(s:ℤˣ)(a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))):
    recover (m:=m+2) hm (stableMask h s (offDiag (suPermTrace (N:=N) a π)))=
      if sign π=s then (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) • suPermTrace (N:=M) a π else 0:=by
  rw [actual_slice_trace]
  by_cases P:∀i,π i≠i
  · by_cases Q:sign π=s
    · rw [if_pos ⟨P,Q⟩,if_pos Q,map_sum]
      simp only [recover_word h hm,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
    · simp [Q]
  · have Z:suPermTrace (N:=M) a π=0:=by
      obtain ⟨i,I⟩:∃i,π i=i:=by simpa using P
      exact fixed_cycle_zero hm a π i I
    simp [P,Z]

def signPart {K L m:ℕ}(s:ℤˣ):Module.End ℂ (TraceCoord K L m):=
  Finsupp.linearCombination ℂ (fun t:TraceTag K L m=>if sign t.2=s then tagVector t.1 t.2 else 0)

lemma signPart_single {K L m:ℕ}(s:ℤˣ)(t:TraceTag K L m)(z:ℂ):
    signPart s (Finsupp.single t z)=if sign t.2=s then Finsupp.single t z else 0:=by
  unfold signPart
  rw [Finsupp.linearCombination_single]
  by_cases H:sign t.2=s <;>simp [H,tagVector,Finsupp.smul_single]

theorem sign_recovery_map {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(s:ℤˣ):
    (recover (K:=K) (L:=L) (m:=m+2) hm).comp ((stableMask h s).comp
      (offDiag.comp (traceSynthesis (N:=N) (m:=m))))=
      (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) •
        ((traceSynthesis (N:=M) (m:=m)).comp (signPart s)) :=by
  apply Finsupp.lhom_ext
  intro t z
  have E:Finsupp.single t z=z • tagVector t.1 t.2:=by simp [tagVector,Finsupp.smul_single]
  have RN:traceSynthesis (N:=N) (Finsupp.single t z)=z • suPermTrace t.1 t.2:=by
    rw [E,map_smul,tagSynthesis]
  have RM:traceSynthesis (N:=M) (Finsupp.single t z)=z • suPermTrace t.1 t.2:=by
    rw [E,map_smul,tagSynthesis]
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,signPart_single]
  rw [RN,map_smul,map_smul,map_smul,recovered_sign_trace h hm]
  by_cases H:sign t.2=s
  · rw [if_pos H,if_pos H,RM,smul_comm]
  · rw [if_neg H,if_neg H,map_zero,smul_zero,smul_zero]

theorem stable_signed_relation {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(s:ℤˣ)(v:TraceCoord K L m)
    (H:traceSynthesis (N:=N) v=0):traceSynthesis (N:=M) (signPart s v)=0:=by
  have T:=LinearMap.congr_fun (sign_recovery_map (K:=K) (L:=L) h hm s) v
  change recover (m:=m+2) hm (stableMask h s (offDiag (traceSynthesis (N:=N) v)))=
    (Fintype.card (Equiv.Perm (Fin (m+2))):ℂ) • traceSynthesis (N:=M) (signPart s v) at T
  rw [H,map_zero,map_zero,map_zero] at T
  have A:(Fintype.card (Equiv.Perm (Fin (m+2))):ℂ)≠0:=by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  exact (smul_eq_zero.mp T.symm).resolve_left A

theorem two_sign_parts {K L m:ℕ}(v:TraceCoord K L m):
    signPart 1 v+signPart (-1) v=v :=by
  have E:signPart (K:=K) (L:=L) (m:=m) 1+signPart (-1)=LinearMap.id:=by
    apply Finsupp.lhom_ext
    intro t z
    simp only [LinearMap.add_apply,LinearMap.id_apply,signPart_single]
    rcases Int.units_eq_one_or (sign t.2) with H|H <;>simp [H]
  exact LinearMap.congr_fun E v

theorem stable_to_every_rank_relation {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(v:TraceCoord K L m)
    (H:traceSynthesis (N:=N) v=0):traceSynthesis (N:=M) v=0:=by
  rw [←two_sign_parts v,map_add,stable_signed_relation h hm 1 v H,
    stable_signed_relation h hm (-1) v H,add_zero]

theorem stable_kernel_rank_free {K L N M m:ℕ}(h:m+2≤N)(j:m+2≤M)(v:TraceCoord K L m):
    traceSynthesis (N:=N) v=0↔traceSynthesis (N:=M) v=0 :=
  ⟨stable_to_every_rank_relation h (by omega) v,stable_to_every_rank_relation j (by omega) v⟩

#print axioms recovered_sign_trace
#print axioms stable_signed_relation
#print axioms stable_kernel_rank_free
end AdS5CFT4.SUSY.FullMixed
