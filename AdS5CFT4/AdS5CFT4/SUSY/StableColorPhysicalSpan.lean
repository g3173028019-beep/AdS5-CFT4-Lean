import AdS5CFT4.SUSY.StableColorInvariantLift
/-! Degreewise actual graded word span equals the finite packet
synthesis range. In the stable color range, every genuine Gauss
singlet of that homogeneous SU Fock sector is a sum of literal
multitraces, and conversely. No trace relations are discarded. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset Submodule
open scoped Classical BigOperators Matrix

def wordSpan (K L N m:ℕ) : Submodule ℂ (Mix K L N) :=
  Submodule.span ℂ (Set.range (fun f:Fin (m+2)→MMode K L N=>suWordState (List.ofFn f)))

def traceSpan (K L N m:ℕ) : Submodule ℂ (Mix K L N) :=
  Submodule.span ℂ (Set.range (fun r:Marks K L m×Equiv.Perm (Fin (m+2))=>suPermTrace (N:=N) r.1 r.2))

lemma packet_single_read {K L N m:ℕ} (c:Marks K L m) (x y:ColorWord N (m+2)) :
    packetRead (EuclideanSpace.single (c,x,y) (1:ℂ))=suWordState (List.ofFn (marked c x y)) := by
  rw [packet_read_apply]
  have R (d:Marks K L m):packetMatrix d (EuclideanSpace.single (c,x,y) (1:ℂ))=
      if d=c then Matrix.single x y 1 else 0 := by
    ext u v
    by_cases H:d=c
    · subst d
      simp [packetMatrix,EuclideanSpace.single,PiLp.single_apply,Matrix.single_apply,eq_comm]
    · simp [packetMatrix,EuclideanSpace.single,PiLp.single_apply,H,Ne.symm H]
  simp only [R,apply_ite,map_zero,sum_ite_eq',mem_univ,if_true]
  exact read_single _ _ _ _

theorem packet_range_eq_wordSpan {K L N m:ℕ} :
    LinearMap.range (packetRead (K:=K) (L:=L) (N:=N) (m:=m))=wordSpan K L N m := by
  apply le_antisymm
  · rintro v ⟨P,rfl⟩
    rw [packet_read_apply]
    apply (wordSpan K L N m).sum_mem
    intro c _
    change (∑x:ColorWord N (m+2),∑y:ColorWord N (m+2),
      packetMatrix c P x y • suWordState (List.ofFn (marked c x y)))∈wordSpan K L N m
    apply (wordSpan K L N m).sum_mem
    intro x _
    apply (wordSpan K L N m).sum_mem
    intro y _
    apply (wordSpan K L N m).smul_mem
    exact Submodule.subset_span ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    let c:Marks K L m:=fun i=>(f i).1
    let x:ColorWord N (m+2):=fun i=>(f i).2.1
    let y:ColorWord N (m+2):=fun i=>(f i).2.2
    refine ⟨EuclideanSpace.single (c,x,y) (1:ℂ),?_⟩
    rw [packet_single_read]
    rfl

theorem stable_gauss_iff_trace {K L N m:ℕ} (h:m+2≤N) (v:Mix K L N) :
    v∈wordSpan K L N m∧(∀a b:Fin N,G a b v=0) ↔ v∈traceSpan K L N m := by
  constructor
  · rintro ⟨X,H⟩
    rw [←packet_range_eq_wordSpan] at X
    obtain ⟨q,R⟩:=stable_physical_trace_span h v X H
    rw [R]
    apply (traceSpan K L N m).sum_mem
    intro c _
    apply (traceSpan K L N m).sum_mem
    intro π _
    apply (traceSpan K L N m).smul_mem
    exact Submodule.subset_span ⟨(c,π.symm),rfl⟩
  · intro H
    induction H using Submodule.span_induction with
    | mem x hx=>
      obtain ⟨⟨c,π⟩,rfl⟩:=hx
      constructor
      · change (∑x:ColorWord N (m+2),suWordState (List.ofFn (colorWord c π x)))∈wordSpan K L N m
        apply (wordSpan K L N m).sum_mem
        intro y _
        exact Submodule.subset_span ⟨_,rfl⟩
      · exact fun a b=>actual_su_perm_singlet a b c π
    | zero=>exact ⟨(wordSpan K L N m).zero_mem,fun _ _=>map_zero _⟩
    | add x y _ _ hx hy=>exact ⟨(wordSpan K L N m).add_mem hx.1 hy.1,fun a b=>by rw [map_add,hx.2,hy.2,add_zero]⟩
    | smul z x _ hx=>exact ⟨(wordSpan K L N m).smul_mem z hx.1,fun a b=>by rw [map_smul,hx.2,smul_zero]⟩

#print axioms packet_range_eq_wordSpan
#print axioms stable_gauss_iff_trace
end AdS5CFT4.SUSY.StableColor
