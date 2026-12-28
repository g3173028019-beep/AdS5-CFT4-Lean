import AdS5CFT4.Localization.BubbleFirstScreenMoment
import AdS5CFT4.Localization.BubbleFirstScreenCuts

/-! Linearized equations on the actual graded ADHM chain.
At a normalized cut all active reverse arrows and active outgoing
framings have zero tangent coordinate. Only the two cut variables
and infinitesimal changes of the rooted chain can survive. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

theorem edge_constant(m k:ℕ)(v:Data)(T:tangent m (seed m k) v):
    ∀i < m,edgeJet (seed m k) v i=edgeJet (seed m k) v 0:=by
  intro i
  induction i with
  | zero=>intro _;rfl
  | succ i IH=>
    intro I
    have E:=T (i+1) (by omega)
    have Z: i+1 ≠ m:=by omega
    simp only [linMoment,if_neg (Nat.succ_ne_zero i),if_pos I,if_neg Z,Nat.add_sub_cancel,
      add_zero] at E
    rw [←IH (by omega)]
    exact sub_eq_zero.mp E |>.symm

theorem edge_vanish(m k:ℕ)(K:k ≤ m+1)(v:Data)(T:tangent m (seed m k) v):
    ∀i < m,edgeJet (seed m k) v i=0:=by
  intro i I
  rw [edge_constant m k v T i I]
  by_cases H:k=0
  · subst k
    have E:=T 0 (by omega)
    simp [linMoment,seed,jhJet,jlJet,show 0 < m by omega,show 0 ≠ m by omega] at E
    exact E
  · by_cases J:k=m+1
    · subst k
      have E:=T m le_rfl
      simp [linMoment,jhJet,jlJet,seed,show m ≠ 0 by omega] at E
      rw [←edge_constant m (m+1) v T (m-1) (by omega)]
      simpa [seed] using E
    · have A:k-1 < m:=by omega
      rw [←edge_constant m k v T (k-1) A]
      simp [edgeJet,seed,show ¬k-1+1 < k by omega,show ¬k ≤ k-1 by omega]

theorem reverse_variations(m k:ℕ)(K:k ≤ m+1)(v:Data)(T:tangent m (seed m k) v):
    (∀i < m,i+1 < k → v.b i=0) ∧
    (∀i < m,k ≤ i → v.a i=0) ∧
    (0 < k → v.jh=0) ∧ (k ≤ m → v.jl=0):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i I H
    simpa [edgeJet,seed,H,show ¬k ≤ i by omega] using edge_vanish m k K v T i I
  · intro i I H
    simpa [edgeJet,seed,H,show ¬i+1 < k by omega] using edge_vanish m k K v T i I
  · intro H
    have E:=T 0 (by omega)
    by_cases M:m=0
    · subst m
      simp [linMoment,jhJet,jlJet,seed,H,show ¬k ≤ 0 by omega] at E
      exact E
    · have I:0 < m:=by omega
      have F:=edge_vanish m k K v T 0 I
      simp only [linMoment,if_pos rfl,if_pos I,if_neg (show 0 ≠ m by omega),F,sub_zero,zero_add,add_zero] at E
      simpa [jhJet,seed,H] using E
  · intro H
    have E:=T m le_rfl
    by_cases M:m=0
    · subst m
      simp [linMoment,jhJet,jlJet,seed,show ¬0 < k by omega,H] at E
      exact E
    · have F:=edge_vanish m k K v T (m-1) (by omega)
      simp only [linMoment,if_neg M,if_neg (lt_irrefl m),if_pos rfl,F,sub_zero,zero_add,add_zero] at E
      simpa [jlJet,seed,H] using E

-- Use the low endpoint m in the actual reduced infinitesimal gauge action.
def gaugeVel(m:ℕ)(d:Data)(u:ℕ → ℂ):Data:=
    ⟨fun i=>(u (i+1)-u i)*d.a i,fun i=>(u i-u (i+1))*d.b i,
      u 0*d.ih,u m*d.il, -u 0*d.jh,-u m*d.jl⟩

theorem gauge_tangent(m k:ℕ)(u:ℕ → ℂ):tangent m (seed m k) (gaugeVel m (seed m k) u):=by
  intro i I
  have E(j:ℕ):edgeJet (seed m k) (gaugeVel m (seed m k) u) j=0:=by
    unfold edgeJet gaugeVel
    dsimp
    ring
  have F:jhJet (seed m k) (gaugeVel m (seed m k) u)=0:=by
    unfold jhJet gaugeVel
    dsimp
    ring
  have G:jlJet (seed m k) (gaugeVel m (seed m k) u)=0:=by
    unfold jlJet gaugeVel
    dsimp
    ring
  simp [linMoment,E,F,G]

def gaugeRead(m k:ℕ)(v:Data)(i:ℕ):ℂ:=
    if i < k then v.ih+∑j∈range i,v.a j else v.il+∑j∈Ico i m,v.b j

theorem read_high(m k:ℕ)(v:Data)(i:ℕ)(H:i+1 < k):
    gaugeRead m k v (i+1)-gaugeRead m k v i=v.a i:=by
  rw [gaugeRead,if_pos H,gaugeRead,if_pos (by omega),sum_range_succ]
  ring

theorem read_low(m k:ℕ)(v:Data)(i:ℕ)(H:k ≤ i)(I:i < m):
    gaugeRead m k v i-gaugeRead m k v (i+1)=v.b i:=by
  rw [gaugeRead,if_neg (not_lt_of_ge H),gaugeRead,if_neg (by omega)]
  have E:Ico i m=insert i (Ico (i+1) m):=by
    ext j;simp only [mem_Ico,mem_insert];omega
  rw [E,sum_insert (by simp)]
  ring

def cutCoords(m k:ℕ)(v:Data):ℂ × ℂ:=
  if k=0 then (v.ih,v.jh) else if k=m+1 then (v.il,v.jl) else (v.a (k-1),v.b (k-1))

def cutVel(m k:ℕ)(p:ℂ × ℂ):Data:=
  ⟨fun i=>if 0 < k ∧ k ≤ m ∧ i+1=k then p.1 else 0,
    fun i=>if 0 < k ∧ k ≤ m ∧ i+1=k then p.2 else 0,
    if k=0 then p.1 else 0,if k=m+1 then p.1 else 0,
    if k=0 then p.2 else 0,if k=m+1 then p.2 else 0⟩

theorem cut_read(m k:ℕ)(K:k ≤ m+1)(p:ℂ × ℂ):cutCoords m k (cutVel m k p)=p:=by
  by_cases H:k=0
  · simp [cutCoords,cutVel,H]
  · by_cases J:k=m+1
    · simp [cutCoords,cutVel,H,J]
    · simp [cutCoords,cutVel,H,J,show 0 < k by omega,show k ≤ m by omega,show k-1+1=k by omega]

theorem cut_tangent(m k:ℕ)(K:k ≤ m+1)(p:ℂ × ℂ):tangent m (seed m k) (cutVel m k p):=by
  intro i I
  have E(j:ℕ):edgeJet (seed m k) (cutVel m k p) j=0:=by
    by_cases H:0 < k ∧ k ≤ m ∧ j+1=k
    · simp [edgeJet,seed,cutVel,H,show ¬j+1 < k by omega,show ¬k ≤ j by omega]
    · simp [edgeJet,cutVel,H]
  have F:jhJet (seed m k) (cutVel m k p)=0:=by
    by_cases H:k=0 <;>simp [jhJet,seed,cutVel,H,show ¬0 < k ↔ k=0 by omega]
  have G:jlJet (seed m k) (cutVel m k p)=0:=by
    by_cases H:k=m+1
    · simp [jlJet,seed,cutVel,H]
    · simp [jlJet,seed,cutVel,H]
  simp [linMoment,E,F,G]

-- Equality on the actual finite coordinate set (no off-domain data).
def samePhysical(m:ℕ)(v w:Data):Prop:=
    (∀i < m,v.a i=w.a i)∧(∀i < m,v.b i=w.b i)∧
      v.ih=w.ih∧v.il=w.il∧v.jh=w.jh∧v.jl=w.jl

theorem split_tangent(m k:ℕ)(K:k ≤ m+1)(v:Data)(T:tangent m (seed m k) v):
    samePhysical m v (add (cutVel m k (cutCoords m k v))
      (gaugeVel m (seed m k) (gaugeRead m k v))):=by
  obtain ⟨A,B,JH,JL⟩:=reverse_variations m k K v T
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i I
    by_cases H:i+1 < k
    · simp [add,cutVel,gaugeVel,seed,H,show ¬(0 < k ∧ k ≤ m ∧ i+1=k) by omega,read_high m k v i H]
    · by_cases E:k ≤ i
      · simp [add,cutVel,gaugeVel,seed,H,show ¬(0 < k ∧ k ≤ m ∧ i+1=k) by omega,B i I E]
      · have C:i+1=k:=by omega
        simp [add,cutVel,gaugeVel,seed,H,C,cutCoords,show k ≠ 0 by omega,
          show k ≠ m+1 by omega,show 0 < k by omega,show k ≤ m by omega,
          show k-1=i by omega]
  · intro i I
    by_cases H:k ≤ i
    · simp [add,cutVel,gaugeVel,seed,H,show ¬(0 < k ∧ k ≤ m ∧ i+1=k) by omega,read_low m k v i H I]
    · by_cases E:i+1 < k
      · simp [add,cutVel,gaugeVel,seed,H,show ¬(0 < k ∧ k ≤ m ∧ i+1=k) by omega,A i I E]
      · have C:i+1=k:=by omega
        simp [add,cutVel,gaugeVel,seed,H,C,cutCoords,show k ≠ 0 by omega,
          show k ≠ m+1 by omega,show 0 < k by omega,show k ≤ m by omega,
          show k-1=i by omega]
  · by_cases H:k=0
    · subst k;simp [add,cutVel,gaugeVel,seed,cutCoords]
    · simp [add,cutVel,gaugeVel,seed,gaugeRead,H,show 0 < k by omega]
  · by_cases H:k=m+1
    · subst k;simp [add,cutVel,gaugeVel,seed,cutCoords,show ¬m+1=0 by omega]
    · simp [add,cutVel,gaugeVel,seed,gaugeRead,H,show k ≤ m by omega,show ¬m < k by omega]
  · by_cases H:k=0
    · subst k;simp [add,cutVel,gaugeVel,seed,cutCoords]
    · simp [add,cutVel,gaugeVel,seed,cutCoords,H,JH (by omega)]
  · by_cases H:k=m+1
    · subst k;simp [add,cutVel,gaugeVel,seed,cutCoords,show ¬m+1=0 by omega]
    · simp [add,cutVel,gaugeVel,seed,cutCoords,H,JL (by omega)]

theorem gauge_cut_zero(m k:ℕ)(K:k ≤ m+1)(u:ℕ → ℂ):
    cutCoords m k (gaugeVel m (seed m k) u)=(0,0):=by
  by_cases H:k=0
  · simp [cutCoords,gaugeVel,seed,H]
  · by_cases J:k=m+1
    · simp [cutCoords,gaugeVel,seed,H,J]
    · simp [cutCoords,gaugeVel,seed,H,J,show ¬k-1+1 < k by omega,show ¬k ≤ k-1 by omega]

#print axioms split_tangent
#print axioms gauge_cut_zero
#print axioms reverse_variations
#print axioms cut_tangent
#print axioms gauge_tangent
end AdS5CFT4.Localization.BubbleFirstScreen
end
