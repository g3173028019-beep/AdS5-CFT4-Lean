import AdS5CFT4.SUSY.FiniteSchurLocalLeg
import AdS5CFT4.SUSY.FiniteSchurOPEInterval
/-! Three actual physical normalized simple seeds produce
an actual common local marginal OPE trajectory. The initial
OPE is the literal selected tensor entry; its phase-independent
derivative at every interior coupling is the physical
horizontal connection and direct tensor insertion. The
previous finite interval bound then applies on closed
subsegments. -/
noncomputable section
open BigOperators Matrix Filter Set
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

structure MarginalSeed (I:Type*)[Fintype I][DecidableEq I](t₀:ℝ) where
  H:ℝ→HMat I
  C:ℝ→HMat I
  g:ℝ
  hermitian:∀t,(H t).IsHermitian
  gpos:0<g
  gap:∀i,2*g≤|seedEnergy (H t₀)-compE (H t₀) (hermitian t₀) i|
  zeroCol:∀i,H t₀ (some i) none=0
  source:∀t i j,HasDerivAt (fun s=>H s i j) (marginalMatrix (C t) i j) t

def matchesSeed{t₀:ℝ}(A:MarginalLeg I)(S:MarginalSeed I t₀):Prop:=
  A.H=S.H∧A.C=S.C∧A.g=S.g∧Continuous A.E∧Continuous A.v∧
  A.E t₀=seedEnergy (S.H t₀)∧A.v t₀=pureSeed

lemma actual_seed_leg_exists{t₀:ℝ}(S:MarginalSeed I t₀):
    ∃δ:ℝ,0<δ∧∃A:MarginalLeg I,matchesSeed A S∧
      ∀t∈Ioo (t₀-δ) (t₀+δ),Nonempty (LegAt A t):=by
  obtain ⟨δ,hδ,A,H,C,g,E,v,E0,V0,L⟩:=
    actual_local_marginal_leg S.H S.C S.hermitian t₀ S.g S.gpos S.gap S.zeroCol S.source
  exact ⟨δ,hδ,A,⟨H,C,g,E,v,E0,V0⟩,L⟩

lemma actual_initial_OPE_read(T:OPETensor I J K):
    triRead T (pureSeed:Option I→ℂ) (pureSeed:Option J→ℂ) (pureSeed:Option K→ℂ)=T none none none:=by
  simp [triRead,Fintype.sum_option,pureSeed]

theorem actual_common_marginal_OPE_path{t₀:ℝ}
    (SA:MarginalSeed I t₀)(SB:MarginalSeed J t₀)(SC:MarginalSeed K t₀)
    (T dT:ℝ→OPETensor I J K)
    (DT:∀t i j k,HasDerivAt (fun s=>T s i j k) (dT t i j k) t):
    ∃δ:ℝ,0<δ∧∃A:MarginalLeg I,∃B:MarginalLeg J,∃C:MarginalLeg K,
      matchesSeed A SA∧matchesSeed B SB∧matchesSeed C SC∧
      localOPE T A.v B.v C.v t₀=T t₀ none none none∧
      ∀t∈Ioo (t₀-δ) (t₀+δ),
        Nonempty (LegAt A t)∧Nonempty (LegAt B t)∧Nonempty (LegAt C t)∧
        HasDerivAt (fun s=>Complex.normSq (localOPE T A.v B.v C.v s))
          (2*(star (localOPE T A.v B.v C.v t)*horizontalOPEjet T (dT t) A.v B.v C.v t).re) t:=by
  obtain ⟨a,ha,A,Am,Al⟩:=actual_seed_leg_exists SA
  obtain ⟨b,hb,B,Bm,Bl⟩:=actual_seed_leg_exists SB
  obtain ⟨c,hc,C,Cm,Cl⟩:=actual_seed_leg_exists SC
  let δ:=min a (min b c)
  have hδ:0<δ:=lt_min ha (lt_min hb hc)
  have da:δ≤a:=min_le_left _ _
  have db:δ≤b:=(min_le_right _ _).trans (min_le_left _ _)
  have dc:δ≤c:=(min_le_right _ _).trans (min_le_right _ _)
  have Z:localOPE T A.v B.v C.v t₀=T t₀ none none none:=by
    unfold localOPE
    rw [Am.2.2.2.2.2.2,Bm.2.2.2.2.2.2,Cm.2.2.2.2.2.2,actual_initial_OPE_read]
  refine ⟨δ,hδ,A,B,C,Am,Bm,Cm,Z,?_⟩
  intro t ht
  have At:t∈Ioo (t₀-a) (t₀+a):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Bt:t∈Ioo (t₀-b) (t₀+b):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Ct:t∈Ioo (t₀-c) (t₀+c):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨LA⟩:=Al t At
  obtain ⟨LB⟩:=Bl t Bt
  obtain ⟨LC⟩:=Cl t Ct
  exact ⟨⟨LA⟩,⟨LB⟩,⟨LC⟩,actual_physical_OPE_flow T (dT t) A.v B.v C.v t
    (DT t) LA.state LB.state LC.state LA.normalized LB.normalized LC.normalized⟩

#print axioms actual_common_marginal_OPE_path
end AdS5CFT4.SUSY.FiniteSchur
