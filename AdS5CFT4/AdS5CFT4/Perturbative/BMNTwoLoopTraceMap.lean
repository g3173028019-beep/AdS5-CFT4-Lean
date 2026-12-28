import AdS5CFT4.Perturbative.BMNTwoLoopEnergy
import AdS5CFT4.Perturbative.BMNTraceSpectrum

/-! # The two-loop operator as an endomorphism of the *actual* cyclic trace space

The independent three-color test established the half-range trace basis.
We define the interacting row on that basis, and prove it acts on every
redundant gap representative as the original range-two Wilson interaction.
No fictitious independent states for r and J−r remain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Module Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def entry (J r : ℕ) : traceSpace (ι:=ι) J :=if H : r≤J then traceVector J r H else 0
@[simp] theorem entry_in (J r : ℕ) (H : r≤J) : entry (ι:=ι) J r=traceVector J r H :=by simp [entry,H]
def edgeV {V : Type*} [AddCommGroup V] (k J : ℕ) (v : ℕ→V) (r : ℕ) :=
 (if k≤r then v r-v (r-k) else 0)+(if r+k≤J then v r-v (r+k) else 0)
def fullRow {V : Type*} [AddCommGroup V] (J : ℕ) (v : ℕ→V) (r : ℕ) :=
  4 • edgeV 2 J v r-16 • edgeV 1 J v r

theorem map_full {V A : Type*} [AddCommGroup V] [CommRing A] (φ : V→+A) (J r : ℕ) (v : ℕ→V) :
    φ (fullRow J v r)=twoRow J (fun k=>φ (v k)) r :=by
  unfold fullRow edgeV twoRow edge
  simp only [map_sub,map_nsmul,map_add,apply_ite φ,map_zero,nsmul_eq_mul,Nat.cast_ofNat]

theorem two_congr {A : Type*} [CommRing A] {J r : ℕ} (H : r≤J) {u v : ℕ→A} (E : ∀k,k≤J→u k=v k) :
    twoRow J u r=twoRow J v r :=by unfold twoRow;rw [edge_congr 1 J r H E,edge_congr 2 J r H E]

theorem row_coe {J r : ℕ} (H : r≤J) :
    ((fullRow J (entry (ι:=ι) J) r : traceSpace J) : Pol ι ℂ)=d4 (twoWord r (J-r)) :=by
  rw [actual_two_loop H]
  let φ:traceSpace (ι:=ι) J→+Pol ι ℂ:=(traceSpace J).subtype.toAddMonoidHom
  change φ (fullRow J (entry J) r)=_
  rw [map_full];apply two_congr H
  intro k h;rw [entry_in _ _ h];rfl

theorem d4_reversal (r s : ℕ) : (d4 (twoWord r s) : Pol ι ℂ)=d4 (twoWord s r) :=by
  let C : Cyclic (obs (ι:=ι) (R:=ℂ)):=fun a b=>obs_rotate a b
  rw [d4,d4,range2_row C,range2_row C,planar_reversal r s,add_comm (step2 _ r s) _]

def trueD4 (c : ThreeColors ι) (J : ℕ) : traceSpace (ι:=ι) J→ₗ[ℂ]traceSpace (ι:=ι) J :=
  (wordBasis c J).constr ℂ (fun i=>fullRow J (entry J) i)
def readGap (c : ThreeColors ι) (J : ℕ) (f : ℕ→ℂ) : traceSpace (ι:=ι) J→ₗ[ℂ]ℂ :=
  (wordBasis c J).constr ℂ (fun i=>f i)

def Sym (J : ℕ) (f : ℕ→ℂ) :=∀r,r≤J→f (J-r)=f r

theorem act_and_read (c : ThreeColors ι) {J r : ℕ} (H : r≤J) {f : ℕ→ℂ} (sym : Sym J f) :
    trueD4 c J (entry J r)=fullRow J (entry J) r ∧ readGap c J f (entry J r)=f r :=by
  by_cases h : r≤J/2
  · let i : Gap J:=⟨r,by omega⟩
    have e : wordBasis c J i=entry J r:=by apply Subtype.ext;rw [wordBasis_coe,entry_in J r H];rfl
    rw [←e];simp [trueD4,readGap,i]
  · let i : Gap J:=⟨J-r,by omega⟩
    have e : wordBasis c J i=entry J r:=by
      apply Subtype.ext;rw [wordBasis_coe,entry_in J r H]
      simp [cyclicFrame,i,traceVector,show J-(J-r)=r by omega,two_flip (J-r) r]
    rw [←e];simp only [trueD4,readGap,Basis.constr_basis]
    constructor
    · apply Subtype.ext;rw [row_coe (show (i:ℕ)≤J by dsimp [i];omega),row_coe H]
      change d4 (twoWord (J-r) (J-(J-r)))=_
      rw [show J-(J-r)=r by omega,d4_reversal]
    · exact sym r H

theorem measured_row (c : ThreeColors ι) {J r : ℕ} (H : r≤J) {f : ℕ→ℂ} (sym : Sym J f) :
    readGap c J f (trueD4 c J (entry J r))=twoRow J f r :=by
  rw [(act_and_read c H sym).1]
  rw [←LinearMap.toAddMonoidHom_coe,map_full]
  apply two_congr H;intro k h;exact (act_and_read c h sym).2

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.measured_row
