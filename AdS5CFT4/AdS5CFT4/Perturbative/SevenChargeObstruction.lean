import AdS5CFT4.Perturbative.TransferPathCharges
import AdS5CFT4.Perturbative.SevenMixingWitness

/-! # Explicit failure of an actual planar commuting transfer charge at finite rank

The coefficient [u²]T(u) acts on the length-seven parity doublet. Its image of
the odd vector contains a fixed nonzero even component, not merely an inferred
symmetry from an energy degeneracy. At finite color rank the exact one-loop
operator on this image has a nonzero residual on traceless rank-four matrices.
This excludes retaining *this very action* as a finite-N symmetry; it does not
exclude a modified higher charge with multitrace corrections. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX
open ThreeMagnon ThreeMagnon.Seven TraceCut Matrix
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def asRow : (w : Word)→Row w.length
  | []=>()
  | p::w=>(p,asRow w)

theorem row_round (w : Word) : rowWord w.length (asRow w)=w := by
  induction w with
  | nil=>rfl
  | cons p w ih=>change p::rowWord w.length (asRow w)=p::w;rw [ih]

def wordCharge (k : ℕ) (w : Word) : Pol ι R :=
  ∑ y : Row w.length,charge (Pol ι R) w.length k (asRow w) y * obs (rowWord w.length y)

theorem wordCharge_paths (k : ℕ) (w : Word) : (wordCharge k w : Pol ι R) =
    ((closed w k).map obs).sum := by
  have H:=charge_readout (letter : Bool→Mat ι (Pol ι R)) w.length k (asRow w)
  simp only [row_round,chain_letter] at H
  exact H

def canon2 (w : Word) := (closed w 2).map canon

set_option maxRecDepth 32768 in
theorem odd_paths :
    (canon2 (word3 3 1 0)++List.replicate 3 (canon (word3 3 1 0))).Perm
    (canon2 (word3 3 0 1)++[canon (word3 4 0 0),canon (word3 2 2 0),canon (word3 2 1 1)]) := by decide

theorem canon2_sum (w : Word) :
    ((canon2 w).map (obs : Word→Pol ι R)).sum=wordCharge 2 w := by
  rw [wordCharge_paths]
  simp [canon2,canon,Function.comp_def,best_obs]

def oddImage : Pol ι R := sevenOdd fun r s t=>wordCharge 2 (word3 r s t)

/-- The scalar-normalized [u²] transfer charge maps 2 odd ↦ even−3 odd. -/
theorem exact_charge_doublet :
    (2*oddImage : Pol ι R)=sevenEven three-3*sevenOdd three := by
  have h := (odd_paths.map (obs : Word→Pol ι R)).sum_eq
  simp only [List.map_append,List.sum_append,canon2_sum,List.map_replicate,List.sum_replicate,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  simp only [canon,best_obs,nsmul_eq_mul] at h
  unfold oddImage sevenEven sevenOdd three
  linear_combination 2*h

/-- On any traceless readout, the failure of exact finite-color conservation on
this odd eigenvector is *half* the already identified even-state double trace. -/
theorem full_charge_defect (φ : Pol ι R→+*S) (h : ∀ f : Bool,φ (obs [f])=0) :
    2*(φ (oneLoop oddImage)-5*(Fintype.card ι:S)*φ oddImage)=φ residual := by
  obtain ⟨O,E⟩:=full_action φ h
  have v:=congrArg φ (exact_charge_doublet (ι:=ι) (R:=R))
  have d:=congrArg (fun p : Pol ι R=>φ (oneLoop p)) (exact_charge_doublet (ι:=ι) (R:=R))
  change φ (oneLoop (2*(oddImage : Pol ι R)))=φ (oneLoop (sevenEven three-3*sevenOdd three)) at d
  have a : oneLoop (2*oddImage : Pol ι R)=2*oneLoop oddImage := loop_nat 2 oddImage
  have b : oneLoop (3*sevenOdd three : Pol ι R)=3*oneLoop (sevenOdd three) := loop_nat 3 _
  rw [a,oneLoop_sub,b] at d
  simp only [map_mul,map_sub,map_ofNat,map_natCast,Nat.cast_ofNat] at d v
  linear_combination d-(5*(Fintype.card ι:S))*v+E-3*O

/-- Actual polynomial measurements: at rank four the normalized D₂ acts on the
odd state with exact eigenvalue 20, but not on its transfer-charge image. -/
theorem rank_four_transfer_obstruction :
    readAt shiftX (diagZ 1 2 4) (oneLoop oddImage)-
      20*readAt shiftX (diagZ 1 2 4) oddImage=2450 := by
  have e:=full_charge_defect (readAt shiftX (diagZ 1 2 4)) (probe_hom_kills 1 2 4)
  rw [two_measured_residuals.1,Fintype.card_fin] at e
  norm_num at e
  linear_combination e/2

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.exact_charge_doublet
#print axioms AdS5CFT4.Perturbative.XXX.rank_four_transfer_obstruction
