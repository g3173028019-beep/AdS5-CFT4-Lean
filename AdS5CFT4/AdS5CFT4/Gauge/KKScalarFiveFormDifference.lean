import AdS5CFT4.Gauge.KKScalarFiveFormStress
/-! Original round-plane scalar RR stress: compare the external
spacelike normal i=1 carrying DT with a distinct external
spacelike slice i=2. Includes the original background F5 and
the independently constructed selfdual scalar pairs. The
background cancels from the difference; the mixed part yields
exactly one half of the genuine tangent angular vector norm. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.IIB.RR Finset
open scoped BigOperators

abbrev ScalarFiveLabel:=Fin 2⊕(Fin 5⊕Fin 5)
def scalarAllSlot(a:ScalarFiveLabel):Sub 5:=
    match a with
    | .inl i=>if i=0 then S5 else A5
    | .inr (.inl j)=>scalarElectricSlot j
    | .inr (.inr j)=>scalarMagneticSlot j
def scalarAllCoeff(f:ℝ)(α:Fin 5→ℝ)(a:ScalarFiveLabel):ℝ:=
    match a with
    | .inl i=>if i=0 then f else -f
    | .inr (.inl j)=> -α j
    | .inr (.inr j)=>(scalarSign j:ℝ)*α j

theorem scalar_slots_injective:Function.Injective scalarAllSlot:=by decide

def scalarFullFive(f:ℝ)(α:Fin 5→ℝ):Form 5:=fun I=>F5 f I+scalarMixedFive α I
theorem scalar_full_selfdual(f:ℝ)(α:Fin 5→ℝ):HodgePair (scalarFullFive f α) (scalarFullFive f α):=by
  intro β
  have A:=star_selfdual f β
  have B:=actual_scalar_mixed_selfdual α β
  have W:wedgeTop β (scalarFullFive f α)=wedgeTop β (F5 f)+wedgeTop β (scalarMixedFive α):=by
    simp [wedgeTop,scalarFullFive,mul_add,Finset.sum_add_distrib]
  have E:inducedInner β (scalarFullFive f α)=inducedInner β (F5 f)+inducedInner β (scalarMixedFive α):=by
    simp [inducedInner,scalarFullFive,mul_add,Finset.sum_add_distrib]
  rw [W,E,A,B]

theorem actual_full_sparse(f:ℝ)(α:Fin 5→ℝ):
    scalarFullFive f α=sparseScalarFive scalarAllSlot (scalarAllCoeff f α):=by
  funext I
  unfold scalarFullFive sparseScalarFive scalarMixedFive
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [scalarAllSlot,scalarAllCoeff,if_true]
  unfold F5 scalarSlotPair signedScalarPair
  simp only [mul_sub,mul_add,Finset.sum_add_distrib]
  have E:(∑j:Fin 5,α j*(-volumeGen (scalarElectricSlot j) I))=
      ∑j:Fin 5,-α j*volumeGen (scalarElectricSlot j) I:=by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have M:(∑j:Fin 5,α j*((scalarSign j:ℝ)*volumeGen (scalarMagneticSlot j) I))=
      ∑j:Fin 5,((scalarSign j:ℝ)*α j)*volumeGen (scalarMagneticSlot j) I:=by
    apply Finset.sum_congr rfl
    intro j _
    ring
  change _=_
  rw [E]
  -- The magnetic companion is exactly comp5 E_j.
  change f*volumeGen S5 I-f*volumeGen A5 I+(_+∑j:Fin 5,α j*((scalarSign j:ℝ)*volumeGen (scalarMagneticSlot j) I))=_
  rw [M]
  simp only [if_neg (show (1:Fin 2)≠0 by decide)]
  ring

theorem scalar_difference_weight(a:ScalarFiveLabel):
    scalarSlotWeight (scalarAllSlot a) 1-scalarSlotWeight (scalarAllSlot a) 2=
      match a with
      | .inl _=>0
      | .inr _=>1:=by
  exact (show ∀a:ScalarFiveLabel,scalarSlotWeight (scalarAllSlot a) 1-
    scalarSlotWeight (scalarAllSlot a) 2=
      match a with | .inl _=>0 | .inr _=>1 by decide) a

theorem actual_scalar_RR_difference(f:ℝ)(α:Fin 5→ℝ):
    scalarRRdiag (scalarFullFive f α) 1-scalarRRdiag (scalarFullFive f α) 2=
      (1/2)*∑j:Fin 5,(α j)^2:=by
  rw [actual_full_sparse,actual_scalar_sparse_diag _ scalar_slots_injective,
    actual_scalar_sparse_diag _ scalar_slots_injective]
  let c:=scalarAllCoeff f α
  change (1/4)*(∑a:ScalarFiveLabel,(c a)^2*(scalarSlotWeight (scalarAllSlot a) 1:ℝ))-
    (1/4)*(∑a:ScalarFiveLabel,(c a)^2*(scalarSlotWeight (scalarAllSlot a) 2:ℝ))=_
  have E:(∑a:ScalarFiveLabel,(c a)^2*(scalarSlotWeight (scalarAllSlot a) 1:ℝ))-
      (∑a:ScalarFiveLabel,(c a)^2*(scalarSlotWeight (scalarAllSlot a) 2:ℝ))=
      ∑a:ScalarFiveLabel,(c a)^2*
        ((scalarSlotWeight (scalarAllSlot a) 1-scalarSlotWeight (scalarAllSlot a) 2:ℤ):ℝ):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    push_cast
    ring
  rw [←mul_sub,E]
  simp_rw [scalar_difference_weight]
  simp only [Fintype.sum_sum_type,scalarAllCoeff,mul_zero,Finset.sum_const_zero,zero_add,
    Int.cast_ofNat,c]
  have S(j:Fin 5):(scalarSign j:ℝ)^2=1:=by exact_mod_cast (scalar_slot_orientation j).2.2.2.2
  simp_rw [neg_sq,mul_pow,S,one_mul,←Finset.sum_mul]
  ring
#print axioms scalar_full_selfdual
#print axioms actual_full_sparse
#print axioms actual_scalar_RR_difference
end AdS5CFT4.Gauge.KKNonAbelian
