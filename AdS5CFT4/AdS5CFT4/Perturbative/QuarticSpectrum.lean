import AdS5CFT4.Perturbative.TraceProduct

/-! # Exact length-four two-impurity action, including finite-N double traces

A=Tr(XXZZ) and B=Tr(XZXZ) are actual elements of a polynomial ring, not
formal independent single-trace symbols. Thus the identities descend through
all finite-rank trace relations automatically. -/
namespace AdS5CFT4.Perturbative
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def blockFour : Pol ι R := obs [false,false,true,true]
noncomputable def alternatingFour : Pol ι R := obs [false,true,false,true]

@[simp] theorem obs_nil : (obs [] : Pol ι R) = Fintype.card ι := by simp [obs,word]

@[simp] theorem sign_nil : (outSign [] : Pol ι R) = 0 := by
  exact sub_eq_zero.mpr (obs_rotate [false] [true])

@[simp] theorem sign_x : (outSign [false] : Pol ι R) = 0 := by
  exact sub_eq_zero.mpr (obs_rotate [false] [true,false])

@[simp] theorem sign_z : (outSign [true] : Pol ι R) = 0 := by
  exact sub_eq_zero.mpr (obs_rotate [false,true] [true])

@[simp] theorem sign_xz : (outSign [false,true] : Pol ι R) = alternatingFour - blockFour := by
  have t : (obs [true,false,false,true] : Pol ι R) = blockFour :=
    obs_rotate [true] [false,false,true]
  simp [outSign,t,alternatingFour]

@[simp] theorem sign_zx : (outSign [true,false] : Pol ι R) = blockFour - alternatingFour := by
  have t : (obs [false,true,true,false] : Pol ι R) = blockFour :=
    obs_rotate [false,true,true] [false]
  have s : (obs [true,false,true,false] : Pol ι R) = alternatingFour :=
    obs_rotate [true] [false,true,false]
  simp [outSign,t,s]

theorem quartic_block_action :
    oneLoop (blockFour : Pol ι R) = 2 * (Fintype.card ι : Pol ι R) *
      (blockFour - alternatingFour) := by
  change oneLoop (obs [false,false,true,true] : Pol ι R) = _
  rw [oneLoop_channels]
  simp [channel, cuts]
  ring

theorem quartic_alternating_action :
    oneLoop (alternatingFour : Pol ι R) = 4 * (Fintype.card ι : Pol ι R) *
      (alternatingFour - blockFour) := by
  change oneLoop (obs [false,true,false,true] : Pol ι R) = _
  rw [oneLoop_channels]
  simp [channel, cuts]
  ring

/-- The Konishi descendant has one-loop anomalous coefficient 6N, hence
3 gYM² N / (4π²) when nonzero. No assertion on higher orders. -/
theorem quartic_konishi :
    oneLoop ((blockFour : Pol ι R)-alternatingFour) =
      6*(Fintype.card ι : Pol ι R)*(blockFour-alternatingFour) := by
  rw [oneLoop_sub, quartic_block_action, quartic_alternating_action]
  ring

theorem quartic_symmetric :
    oneLoop ((blockFour : Pol ι R)+blockFour+alternatingFour) = 0 := by
  rw [oneLoop_add,oneLoop_add,quartic_alternating_action,quartic_block_action]
  ring

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.quartic_konishi
#print axioms AdS5CFT4.Perturbative.quartic_symmetric
