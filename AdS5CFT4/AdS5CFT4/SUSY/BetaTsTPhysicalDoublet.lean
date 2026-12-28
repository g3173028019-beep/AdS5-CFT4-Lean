import AdS5CFT4.SUSY.BetaTsTSpinDressing
import AdS5CFT4.SUSY.BetaTsTSeedCount

/-! Apply the original asymmetric TsT spin map to the two genuine
real IIB Majorana–Weyl components, leaving the left component
unchanged. It transports the eight-dimensional neutral seed family
injectively; not a proof of the complete transformed KSE. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.BetaDressing

def dressedMW(lam r s t:ℝ):MWfixed→ₗ[ℝ]MWfixed:=
 RankWall.realLinear16 (Dyon.leftBlock (spinMap lam r s t))
  (Dyon.even_real_left _ (map_even lam r s t) (map_real lam r s t))
lemma dressedMW_inj(lam r s t:ℝ):Function.Injective (dressedMW lam r s t):=by
 intro a b H
 apply Subtype.ext
 apply left_inj_real
 apply map_injective lam r s t
 change spinMap lam r s t *ᵥ left a.val=spinMap lam r s t *ᵥ left b.val
 rw [Dyon.even_apply_left _ (map_even lam r s t),Dyon.even_apply_left _ (map_even lam r s t)]
 exact congrArg (fun v:MWfixed=>left v.val) H

def dressed(lam r s t:ℝ)(v:V16):V16:=MWjoin (mwReal v,dressedMW lam r s t (mwImag v))
theorem dressed_inj(lam r s t:ℝ):Function.Injective (dressed lam r s t):=by
 intro u v H
 unfold dressed at H
 have E:(mwReal u,dressedMW lam r s t (mwImag u))=(mwReal v,dressedMW lam r s t (mwImag v)):=
   MajoranaWeylDecomp.symm.injective H
 have E1:mwReal u=mwReal v:=congrArg Prod.fst E
 have E2:mwImag u=mwImag v:=dressedMW_inj lam r s t (congrArg Prod.snd E)
 apply MajoranaWeylDecomp.injective
 exact Prod.ext E1 E2
theorem neutral_transported(lam r s t:ℝ):
 Module.finrank ℝ BetaSUSY.neutralData=8 ∧
 Function.Injective (fun v:BetaSUSY.neutralData=>dressed lam r s t v.val):=by
 exact ⟨BetaSUSY.neutral_real_dim,(dressed_inj lam r s t).comp Subtype.val_injective⟩
#print axioms dressedMW_inj
#print axioms neutral_transported
end AdS5CFT4.SUSY.IIBSpin.BetaDressing
