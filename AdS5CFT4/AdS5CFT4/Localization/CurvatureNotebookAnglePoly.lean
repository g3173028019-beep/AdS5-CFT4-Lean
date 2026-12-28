import AdS5CFT4.Localization.CurvatureNotebookJet
/-! Exact rational Laurent certificates for the true
weak boundary of the h=gφ angular-first coefficient.
These are unabsorbed source exponentials, distinct from
the earlier fixed-angle weak-g jet. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent

def weakAngRX:Jet:=⟨iX,smul 2 (mul iX iX),smul 2 (mul iX (mul iX iX))⟩
def weakAngRY:Jet:=⟨iY,smul 2 (mul iY iY),smul 2 (mul iY (mul iY iY))⟩
def weakAngRho:Jet:=⟨[],smul 2 one,[]⟩
def weakAngEXP(L:Poly):Jet:=⟨one,smul 2 L,smul 2 (mul L L)⟩
def weakAngE1:Jet:=weakAngEXP (add Jy (smul (-1) Jx))
def weakAngE2:Jet:=weakAngEXP (add Jy Jx)
def weakAngEm:Jet:=weakAngEXP (add Jx (smul (-1) Jy))
def weakAngPlus:Jet:=
    jscale (-2) (both*weakAngRY*weakAngRY*weakAngE1)+
    jscale (-2) (both*weakAngRX*weakAngRY*weakAngE2)+
    jscale 2 (left*weakAngRY*weakAngE1)+jscale 2 (right*weakAngRY*weakAngE1)+
    right*weakAngRho*weakAngRY*weakAngRY*weakAngE1
def weakAngMinus:Jet:=right*weakAngRho*weakAngRX*weakAngRX*weakAngEm
def weakAngD:Poly:=add U (smul (-1) V)
def weakAngMoment1:Poly:=mul weakAngD (add weakAngPlus.c1 (smul (-1) weakAngMinus.c1))
def weakAngMoment2:Poly:=mul (mul weakAngD weakAngD) weakAngPlus.c0

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
lemma weakAng_cert1:moment weakAngMoment1=[⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩]:=by decide +kernel
theorem actual_weakAng_moment1(f P:ℂ):(∫p,eval f P p weakAngMoment1 ∂circle2)=4:=by
  rw [actual_constant_coefficient,weakAng_cert1]
  simp [eval,monEval,char_zero] <;>ring
lemma weakAng_cert2:moment weakAngMoment2=[⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩]:=by decide +kernel
theorem actual_weakAng_moment2(f P:ℂ):(∫p,eval f P p weakAngMoment2 ∂circle2)=-4:=by
  rw [actual_constant_coefficient,weakAng_cert2]
  simp [eval,monEval,char_zero] <;>ring
#print axioms actual_weakAng_moment1
#print axioms actual_weakAng_moment2
end AdS5CFT4.Localization.CurvatureNotebook
