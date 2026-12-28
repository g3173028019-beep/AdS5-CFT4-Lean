import AdS5CFT4.Perturbative.CorrelatorNullTripleTopology

/-! Independent original momentum routing of the two genuinely distinct
three-loop color-ordered diagrams, Bern–Dixon–Smirnov hep-th/0505205v3
Eq.3.1 and 3.2. The extra tennis-court numerator is the actual squared
sum of momenta. Only the integrands are related, not their divergent
dimensionally regularized integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open FourMass

theorem ladder_momentum (a b c d y z w:V ℂ):
    let p:=c-y
    let r:=z-c
    let q:=w-c
    let k1:=c-a
    let k2:=a-d
    let k3:=d-b
    let k4:=b-c
    FourMass.sq p*FourMass.sq (p-k1)*FourMass.sq (p-k1-k2)*
      FourMass.sq (p+r)*FourMass.sq r*FourMass.sq (q-r)*FourMass.sq (r-k3-k4)*
      FourMass.sq q*FourMass.sq (q-k4)*FourMass.sq (q-k3-k4)=
    FourMass.dist a y*FourMass.dist c y*FourMass.dist d y*FourMass.dist c z*
      FourMass.dist d z*FourMass.dist b w*FourMass.dist c w*FourMass.dist d w*
      FourMass.dist y z*FourMass.dist z w:=by
  dsimp only
  rw [show c-y-(c-a)=a-y by abel,
    show a-y-(a-d)=d-y by abel,
    show c-y+(z-c)=z-y by abel,
    show w-c-(z-c)=w-z by abel,
    show z-c-(d-b)-(b-c)=z-d by abel,
    show w-c-(b-c)=w-b by abel,
    show w-c-(d-b)-(b-c)=w-d by abel]
  change FourMass.dist c y*FourMass.dist a y*FourMass.dist d y*
    FourMass.dist z y*FourMass.dist z c*FourMass.dist w z*FourMass.dist z d*
    FourMass.dist w c*FourMass.dist w b*FourMass.dist w d=_
  rw [FourMass.dist_symm z y,FourMass.dist_symm z c,FourMass.dist_symm w z,
    FourMass.dist_symm z d,FourMass.dist_symm w c,FourMass.dist_symm w b,FourMass.dist_symm w d]
  ring

theorem tennis_momentum (a b c d y z w:V ℂ):
    let p:=a-y
    let r:=y-w
    let q:=z-a
    let k1:=a-c
    let k2:=c-b
    let k4:=d-a
    (FourMass.sq (p+r),FourMass.sq p*FourMass.sq q*FourMass.sq r*
      FourMass.sq (p-k1)*FourMass.sq (p+r-k1)*FourMass.sq (p+r-k1-k2)*
      FourMass.sq (p+r+k4)*FourMass.sq (q-k4)*FourMass.sq (r+p+q)*FourMass.sq (p+q))=
    (FourMass.dist a w,FourMass.dist a y*FourMass.dist c y*FourMass.dist a z*
      FourMass.dist d z*FourMass.dist b w*FourMass.dist c w*FourMass.dist d w*
      FourMass.dist y z*FourMass.dist y w*FourMass.dist z w):=by
  dsimp only
  rw [show a-y+(y-w)=a-w by abel,
    show a-y-(a-c)=c-y by abel,
    show a-w-(a-c)=c-w by abel,
    show c-w-(c-b)=b-w by abel,
    show a-w+(d-a)=d-w by abel,
    show z-a-(d-a)=z-d by abel,
    show y-w+(a-y)+(z-a)=z-w by abel,
    show a-y+(z-a)=z-y by abel]
  apply Prod.ext
  · rfl
  · change FourMass.dist a y*FourMass.dist z a*FourMass.dist y w*FourMass.dist c y*
      FourMass.dist c w*FourMass.dist b w*FourMass.dist d w*FourMass.dist z d*
      FourMass.dist z w*FourMass.dist z y=_
    rw [FourMass.dist_symm z a,FourMass.dist_symm z d,FourMass.dist_symm z y]
    ring
#print axioms ladder_momentum
#print axioms tennis_momentum
end AdS5CFT4.Perturbative.CorrelatorNullTriple
