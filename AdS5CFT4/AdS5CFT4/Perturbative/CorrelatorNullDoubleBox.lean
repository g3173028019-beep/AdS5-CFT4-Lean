import AdS5CFT4.Perturbative.CorrelatorNullTwoGraph

/-! Independent color-ordered momentum double boxes of
1007.3246v3 Eqs.(5.11),(5.13), at the same loop measure κ.
The two insertion points in the correlator are unlabelled,
so the momentum integrand is symmetrized in y,z before
identifying it with the connected correlator integrand.
No integral-limit exchange is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass

def ladderS(x:X)(y z:V ℂ):ℂ:=
    Dy x y 0*Dy x y 1*Dy x y 2*FourMass.dist y z*
    Dy x z 0*Dy x z 3*Dy x z 2
def rotate(x:X):X:=fun i=>x (i+1)

theorem ladder_momentum(x:X)(y z:V ℂ):
    let k0:=x 0-y
    let l0:=z-x 0
    FourMass.sq k0*FourMass.sq (k0-p x 0)*FourMass.sq (k0-p x 0-p x 1)*
      FourMass.sq (k0+l0)*FourMass.sq l0*FourMass.sq (l0-p x 3)*
      FourMass.sq (l0-p x 2-p x 3)=ladderS x y z:=by
  dsimp only
  have A:x 0-y-p x 0=x 1-y:=by
    funext j;change x 0 j-y j-(x 0 j-x 1 j)=x 1 j-y j;ring
  have B:x 0-y-p x 0-p x 1=x 2-y:=by
    rw [A];funext j;change x 1 j-y j-(x 1 j-x 2 j)=x 2 j-y j;ring
  have C:x 0-y+(z-x 0)=z-y:=by
    funext j;change x 0 j-y j+(z j-x 0 j)=z j-y j;ring
  have D:z-x 0-p x 3=z-x 3:=by
    funext j;change z j-x 0 j-(x 3 j-x 0 j)=z j-x 3 j;ring
  have E:z-x 0-p x 2-p x 3=z-x 2:=by
    funext j;change z j-x 0 j-(x 2 j-x 3 j)-(x 3 j-x 0 j)=z j-x 2 j;ring
  rw [B,A,C,D,E]
  change Dy x y 0*Dy x y 1*Dy x y 2*FourMass.dist z y*
    FourMass.dist z (x 0)*FourMass.dist z (x 3)*FourMass.dist z (x 2)=ladderS x y z
  rw [FourMass.dist_symm z y,FourMass.dist_symm z (x 0),
    FourMass.dist_symm z (x 3),FourMass.dist_symm z (x 2)]
  rfl

def amplitude2(x:X)(y z:V ℂ)(κ:ℂ):ℂ:=
  sInv x*tInv x*(sInv x*(κ^2/ladderS x y z)+tInv x*(κ^2/ladderS (rotate x) y z))

def symAmplitude2(x:X)(y z:V ℂ)(κ:ℂ):ℂ:=
    (amplitude2 x y z κ+amplitude2 x z y κ)/2

private theorem decompose (A0 A1 A2 A3 B0 B1 B2 B3 C S T κ:ℂ)
    (a0:A0≠0)(a1:A1≠0)(a2:A2≠0)(a3:A3≠0)
    (b0:B0≠0)(b1:B1≠0)(b2:B2≠0)(b3:B3≠0)(c:C≠0):
    2*(S*T)*(κ^2/2*(S*T*C+S*(A1*B3+B1*A3)+T*(A0*B2+B0*A2))/
      ((A0*A1*A2*A3)*(B0*B1*B2*B3)*C))=
    (S*T*(κ/(A0*A1*A2*A3)))*(S*T*(κ/(B0*B1*B2*B3)))+
    (S*T*(S*(κ^2/(A0*A1*A2*C*B0*B3*B2))+
          T*(κ^2/(A1*A2*A3*C*B1*B0*B3)))+
     S*T*(S*(κ^2/(B0*B1*B2*C*A0*A3*A2))+
          T*(κ^2/(B1*B2*B3*C*A1*A0*A3)))):=by
  field_simp [a0,a1,a2,a3,b0,b1,b2,b3,c]
  <;>ring

theorem individual_spoke(x:X)(y:V ℂ)(B:spokes x y≠0)(i:Fin 4):
    Dy x y i≠0:=by
  intro Z
  apply B
  fin_cases i <;> simp [spokes,Dy] at Z ⊢ <;> simp [Z]

theorem two_loop_square_integrand(h:Harm)(x:X)(y z:V ℂ)(κ:ℂ)
    (N:nullEdge x)(H:HP h≠0)(Y:spokes x y≠0)(Z:spokes x z≠0)
    (C:FourMass.dist y z≠0):
    canceledRatio2 h x y z κ=amplitude1 x y κ*amplitude1 x z κ+
      2*symAmplitude2 x y z κ:=by
  rw [canceledRatio2,null_prefactor h x N H,reduced2,actual_five_numerators x y z N,
    first_amplitude_coefficient,first_amplitude_coefficient]
  have E:=decompose (Dy x y 0) (Dy x y 1) (Dy x y 2) (Dy x y 3)
      (Dy x z 0) (Dy x z 1) (Dy x z 2) (Dy x z 3) (FourMass.dist y z)
      (sInv x) (tInv x) κ
      (individual_spoke x y Y 0) (individual_spoke x y Y 1)
      (individual_spoke x y Y 2) (individual_spoke x y Y 3)
      (individual_spoke x z Z 0) (individual_spoke x z Z 1)
      (individual_spoke x z Z 2) (individual_spoke x z Z 3) C
  unfold symAmplitude2 amplitude2 ladderS loopBox
  rw [FourMass.dist_symm z y]
  -- the two rotated cyclic boxes are the other genuine planar orientation
  have EY (i:Fin 4):Dy (rotate x) y i=Dy x y (i+1):=rfl
  have EZ (i:Fin 4):Dy (rotate x) z i=Dy x z (i+1):=rfl
  simp_rw [EY,EZ]
  rw [show (0:Fin 4)+1=1 by decide,show (1:Fin 4)+1=2 by decide,
    show (2:Fin 4)+1=3 by decide,show (3:Fin 4)+1=0 by decide]
  have T (u:ℂ):2*(u/2)=u:=by ring
  rw [T]
  exact E

#print axioms ladder_momentum
#print axioms two_loop_square_integrand
end AdS5CFT4.Perturbative.CorrelatorNull
