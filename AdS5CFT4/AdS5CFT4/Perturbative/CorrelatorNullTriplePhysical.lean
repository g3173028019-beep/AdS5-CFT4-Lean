import AdS5CFT4.Perturbative.CorrelatorNullTripleSquare
import AdS5CFT4.Perturbative.CorrelatorNullTwoLimit

/-! Actual seven-position insertions, Born normalization and null
ratio. This uses the same tree Wick coefficient and polarization
prefactor as the independently verified one/two-loop bridge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open FourMass CorrelatorNull

def point7(x:X)(y z w:V ℂ):Fin 7→V ℂ:=![x 0,x 1,x 2,x 3,y,z,w]

def W7(x:X)(y z w:V ℂ):Dist:=fun i j=>FourMass.dist (point7 x y z w i) (point7 x y z w j)

theorem W7_sym(x:X)(y z w:V ℂ):∀i j,W7 x y z w i j=W7 x y z w j i:=
    fun _ _=>FourMass.dist_symm _ _

theorem W7_null(x:X)(y z w:V ℂ)(N:nullEdge x):∀e∈nullEdges,W7 x y z w e.1 e.2=0:=by
  obtain ⟨A,B,C,D⟩:=N
  intro e E
  simp [nullEdges] at E
  rcases E with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact (FourMass.dist_symm (x 0) (x 3)).trans D

theorem denominator_actual(x:X)(y z w:V ℂ):
    denominator (W7 x y z w)=spokes x y*spokes x z*spokes x w*
      FourMass.dist y z*FourMass.dist y w*FourMass.dist z w:=rfl

def fgraph3(x:X)(y z w:V ℂ):ℂ:=literalOrbit (W7 x y z w)/(external x*denominator (W7 x y z w))

def inserted3(x:X)(y z w:V ℂ)(κ:ℂ):ℂ:=κ^3/6*external x*fgraph3 x y z w

def canceledRatio3(h:Harm)(x:X)(y z w:V ℂ)(κ:ℂ):ℂ:=
  2*(Rpoly h x/HP h)*Fthree (W7 x y z w) κ

def corr3(h:Harm)(x:X)(y z w:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ):ℂ:=
  2*((dA:ℂ)*κ₀^4)*(Rpoly h x/adj x)*inserted3 x y z w κ₁

theorem external_cancel3(x:X)(y z w:V ℂ)(κ:ℂ)(E:external x≠0):
    inserted3 x y z w κ=Fthree (W7 x y z w) κ:=by
  unfold inserted3 fgraph3 Fthree
  simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,E]

theorem actual_offshell_ratio3(h:Harm)(x:X)(y z w:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)(E:external x≠0):
    corr3 h x y z w κ₀ κ₁ dA/born (edgeCov h x κ₀) dA=canceledRatio3 h x y z w κ₁:=by
  have D:adj x≠0:=fun Z=>E (by simp [external,Z])
  rw [corr3,external_cancel3 x y z w κ₁ E,born_physical,canceledRatio3]
  field_simp [C,K,H,D]

theorem actual_st (x:X)(y z w:V ℂ):st (W7 x y z w)=sInv x*tInv x:=rfl

theorem actual_oldMone(x:X)(y z w:V ℂ)(i:Fin 7)(κ:ℂ):
    Mone (W7 x y z w) κ i=amplitude1 x (point7 x y z w i) κ:=by
  rw [first_amplitude_coefficient]
  rfl

theorem actual_oldMtwo_sym(x:X)(y z w:V ℂ)(j k:Fin 7)(κ:ℂ):
    (Mtwo (W7 x y z w) κ j k+Mtwo (W7 x y z w) κ k j)/2=
      symAmplitude2 x (point7 x y z w j) (point7 x y z w k) κ:=by
  have A(i l:Fin 7):hDen (W7 x y z w) 1 3 0 2 i l=ladderS x (point7 x y z w i) (point7 x y z w l):=by
    unfold hDen ladderS Dy W7
    change FourMass.dist (x 1) (point7 x y z w i)*FourMass.dist (x 0) (point7 x y z w i)*
      FourMass.dist (x 2) (point7 x y z w i)*FourMass.dist (x 3) (point7 x y z w l)*
      FourMass.dist (x 0) (point7 x y z w l)*FourMass.dist (x 2) (point7 x y z w l)*
      FourMass.dist (point7 x y z w i) (point7 x y z w l)=_
    ring
  have B(i l:Fin 7):hDen (W7 x y z w) 0 2 1 3 i l=ladderS (rotate x) (point7 x y z w l) (point7 x y z w i):=by
    unfold hDen ladderS Dy W7 rotate
    rw [show (0:Fin 4)+1=1 by decide,show (1:Fin 4)+1=2 by decide,
      show (2:Fin 4)+1=3 by decide,show (3:Fin 4)+1=0 by decide]
    change FourMass.dist (x 0) (point7 x y z w i)*FourMass.dist (x 1) (point7 x y z w i)*
      FourMass.dist (x 3) (point7 x y z w i)*FourMass.dist (x 2) (point7 x y z w l)*
      FourMass.dist (x 1) (point7 x y z w l)*FourMass.dist (x 3) (point7 x y z w l)*
      FourMass.dist (point7 x y z w i) (point7 x y z w l)=_
    rw [FourMass.dist_symm (point7 x y z w l) (point7 x y z w i)]
    ring
  unfold Mtwo symAmplitude2 amplitude2
  simp only [actual_st,A,B]
  change ((sInv x*tInv x)*(sInv x*(κ^2/ladderS x (point7 x y z w j) (point7 x y z w k))+
    tInv x*(κ^2/ladderS (rotate x) (point7 x y z w k) (point7 x y z w j)))+
    (sInv x*tInv x)*(sInv x*(κ^2/ladderS x (point7 x y z w k) (point7 x y z w j))+
    tInv x*(κ^2/ladderS (rotate x) (point7 x y z w j) (point7 x y z w k))))/2=_
  ring

theorem actual_old_mixed(x:X)(y z w:V ℂ)(κ:ℂ):
    symMixed (W7 x y z w) κ=
      (1/3)*(amplitude1 x y κ*symAmplitude2 x z w κ+
        amplitude1 x z κ*symAmplitude2 x y w κ+amplitude1 x w κ*symAmplitude2 x y z κ):=by
  let V:=W7 x y z w
  have E(i j k:Fin 7):Mone V κ i*Mtwo V κ j k+Mone V κ i*Mtwo V κ k j=
      2*amplitude1 x (point7 x y z w i) κ*
        symAmplitude2 x (point7 x y z w j) (point7 x y z w k) κ:=by
    have T:=actual_oldMtwo_sym x y z w j k κ
    rw [←mul_add,actual_oldMone x y z w i κ]
    rw [←T]
    ring
  unfold symMixed mixed
  norm_num [Fin.sum_univ_succ,ins]
  change (1/6)*(Mone V κ 4*Mtwo V κ 5 6+(Mone V κ 4*Mtwo V κ 6 5+
    (Mone V κ 5*Mtwo V κ 4 6+(Mone V κ 5*Mtwo V κ 6 4+
      (Mone V κ 6*Mtwo V κ 4 5+Mone V κ 6*Mtwo V κ 5 4)))))=_
  have A:=E 4 5 6
  have B:=E 5 4 6
  have C:=E 6 4 5
  rw [show point7 x y z w 4=y by rfl,show point7 x y z w 5=z by rfl,
    show point7 x y z w 6=w by rfl] at A B C
  linear_combination (1/6)*A+(1/6)*B+(1/6)*C

theorem actual_three_loop_square(h:Harm)(x:X)(y z w:V ℂ)(κ:ℂ)
    (N:nullEdge x)(H:HP h≠0)(D:denominator (W7 x y z w)≠0):
    canceledRatio3 h x y z w κ=
      2*(symTriple (W7 x y z w) κ+symMixed (W7 x y z w) κ):=by
  rw [canceledRatio3,null_prefactor h x N H,←actual_st x y z w,mul_assoc,
    three_loop_integrand_identity _ (W7_sym x y z w) (W7_null x y z w N) D]
#print axioms actual_offshell_ratio3
#print axioms actual_oldMone
#print axioms actual_old_mixed
#print axioms actual_three_loop_square
end AdS5CFT4.Perturbative.CorrelatorNullTriple
